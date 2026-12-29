//! Desugaring: the resolved surface program becomes one core [`Program`], the data the textual
//! reader also produces. Type-independent sugar is written out as core nodes (`if`, `and`, `or`,
//! `not`, comparisons, blocks, `let` patterns, records and pipes into functions); what needs a
//! type is left as a node for inference: a field or method access ([`Kind::Member`],
//! [`Kind::Method`]) and a pipe stage whose bare name may be a method ([`Kind::PipeName`]). Every
//! node's type is [`Ty::Unknown`] and its use mode is unset, so the core is not yet typed.
//!
//! Desugaring never copies a subtree and never reorders evaluation: each operand is emitted once,
//! in the order written. The work is a stack of tasks over the parse tree, so nesting costs heap,
//! not Rust stack, and each node is visited once: linear in the program size.
//!
//! Anything the language has but this stage does not yet implement is one `not-supported-yet`
//! diagnostic at the construct, naming the roadmap item that adds it. A program with resolution
//! errors is not desugared.
//!
//! ```
//! use std::io;
//! use std::path::Path;
//! use iona_base::{SourceMap, has_errors};
//! use iona_desugar::desugar;
//! use iona_resolve::resolve_entry;
//!
//! let mut map = SourceMap::default();
//! let mut read = |path: &Path| {
//!     if path == Path::new("main.iona") {
//!         Ok("fn main() -> Int = 42\n".to_string())
//!     } else {
//!         Err(io::Error::new(io::ErrorKind::NotFound, "missing"))
//!     }
//! };
//! let res = resolve_entry(&mut map, Path::new("main.iona"), &mut read);
//! assert!(!res.has_errors());
//! let out = desugar(&map, &res);
//! assert!(!has_errors(&out.diagnostics));
//! assert!(out.bugs.is_empty());
//! ```

#![forbid(unsafe_code)]

mod body;
mod decls;
mod effects;
mod sessions;
mod tests;
mod traits;
mod types;

use std::collections::{HashMap, HashSet};

use iona_base::{Bug, Code, Diagnostic, Phase, SourceMap, Span};
use iona_core::{Body, DefId, DefKind, Lang as CoreLang, Named, Program, SymbolId, Ty, TypeId};
use iona_resolve::{DefId as RDefId, DefKind as RKind, ModId, ModInfo, Res, Resolution};
use iona_syntax::{NodeKind, Tree};

/// The result of desugaring: the program, and every diagnostic and bug found.
pub struct Desugared {
    pub program: Program,
    pub diagnostics: Vec<Diagnostic>,
    pub bugs: Vec<Bug>,
}

/// Desugars a resolved program. `map` holds the source the resolution was made from, so that
/// names and literals can be read. A resolution with errors is not desugared.
pub fn desugar(map: &SourceMap, res: &Resolution) -> Desugared {
    let mut ds = Ds::new(map, res);
    if res.has_errors() {
        ds.bug(
            "a resolution with errors is not desugared",
            "the driver reports resolution errors before desugaring",
        );
        return ds.finish();
    }
    decls::declare(&mut ds);
    if ds.setup_consts() {
        traits::supertraits(&mut ds);
        traits::impl_bounds(&mut ds);
        traits::impl_heads(&mut ds);
        traits::impl_assoc(&mut ds);
        decls::signatures(&mut ds);
        traits::check_impls(&mut ds);
        decls::bodies(&mut ds);
        tests::bodies(&mut ds);
    }
    ds.finish()
}

/// The core ids of the built-in types and constructors that desugaring writes into nodes.
#[derive(Clone, Copy)]
pub(crate) struct Consts {
    pub int: TypeId,
    pub unit: TypeId,
    pub boolean: TypeId,
    pub unknown: TypeId,
    /// The one constructor of `Unit`.
    pub unit_ctor: DefId,
    /// `False` and `True`, in that order.
    pub false_ctor: DefId,
    pub true_ctor: DefId,
    /// `Ok` and `Err`, in that order: the constructors of a `Result`, which `?` matches on.
    pub ok_ctor: DefId,
    pub err_ctor: DefId,
}

/// A declared function whose core definition exists, and what is still to be read from it.
pub(crate) struct FnJob {
    pub module: ModId,
    pub decl: usize,
    pub def: DefId,
}

/// The type a comparison test returns, and its two constructors: `Pass`, and `Fail` over the two
/// operands. It is a type of the test runner's alone, so a run of the program never lowers it.
#[derive(Clone, Copy)]
pub(crate) struct Outcome {
    pub pass: DefId,
    pub fail: DefId,
}

/// A declared data type, and its constructors, to be given their fields.
pub(crate) struct DataJob {
    pub module: ModId,
    pub ctors: Vec<CtorJob>,
}

/// One constructor of a data type: its definition, its index, and the node it is written in.
pub(crate) struct CtorJob {
    pub def: DefId,
    pub index: u32,
    pub node: usize,
    /// Set when the constructor's type is `opaque`, so its fields are hidden outside its module.
    pub hidden: Option<iona_core::Hidden>,
}

/// The state of desugaring: the program being built, the diagnostics, the maps from resolver ids
/// to core ids, and the state of the body being built.
pub(crate) struct Ds<'r> {
    pub map: &'r SourceMap,
    pub res: &'r Resolution,
    pub program: Program,
    pub diags: Vec<Diagnostic>,
    pub bugs: Vec<Bug>,
    /// The core definition of each resolver definition, by resolver index.
    pub core: Vec<Option<DefId>>,
    /// The module and declaration node of each type alias.
    pub aliases: HashMap<RDefId, (ModId, usize)>,
    /// The module and declaration node of each session declaration.
    pub sessions: HashMap<RDefId, (ModId, usize)>,
    /// Memoized interned `SessionId` per declared session.
    pub session_ids: HashMap<RDefId, iona_core::SessionId>,
    /// Active recursive session lowering stack (for de Bruijn indices).
    pub session_stack: Vec<RDefId>,
    /// The position of each type parameter in its declaration's list, by resolver definition. A
    /// parameter's resolver definition belongs to one declaration, so the map is global.
    pub tparams: HashMap<RDefId, u32>,
    /// The names of the functions declared in a type, a trait or an impl: a bare pipe stage with
    /// one of these names may be a method.
    pub method_names: HashSet<SymbolId>,
    /// The core local of each resolver local, per module: indices are resolver local ids.
    pub locals: Vec<Vec<u32>>,
    /// Active lambda capture frames, innermost last. Each frame records which outer locals have
    /// been captured by the lambda body currently being desugared.
    pub(crate) capture_frames: Vec<CaptureFrame>,
    pub fns: Vec<FnJob>,
    /// The `test` declarations, whose bodies are desugared once the constants exist.
    pub tests: Vec<tests::TestJob>,
    pub datas: Vec<DataJob>,
    /// The outcome type of comparison tests, created on the first one.
    pub outcome: Option<Outcome>,
    /// Synthetic structural tuple types keyed by arity `k >= 2`: `(data_def, ctor_def)`.
    pub tuples: HashMap<usize, (DefId, DefId)>,
    /// The comparison that ends the block of the test being desugared, if it ends in one. Its
    /// block reads it as the block's last item.
    pub test_tail: Option<usize>,
    pub consts: Option<Consts>,
    /// The module whose syntax the current function reads.
    pub module: ModId,
    /// The body being built, and the tasks that remain for it.
    pub body: Body,
    pub tasks: Vec<body::Task>,
    /// Whether the type being translated sits in the error position of `Result`, where an error
    /// union may be written. Set by [`types::translate`]'s caller for that argument alone.
    pub union_here: bool,
    /// Set while the return type of a function is translated, for the type it names at its top:
    /// an applied type there may hold references as its arguments. Taken by the type it applies to.
    pub ret_sum: bool,
    /// The implementations declared, until their traits and types are read.
    pub impls: Vec<traits::ImplJob>,
    /// Every trait, in declaration order, until its supertraits are read.
    pub trait_jobs: Vec<traits::TraitJob>,
    /// The required methods of traits that have a default body.
    pub defaults: std::collections::HashSet<DefId>,
    /// The type `Self` means in each implementation, by its resolver definition, once it is read.
    pub impl_heads: HashMap<RDefId, TypeId>,
    /// The traits each type parameter is bounded by directly, by its resolver definition. A projection
    /// `S.Item` is looked up among these and their supertraits.
    pub param_bounds: HashMap<RDefId, Vec<DefId>>,
}

/// Tracks locals bound inside and captured by the lambda currently being desugared.
#[derive(Default)]
pub(crate) struct CaptureFrame {
    /// Locals bound inside this lambda: `resolver_local -> inner_core_local`.
    pub inner_locals: HashMap<u32, u32>,
    /// Captured locals in discovery order: `(outer_core_local, inner_core_local)`.
    pub captures: Vec<(u32, u32)>,
    /// Resolver local -> inner core local for already-captured outer locals.
    pub captured: HashMap<u32, u32>,
}

impl<'r> Ds<'r> {
    fn new(map: &'r SourceMap, res: &'r Resolution) -> Self {
        let locals = res
            .states
            .iter()
            .map(|state| vec![u32::MAX; state.locals.len()])
            .collect();
        Ds {
            map,
            res,
            program: Program::default(),
            diags: Vec::new(),
            bugs: Vec::new(),
            core: vec![None; res.defs.len()],
            aliases: HashMap::new(),
            sessions: HashMap::new(),
            session_ids: HashMap::new(),
            session_stack: Vec::new(),
            tparams: HashMap::new(),
            method_names: HashSet::new(),
            locals,
            capture_frames: Vec::new(),
            fns: Vec::new(),
            tests: Vec::new(),
            datas: Vec::new(),
            outcome: None,
            tuples: HashMap::new(),
            test_tail: None,
            consts: None,
            module: ModId(0),
            body: Body::default(),
            tasks: Vec::new(),
            union_here: false,
            ret_sum: false,
            impls: Vec::new(),
            trait_jobs: Vec::new(),
            defaults: std::collections::HashSet::new(),
            impl_heads: HashMap::new(),
            param_bounds: HashMap::new(),
        }
    }

    /// Records a bug: a condition the front end should have ruled out.
    pub fn bug(&mut self, check: &'static str, detail: &str) {
        self.bugs.push(Bug::new(Phase::Desugar, check, detail));
    }

    /// Reports a construct the compiler does not implement yet. `item` names the roadmap item.
    pub fn unsupported(&mut self, span: Span, what: &str, item: &str) {
        self.diags.push(
            Diagnostic::new(
                Code::NotSupportedYet,
                format!("{what} is not supported yet (roadmap item {item})"),
            )
            .with_primary(span, "not supported yet")
            .with_help(format!("it arrives with roadmap item {item}")),
        );
    }

    /// The core id of a resolver definition, if it has one.
    pub fn core_of(&self, def: RDefId) -> Option<DefId> {
        self.core.get(def.0 as usize).copied().flatten()
    }

    /// The constants, which exist once the lang roles are found. Desugaring of signatures and
    /// bodies runs only then.
    pub fn k(&self) -> Consts {
        self.consts
            .expect("the constants exist once the lang roles are found")
    }

    /// Finds the lang roles of the standard library, and records the built-in types and
    /// constructors. Returns false, with a bug, when a role is missing.
    fn setup_consts(&mut self) -> bool {
        let found = |lang| self.res.lang(lang).and_then(|def| self.core_of(def));
        let (Some(boolean), Some(unit), Some(never), Some(result)) = (
            found(iona_resolve::Lang::Bool),
            found(iona_resolve::Lang::Unit),
            found(iona_resolve::Lang::Never),
            found(iona_resolve::Lang::Result),
        ) else {
            self.bug(
                "the standard library lacks a lang role",
                "bool, unit, never and result are needed by desugaring",
            );
            return false;
        };
        let option = found(iona_resolve::Lang::Option);
        let buf = found(iona_resolve::Lang::Buf);
        let slice = found(iona_resolve::Lang::Slice);
        let byte = found(iona_resolve::Lang::Byte);
        let u64_ty = found(iona_resolve::Lang::U64);
        let string = found(iona_resolve::Lang::String);
        let nonzero = found(iona_resolve::Lang::NonZeroInt);
        let split = found(iona_resolve::Lang::Split);
        let chan = found(iona_resolve::Lang::Chan);
        self.program.lang.set(CoreLang::Bool, boolean);
        self.program.lang.set(CoreLang::Unit, unit);
        self.program.lang.set(CoreLang::Never, never);
        self.program.lang.set(CoreLang::Result, result);
        if let Some(option) = option {
            self.program.lang.set(CoreLang::Option, option);
        }
        if let Some(buf) = buf {
            self.program.lang.set(CoreLang::Buf, buf);
        }
        if let Some(slice) = slice {
            self.program.lang.set(CoreLang::Slice, slice);
        }
        if let Some(byte) = byte {
            self.program.lang.set(CoreLang::Byte, byte);
        }
        if let Some(u64_ty) = u64_ty {
            self.program.lang.set(CoreLang::U64, u64_ty);
        }
        if let Some(string) = string {
            self.program.lang.set(CoreLang::String, string);
        }
        if let Some(nonzero) = nonzero {
            self.program.lang.set(CoreLang::NonZeroInt, nonzero);
        }
        if let Some(split) = split {
            self.program.lang.set(CoreLang::Split, split);
        }
        if let Some(chan) = chan {
            self.program.lang.set(CoreLang::Chan, chan);
        }
        let ctors = |def: DefId| match &self.program.defs[def.index()].kind {
            DefKind::Data { ctors } => ctors.clone(),
            _ => Vec::new(),
        };
        let bool_ctors = ctors(boolean);
        let unit_ctors = ctors(unit);
        let result_ctors = ctors(result);
        let (&[false_ctor, true_ctor], &[unit_ctor], &[ok_ctor, err_ctor]) = (
            bool_ctors.as_slice(),
            unit_ctors.as_slice(),
            result_ctors.as_slice(),
        ) else {
            self.bug(
                "a lang role has the wrong shape",
                "bool has two constructors, unit has one and result has two",
            );
            return false;
        };
        let consts = Consts {
            int: self.program.types.intern(Ty::Int),
            unit: self.program.types.intern(Ty::Data(unit)),
            boolean: self.program.types.intern(Ty::Data(boolean)),
            unknown: self.program.types.intern(Ty::Unknown),
            unit_ctor,
            false_ctor,
            true_ctor,
            ok_ctor,
            err_ctor,
        };
        self.consts = Some(consts);
        true
    }

    /// Computes the capabilities and the entry point, and returns the result.
    fn finish(mut self) -> Desugared {
        if self.consts.is_some() {
            for def in iona_core::capability::compute(&mut self.program) {
                let declared = &self.program.defs[def.index()];
                let (name, span) = (declared.name.clone(), declared.span);
                self.diags.push(
                    Diagnostic::new(
                        Code::UnboundedType,
                        format!("`{name}` contains itself at a larger argument"),
                    )
                    .with_primary(span, "this type is declared here"),
                );
            }
            self.set_main();
        }
        Desugared {
            program: self.program,
            diagnostics: self.diags,
            bugs: self.bugs,
        }
    }

    /// Marks the entry module's `main`, when it is a function with no parameters.
    fn set_main(&mut self) {
        let Some(entry) = self.res.entry else { return };
        let Some(sym) = self.res.names.find("main") else {
            return;
        };
        let Some(bound) = self.res.states[entry.index()]
            .scope
            .get(&sym)
            .and_then(|slots| slots.value)
        else {
            return;
        };
        if let Some(def) = self.core_of(bound.def) {
            self.program.entry_main = Some(def);
            if let DefKind::Fn { params, .. } = &self.program.defs[def.index()].kind
                && params.is_empty()
            {
                self.program.main = Some(def);
            }
        }
    }

    // ----- Reading the syntax of the current module -----

    pub fn info(&self) -> &'r ModInfo {
        let res = self.res;
        &res.modules[self.module.index()]
    }

    pub fn tree(&self) -> &'r Tree {
        &self.info().parsed.tree
    }

    pub fn kind(&self, node: usize) -> NodeKind {
        self.tree().kinds[node]
    }

    pub fn kids(&self, node: usize) -> Vec<usize> {
        self.tree().children(node)
    }

    /// The first child of a kind.
    pub fn child(&self, node: usize, kind: NodeKind) -> Option<usize> {
        let tree = self.tree();
        tree.children(node)
            .into_iter()
            .find(|&k| tree.kinds[k] == kind)
    }

    pub fn has_child(&self, node: usize, kind: NodeKind) -> bool {
        self.child(node, kind).is_some()
    }

    pub fn token_kind(&self, node: usize) -> iona_syntax::TokenKind {
        let info = self.info();
        info.parsed.tokens[self.tree().tokens[node] as usize].kind
    }

    pub fn span(&self, node: usize) -> Span {
        let info = self.info();
        info.parsed.tokens[self.tree().tokens[node] as usize].span
    }

    /// The source text of a node's token.
    pub fn text(&self, node: usize) -> &'r str {
        let map = self.map;
        let span = self.span(node);
        map.text(self.info().file)
            .get(span.start as usize..span.end as usize)
            .unwrap_or("")
    }

    pub fn res_of(&self, node: usize) -> Res {
        self.res.res(self.module, node)
    }

    /// The resolver definition a name node refers to.
    pub fn rdef_kind(&self, def: RDefId) -> RKind {
        self.res.def(def).kind
    }

    // ----- Core construction shared by the passes -----

    /// Appends a core definition.
    pub fn new_def(&mut self, name: &str, span: Span, kind: DefKind) -> DefId {
        let id = DefId::new(self.program.defs.len());
        self.program.defs.push(iona_core::Def {
            name: name.to_string(),
            span,
            kind,
            params: Vec::new(),
            test_only: false,
            owner: None,
            bounds: Vec::new(),
            cap_bounds: Vec::new(),
            effects: Default::default(),
            partial: false,
        });
        id
    }

    /// The symbol for a selector name, interned on first use.
    pub fn symbol(&mut self, text: &str) -> SymbolId {
        self.program.symbol(text)
    }

    /// Whether a selector's name is the name of a method declared in a type, a trait or an impl.
    pub fn is_method_name(&self, symbol: SymbolId) -> bool {
        self.method_names.contains(&symbol)
    }

    /// Appends a length-prefixed list to the body's extra entries, and returns its offset.
    pub fn push_list(&mut self, items: &[u32]) -> u32 {
        iona_core::push_list(&mut self.body.extra, items)
    }

    /// Allocates a core local with the given name, for a binder or a temporary.
    pub fn new_local(&mut self, name: &str) -> u32 {
        let id = self.body.local_names.len() as u32;
        self.body.local_names.push(name.to_string());
        id
    }

    /// The core local of a resolver local of the current module. It was bound earlier in the
    /// body, so a missing entry is a compiler bug.
    pub fn local_of(&mut self, local: iona_resolve::LocalId) -> Option<u32> {
        let mod_idx = self.module.index();
        if let Some(frame) = self.capture_frames.last() {
            if let Some(&inner) = frame.inner_locals.get(&local.0) {
                return Some(inner);
            }
            if let Some(&inner) = frame.captured.get(&local.0) {
                return Some(inner);
            }
            // Look up the nearest enclosing frame, or the top-level function's locals table.
            let outer_core = if self.capture_frames.len() > 1 {
                let prev = &self.capture_frames[self.capture_frames.len() - 2];
                prev.inner_locals
                    .get(&local.0)
                    .or_else(|| prev.captured.get(&local.0))
                    .copied()
                    .unwrap_or(u32::MAX)
            } else {
                self.locals[mod_idx]
                    .get(local.0 as usize)
                    .copied()
                    .unwrap_or(u32::MAX)
            };
            if outer_core != u32::MAX {
                let inner_core = self.new_local(&format!("cap_{}", local.0));
                let frame = self.capture_frames.last_mut().expect("frame exists");
                frame.captured.insert(local.0, inner_core);
                frame.captures.push((outer_core, inner_core));
                return Some(inner_core);
            }
        } else {
            let mapped = self.locals[mod_idx]
                .get(local.0 as usize)
                .copied()
                .unwrap_or(u32::MAX);
            if mapped != u32::MAX {
                return Some(mapped);
            }
        }
        // A construct that is not supported, or is in error, may leave its binders unbound, since
        // it reports its own diagnostic and does not desugar its parts. Its uses then get a local
        // of their own: the program is rejected by that diagnostic, so nothing lowers them.
        if self
            .diags
            .iter()
            .any(|d| d.severity() == iona_base::Severity::Error)
        {
            return Some(self.bind_local(local, "_"));
        }
        self.bug(
            "a local is used before its binder is desugared",
            "the binder of a use precedes it in evaluation order",
        );
        None
    }

    /// Binds a resolver local of the current module to a new core local.
    pub fn bind_local(&mut self, local: iona_resolve::LocalId, name: &str) -> u32 {
        let core = self.new_local(name);
        if let Some(frame) = self.capture_frames.last_mut() {
            frame.inner_locals.insert(local.0, core);
        } else {
            self.locals[self.module.index()][local.0 as usize] = core;
        }
        core
    }

    /// Literal integer value of a node, folded with an optional minus sign. The parser reports
    /// every literal past `Int`'s range, so a value that does not fit here is a compiler bug: it
    /// is reported as one, and the literal is 0.
    pub fn int_value(&mut self, node: usize, negative: bool) -> i64 {
        let value = iona_syntax::int_value(self.text(node));
        let magnitude = i128::try_from(value).ok();
        let signed = magnitude.map(|m| if negative { -m } else { m });
        match signed.and_then(|v| i64::try_from(v).ok()) {
            Some(value) => value,
            None => {
                self.bug(
                    "an integer literal does not fit in Int",
                    "the parser accepted a literal past the range of Int",
                );
                0
            }
        }
    }

    /// The number of parameters of a function, or of fields of a constructor.
    pub fn arity_of(&self, def: DefId) -> usize {
        match &self.program.defs[def.index()].kind {
            DefKind::Fn { params, .. } | DefKind::Intrinsic { params, .. } => params.len(),
            DefKind::Ctor { fields, .. } => fields.len(),
            DefKind::Data { .. } | DefKind::Trait { .. } | DefKind::Impl { .. } => 0,
        }
    }

    /// A named slot of a constructor or a function.
    pub fn named(name: &str, ty: Option<TypeId>, span: Span) -> Named {
        Named {
            hidden: None,
            name: name.to_string(),
            ty,
            span,
            qual: iona_core::BoundaryQual::None,
        }
    }

    /// Returns the canonical synthetic `(data_def, ctor_def)` pair for a tuple of `arity`.
    ///
    /// Tuples desugar directly to single-constructor generic data types `__TupleK[T0, ..., T{K-1}]`,
    /// reusing inference, unification, `Cap::Strict` inheritance, `Own`, layouts, and drop glue.
    pub(crate) fn tuple_def(&mut self, arity: usize, span: Span) -> (DefId, DefId) {
        if let Some(&pair) = self.tuples.get(&arity) {
            return pair;
        }
        let name = format!("__Tuple{arity}");
        let data = self.new_def(&name, span, DefKind::Data { ctors: Vec::new() });
        let mut params = Vec::with_capacity(arity);
        let mut fields = Vec::with_capacity(arity);
        for i in 0..arity {
            let p_sym = self.symbol(&format!("T{i}"));
            params.push(p_sym);
            let p_ty = self.program.types.intern(Ty::Param {
                index: i as u32,
                name: p_sym,
            });
            fields.push(Ds::named("", Some(p_ty), span));
        }
        self.program.defs[data.index()].params = params;
        let ctor = self.new_def(
            &name,
            span,
            DefKind::Ctor {
                data,
                index: 0,
                fields: fields.into(),
                field_index: Default::default(),
            },
        );
        self.program.defs[data.index()].kind = DefKind::Data { ctors: vec![ctor] };
        self.program.defs[ctor.index()].params = self.program.defs[data.index()].params.clone();
        self.tuples.insert(arity, (data, ctor));
        (data, ctor)
    }
}
