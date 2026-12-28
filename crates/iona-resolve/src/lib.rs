//! Name resolution and modules for the surface language.
//!
//! The entry file is the root of a package, and its directory is the source root. Module `a.b`
//! is `a/b.iona` under it; paths that start with `std` name the standard library, which is
//! embedded in the compiler ([`stdlib`](self)). [`resolve_entry`] loads every module the program
//! reaches, then resolves each module in dependency order:
//!
//! 1. the declarations of the module become definitions, in its scope, and the members of its
//!    types, traits, resources and impls become definitions owned by them;
//! 2. its imports bind qualifiers and names, and its exports are the public bindings;
//! 3. its bodies are walked, and every name node receives a [`Res`]: a local, a definition, or
//!    nothing.
//!
//! What is decided here is named in each module's `collect`, `imports` and `walk` documentation.
//! What is left for later stages is in [`walk`]: field and method access after the head of a
//! path, method names, bare pipe stages that may be methods, and trait-method and associated-type
//! projections. Each of these has a `Res` of `Nothing`.
//!
//! Resolution costs one hash lookup per name per scope it passes, and the walk is iterative, so
//! the whole pass is linear in the size of the program.
//!
//! ```
//! use std::io;
//! use std::path::Path;
//! use iona_base::SourceMap;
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
//! ```

#![deny(unsafe_code)]

mod collect;
mod ids;
mod imports;
mod load;
mod stdlib;
mod walk;

use std::collections::HashMap;
use std::io;
use std::path::Path;

use iona_base::{Code, Diagnostic, FileId, SourceMap, Span};
use iona_syntax::{NodeKind, Parsed, TokenKind};

pub use ids::{
    Bound, Def, DefId, DefKind, Interner, Lang, Local, LocalId, ModId, Ns, Res, Slots, Sym, closest,
};

/// How many unknown names get a suggested name in one resolution. Each suggestion scans the
/// names in scope, so the bound keeps the total work linear whatever the number of errors.
const SUGGESTION_BUDGET: usize = 32;

/// A module's source and syntax, fixed once it is loaded.
pub struct ModInfo {
    pub name: Sym,
    pub file: FileId,
    pub std: bool,
    /// The tokens and the parse tree. Diagnostics are reported by [`Resolution::diagnostics`].
    pub parsed: Parsed,
    /// The module's own definition, which a qualifier binds to.
    pub def: DefId,
}

/// What resolution decides about one module.
#[derive(Default)]
pub struct ModState {
    /// The `res` column, parallel to the parse tree: one entry per node.
    pub res: Vec<Res>,
    pub locals: Vec<Local>,
    /// The module's own scope: its declarations and imports.
    pub scope: HashMap<Sym, Slots>,
    /// The scope of each `tests` block: the names declared inside it.
    pub tests: Vec<HashMap<Sym, Slots>>,
    /// The index in `tests` of each `tests` node.
    pub tests_of: HashMap<u32, usize>,
    /// The names other modules may import: the public bindings of the scope.
    pub exports: HashMap<Sym, Slots>,
    /// Each `Import` node and the module it names.
    pub imports: HashMap<u32, Option<ModId>>,
    /// The definition each declaration node introduces.
    pub node_defs: HashMap<u32, DefId>,
}

/// The output of resolution. It owns everything; later stages read its columns and tables.
pub struct Resolution {
    /// The modules, indexed by [`ModId`].
    pub modules: Vec<ModInfo>,
    /// The per-module results, indexed by [`ModId`].
    pub states: Vec<ModState>,
    pub names: Interner,
    /// Every definition of the program, indexed by [`DefId`].
    pub defs: Vec<Def>,
    /// The members of a type, trait, resource or impl, by parent and name. Constructors,
    /// fields, methods, resource operations and associated types are members.
    pub members: HashMap<(DefId, Sym), DefId>,
    /// The definition each lang role marks, indexed by `Lang as usize`.
    pub lang: [Option<DefId>; Lang::COUNT],
    /// The built-in type `Int`, which is declared in no module.
    pub int: Option<DefId>,
    /// The candidate sets of [`Res::Candidates`], by index: the constructors of sum types that
    /// share a name, in binding order.
    pub candidates: Vec<Vec<DefId>>,
    /// The modules in dependency order. Empty if the import graph has a cycle.
    pub order: Vec<ModId>,
    /// The entry module, if the file could be read.
    pub entry: Option<ModId>,
    /// The lexical, syntax and resolution diagnostics, in the order they were found.
    pub diagnostics: Vec<Diagnostic>,
}

impl Resolution {
    /// What a name node of a module refers to.
    pub fn res(&self, module: ModId, node: usize) -> Res {
        self.states
            .get(module.index())
            .and_then(|s| s.res.get(node))
            .copied()
            .unwrap_or_default()
    }

    pub fn def(&self, def: DefId) -> &Def {
        &self.defs[def.0 as usize]
    }

    /// The constructors of a candidate set.
    pub fn candidates_of(&self, index: u32) -> &[DefId] {
        self.candidates
            .get(index as usize)
            .map_or(&[], Vec::as_slice)
    }

    pub fn lang(&self, lang: Lang) -> Option<DefId> {
        self.lang[lang as usize]
    }

    pub fn name(&self, sym: Sym) -> &str {
        self.names.get(sym)
    }

    pub fn module_name(&self, module: ModId) -> &str {
        self.names.get(self.modules[module.index()].name)
    }

    pub fn local(&self, module: ModId, local: LocalId) -> Option<&Local> {
        self.states
            .get(module.index())?
            .locals
            .get(local.0 as usize)
    }

    /// The span of a definition's name, where its declaration is.
    pub fn span_of(&self, def: DefId) -> Span {
        self.defs[def.0 as usize].span
    }

    /// Whether any error was reported.
    /// A debug listing of where each decided name and binder refers, one per line, as
    /// `module:line:column -> target`. A target is `module:line:column` of its definition, or
    /// `local:line:column` of its binder. Names left to inference are not listed.
    pub fn debug_shadowing(&self, map: &SourceMap) -> String {
        let mut out = String::new();
        for (index, info) in self.modules.iter().enumerate() {
            let module = ModId(index as u32);
            let tree = &info.parsed.tree;
            for node in 0..tree.len() {
                if !matches!(tree.kinds[node], NodeKind::Name | NodeKind::Bind) {
                    continue;
                }
                let target = match self.res(module, node) {
                    Res::Def(def) => {
                        let d = self.def(def);
                        let lc = map.line_col(d.span.file, d.span.start);
                        format!("{}:{}:{}", self.module_name(d.module), lc.line, lc.column)
                    }
                    Res::Candidates(_) => continue,
                    Res::Nothing => continue,
                    Res::Local(local) => match self.local(module, local) {
                        Some(l) => {
                            let lc = map.line_col(l.span.file, l.span.start);
                            format!("local:{}:{}", lc.line, lc.column)
                        }
                        None => continue,
                    },
                };
                let span = info.parsed.tokens[tree.tokens[node] as usize].span;
                let lc = map.line_col(info.file, span.start);
                out.push_str(&format!(
                    "{}:{}:{} -> {target}\n",
                    self.module_name(module),
                    lc.line,
                    lc.column
                ));
            }
        }
        out
    }

    pub fn has_errors(&self) -> bool {
        iona_base::has_errors(&self.diagnostics)
    }
}

/// The compiler-wide context of resolution. The per-module results are kept apart in
/// [`ModState`]s, so a module can be processed while the others are read.
pub(crate) struct Cx<'a> {
    pub map: &'a SourceMap,
    pub mods: &'a [ModInfo],
    pub states: Vec<ModState>,
    pub names: Interner,
    pub defs: Vec<Def>,
    pub members: HashMap<(DefId, Sym), DefId>,
    pub diags: Vec<Diagnostic>,
    pub lang: [Option<DefId>; Lang::COUNT],
    pub budget: usize,
    pub prelude: Option<ModId>,
    pub self_sym: Sym,
    /// The built-in type `Int`, which every module sees after the prelude.
    pub int: Option<DefId>,
    pub int_sym: Sym,
    /// The candidate sets, and the index of each set already interned.
    pub candidates: Vec<Vec<DefId>>,
    pub candidate_ids: HashMap<Vec<DefId>, u32>,
}

impl Cx<'_> {
    /// The index of a candidate set, interned so that equal sets share one entry.
    pub(crate) fn intern_candidates(&mut self, defs: Vec<DefId>) -> u32 {
        if let Some(&index) = self.candidate_ids.get(&defs) {
            return index;
        }
        let index = self.candidates.len() as u32;
        self.candidate_ids.insert(defs.clone(), index);
        self.candidates.push(defs);
        index
    }
}

/// The context of one module being resolved: the program's context, the module's syntax, and
/// the module's results so far.
pub(crate) struct Mx<'w, 'a> {
    pub cx: &'w mut Cx<'a>,
    pub info: &'a ModInfo,
    pub st: ModState,
    pub m: ModId,
}

/// A definition to add.
pub(crate) struct New {
    pub kind: DefKind,
    pub name: Sym,
    pub span: Span,
    pub public: bool,
    pub opaque: bool,
    pub parent: Option<DefId>,
}

impl<'a> Mx<'_, 'a> {
    pub fn add_def(&mut self, new: New) -> DefId {
        let id = DefId(self.cx.defs.len() as u32);
        self.cx.defs.push(Def {
            kind: new.kind,
            name: new.name,
            module: self.m,
            span: new.span,
            public: new.public,
            opaque: new.opaque,
            parent: new.parent,
            sum_ctor: false,
        });
        id
    }

    pub fn kind(&self, node: usize) -> NodeKind {
        self.info.parsed.tree.kinds[node]
    }

    pub fn kids(&self, node: usize) -> Vec<usize> {
        self.info.parsed.tree.children(node)
    }

    /// The first child of a kind.
    pub fn child(&self, node: usize, kind: NodeKind) -> Option<usize> {
        let tree = &self.info.parsed.tree;
        tree.children(node)
            .into_iter()
            .find(|&k| tree.kinds[k] == kind)
    }

    /// The token a node is anchored at.
    pub fn token(&self, node: usize) -> &'a iona_syntax::Token {
        let info = self.info;
        let index = info.parsed.tree.tokens[node] as usize;
        &info.parsed.tokens[index]
    }

    pub fn span(&self, node: usize) -> Span {
        self.token(node).span
    }

    pub fn tok_kind(&self, node: usize) -> TokenKind {
        self.token(node).kind
    }

    /// Whether a node has a keyword child of this token kind (a `pub`, for example).
    pub fn has_kw(&self, node: usize, kind: TokenKind) -> bool {
        let tree = &self.info.parsed.tree;
        tree.children(node).into_iter().any(|k| {
            tree.kinds[k] == NodeKind::Kw
                && self.info.parsed.tokens[tree.tokens[k] as usize].kind == kind
        })
    }

    /// The source text of a node's token. The text belongs to the source map, not to `self`.
    pub fn text(&self, node: usize) -> &'a str {
        let map: &'a SourceMap = self.cx.map;
        let span = self.span(node);
        map.text(self.info.file)
            .get(span.start as usize..span.end as usize)
            .unwrap_or("")
    }

    pub fn set(&mut self, node: usize, res: Res) {
        if let Some(slot) = self.st.res.get_mut(node) {
            *slot = res;
        }
    }

    pub fn intern(&mut self, text: &str) -> Sym {
        self.cx.names.intern(text)
    }

    pub fn name_of(&self, sym: Sym) -> &str {
        self.cx.names.get(sym)
    }

    pub fn module_name_of(&self, module: ModId) -> &str {
        self.cx.names.get(self.cx.mods[module.index()].name)
    }

    /// Whether a definition can be used from this module.
    pub fn visible(&self, def: DefId) -> bool {
        let d = &self.cx.defs[def.0 as usize];
        d.public || d.module == self.m
    }

    /// Reports a use of a definition that is not visible here.
    pub fn private(&mut self, span: Span, name: &str, def: DefId) {
        let d = self.cx.defs[def.0 as usize];
        let owner = self.module_name_of(d.module).to_string();
        let message = if d.opaque {
            format!("`{name}` is hidden by `opaque` in module `{owner}`")
        } else {
            format!("`{name}` is private to module `{owner}`")
        };
        self.cx.diags.push(
            Diagnostic::new(Code::PrivateAccess, message)
                .with_primary(span, "not visible from this module")
                .with_secondary(d.span, "private, declared here"),
        );
    }
}

/// Resolves the program whose entry file is `entry`. Files are read through `read`, so a driver
/// reads them from disk and a test may supply them in memory. Every file read is added to `map`,
/// so diagnostics can be rendered against it.
pub fn resolve_entry(
    map: &mut SourceMap,
    entry: &Path,
    read: &mut dyn FnMut(&Path) -> io::Result<String>,
) -> Resolution {
    let mut names = Interner::default();
    let program = load::load(map, entry, read, &mut names);
    let map: &SourceMap = map;
    let mut diags = program.diagnostics;

    let mut defs: Vec<Def> = Vec::new();
    let mut mods: Vec<ModInfo> = Vec::new();
    let mut states: Vec<ModState> = Vec::new();
    for (i, module) in program.modules.into_iter().enumerate() {
        let mut parsed = module.parsed;
        diags.append(&mut parsed.diagnostics);
        let short = names
            .get(module.name)
            .rsplit('.')
            .next()
            .unwrap_or_default()
            .to_string();
        let short = names.intern(&short);
        let id = ModId(i as u32);
        let def = DefId(defs.len() as u32);
        defs.push(Def {
            kind: DefKind::Module,
            name: short,
            module: id,
            span: Span {
                file: module.file,
                start: 0,
                end: 0,
            },
            public: false,
            opaque: false,
            parent: None,
            sum_ctor: false,
        });
        let len = parsed.tree.len();
        mods.push(ModInfo {
            name: module.name,
            file: module.file,
            std: module.std,
            parsed,
            def,
        });
        states.push(ModState {
            res: vec![Res::Nothing; len],
            imports: module
                .imports
                .into_iter()
                .collect::<HashMap<u32, Option<ModId>>>(),
            ..ModState::default()
        });
    }

    let self_sym = names.intern("Self");
    let int_sym = names.intern("Int");
    // `Int` is built in: it is declared in no module, and has the span of the entry file's start.
    let int = mods.first().map(|first| {
        let id = DefId(defs.len() as u32);
        defs.push(Def {
            kind: DefKind::Type,
            name: int_sym,
            module: ModId(0),
            span: Span {
                file: first.file,
                start: 0,
                end: 0,
            },
            public: true,
            opaque: false,
            parent: None,
            sum_ctor: false,
        });
        id
    });
    let mut cx = Cx {
        map,
        mods: &mods,
        states,
        names,
        defs,
        members: HashMap::new(),
        diags,
        lang: [None; Lang::COUNT],
        budget: SUGGESTION_BUDGET,
        prelude: program.prelude,
        self_sym,
        int,
        int_sym,
        candidates: Vec::new(),
        candidate_ids: HashMap::new(),
    };
    if !program.cyclic {
        for &m in &program.order {
            process_module(&mut cx, m);
        }
        // A role the library marks only in its internals (the buffers) need not be declared.
        for lang in Lang::ALL.into_iter().filter(|lang| !lang.optional_in_std()) {
            if cx.lang[lang as usize].is_none() {
                cx.diags.push(Diagnostic::new(
                    Code::LangRoleMissing,
                    format!(
                        "the standard library has no declaration marked `lang \"{}\"`",
                        lang.word()
                    ),
                ));
            }
        }
    }
    let Cx {
        names,
        defs,
        members,
        diags,
        lang,
        states,
        candidates,
        ..
    } = cx;
    Resolution {
        modules: mods,
        states,
        names,
        defs,
        members,
        lang,
        order: program.order,
        entry: program.entry,
        diagnostics: diags,
        int,
        candidates,
    }
}

/// Resolves one module: its declarations, its imports and exports, then its bodies.
fn process_module<'a>(cx: &mut Cx<'a>, m: ModId) {
    let mods: &'a [ModInfo] = cx.mods;
    let info: &'a ModInfo = &mods[m.index()];
    let st = std::mem::take(&mut cx.states[m.index()]);
    let mut mx = Mx {
        cx: &mut *cx,
        info,
        st,
        m,
    };
    collect::collect_module(&mut mx);
    imports::process(&mut mx);
    imports::exports(&mut mx.st);
    walk::walk_module(&mut mx);
    let st = mx.st;
    cx.states[m.index()] = st;
}
