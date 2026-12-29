//! Lowers the typed core to SIR: one forward pass over each function's body.
//!
//! The core is read after Own has checked it. Own's residue carries the facts that are decided
//! there (scope-end drops, match releases, the roots of each reference, which assignments
//! replace a value, and the parameters the result may refer to), and this pass only turns them
//! into statements. It decides no ownership: a fact is read from the residue or from the core's
//! types, never recomputed.
//!
//! Each node is visited once, by an explicit task stack, so the pass is linear in the size of the
//! body. Every value is put in a temporary, except a path, which is an operand of its place. A
//! `let` and a `match` open a region of their own, and the value they leave is declared in the
//! enclosing region before the region opens.

use std::collections::HashMap;

use iona_base::scc::components;
use iona_base::{FileId, SourceMap, Span as CoreSpan};
use iona_core::{
    Body, DefId, DefKind, Evidence, FUNCTION_SCOPE, Kind, Lang, NO_INST, Named, Owner, Program,
    RefRoots, Ty as CoreTy, TypeId as CoreTypeId, UseMode,
};

mod chain;
mod matches;
mod tailcall;
mod unions;

use chain::{ChainArm, deref_of};
use tailcall::{ArmScope, Callee, Shared};

use crate::model::{
    Arm, ArmKey, Ctor, CtorId, Data, DataId, Field, FnId, Function, Global, GlobalDef, GlobalId,
    ImplDef, Local, LocalId, LocalKind, MatchMode, Module, Operand, Place, ProviderSpec, Range,
    RefMode, Region, RegionId, Roots, Rvalue, Span, Stmt, Sym, TraitDef, Ty, TyId, Widening,
    Witness,
};

/// Why a body could not be lowered.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LowerError {
    /// A form the lowering does not handle yet. It is a limit of the compiler, not of the program.
    /// `item` is the roadmap item that adds it, or empty when there is none.
    Unsupported {
        what: &'static str,
        span: CoreSpan,
        item: &'static str,
    },
    /// A fact the core or Own should have provided is missing or inconsistent: a compiler bug.
    Bug { check: &'static str, detail: String },
}

/// Lowers a checked program to SIR. Every function with a body is lowered; the program must have
/// been read and checked without errors.
pub fn lower(program: &Program, map: &SourceMap) -> Result<Module, LowerError> {
    lower_with_defs(program, map).map(|(module, _)| module)
}

/// The core definitions a lowered module came from: the definition of each data type and of each
/// function, by id. Monomorphization reads the core's capabilities through the data types.
#[derive(Clone, Debug, Default)]
pub struct Origins {
    pub data: Vec<DataOrigin>,
    pub func: Vec<DefId>,
}

/// What a data type of the module is in the core: a declared data type, or an error union, which has
/// no definition of its own.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataOrigin {
    Def(DefId),
    /// The union with this index in the core's interner.
    Union(u32),
}

/// Lowers a checked program to SIR, and returns with it the core definitions it came from. The
/// definitions that exist only for the tests are not lowered: a run of the program pays nothing for
/// them. [`lower_tests_with_defs`] lowers them too.
pub fn lower_with_defs(
    program: &Program,
    map: &SourceMap,
) -> Result<(Module, Origins), LowerError> {
    lower_defs(program, map, false)
}

/// As [`lower_with_defs`], and also lowers the definitions of the `test` declarations and the types
/// the test runner makes, so that each test is a function of the module.
pub fn lower_tests_with_defs(
    program: &Program,
    map: &SourceMap,
) -> Result<(Module, Origins), LowerError> {
    lower_defs(program, map, true)
}

fn lower_defs(
    program: &Program,
    map: &SourceMap,
    include_tests: bool,
) -> Result<(Module, Origins), LowerError> {
    let mut lw = Lowering::new(program, map);
    lw.include_tests = include_tests;
    lw.declare_items()?;
    lw.declare_applied()?;
    lw.m.seal_applied()
        .map_err(|message| bug("an applied type", message))?;
    lw.declare_supers()?;
    // The recursive groups: the strongly connected components of the call graph, once per program.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); program.defs.len()];
    for (index, def) in program.defs.iter().enumerate() {
        if !lw.lowered(def) {
            continue;
        }
        if let DefKind::Fn {
            body: Some(body), ..
        } = &def.kind
        {
            for i in 0..body.len() {
                if body.kind[i] == Kind::Call {
                    edges[index].push(body.payload[i] as usize);
                }
            }
        }
    }
    // A trait's required method has no body, so it is a node of its own. Its calls reach each
    // implementation's method through it, so a recursion through the trait is one component.
    for def in program.defs.iter() {
        let DefKind::Impl {
            trait_def, methods, ..
        } = &def.kind
        else {
            continue;
        };
        let Some(trait_def) = program.defs.get(trait_def.index()) else {
            continue;
        };
        let DefKind::Trait { methods: required } = &trait_def.kind else {
            continue;
        };
        for (slot, method) in methods.iter().enumerate() {
            let (Some(method), Some(&required)) = (method, required.get(slot)) else {
                continue;
            };
            edges[required.index()].push(method.index());
        }
    }
    lw.group = components(&edges);
    lw.group_calls = vec![0; program.defs.len()];
    for (index, def) in program.defs.iter().enumerate() {
        let DefKind::Fn { params, body, .. } = &def.kind else {
            continue;
        };
        if !lw.lowered(def) {
            continue;
        }
        // A body-less function has no function here: a trait's required method has its calls made
        // at the implementation, and a resource operation is a host operation, which is not lowered
        // yet (its calls are reported as unsupported, at the call).
        let Some(body) = body.as_deref() else {
            continue;
        };
        let fid = lw.fn_of[index].expect("a declared function has an id");
        lw.caller = index;
        let mut f = lw.function(body, params, def.name.as_str(), fid)?;
        f.type_names = lw.param_names(&def.params);
        f.witnesses = def.bounds.len() as u32;
        lw.m.fns[fid.0 as usize] = f;
    }
    lw.assoc_tables(program)?;
    let mut data_def = vec![DataOrigin::Def(DefId::new(0)); lw.m.datas.len()];
    for (def, data) in lw.data_of.iter().enumerate() {
        if let Some(data) = data {
            data_def[data.ix()] = DataOrigin::Def(DefId::new(def));
        }
    }
    for (index, data) in lw.union_of.iter().enumerate() {
        if let Some(data) = data {
            data_def[data.ix()] = DataOrigin::Union(index as u32);
        }
    }
    let mut func_def = vec![DefId::new(0); lw.m.fns.len()];
    for (def, fid) in lw.fn_of.iter().enumerate() {
        if let Some(fid) = fid {
            func_def[fid.ix()] = DefId::new(def);
        }
    }
    Ok((
        lw.m,
        Origins {
            data: data_def,
            func: func_def,
        },
    ))
}

fn bug(check: &'static str, detail: impl Into<String>) -> LowerError {
    LowerError::Bug {
        check,
        detail: detail.into(),
    }
}

/// A value on the stack: an operand, and the type of the value it holds.
#[derive(Clone, Copy)]
struct Val {
    op: Operand,
    ty: TyId,
}

/// The work left, in the order it runs: `Visit` evaluates a node, `Finish` emits what the node
/// does once its children are done, and the others are the steps between a node's children.
#[derive(Clone, Copy)]
enum Task {
    Visit(usize),
    Finish(usize),
    /// Binds a `let`'s pattern to the value its value child left.
    BindLet(usize),
    /// Drops the value a sequence's first part left.
    Discard,
    /// Turns a match's scrutinee value into the place the match reads.
    MatchScrut(usize),
    /// Opens a `for` loop's body region and declares its loop variable.
    ForStart(usize),
    /// Opens a `with` override's body region and binds its provider local.
    WithStart(usize),
}

/// A region under construction: its locals, and its statements with their spans.
#[derive(Default)]
struct Buf {
    locals: Vec<LocalId>,
    stmts: Vec<(Stmt, Option<Span>)>,
    /// The indices of the statements that are tail calls: the function's tail column.
    tails: Vec<usize>,
}

/// One arm as it is built, before its binders and body are placed in the function's arrays.
struct ArmDef {
    key: ArmKey,
    binders: Vec<LocalId>,
    body: RegionId,
}

/// A match in progress: what it reads, and the arms done so far.
struct MatchFrame {
    node: usize,
    dst: LocalId,
    /// The matched data type, or `None` for an `Int` match.
    data: Option<DataId>,
    mode: MatchMode,
    /// The place the match reads. Set when the scrutinee is known.
    scrut: Option<Place>,
    /// For an `Int` match: the scrutinee's value, which the default arm copies from.
    int_temp: Option<LocalId>,
    /// For an `Int` match: the place its scrutinee names, when it names one. A catch-all binder
    /// that Own holds as a reference of the scrutinee borrows this place, not the copy.
    int_place: Option<Place>,
    /// The reference a by-reference match consumes by moving it, released after the match.
    consumed: Option<LocalId>,
    /// The temporary that holds a reference scrutinee which is not a place, released after the match.
    scrut_ref: Option<LocalId>,
    arms: Vec<ArmDef>,
    /// Whether the match is a chain: its arms are tried in turn, in the done block.
    chain: bool,
    /// The done block of a chain, once its first arm has started.
    done: Option<usize>,
}

enum Frame {
    Let {
        /// The `let` node: its scope is the node.
        node: usize,
        dst: LocalId,
        /// The levels a destructuring `let` opens for its pattern, which stay open for its body.
        levels: Vec<chain::Level>,
        /// The roots of the value, when it is a reference.
        value_roots: Option<Roots>,
        /// The temporary that holds a reference value a destructuring `let` matches through.
        value_ref: Option<LocalId>,
        /// The number of droppable lets in scope when the `let` began: its own binder, if it has
        /// one, is the last of them.
        lets_mark: usize,
    },
    Match(MatchFrame),
    Arm {
        dst: LocalId,
        key: ArmKey,
        binders: Vec<LocalId>,
    },
    ChainArm(ChainArm),
    For {
        var: LocalId,
    },
    With {
        spec: u32,
        provider: LocalId,
        dst: LocalId,
    },
}

struct Lowering<'a> {
    program: &'a Program,
    map: &'a SourceMap,
    /// The span of the definition whose signature is lowered, for an error about its types.
    def_span: Option<CoreSpan>,
    m: Module,
    data_of: Vec<Option<DataId>>,
    /// The widening functions of error unions already built, by the pair of union indices.
    wideners: HashMap<(u32, u32), GlobalId>,
    ctor_of: Vec<Option<CtorId>>,
    /// The data type of each error union, by the union's index in the core's interner.
    union_of: Vec<Option<DataId>>,
    global_of: Vec<Option<GlobalId>>,
    fn_of: Vec<Option<FnId>>,
    /// Whether the definitions that exist only for the tests are lowered too.
    include_tests: bool,
    ty_memo: HashMap<CoreTypeId, TyId>,
    file_syms: HashMap<FileId, Sym>,
    unit_ctor: Option<CtorId>,
    unit_ty: Option<TyId>,
    int_ty: TyId,
    tmp: Sym,
    result: Sym,

    // The function being lowered.
    body: Option<&'a Body>,
    bufs: Vec<Buf>,
    open: Vec<usize>,
    locals: Vec<Local>,
    local_of: Vec<Option<LocalId>>,
    lists: Vec<LocalId>,
    operands: Vec<Operand>,
    steps: Vec<u32>,
    arms: Vec<Arm>,
    tasks: Vec<Task>,
    vals: Vec<Val>,
    frames: Vec<Frame>,
    /// The nodes whose value is the function's result, which is written straight to `_0` so that
    /// a call there is a tail call. Only for a result that is not a reference.
    tail: Vec<bool>,
    tail_ok: bool,
    /// The recursive group of each definition: its strongly connected component in the call
    /// graph. A call is a tail call only when its callee is in the caller's group.
    group: Vec<u32>,
    /// The definition whose body is being lowered.
    caller: usize,
    /// For each definition, the calls in the body being lowered to callees of the caller's group.
    group_calls: Vec<u32>,
    /// The type arguments of the calls and constructions of the body being lowered, in one array.
    type_args: Vec<TyId>,
    /// The witnesses of calls in the function being lowered, a run per call.
    witnesses: Vec<Witness>,
    /// Resolved provider tables for `Stmt::WithProvider` in the function being lowered.
    providers: Vec<ProviderSpec>,
    /// The index in the module's implementations of each implementation definition.
    impl_of: Vec<Option<u32>>,
    /// The index in the module's traits of each trait definition.
    trait_of: Vec<Option<u32>>,
    /// The function of each trait method that has a default body, by the method's definition.
    default_of: Vec<Option<GlobalId>>,

    /// The arm and match scopes enclosing the current point, innermost last.
    arm_scopes: Vec<ArmScope>,
    /// The droppable `let` binders in scope, innermost last. Each is hoisted to the body's region.
    lets: Vec<LocalId>,
    /// Whether each local is a droppable `let` binder or parameter in scope.
    live: Vec<bool>,
    /// The number of droppable parameters.
    param_drops: usize,
    /// The labelled block that holds the body when it has early exits, which exits leave; the
    /// shared exit chain follows it.
    exit_block: Option<usize>,
    /// The shared tail blocks of the body being lowered, one per callee that needs them.
    shared: Vec<Shared>,
    shared_of: HashMap<usize, usize>,
    /// The node each callee's shared block wraps: the lowest common ancestor of its calls. The
    /// block is placed there, so that its sites exit only the scopes between themselves and it.
    wrap_at: HashMap<usize, Vec<usize>>,
    /// The nodes being lowered that a shared block wraps, with where their statements begin.
    marks: Vec<tailcall::Mark>,
    /// The callees with a shared block planned at some node.
    planned: std::collections::HashSet<usize>,
    /// The lets in scope where a callee's shared block is wrapped: the lets of the enclosing
    /// scopes, which every site shares. A let pushed after it belongs to one site and is released
    /// there.
    common_lets: HashMap<usize, usize>,
}

impl<'a> Lowering<'a> {
    fn new(program: &'a Program, map: &'a SourceMap) -> Self {
        let mut m = Module::new();
        let int_ty = m.intern(Ty::Int);
        let tmp = m.sym("_t");
        let result = m.sym("_0");
        Lowering {
            def_span: None,
            program,
            map,
            include_tests: false,
            m,
            data_of: vec![None; program.defs.len()],
            wideners: HashMap::new(),
            ctor_of: vec![None; program.defs.len()],
            union_of: vec![None; program.types.union_count()],
            global_of: vec![None; program.defs.len()],
            fn_of: vec![None; program.defs.len()],
            impl_of: vec![None; program.defs.len()],
            trait_of: vec![None; program.defs.len()],
            default_of: vec![None; program.defs.len()],
            ty_memo: HashMap::new(),
            file_syms: HashMap::new(),
            unit_ctor: None,
            unit_ty: None,
            int_ty,
            tmp,
            result,
            body: None,
            bufs: Vec::new(),
            open: Vec::new(),
            locals: Vec::new(),
            local_of: Vec::new(),
            lists: Vec::new(),
            operands: Vec::new(),
            steps: Vec::new(),
            arms: Vec::new(),
            tasks: Vec::new(),
            vals: Vec::new(),
            frames: Vec::new(),
            tail: Vec::new(),
            tail_ok: false,
            group: Vec::new(),
            caller: 0,
            group_calls: Vec::new(),
            type_args: Vec::new(),
            witnesses: Vec::new(),
            providers: Vec::new(),

            arm_scopes: Vec::new(),
            lets: Vec::new(),
            live: Vec::new(),
            param_drops: 0,
            exit_block: None,
            shared: Vec::new(),
            shared_of: HashMap::new(),
            wrap_at: HashMap::new(),
            marks: Vec::new(),
            planned: std::collections::HashSet::new(),
            common_lets: HashMap::new(),
        }
    }

    /// Whether a definition is lowered: every one, except those that exist only for the tests, unless
    /// the tests are lowered too.
    fn lowered(&self, def: &iona_core::Def) -> bool {
        self.include_tests || !def.test_only
    }

    /// Declares the module's data types, constructors, intrinsics, globals and functions, so that
    /// bodies can refer to any of them.
    fn declare_items(&mut self) -> Result<(), LowerError> {
        let program = self.program;
        self.m.resources = program
            .resources
            .iter()
            .map(|res| crate::model::ResourceDesc {
                name: program.symbols[res.name.index()].clone(),
                ops: res
                    .ops
                    .iter()
                    .map(|op| program.defs[op.index()].name.clone())
                    .collect(),
            })
            .collect();
        // A generic data type is declared only when some application names it: a type is used only
        // through an application, so a generic type nothing applies is never needed, and a program
        // that declares one and never uses it lowers as it did before generics.
        let mut applied = vec![false; program.defs.len()];
        for index in 0..program.types.len() {
            if let CoreTy::Apply(head, _) = program.types.get(CoreTypeId::new(index))
                && let CoreTy::Data(def) = program.types.get(head)
            {
                applied[def.index()] = true;
            }
        }
        // Data types first, so that field types can refer to any of them.
        for (index, def) in program.defs.iter().enumerate() {
            if let DefKind::Data { .. } = def.kind
                && (def.arity() == 0 || applied[index])
                && self.lowered(def)
            {
                // The head of `Int`'s implementations is named by its own word: `Int` is a keyword of the
                // textual form, and the head is not a data type a program can name.
                let name = if program.is_int_head(DefId::new(index)) {
                    self.m.sym("int_head")
                } else {
                    self.m.sym(&def.name)
                };
                let id = DataId(self.m.datas.len() as u32);
                let param_names = self.param_names(&def.params);
                self.m.datas.push(Data {
                    name,
                    owned: program.cap.get(index).is_some_and(|c| c.is_owned()),
                    strict: program.cap.get(index).is_some_and(|c| c.is_strict()),
                    group: id,
                    tag: false,
                    ctors: Range { start: 0, len: 0 },
                    lang: program.lang.role_of(DefId::new(index)),
                    args: Vec::new(),
                    param_names,
                });
                self.data_of[index] = Some(id);
                if self.m.datas[id.0 as usize].lang == Some(Lang::Unit) {
                    self.unit_ty = Some(self.m.intern(Ty::Data(id)));
                }
            }
        }
        // The groups, once every data type has its id: a group's representative is a data type.
        for (index, def) in program.defs.iter().enumerate() {
            if let DefKind::Data { .. } = def.kind
                && self.data_of[index].is_some()
            {
                let rep = program.group.get(index).map_or(index, |g| g.index());
                let Some(group) = self.data_of.get(rep).copied().flatten() else {
                    return Err(bug("a recursive group has no data type", def.name.clone()));
                };
                let id = self.data_of[index].expect("a data type has an id");
                self.m.datas[id.0 as usize].group = group;
            }
        }
        for (index, def) in program.defs.iter().enumerate() {
            let DefKind::Data { ctors } = &def.kind else {
                continue;
            };
            let Some(data) = self.data_of[index] else {
                continue;
            };
            let start = self.m.ctors.len() as u32;
            for (tag, &ctor_def) in ctors.iter().enumerate() {
                let DefKind::Ctor { fields, .. } = &program.defs[ctor_def.index()].kind else {
                    return Err(bug("a data type lists a non-constructor", def.name.clone()));
                };
                let field_start = self.m.fields.len() as u32;
                for (k, named) in fields.iter().enumerate() {
                    let ty = self.field_ty(named)?;
                    // A positional field has no name in the core; the textual form needs one, so it
                    // is named by its position.
                    let text = if named.name.is_empty() {
                        format!("f{k}")
                    } else {
                        named.name.clone()
                    };
                    let name = self.m.sym(&text);
                    self.m.fields.push(Field { name, ty });
                }
                let cname = self.m.sym(&program.defs[ctor_def.index()].name);
                let cid = CtorId(self.m.ctors.len() as u32);
                self.m.ctors.push(Ctor {
                    name: cname,
                    data,
                    tag: tag as u32,
                    fields: Range {
                        start: field_start,
                        len: self.m.fields.len() as u32 - field_start,
                    },
                });
                self.ctor_of[ctor_def.index()] = Some(cid);
                if self.m.datas[data.0 as usize].lang == Some(Lang::Unit) {
                    self.unit_ctor = Some(cid);
                }
            }
            self.m.datas[data.0 as usize].ctors = Range {
                start,
                len: self.m.ctors.len() as u32 - start,
            };
            self.m.seal_data(data);
        }
        self.declare_unions(program)?;
        for (index, def) in program.defs.iter().enumerate() {
            self.def_span = Some(def.span);
            if !self.lowered(def) {
                continue;
            }
            match &def.kind {
                DefKind::Intrinsic {
                    prim, params, ret, ..
                } => {
                    let Some(prim) = *prim else {
                        return Err(bug("intrinsic", "a rejected intrinsic reached lowering"));
                    };
                    let mut tys = Vec::with_capacity(params.len());
                    for named in params.iter() {
                        tys.push(self.field_ty(named)?);
                    }
                    let ret = self.ret_ty(*ret, def.name.as_str())?;
                    let name = self.m.sym(&def.name);
                    let iid = self.m.push_intrinsic(prim, tys, ret);
                    self.global_of[index] = Some(self.push_global(name, GlobalDef::Intrinsic(iid)));
                }
                DefKind::Fn { ret, body, .. } => {
                    // A body-less function that no trait declares is a resource operation: it is
                    // not lowered, so it gets no global.
                    if body.is_none() && def.owner.is_none() {
                        continue;
                    }
                    if let Some(Owner::Trait { slot, .. }) = def.owner {
                        // A required method has no function: its calls are made at the implementation.
                        let name = self.m.sym(&def.name);
                        self.global_of[index] =
                            Some(self.push_global(name, GlobalDef::Method(slot)));
                        // A default method is a function of `Self`, which an implementation that does not
                        // define the method uses.
                        if body.is_some() {
                            let ret = self.ret_ty(*ret, def.name.as_str())?;
                            let fid = FnId(self.m.fns.len() as u32);
                            self.m.fns.push(Function::new(name, ret, self.result));
                            self.fn_of[index] = Some(fid);
                            self.default_of[index] =
                                Some(self.push_global(name, GlobalDef::Fn(fid)));
                        }
                        continue;
                    }
                    let ret = self.ret_ty(*ret, def.name.as_str())?;
                    let name = self.m.sym(&def.name);
                    let fid = FnId(self.m.fns.len() as u32);
                    self.m.fns.push(Function::new(name, ret, self.result));
                    self.fn_of[index] = Some(fid);
                    self.global_of[index] = Some(self.push_global(name, GlobalDef::Fn(fid)));
                }
                _ => {}
            }
        }
        // The traits, once their methods have globals.
        for (index, def) in program.defs.iter().enumerate() {
            let DefKind::Trait { methods } = &def.kind else {
                continue;
            };
            if !self.lowered(def) {
                continue;
            }
            let mut globals = Vec::with_capacity(methods.len());
            for method in methods {
                let global = self.global_of[method.index()]
                    .ok_or_else(|| bug("a trait", "a method has no global"))?;
                globals.push(global);
            }
            self.trait_of[index] = Some(self.m.traits.len() as u32);
            let name = self.m.sym(&def.name);
            self.m.traits.push(TraitDef {
                name,
                methods: globals,
            });
        }
        // The implementations, once the methods they define have globals.
        for (index, def) in program.defs.iter().enumerate() {
            let DefKind::Impl {
                trait_def,
                head,
                methods,
                ..
            } = &def.kind
            else {
                continue;
            };
            if !self.lowered(def) {
                continue;
            }
            let DefKind::Trait {
                methods: trait_methods,
            } = &program.defs[trait_def.index()].kind
            else {
                return Err(bug("an implementation", "its trait is not a trait"));
            };
            let mut globals = Vec::with_capacity(trait_methods.len());
            let mut defaulted = Vec::with_capacity(trait_methods.len());
            for slot in 0..trait_methods.len() {
                if let Some(method) = methods.get(slot).copied().flatten() {
                    let global = self.global_of[method.index()]
                        .ok_or_else(|| bug("an implementation", "a method has no global"))?;
                    globals.push(global);
                    defaulted.push(false);
                    continue;
                }
                let default = self.default_of[trait_methods[slot].index()].ok_or_else(|| {
                    bug(
                        "an implementation",
                        "an implementation lacks a method of its trait",
                    )
                })?;
                globals.push(default);
                defaulted.push(true);
            }
            let data = self.data_of[head.index()]
                .ok_or_else(|| bug("an implementation", "its type is not a data type"))?;
            let trait_index = self.trait_of[trait_def.index()]
                .ok_or_else(|| bug("an implementation", "its trait is not lowered"))?;
            self.impl_of[index] = Some(self.m.impls.len() as u32);
            self.m.impls.push(ImplDef {
                trait_index,
                head: data,
                methods: globals,
                defaulted,
                supers: Vec::new(),
            });
        }
        Ok(())
    }

    /// The evidence of each implementation's supertraits, once every implementation has its index:
    /// the witnesses of the bounds its default methods take after the first.
    fn declare_supers(&mut self) -> Result<(), LowerError> {
        let program = self.program;
        for (index, def) in program.defs.iter().enumerate() {
            let DefKind::Impl { supers, .. } = &def.kind else {
                continue;
            };
            let Some(at) = self.impl_of[index] else {
                continue;
            };
            let mut out = Vec::with_capacity(supers.len());
            for term in supers {
                out.push(self.witness(term)?);
            }
            self.m.impls[at as usize].supers = out;
        }
        Ok(())
    }

    /// Declares every saturated application in the core, with its capability. A partial application
    /// is on the way to one and is no value's type, so it is not declared.
    fn declare_applied(&mut self) -> Result<(), LowerError> {
        let program = self.program;
        for index in 0..program.types.len() {
            let core = CoreTypeId::new(index);
            if !matches!(program.types.get(core), CoreTy::Apply(..)) {
                continue;
            }
            let mut head = core;
            let mut args = 0;
            while let CoreTy::Apply(f, _) = program.types.get(head) {
                args += 1;
                head = f;
            }
            let saturated = match program.types.get(head) {
                CoreTy::Data(def) => args == program.defs[def.index()].arity(),
                _ => false,
            };
            if saturated {
                let ty = self.ty(core)?;
                self.m.declare_applied(ty, program.is_owned(core));
            }
        }
        Ok(())
    }

    /// The names of a declaration's type parameters, interned.
    fn param_names(&mut self, params: &[iona_core::SymbolId]) -> Vec<Sym> {
        params
            .iter()
            .map(|p| {
                let text = self.program.symbols[p.index()].clone();
                self.m.sym(&text)
            })
            .collect()
    }

    /// The type arguments of a call or construction, read from its instantiation: a count, then the
    /// core types. Appended to the function's array, and empty for a node with no instantiation.
    /// The witnesses of a call, from the evidence the core recorded at its node: a run of the function's
    /// witnesses per call.
    fn witnesses_of(&mut self, node: usize) -> Result<Range, LowerError> {
        let evidence = self.body().evidence(node);
        let mut witnesses = Vec::with_capacity(evidence.len());
        for term in &evidence {
            witnesses.push(self.witness(term)?);
        }
        let start = self.witnesses.len() as u32;
        self.witnesses.extend(witnesses);
        Ok(Range {
            start,
            len: self.witnesses.len() as u32 - start,
        })
    }

    /// The witness of one term of evidence, with the types its implementation takes and the witnesses
    /// of its bounds.
    fn witness(&mut self, term: &Evidence) -> Result<Witness, LowerError> {
        match term {
            Evidence::Param(k) => Ok(Witness::Param(*k)),
            Evidence::Impl {
                implementation,
                args,
                subs,
            } => {
                let index = self.impl_of[implementation.index()]
                    .ok_or_else(|| bug("evidence", "evidence names no implementation"))?;
                let mut tys = Vec::with_capacity(args.len());
                for &arg in args {
                    tys.push(self.ty(arg)?);
                }
                let mut inner = Vec::with_capacity(subs.len());
                for sub in subs {
                    inner.push(self.witness(sub)?);
                }
                Ok(Witness::Impl {
                    index,
                    args: tys,
                    subs: inner,
                })
            }
        }
    }

    fn type_args_of(&mut self, inst: u32) -> Result<Range, LowerError> {
        if inst == NO_INST {
            return Ok(Range::default());
        }
        let body = self.body();
        let start = self.type_args.len() as u32;
        for k in 0..body.list(inst).len() {
            let raw = body.list(inst)[k];
            let ty = self.ty(CoreTypeId::new(raw as usize))?;
            self.type_args.push(ty);
        }
        Ok(Range {
            start,
            len: self.type_args.len() as u32 - start,
        })
    }

    fn push_global(&mut self, name: Sym, def: GlobalDef) -> GlobalId {
        self.m.globals.push(Global { name, def });
        GlobalId(self.m.globals.len() as u32 - 1)
    }

    fn field_ty(&mut self, named: &Named) -> Result<TyId, LowerError> {
        match named.ty {
            Some(ty) => self.ty(ty),
            None => Err(bug("a field has no type", named.name.clone())),
        }
    }

    fn ret_ty(&mut self, ret: Option<CoreTypeId>, name: &str) -> Result<TyId, LowerError> {
        match ret {
            Some(ty) => self.ty(ty),
            None => Err(bug("a function has no result type", name.to_owned())),
        }
    }

    /// The SIR type of a core type, interned. A reference nests its referent, so the walk down
    /// the references is an explicit stack: a type nested any depth lowers without recursion.
    /// The associated types of every implementation, each read through the core's `assoc_value`, so
    /// that monomorphization can replace a projection without the core.
    fn assoc_tables(&mut self, program: &Program) -> Result<(), LowerError> {
        let mut pairs: Vec<(DefId, DefId)> = program.impls.keys().copied().collect();
        pairs.sort_unstable_by_key(|&(t, h)| (t.index(), h.index()));
        for (trait_def, head) in pairs {
            let slots = program.trait_assoc.get(&trait_def).map_or(0, Vec::len);
            for slot in 0..slots {
                let Ok(assoc) = program.assoc_value(trait_def, slot as u32, head) else {
                    continue;
                };
                let value = self.ty(assoc.value)?;
                self.m.assoc_values.insert(
                    (trait_def.index() as u32, slot as u32, head.index() as u32),
                    crate::model::AssocEntry {
                        head_params: assoc.head_params,
                        params: assoc.params,
                        value,
                    },
                );
            }
        }
        Ok(())
    }

    fn ty(&mut self, core: CoreTypeId) -> Result<TyId, LowerError> {
        // The references above the first type that is not one, outermost first.
        let mut pending = Vec::new();
        let mut current = core;
        let mut base = loop {
            if let Some(&ty) = self.ty_memo.get(&current) {
                break ty;
            }
            match self.program.types.get(current) {
                CoreTy::Ref(mode, inner) => {
                    pending.push((current, mode));
                    current = inner;
                }
                CoreTy::Int => break self.int_ty,
                CoreTy::Union(index) => {
                    let data = self.union_data(index)?;
                    break self.m.intern(Ty::Data(data));
                }
                CoreTy::Unknown => {
                    return Err(bug(
                        "a type was not inferred before lowering",
                        String::new(),
                    ));
                }
                CoreTy::Param { index, .. } => {
                    break self.m.intern(Ty::Param { index });
                }
                CoreTy::Proj {
                    trait_def,
                    slot,
                    of,
                    ..
                } => {
                    let of = self.ty(of)?;
                    break self.m.intern(Ty::Proj {
                        trait_def: trait_def.index() as u32,
                        slot,
                        of,
                    });
                }
                CoreTy::Apply(f, a) => {
                    let head = self.ty(f)?;
                    let arg = self.ty(a)?;
                    break self.m.intern(Ty::Apply(head, arg));
                }
                CoreTy::Data(def) => {
                    let data = self.data_of[def.index()]
                        .ok_or_else(|| bug("a type names a non-data definition", String::new()))?;
                    break self.m.intern(Ty::Data(data));
                }
                CoreTy::Fn(_) => {
                    break self.m.intern(Ty::Fn);
                }
                CoreTy::Session(_) => {
                    return Err(bug("a session type reached SIR lowering", String::new()));
                }
            }
        };
        // Each reference, innermost first, wraps the type below it.
        while let Some((id, mode)) = pending.pop() {
            base = self.m.intern(Ty::Ref(mode, base));
            self.ty_memo.insert(id, base);
        }
        self.ty_memo.insert(core, base);
        Ok(base)
    }

    fn lower_span(&mut self, span: CoreSpan) -> Span {
        let file = match self.file_syms.get(&span.file) {
            Some(&sym) => sym,
            None => {
                let sym = self.m.sym(self.map.path(span.file));
                self.file_syms.insert(span.file, sym);
                sym
            }
        };
        Span {
            file,
            start: span.start,
            end: span.end,
        }
    }

    // Per-function state.

    fn body(&self) -> &'a Body {
        self.body.expect("a function is being lowered")
    }

    fn function(
        &mut self,
        body: &'a Body,
        params: &[Named],
        name: &str,
        fid: FnId,
    ) -> Result<Function, LowerError> {
        self.body = Some(body);
        self.bufs.clear();
        self.open.clear();
        self.locals.clear();
        self.lists.clear();
        self.operands.clear();
        self.steps.clear();
        self.arms.clear();
        self.tasks.clear();
        self.vals.clear();
        self.frames.clear();
        self.tail = vec![false; body.kind.len()];
        self.local_of = vec![None; body.local_count as usize];
        self.lets.clear();
        self.live.clear();
        self.arm_scopes.clear();
        self.type_args.clear();
        self.witnesses.clear();
        self.providers.clear();
        self.shared.clear();
        self.shared_of.clear();
        self.count_group_calls(body);
        self.marks.clear();
        self.plan_shared(body);

        let ret = self.m.fns[fid.0 as usize].ret;
        self.tail_ok = !self.m.is_ref(ret);
        let root = self.open_region();
        debug_assert_eq!(root, 0);
        // The result is `_0`, local 0 of region 0. Its roots are set once the parameters exist.
        self.locals.push(Local {
            name: self.result,
            ty: ret,
            kind: LocalKind::Result,
            region: RegionId(0),
            roots: Roots::None,
        });
        let mut params_out = Vec::with_capacity(params.len());
        for (k, named) in params.iter().enumerate() {
            let ty = self.field_ty(named)?;
            let name = self.m.sym(&named.name);
            let local = self.declare(0, name, ty, LocalKind::Param, Roots::None);
            self.local_of[k] = Some(local);
            params_out.push(local);
        }
        self.mark_param_drops()?;
        // The body of a function with early exits is a labelled block, so that every exit leaves
        // it for the one exit chain after it, which releases what the exits may hold.
        // Lowering is reused across functions, and only this body's exits have an exit block.
        self.exit_block = None;
        let has_exit = body.kind.contains(&Kind::Exit);
        if has_exit {
            let block = self.new_region();
            self.exit_block = Some(block);
            self.emit_here(Stmt::Block(RegionId(block as u32)));
            self.open.push(block);
        }
        if self.m.is_ref(ret) {
            let mut list = Vec::with_capacity(body.returns.len());
            for &p in &body.returns {
                let Some(local) = self.local_of.get(p as usize).copied().flatten() else {
                    return Err(bug("a returned parameter is not declared", name.to_owned()));
                };
                list.push(local);
            }
            self.locals[0].roots = self.list_roots(list);
        }

        let root_node = body
            .root()
            .ok_or_else(|| bug("a function has an empty body", name.to_owned()))?;
        self.mark_tail(root_node);
        self.tasks.push(Task::Visit(root_node));
        self.run()?;
        let Some(val) = self.vals.pop() else {
            return Err(bug("a body leaves no value", name.to_owned()));
        };
        let result = self.result_local();
        self.assign_result(result, val.op, root_node);
        if has_exit {
            self.close_region();
            self.release_exit_chain()?;
        }
        self.release_scope(FUNCTION_SCOPE, root_node)?;
        self.close_region();
        let function = self.finish(name, ret, params_out);
        Ok(function)
    }

    fn result_local(&self) -> LocalId {
        LocalId(0)
    }

    /// Marks a node as the function's result. Nothing is marked for a reference result.
    fn mark_tail(&mut self, node: usize) {
        if self.tail_ok {
            self.tail[node] = true;
        }
    }

    fn is_tail(&self, node: usize) -> bool {
        self.tail.get(node).copied().unwrap_or(false)
    }

    /// Assigns a value to a destination. A value that is already the destination (a tail call
    /// wrote it there) needs no statement.
    fn assign_result(&mut self, dst: LocalId, op: Operand, node: usize) {
        if op == Operand::Move(whole(dst)) {
            return;
        }
        self.emit(
            Stmt::Assign {
                dst: whole(dst),
                rv: Rvalue::Use(op),
            },
            node,
        );
    }

    fn run(&mut self) -> Result<(), LowerError> {
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Visit(i) => self.visit(i)?,
                Task::Finish(i) => self.finish_node(i)?,
                Task::BindLet(i) => self.bind_let(i)?,
                Task::Discard => {
                    let val = self.pop_val()?;
                    if let Operand::Const(_) = val.op {
                        continue;
                    }
                    let t = self.temp(val.ty, None);
                    self.emit_here(Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::Use(val.op),
                    });
                    self.emit_here(Stmt::Release(t));
                }
                Task::MatchScrut(i) => self.match_scrut(i)?,
                Task::ForStart(i) => {
                    let core = self.body().payload[i];
                    let name = self.core_local_name(core);
                    let region = self.open_region();
                    let int_ty = self.m.intern(Ty::Int);
                    let var = self.declare(region, name, int_ty, LocalKind::Decl, Roots::None);
                    self.local_of[core as usize] = Some(var);
                    self.frames.push(Frame::For { var });
                }
                Task::WithStart(i) => {
                    let prov_val = self.pop_val()?;
                    let provider = self.temp(prov_val.ty, None);
                    self.emit_here(Stmt::Assign {
                        dst: whole(provider),
                        rv: Rvalue::Use(prov_val.op),
                    });
                    let res_id = self.body().payload[i];
                    let method_globals: Vec<GlobalId> = self
                        .body()
                        .with_methods_of(i)
                        .unwrap_or(&[])
                        .iter()
                        .filter_map(|def| self.global_of[def.index()])
                        .collect();
                    let spec = self.providers.len() as u32;
                    self.providers.push(ProviderSpec {
                        resource: res_id,
                        methods: method_globals,
                    });
                    let ty = self.ty(self.body().ty[i])?;
                    let roots = self.roots_of(i, ty)?;
                    let dst = self.temp(ty, roots);
                    self.open_region();
                    self.frames.push(Frame::With {
                        spec,
                        provider,
                        dst,
                    });
                }
            }
        }
        Ok(())
    }

    fn visit(&mut self, i: usize) -> Result<(), LowerError> {
        let body = self.body();
        let kids = body.children(i);
        // A `let` and an arm mark their own region, which their statements go into; they mark it
        // when they open it.
        if !matches!(body.kind[i], Kind::Let | Kind::Arm) {
            self.note_mark(i);
        }
        match body.kind[i] {
            Kind::Lit => {
                // A literal has the type the checker gave it: `Int`, or `Byte` where a byte is expected.
                let value = body.literals[body.payload[i] as usize];
                let ty = self.ty(body.ty[i])?;
                self.vals.push(Val {
                    op: Operand::Const(value),
                    ty,
                });
            }
            Kind::Local | Kind::Field => {
                let Some(mode) = body.mode[i] else {
                    return Err(bug("a path chain is visited below its top", String::new()));
                };
                // A copy reads the referent of a reference, as a view does; a move takes the reference.
                let (place, pty) = self.place_of(i, mode != UseMode::Move)?;
                let val = match mode {
                    // A read or a move happens where the operand is evaluated, not where it is
                    // used, so a later operand's effects do not change what it reads.
                    UseMode::Move | UseMode::Copy => {
                        let rv_op = if mode == UseMode::Move {
                            Operand::Move(place)
                        } else {
                            Operand::Copy(place)
                        };
                        let roots = self.roots_of(i, pty)?;
                        let t = self.temp(pty, roots);
                        self.emit(
                            Stmt::Assign {
                                dst: whole(t),
                                rv: Rvalue::Use(rv_op),
                            },
                            i,
                        );
                        Val {
                            op: Operand::Move(whole(t)),
                            ty: pty,
                        }
                    }
                    UseMode::View | UseMode::Mut => {
                        let rmode = if mode == UseMode::View {
                            RefMode::View
                        } else {
                            RefMode::Mut
                        };
                        let ty = self.ty(body.ty[i])?;
                        let roots = self.roots_of(i, ty)?;
                        let t = self.temp(ty, roots);
                        self.emit(
                            Stmt::Assign {
                                dst: whole(t),
                                rv: Rvalue::Borrow(rmode, place),
                            },
                            i,
                        );
                        Val {
                            op: Operand::Move(whole(t)),
                            ty,
                        }
                    }
                };
                self.vals.push(val);
                self.widen_node(i)?;
            }
            Kind::Call | Kind::Construct => {
                self.tasks.push(Task::Finish(i));
                for &k in kids.iter().rev() {
                    self.tasks.push(Task::Visit(k));
                }
            }
            Kind::Seq => {
                let (first, second) = (kids[0], kids[1]);
                if self.is_tail(i) {
                    self.mark_tail(second);
                }
                self.tasks.push(Task::Visit(second));
                self.tasks.push(Task::Discard);
                self.tasks.push(Task::Visit(first));
            }
            Kind::Assign => {
                self.tasks.push(Task::Finish(i));
                self.tasks.push(Task::Visit(kids[1]));
            }
            Kind::Let => {
                let (value, pattern, body_node) = (kids[1], kids[2], kids[3]);
                let ty = self.ty(body.ty[i])?;
                let roots = self.roots_of(i, ty)?;
                let dst = if self.is_tail(i) {
                    self.mark_tail(body_node);
                    self.result_local()
                } else {
                    self.temp(ty, roots)
                };
                self.open_region();
                self.note_mark(i);
                let value_ty = self.ty(body.ty[value])?;
                let value_roots = self.roots_of(value, value_ty)?;
                self.frames.push(Frame::Let {
                    node: i,
                    dst,
                    levels: Vec::new(),
                    value_roots,
                    value_ref: None,
                    lets_mark: self.lets.len(),
                });
                self.tasks.push(Task::Finish(i));
                self.tasks.push(Task::Visit(body_node));
                self.tasks.push(Task::BindLet(pattern));
                self.tasks.push(Task::Visit(value));
            }
            Kind::Match => self.start_match(i, &kids)?,
            Kind::Arm => self.start_arm(i, &kids)?,
            Kind::Exit => {
                self.tasks.push(Task::Finish(i));
                self.tasks.push(Task::Visit(kids[0]));
            }
            Kind::For => {
                self.tasks.push(Task::Finish(i));
                self.tasks.push(Task::Visit(kids[2]));
                self.tasks.push(Task::ForStart(i));
                self.tasks.push(Task::Visit(kids[1]));
                self.tasks.push(Task::Visit(kids[0]));
            }
            Kind::With => {
                self.tasks.push(Task::Finish(i));
                self.tasks.push(Task::Visit(kids[1]));
                self.tasks.push(Task::WithStart(i));
                self.tasks.push(Task::Visit(kids[0]));
            }
            Kind::FnRef => {
                self.tasks.push(Task::Finish(i));
            }
            Kind::Closure | Kind::CallValue => {
                self.tasks.push(Task::Finish(i));
                for child in body.children(i).into_iter().rev() {
                    self.tasks.push(Task::Visit(child));
                }
            }
            Kind::LetIntro | Kind::ArmIntro | Kind::PVar | Kind::PLit | Kind::PCtor => {
                return Err(bug(
                    "a marker or pattern is visited as a value",
                    String::new(),
                ));
            }
            Kind::Member | Kind::Method | Kind::PipeName | Kind::CtorChoice | Kind::PCtorChoice => {
                return Err(bug(
                    "a selector was not resolved by inference before lowering",
                    String::new(),
                ));
            }
        }
        Ok(())
    }

    fn finish_node(&mut self, i: usize) -> Result<(), LowerError> {
        self.finish_kind(i)?;
        self.widen_node(i)?;
        self.finish_marks(i)
    }

    fn finish_kind(&mut self, i: usize) -> Result<(), LowerError> {
        let body = self.body();
        match body.kind[i] {
            Kind::FnRef => {
                let callee = body.payload[i] as usize;
                let global = self.global_of[callee].ok_or_else(|| {
                    bug("a fn ref names a definition with no global", String::new())
                })?;
                let ty = self.ty(body.ty[i])?;
                let roots = self.roots_of(i, ty)?;
                let t = self.temp(ty, roots);
                self.emit(
                    Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::MakeClosure(global, Range::default()),
                    },
                    i,
                );
                self.vals.push(Val {
                    op: Operand::Move(whole(t)),
                    ty,
                });
                return Ok(());
            }
            Kind::Closure => {
                let n = body.children(i).len();
                let caps = self.pop_operands(n)?;
                let callee = body.payload[i] as usize;
                let global = self.global_of[callee].ok_or_else(|| {
                    bug("a closure names a definition with no global", String::new())
                })?;
                let ty = self.ty(body.ty[i])?;
                let roots = self.roots_of(i, ty)?;
                let range = self.operand_range(&caps);
                let t = self.temp(ty, roots);
                self.emit(
                    Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::MakeClosure(global, range),
                    },
                    i,
                );
                self.vals.push(Val {
                    op: Operand::Move(whole(t)),
                    ty,
                });
                return Ok(());
            }
            Kind::CallValue => {
                let n = body.children(i).len();
                let mut all = self.pop_operands(n)?;
                let callee = all.remove(0);
                let ty = self.ty(body.ty[i])?;
                let roots = self.roots_of(i, ty)?;
                let range = self.operand_range(&all);
                let t = self.temp(ty, roots);
                self.emit(
                    Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::CallValue(callee, range),
                    },
                    i,
                );
                self.vals.push(Val {
                    op: Operand::Move(whole(t)),
                    ty,
                });
                return Ok(());
            }
            Kind::Call => {
                let n = body.children(i).len();
                let args = self.pop_operands(n)?;
                let ty = self.ty(body.ty[i])?;
                let roots = self.roots_of(i, ty)?;
                let callee = body.payload[i] as usize;
                if let Some(&info) = self.program.resource_ops.get(&DefId::new(callee)) {
                    let range = self.operand_range(&args);
                    let t = self.temp(ty, roots);
                    self.emit(
                        Stmt::Assign {
                            dst: whole(t),
                            rv: Rvalue::HostCall(info.resource, info.op, range),
                        },
                        i,
                    );
                    self.vals.push(Val {
                        op: Operand::Move(whole(t)),
                        ty,
                    });
                    return Ok(());
                }
                let global = self.global_of[callee].ok_or_else(|| {
                    bug("a call names a definition with no global", String::new())
                })?;
                let witnesses = self.witnesses_of(i)?;
                // A trait method's implementation is named by its witness, so the call has no type arguments.
                let targs = if matches!(self.m.globals[global.ix()].def, GlobalDef::Method(_)) {
                    Range::default()
                } else {
                    self.type_args_of(body.inst[i])?
                };
                // Only a call within the caller's recursive group can be a tail call. Its evidence is
                // passed on: a trait method's implementation is chosen by monomorphization from it.
                let call = Callee {
                    global,
                    targs,
                    witnesses,
                };
                if self.is_tail(i)
                    && self.group[callee] == self.group[self.caller]
                    && self.tail_call(i, callee, call, &args)?
                {
                    self.vals.push(Val {
                        op: Operand::Move(whole(self.result_local())),
                        ty,
                    });
                    return Ok(());
                }
                let range = self.operand_range(&args);
                let t = self.temp(ty, roots);
                self.emit(
                    Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::Call(global, targs, range, witnesses),
                    },
                    i,
                );
                self.vals.push(Val {
                    op: Operand::Move(whole(t)),
                    ty,
                });
            }
            Kind::Construct => {
                let n = body.children(i).len();
                let fields = self.pop_operands(n)?;
                let ty = self.construct_ty(i)?;
                let roots = self.roots_of(i, ty)?;
                let ctor = self.ctor_of[body.payload[i] as usize]
                    .ok_or_else(|| bug("a construction names a non-constructor", String::new()))?;
                let targs = self.type_args_of(body.inst[i])?;
                let range = self.operand_range(&fields);
                let t = self.temp(ty, roots);
                self.emit(
                    Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::Construct(ctor, targs, range),
                    },
                    i,
                );
                self.vals.push(Val {
                    op: Operand::Move(whole(t)),
                    ty,
                });
            }
            Kind::Assign => self.finish_assign(i)?,
            Kind::Let => {
                let Some(Frame::Let {
                    dst,
                    levels,
                    value_ref,
                    lets_mark,
                    ..
                }) = self.frames.pop()
                else {
                    return Err(bug("a let ends without its frame", String::new()));
                };
                let val = self.pop_val()?;
                self.assign_result(dst, val.op, i);
                self.release_scope(i as u32, i)?;
                let open_levels = !levels.is_empty();
                self.finish_levels(levels, i)?;
                if open_levels {
                    self.arm_scopes.pop();
                }
                self.end_lets(lets_mark);
                if let Some(r) = value_ref {
                    self.emit(Stmt::Release(r), i);
                }
                let region = self.close_region();
                self.emit(Stmt::Block(RegionId(region as u32)), i);
                self.vals.push(Val {
                    op: Operand::Move(whole(dst)),
                    ty: self.locals[dst.0 as usize].ty,
                });
            }
            Kind::Arm => self.finish_arm(i)?,
            Kind::Match => self.finish_match(i)?,
            Kind::Exit => {
                let val = self.pop_val()?;
                let result = self.result_local();
                self.assign_result(result, val.op, i);
                self.release_exit(i)?;
                let block = self
                    .exit_block
                    .ok_or_else(|| bug("an exit has no block to leave", String::new()))?;
                self.emit(Stmt::Exit(RegionId(block as u32)), i);
                // The path ends at the exit, so nothing reads this placeholder: it keeps the
                // stack in the shape every other node leaves it in.
                let ty = self.ty(body.ty[i])?;
                self.vals.push(Val {
                    op: Operand::Const(0),
                    ty,
                });
            }
            Kind::For => {
                let body_val = self.pop_val()?;
                if !matches!(body_val.op, Operand::Const(_)) {
                    let t = self.temp(body_val.ty, None);
                    self.emit_here(Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::Use(body_val.op),
                    });
                    self.emit_here(Stmt::Release(t));
                }
                let end_val = self.pop_val()?;
                let start_val = self.pop_val()?;
                let Some(Frame::For { var }) = self.frames.pop() else {
                    return Err(bug("a for loop ends without its frame", String::new()));
                };
                self.emit_here(Stmt::Release(var));
                let region = self.close_region();
                self.emit(
                    Stmt::For {
                        var,
                        start: start_val.op,
                        end: end_val.op,
                        body: RegionId(region as u32),
                    },
                    i,
                );
                let unit_ty = self
                    .unit_ty
                    .ok_or_else(|| bug("a for loop needs the Unit type", String::new()))?;
                let unit_ctor = self
                    .unit_ctor
                    .ok_or_else(|| bug("a for loop needs the Unit constructor", String::new()))?;
                let t = self.temp(unit_ty, None);
                self.emit(
                    Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::Construct(unit_ctor, Range::default(), Range::default()),
                    },
                    i,
                );
                self.vals.push(Val {
                    op: Operand::Move(whole(t)),
                    ty: unit_ty,
                });
            }
            Kind::With => {
                let body_val = self.pop_val()?;
                let Some(Frame::With {
                    spec,
                    provider,
                    dst,
                }) = self.frames.pop()
                else {
                    return Err(bug("a with block ends without its frame", String::new()));
                };
                self.emit_here(Stmt::Assign {
                    dst: whole(dst),
                    rv: Rvalue::Use(body_val.op),
                });
                let region = self.close_region();
                self.emit(
                    Stmt::WithProvider {
                        spec,
                        provider,
                        body: RegionId(region as u32),
                    },
                    i,
                );
                self.emit_here(Stmt::Release(provider));
                let ty = self.locals[dst.ix()].ty;
                self.vals.push(Val {
                    op: Operand::Move(whole(dst)),
                    ty,
                });
            }
            _ => return Err(bug("a node has no effect to finish", String::new())),
        }
        Ok(())
    }

    /// Binds a `let`'s pattern. A variable is assigned the value. Any other pattern is walked over
    /// a temporary that holds the value, which the pattern moves its parts out of; the reader has
    /// already checked that such a `let` matches every value of its type.
    fn bind_let(&mut self, p: usize) -> Result<(), LowerError> {
        let body = self.body();
        let val = self.pop_val()?;
        if body.kind[p] != Kind::PVar {
            let node_of_let = match self.frames.last() {
                Some(Frame::Let { node, .. }) => *node,
                _ => return Err(bug("a let pattern has no let", String::new())),
            };
            // A reference value is matched through, from a temporary that holds it; any other
            // value is moved into a temporary the pattern takes its parts from.
            let (place, mode, value_ref) = match self.m.ty(val.ty) {
                Ty::Ref(ref_mode_of, _) => {
                    let Some(Frame::Let { value_roots, .. }) = self.frames.last() else {
                        return Err(bug("a let pattern has no let", String::new()));
                    };
                    let roots = *value_roots;
                    let r = self.temp(val.ty, roots);
                    self.emit(
                        Stmt::Assign {
                            dst: whole(r),
                            rv: Rvalue::Use(val.op),
                        },
                        p,
                    );
                    (deref_of(r), MatchMode::Ref(ref_mode_of), Some(r))
                }
                _ => {
                    let scrut = self.temp(val.ty, None);
                    self.emit(
                        Stmt::Assign {
                            dst: whole(scrut),
                            rv: Rvalue::Use(val.op),
                        },
                        p,
                    );
                    (whole(scrut), MatchMode::Move, None)
                }
            };
            let Some(Frame::Let {
                levels,
                value_ref: slot,
                ..
            }) = self.frames.last_mut()
            else {
                return Err(bug("a let pattern has no let", String::new()));
            };
            *slot = value_ref;
            let mut levels = std::mem::take(levels);
            let was_open = !levels.is_empty();
            let walked = self.bind_destructure(p, place, mode, &mut levels);
            if !was_open && !levels.is_empty() {
                self.arm_scopes.push(ArmScope::Arm(node_of_let));
            }
            if let Some(Frame::Let { levels: slot, .. }) = self.frames.last_mut() {
                *slot = levels;
            }
            return walked;
        }
        let core = body.payload[p];
        let ty = self.ty(body.ty[p])?;
        let roots = self.roots_of(p, ty)?;
        let name = self.core_local_name(core);
        // A binder that is not a reference lives in the body's region, so that a tail call or an exit
        // anywhere in the body can release it. Nothing else about its scope changes.
        let region = self.binder_region(ty, self.cur());
        let local = self.declare(
            region,
            name,
            ty,
            LocalKind::Decl,
            roots.unwrap_or(Roots::None),
        );
        self.local_of[core as usize] = Some(local);
        self.begin_let_binder(core, local)?;
        self.emit(
            Stmt::Assign {
                dst: whole(local),
                rv: Rvalue::Use(val.op),
            },
            p,
        );
        Ok(())
    }

    /// The statement that assigns a target. A target that held a value is replaced, and its old
    /// value dropped; an empty target is filled.
    fn finish_assign(&mut self, i: usize) -> Result<(), LowerError> {
        let body = self.body();
        let value_top = i - 1;
        let target_top = value_top - body.size[value_top] as usize;
        let val = self.pop_val()?;
        let (place, pty) = self.place_of(target_top, true)?;
        if body.assigns_full.binary_search(&(i as u32)).is_ok() {
            let old = self.temp(pty, None);
            self.emit(
                Stmt::Replace {
                    dst: place,
                    src: val.op,
                    old,
                },
                i,
            );
            self.emit(Stmt::Drop(whole(old)), i);
        } else {
            self.emit(
                Stmt::Assign {
                    dst: place,
                    rv: Rvalue::Use(val.op),
                },
                i,
            );
        }
        let unit_ctor = self
            .unit_ctor
            .ok_or_else(|| bug("the prelude has no Unit constructor", String::new()))?;
        let unit = self
            .unit_ty
            .ok_or_else(|| bug("the prelude has no Unit type", String::new()))?;
        let t = self.temp(unit, None);
        let empty = self.operand_range(&[]);
        self.emit(
            Stmt::Assign {
                dst: whole(t),
                rv: Rvalue::Construct(unit_ctor, Range::default(), empty),
            },
            i,
        );
        self.vals.push(Val {
            op: Operand::Move(whole(t)),
            ty: unit,
        });
        Ok(())
    }

    // Places, roots and operands.

    /// The place a path chain names, and its type. The chain's top is a local or field node, and
    /// each field node below it names one step. A reference root is looked through when the path
    /// reaches into its referent (`forced`, or any field step): a whole reference that is moved
    /// is the reference itself.
    fn place_of(&mut self, top: usize, forced: bool) -> Result<(Place, TyId), LowerError> {
        let body = self.body();
        let ty = self.ty(body.ty[top])?;
        let mut fields = Vec::new();
        let mut cur = top;
        while body.kind[cur] == Kind::Field {
            fields.push(body.payload[cur]);
            cur -= 1;
        }
        if body.kind[cur] != Kind::Local {
            return Err(bug("a path chain has no local at its root", String::new()));
        }
        let core = body.payload[cur];
        let local = self.local_of[core as usize]
            .ok_or_else(|| bug("a path names an undeclared local", format!("local {core}")))?;
        let deref =
            self.m.is_ref(self.locals[local.0 as usize].ty) && (forced || !fields.is_empty());
        let start = self.steps.len() as u32;
        self.steps.extend(fields.iter().rev());
        let path = Range {
            start,
            len: self.steps.len() as u32 - start,
        };
        Ok((Place { deref, local, path }, ty))
    }

    /// The roots of a reference-valued node, from Own's residue. A node that is not a reference
    /// has none.
    fn roots_of(&mut self, node: usize, ty: TyId) -> Result<Option<Roots>, LowerError> {
        if !self.m.is_ref(ty) {
            return Ok(None);
        }
        let body = self.body();
        let index = body
            .node_roots
            .binary_search_by_key(&(node as u32), |r| r.node)
            .map_err(|_| {
                bug(
                    "a reference node has no roots from Own",
                    format!("node {node} of kind {:?}", body.kind[node]),
                )
            })?;
        let roots = match &body.node_roots[index].roots {
            RefRoots::Unknown => Roots::Unknown,
            RefRoots::Locals(list) => {
                let mut locals = Vec::with_capacity(list.len());
                for &core in list {
                    let local = self.local_of[core as usize].ok_or_else(|| {
                        bug("a root names an undeclared local", format!("local {core}"))
                    })?;
                    locals.push(local);
                }
                self.list_roots(locals)
            }
        };
        Ok(Some(roots))
    }

    /// Stores a list of locals and names it as the roots of a reference.
    fn list_roots(&mut self, locals: Vec<LocalId>) -> Roots {
        let start = self.lists.len() as u32;
        self.lists.extend(locals);
        Roots::List(Range {
            start,
            len: self.lists.len() as u32 - start,
        })
    }

    fn list(&mut self, locals: &[LocalId]) -> Range {
        let start = self.lists.len() as u32;
        self.lists.extend_from_slice(locals);
        Range {
            start,
            len: self.lists.len() as u32 - start,
        }
    }

    fn operand_range(&mut self, ops: &[Operand]) -> Range {
        let start = self.operands.len() as u32;
        self.operands.extend_from_slice(ops);
        Range {
            start,
            len: self.operands.len() as u32 - start,
        }
    }

    fn pop_val(&mut self) -> Result<Val, LowerError> {
        self.vals
            .pop()
            .ok_or_else(|| bug("an operand is missing from the stack", String::new()))
    }

    /// The data type of the member a constructor belongs to.
    fn ctor_member(&self, ctor_def: usize) -> Result<DefId, LowerError> {
        match self.program.defs[ctor_def].kind {
            DefKind::Ctor { data, .. } => Ok(data),
            _ => Err(bug("a construction names a non-constructor", String::new())),
        }
    }

    /// The type of the value a construction builds: its member's data type, when it is widened to a
    /// union, since the widening changes only what the node is used as.
    fn construct_ty(&mut self, i: usize) -> Result<TyId, LowerError> {
        let body = self.body();
        if body.widened_to(i).is_none() {
            return self.ty(body.ty[i]);
        }
        let member = self.ctor_member(body.payload[i] as usize)?;
        let data = self.data_of[member.index()]
            .ok_or_else(|| bug("a widened value has no data type", String::new()))?;
        Ok(self.m.intern(Ty::Data(data)))
    }

    /// The last `n` values, in the order they were pushed.
    fn pop_operands(&mut self, n: usize) -> Result<Vec<Operand>, LowerError> {
        if self.vals.len() < n {
            return Err(bug("operands are missing from the stack", String::new()));
        }
        let at = self.vals.len() - n;
        let ops = self.vals.drain(at..).map(|v| v.op).collect();
        Ok(ops)
    }

    // Declarations, regions and statements.

    fn declare(
        &mut self,
        region: usize,
        name: Sym,
        ty: TyId,
        kind: LocalKind,
        roots: Roots,
    ) -> LocalId {
        let id = LocalId(self.locals.len() as u32);
        self.locals.push(Local {
            name,
            ty,
            kind,
            region: RegionId(region as u32),
            roots,
        });
        self.bufs[region].locals.push(id);
        id
    }

    /// The constructor a pattern matches, as the matched type has it: a member's constructor matched
    /// against an error union is the union's constructor with the member's tag offset.
    fn pattern_ctor(&self, pattern: usize) -> Result<CtorId, LowerError> {
        let body = self.body();
        let member_def = DefId::new(body.payload[pattern] as usize);
        let member = self.ctor_of[member_def.index()]
            .ok_or_else(|| bug("a pattern names a non-constructor", String::new()))?;
        let mut matched = body.ty[pattern];
        if let CoreTy::Ref(_, inner) = self.program.types.get(matched) {
            matched = inner;
        }
        let CoreTy::Union(index) = self.program.types.get(matched) else {
            return Ok(member);
        };
        let DefKind::Ctor {
            data: member_data, ..
        } = self.program.defs[member_def.index()].kind
        else {
            return Err(bug("a pattern names a non-constructor", String::new()));
        };
        let offset = self
            .program
            .types
            .union_offset(index, member_data)
            .ok_or_else(|| {
                bug(
                    "a pattern's constructor is not a member of its union",
                    String::new(),
                )
            })?;
        let union = self.union_data(index)?;
        let start = self.m.datas[union.ix()].ctors.start;
        Ok(CtorId(start + offset + self.m.ctors[member.ix()].tag))
    }

    /// A temporary of a type, declared in the current region.
    fn temp(&mut self, ty: TyId, roots: Option<Roots>) -> LocalId {
        let region = self.cur();
        let tmp = self.tmp;
        self.declare(
            region,
            tmp,
            ty,
            LocalKind::Decl,
            roots.unwrap_or(Roots::None),
        )
    }

    fn core_local_name(&mut self, core: u32) -> Sym {
        let text = self
            .body()
            .local_names
            .get(core as usize)
            .cloned()
            .unwrap_or_default();
        self.m.sym(&text)
    }

    /// The region a binder is declared in. A binder that holds a heap object lives in the body's
    /// region, so that the exit chain, which runs after the block its exits leave, can release it.
    /// Any other binder lives in the region it is bound in.
    fn binder_region(&self, ty: TyId, bound_in: usize) -> usize {
        if self.m.is_heap(ty) { 0 } else { bound_in }
    }

    fn open_region(&mut self) -> usize {
        let region = self.new_region();
        self.open.push(region);
        region
    }

    /// A region that is not opened: it is filled and then placed by its owner.
    fn new_region(&mut self) -> usize {
        self.bufs.push(Buf::default());
        self.bufs.len() - 1
    }

    fn close_region(&mut self) -> usize {
        self.open.pop().expect("a region is open")
    }

    fn cur(&self) -> usize {
        *self.open.last().expect("a region is open")
    }

    /// Emits a statement into the current region, with the span of a node.
    fn emit(&mut self, stmt: Stmt, node: usize) {
        let body = self.body();
        let span = self.lower_span(body.origin[node]);
        let region = self.cur();
        self.bufs[region].stmts.push((stmt, Some(span)));
    }

    /// Emits a statement that has no node of its own: it takes the span of the node being done.
    fn emit_here(&mut self, stmt: Stmt) {
        let region = self.cur();
        self.bufs[region].stmts.push((stmt, None));
    }

    /// Emits a tail call: an assignment to the result that the back end may make a tail call.
    fn emit_tail(&mut self, stmt: Stmt, node: usize) {
        let span = self.lower_span(self.body().origin[node]);
        let region = self.cur();
        let buf = &mut self.bufs[region];
        buf.tails.push(buf.stmts.len());
        buf.stmts.push((stmt, Some(span)));
    }

    /// The droppable locals a scope drops at its end, appended to `out` in Own's order.
    fn scope_locals(&self, scope: u32, out: &mut Vec<LocalId>) -> Result<(), LowerError> {
        let body = self.body();
        let drops = &body.scope_drops;
        let mut k = drops.partition_point(|d| d.scope < scope);
        while k < drops.len() && drops[k].scope == scope {
            out.push(
                self.local_of[drops[k].local as usize]
                    .ok_or_else(|| bug("a scope drops an undeclared local", String::new()))?,
            );
            k += 1;
        }
        Ok(())
    }

    /// Releases the locals a scope drops at its end, in Own's order.
    fn release_scope(&mut self, scope: u32, node: usize) -> Result<(), LowerError> {
        let body = self.body();
        let drops = &body.scope_drops;
        let mut k = drops.partition_point(|d| d.scope < scope);
        while k < drops.len() && drops[k].scope == scope {
            let local = self.local_of[drops[k].local as usize]
                .ok_or_else(|| bug("a scope drops an undeclared local", String::new()))?;
            self.emit(Stmt::Release(local), node);
            k += 1;
        }
        Ok(())
    }

    /// Lays out the function's regions, statements and spans, in the model's order.
    fn finish(&mut self, name: &str, ret: TyId, params: Vec<LocalId>) -> Function {
        let mut regions = Vec::with_capacity(self.bufs.len());
        let mut stmts = Vec::new();
        let mut spans = Vec::new();
        let mut lists = std::mem::take(&mut self.lists);
        let mut tail = Vec::new();
        for buf in std::mem::take(&mut self.bufs) {
            let lstart = lists.len() as u32;
            lists.extend(buf.locals);
            let sstart = stmts.len() as u32;
            let mut marks = buf.tails.iter().peekable();
            for (k, (stmt, span)) in buf.stmts.into_iter().enumerate() {
                let is_tail = marks.next_if(|&&m| m == k).is_some();
                stmts.push(stmt);
                spans.push(span);
                tail.push(is_tail);
            }
            regions.push(Region {
                locals: Range {
                    start: lstart,
                    len: lists.len() as u32 - lstart,
                },
                stmts: Range {
                    start: sstart,
                    len: stmts.len() as u32 - sstart,
                },
            });
        }
        let mut uniq_locals = vec![false; self.locals.len()];
        if let Some(body) = self.body {
            for (core_idx, &sir_local) in self.local_of.iter().enumerate() {
                if let Some(lid) = sir_local
                    && body.local_uniq.get(core_idx) == Some(&iona_core::Uniq::Uniq)
                    && lid.ix() < uniq_locals.len()
                {
                    uniq_locals[lid.ix()] = true;
                }
            }
        }
        let name = self.m.sym(name);
        Function {
            name,
            ret,
            params,
            exit_block: self.exit_block.map(|b| RegionId(b as u32)),
            locals: std::mem::take(&mut self.locals),
            regions,
            stmts,
            arms: std::mem::take(&mut self.arms),
            lists,
            operands: std::mem::take(&mut self.operands),
            steps: std::mem::take(&mut self.steps),
            spans,
            tail,
            type_names: Vec::new(),
            type_args: std::mem::take(&mut self.type_args),
            witnesses: 0,
            witness_pool: std::mem::take(&mut self.witnesses),
            uniq_locals,
            providers: std::mem::take(&mut self.providers),
        }
    }
}

fn whole(local: LocalId) -> Place {
    Place {
        deref: false,
        local,
        path: Range { start: 0, len: 0 },
    }
}
