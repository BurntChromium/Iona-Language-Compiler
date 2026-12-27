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
    Body, DefId, DefKind, FUNCTION_SCOPE, Kind, Lang, Named, Program, RefMode as CoreRef, RefRoots,
    Ty as CoreTy, TypeId as CoreTypeId, UseMode,
};

mod chain;
mod tailcall;

use chain::{ChainArm, deref_of};
use tailcall::{ArmScope, Shared};

use crate::model::{
    Arm, ArmKey, Ctor, CtorId, Data, DataId, Field, FnId, Function, Global, GlobalDef, GlobalId,
    Intrinsic, Local, LocalId, LocalKind, MatchMode, Module, Operand, Place, Range, RefMode,
    Region, RegionId, Roots, Rvalue, Span, Stmt, Sym, Ty, TyId,
};

/// Why a body could not be lowered.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LowerError {
    /// A form the lowering does not handle yet. It is a limit of the compiler, not of the program.
    Unsupported { what: &'static str, span: CoreSpan },
    /// A fact the core or Own should have provided is missing or inconsistent: a compiler bug.
    Bug { check: &'static str, detail: String },
}

/// Lowers a checked program to SIR. Every function with a body is lowered; the program must have
/// been read and checked without errors.
pub fn lower(program: &Program, map: &SourceMap) -> Result<Module, LowerError> {
    let mut lw = Lowering::new(program, map);
    lw.declare_items()?;
    // The recursive groups: the strongly connected components of the call graph, once per program.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); program.defs.len()];
    for (index, def) in program.defs.iter().enumerate() {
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
    lw.group = components(&edges);
    lw.group_calls = vec![0; program.defs.len()];
    for (index, def) in program.defs.iter().enumerate() {
        let DefKind::Fn { params, body, .. } = &def.kind else {
            continue;
        };
        let Some(body) = body.as_deref() else {
            return Err(bug("a function has no body", format!("`{}`", def.name)));
        };
        let fid = lw.fn_of[index].expect("a declared function has an id");
        lw.caller = index;
        let f = lw.function(body, params, def.name.as_str(), fid)?;
        lw.m.fns[fid.0 as usize] = f;
    }
    Ok(lw.m)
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
}

struct Lowering<'a> {
    program: &'a Program,
    map: &'a SourceMap,
    m: Module,
    data_of: Vec<Option<DataId>>,
    ctor_of: Vec<Option<CtorId>>,
    global_of: Vec<Option<GlobalId>>,
    fn_of: Vec<Option<FnId>>,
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

    /// The arm and match scopes enclosing the current point, innermost last.
    arm_scopes: Vec<ArmScope>,
    /// The droppable `let` binders in scope, innermost last. Each is hoisted to the body's region.
    lets: Vec<LocalId>,
    /// Whether each local is a droppable `let` binder or parameter in scope.
    live: Vec<bool>,
    /// The number of droppable parameters.
    param_drops: usize,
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
            program,
            map,
            m,
            data_of: vec![None; program.defs.len()],
            ctor_of: vec![None; program.defs.len()],
            global_of: vec![None; program.defs.len()],
            fn_of: vec![None; program.defs.len()],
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

            arm_scopes: Vec::new(),
            lets: Vec::new(),
            live: Vec::new(),
            param_drops: 0,
            shared: Vec::new(),
            shared_of: HashMap::new(),
            wrap_at: HashMap::new(),
            marks: Vec::new(),
            planned: std::collections::HashSet::new(),
            common_lets: HashMap::new(),
        }
    }

    /// Declares the module's data types, constructors, intrinsics, globals and functions, so that
    /// bodies can refer to any of them.
    fn declare_items(&mut self) -> Result<(), LowerError> {
        let program = self.program;
        // Data types first, so that field types can refer to any of them.
        for (index, def) in program.defs.iter().enumerate() {
            if let DefKind::Data { .. } = def.kind {
                let name = self.m.sym(&def.name);
                let id = DataId(self.m.datas.len() as u32);
                self.m.datas.push(Data {
                    name,
                    owned: program.owned.get(index).copied().unwrap_or(false),
                    group: id,
                    tag: false,
                    ctors: Range { start: 0, len: 0 },
                    lang: program.lang.role_of(DefId::new(index)),
                });
                self.data_of[index] = Some(id);
                if self.m.datas[id.0 as usize].lang == Some(Lang::Unit) {
                    self.unit_ty = Some(self.m.intern(Ty::Data(id)));
                }
            }
        }
        // The groups, once every data type has its id: a group's representative is a data type.
        for (index, def) in program.defs.iter().enumerate() {
            if let DefKind::Data { .. } = def.kind {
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
            let data = self.data_of[index].expect("a data type has an id");
            let start = self.m.ctors.len() as u32;
            for (tag, &ctor_def) in ctors.iter().enumerate() {
                let DefKind::Ctor { fields, .. } = &program.defs[ctor_def.index()].kind else {
                    return Err(bug("a data type lists a non-constructor", def.name.clone()));
                };
                let field_start = self.m.fields.len() as u32;
                for named in fields.iter() {
                    let ty = self.field_ty(named)?;
                    let name = self.m.sym(&named.name);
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
        for (index, def) in program.defs.iter().enumerate() {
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
                    let iid = self.m.intrinsics.len() as u32;
                    self.m.intrinsics.push(Intrinsic {
                        prim,
                        params: tys,
                        ret,
                    });
                    self.global_of[index] = Some(self.push_global(name, GlobalDef::Intrinsic(iid)));
                }
                DefKind::Fn { ret, .. } => {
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
        Ok(())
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
                CoreTy::Unknown => {
                    return Err(bug(
                        "a type was not inferred before lowering",
                        String::new(),
                    ));
                }
                CoreTy::Data(def) => {
                    let data = self.data_of[def.index()]
                        .ok_or_else(|| bug("a type names a non-data definition", String::new()))?;
                    break self.m.intern(Ty::Data(data));
                }
            }
        };
        // Each reference, innermost first, wraps the type below it.
        while let Some((id, mode)) = pending.pop() {
            base = self.m.intern(Ty::Ref(ref_mode(mode), base));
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
                let value = body.literals[body.payload[i] as usize];
                let int = self.int_ty;
                self.vals.push(Val {
                    op: Operand::Const(value),
                    ty: int,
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
                    UseMode::View | UseMode::Edit => {
                        let rmode = if mode == UseMode::View {
                            RefMode::View
                        } else {
                            RefMode::Edit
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
        self.finish_marks(i)
    }

    fn finish_kind(&mut self, i: usize) -> Result<(), LowerError> {
        let body = self.body();
        match body.kind[i] {
            Kind::Call => {
                let n = body.children(i).len();
                let args = self.pop_operands(n)?;
                let ty = self.ty(body.ty[i])?;
                let roots = self.roots_of(i, ty)?;
                let callee = body.payload[i] as usize;
                let global = self.global_of[callee].ok_or_else(|| {
                    bug("a call names a definition with no global", String::new())
                })?;
                // Only a call within the caller's recursive group can be a tail call: any other
                // call keeps the drop order of its scopes.
                if self.is_tail(i)
                    && self.group[callee] == self.group[self.caller]
                    && self.tail_call(i, callee, global, &args)?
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
                        rv: Rvalue::Call(global, range),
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
                let ty = self.ty(body.ty[i])?;
                let roots = self.roots_of(i, ty)?;
                let ctor = self.ctor_of[body.payload[i] as usize]
                    .ok_or_else(|| bug("a construction names a non-constructor", String::new()))?;
                let range = self.operand_range(&fields);
                let t = self.temp(ty, roots);
                self.emit(
                    Stmt::Assign {
                        dst: whole(t),
                        rv: Rvalue::Construct(ctor, range),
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
        // An owned binder lives in the body's region, so that a tail call anywhere in the body can
        // release it through the body's shared block. Nothing else about its scope changes.
        let region = if self.m.is_owned(ty) { 0 } else { self.cur() };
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
                rv: Rvalue::Construct(unit_ctor, empty),
            },
            i,
        );
        self.vals.push(Val {
            op: Operand::Move(whole(t)),
            ty: unit,
        });
        Ok(())
    }

    fn start_match(&mut self, i: usize, kids: &[usize]) -> Result<(), LowerError> {
        let body = self.body();
        let scrut = kids[0];
        let scrut_ty = body.ty[scrut];
        let ty = self.ty(body.ty[i])?;
        let roots = self.roots_of(i, ty)?;
        let dst = if self.is_tail(i) {
            for &arm in &kids[1..] {
                let arm_kids = body.children(arm);
                self.mark_tail(arm_kids[2]);
            }
            self.result_local()
        } else {
            self.temp(ty, roots)
        };
        let mut consumed = None;
        let (data, mode, placed) = match self.program.types.get(scrut_ty) {
            CoreTy::Ref(ref_mode_of, inner) => {
                // A reference is matched through. A data referent is matched by reference, from
                // the reference's own value (match_scrut); an integer referent is copied out of it.
                match self.program.types.get(inner) {
                    CoreTy::Data(def) => {
                        let data = self.data_of[def.index()]
                            .ok_or_else(|| bug("a reference to a non-data type", String::new()))?;
                        let mode = MatchMode::Ref(ref_mode(ref_mode_of));
                        let placed = if matches!(body.kind[scrut], Kind::Local | Kind::Field) {
                            let (place, _) = self.place_of(scrut, true)?;
                            // Matching a moved reference through it consumes the reference: its
                            // local is released once the match is done, when the arms' references
                            // are out of scope.
                            if body.mode[scrut] == Some(UseMode::Move) && place.path.len == 0 {
                                consumed = Some(place.local);
                            }
                            Some(place)
                        } else {
                            // Any other reference is held in a temporary (match_scrut).
                            None
                        };
                        (Some(data), mode, placed)
                    }
                    CoreTy::Int => (None, MatchMode::Move, None),
                    CoreTy::Unknown => {
                        return Err(bug(
                            "a type was not inferred before lowering",
                            String::new(),
                        ));
                    }
                    _ => return Err(bug("a reference to a reference is matched", String::new())),
                }
            }
            CoreTy::Data(def) => {
                let data = self.data_of[def.index()]
                    .ok_or_else(|| bug("a match names a non-data type", String::new()))?;
                match body.kind[scrut] {
                    Kind::Local | Kind::Field if body.mode[scrut].is_some() => {
                        let (place, _) = self.place_of(scrut, false)?;
                        (Some(data), MatchMode::Move, Some(place))
                    }
                    _ => (Some(data), MatchMode::Move, None),
                }
            }
            CoreTy::Int => (None, MatchMode::Move, None),
            CoreTy::Unknown => {
                return Err(bug(
                    "a type was not inferred before lowering",
                    String::new(),
                ));
            }
        };
        // The reader decided the route once; a chain is every match that is not one switch.
        let chain = !body.flat[i];
        self.arm_scopes.push(ArmScope::Match(i));
        self.frames.push(Frame::Match(MatchFrame {
            node: i,
            dst,
            data,
            mode,
            scrut: placed,
            int_temp: None,
            int_place: None,
            consumed,
            scrut_ref: None,
            arms: Vec::new(),
            chain,
            done: None,
        }));
        self.tasks.push(Task::Finish(i));
        for &arm in kids[1..].iter().rev() {
            self.tasks.push(Task::Visit(arm));
        }
        if placed.is_none() {
            self.tasks.push(Task::MatchScrut(i));
            self.tasks.push(Task::Visit(scrut));
        }
        Ok(())
    }

    /// Sets the scrutinee of a match whose value was computed: a data value is put in a temporary
    /// the match consumes; an integer is kept in a temporary, and the match reads a copy of it.
    fn match_scrut(&mut self, i: usize) -> Result<(), LowerError> {
        let val = self.pop_val()?;
        let Some(Frame::Match(frame)) = self.frames.last_mut() else {
            return Err(bug("a scrutinee has no match", String::new()));
        };
        debug_assert_eq!(frame.node, i);
        let data = frame.data;
        // A reference scrutinee is held in a temporary that carries its roots; the match reads
        // its referent, and the temporary is released after the match.
        let through_ref = self.m.is_ref(val.ty);
        let roots = if through_ref {
            let scrut_node = self.body().children(i)[0];
            self.roots_of(scrut_node, val.ty)?
        } else {
            None
        };
        if data.is_some() {
            let t = self.temp(val.ty, roots);
            self.emit_here(Stmt::Assign {
                dst: whole(t),
                rv: Rvalue::Use(val.op),
            });
            let place = if through_ref { deref_of(t) } else { whole(t) };
            if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                frame.scrut = Some(place);
                frame.scrut_ref = through_ref.then_some(t);
            }
        } else {
            // An integer matched through a reference is copied out of its referent.
            // A chain's place is the referent itself: its tests copy from it, and a catch-all
            // binder borrows it, from the reference's roots.
            let (op, value_ty, referent) = if through_ref {
                let r = self.temp(val.ty, roots);
                self.emit_here(Stmt::Assign {
                    dst: whole(r),
                    rv: Rvalue::Use(val.op),
                });
                if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                    frame.scrut_ref = Some(r);
                }
                (Operand::Copy(deref_of(r)), self.int_ty, Some(deref_of(r)))
            } else {
                // An integer scrutinee that a match views or edits names a place that stays
                // whole for the match, so a binder Own holds as a reference of it borrows the
                // place itself. A moved scrutinee is consumed, and its binders are copies.
                let scrut_node = self.body().children(i)[0];
                let body = self.body();
                let kept = matches!(body.mode[scrut_node], Some(UseMode::View | UseMode::Edit));
                let named = matches!(body.kind[scrut_node], Kind::Local | Kind::Field) && kept;
                let place = if named {
                    Some(self.place_of(scrut_node, false)?.0)
                } else {
                    None
                };
                (val.op, val.ty, place)
            };
            if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                frame.int_place = referent;
            }
            let s = self.temp(value_ty, None);
            self.emit_here(Stmt::Assign {
                dst: whole(s),
                rv: Rvalue::Use(op),
            });
            if let Some(Frame::Match(frame)) = self.frames.last()
                && frame.chain
            {
                // A chain copies the integer for each test, so the place itself is the place of
                // the tests when there is one, and the temporary otherwise.
                let Some(Frame::Match(frame)) = self.frames.last_mut() else {
                    unreachable!("the match frame is on top");
                };
                frame.scrut = Some(referent.unwrap_or(whole(s)));
                frame.int_temp = Some(s);
                return Ok(());
            }
            let m = self.temp(value_ty, None);
            self.emit_here(Stmt::Assign {
                dst: whole(m),
                rv: Rvalue::Use(Operand::Copy(whole(s))),
            });
            if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                frame.scrut = Some(whole(m));
                frame.int_temp = Some(s);
            }
        }
        Ok(())
    }

    fn start_arm(&mut self, i: usize, kids: &[usize]) -> Result<(), LowerError> {
        let body = self.body();
        let pattern = kids[1];
        let body_node = kids[2];
        let (data, scrut_place, mode, int_temp, int_place, dst, chain, done) =
            match self.frames.last() {
                Some(Frame::Match(frame)) => (
                    frame.data,
                    frame.scrut,
                    frame.mode,
                    frame.int_temp,
                    frame.int_place,
                    frame.dst,
                    frame.chain,
                    frame.done,
                ),
                _ => return Err(bug("an arm is outside its match", String::new())),
            };
        if chain {
            let done = match done {
                Some(done) => done,
                None => {
                    let done = self.open_done(i);
                    if let Some(Frame::Match(frame)) = self.frames.last_mut() {
                        frame.done = Some(done);
                    }
                    done
                }
            };
            let scrut =
                scrut_place.ok_or_else(|| bug("a chain has no scrutinee", String::new()))?;
            let arm = self.start_chain_arm(i, pattern, done, scrut, mode, dst)?;
            self.arm_scopes.push(ArmScope::Arm(i));
            self.frames.push(Frame::ChainArm(arm));
            self.tasks.push(Task::Finish(i));
            self.tasks.push(Task::Visit(body_node));
            return Ok(());
        }
        self.open_region();
        self.note_mark(i);
        let (key, binders) = match body.kind[pattern] {
            Kind::PCtor => {
                if data.is_none() {
                    return Err(bug("a constructor arm in an integer match", String::new()));
                }
                let ctor = self.ctor_of[body.payload[pattern] as usize]
                    .ok_or_else(|| bug("a pattern names a non-constructor", String::new()))?;
                let subs = body.children(pattern);
                let fields = self.m.fields_of(ctor).len();
                if subs.len() != fields {
                    return Err(bug(
                        "a constructor pattern has the wrong arity",
                        String::new(),
                    ));
                }
                let mut binders = Vec::with_capacity(subs.len());
                for &sub in &subs {
                    // The route decided a switch only for variable sub-patterns.
                    if body.kind[sub] != Kind::PVar {
                        return Err(bug("a switch arm has a nested pattern", String::new()));
                    }
                    let core = body.payload[sub];
                    let ty = self.ty(body.ty[sub])?;
                    let roots = if self.m.is_ref(ty) {
                        match (mode, scrut_place) {
                            (MatchMode::Ref(_), Some(place)) => Roots::Inherit(place.local),
                            _ => self.roots_of(sub, ty)?.unwrap_or(Roots::None),
                        }
                    } else {
                        Roots::None
                    };
                    let name = self.core_local_name(core);
                    let local = self.declare(self.cur(), name, ty, LocalKind::Binder, roots);
                    self.local_of[core as usize] = Some(local);
                    binders.push(local);
                }
                (ArmKey::Ctor(ctor), binders)
            }
            Kind::PLit => {
                if data.is_some() {
                    return Err(bug("a literal arm in a constructor match", String::new()));
                }
                let value = body.literals[body.payload[pattern] as usize];
                (ArmKey::Int(value), Vec::new())
            }
            Kind::PVar => {
                if data.is_some() {
                    // A constructor match with a catch-all is a chain, so the switch never sees one.
                    return Err(bug(
                        "a switch has a catch-all constructor arm",
                        String::new(),
                    ));
                }
                let core = body.payload[pattern];
                let name = self.core_local_name(core);
                let ty = self.ty(body.ty[pattern])?;
                if let Ty::Ref(r, _) = self.m.ty(ty) {
                    // Own holds the binder as a reference of the scrutinee's place, so it borrows
                    // that place, and its roots are the place's roots.
                    let place = int_place
                        .ok_or_else(|| bug("an integer binder has no place", String::new()))?;
                    let roots = self.roots_of(pattern, ty)?.unwrap_or(Roots::None);
                    let local = self.declare(self.cur(), name, ty, LocalKind::Binder, roots);
                    self.local_of[core as usize] = Some(local);
                    self.emit(
                        Stmt::Assign {
                            dst: whole(local),
                            rv: Rvalue::Borrow(r, place),
                        },
                        i,
                    );
                } else {
                    let int = self.int_ty;
                    let local = self.declare(self.cur(), name, int, LocalKind::Binder, Roots::None);
                    self.local_of[core as usize] = Some(local);
                    let source = int_temp
                        .ok_or_else(|| bug("an integer match has no copy", String::new()))?;
                    self.emit(
                        Stmt::Assign {
                            dst: whole(local),
                            rv: Rvalue::Use(Operand::Copy(whole(source))),
                        },
                        i,
                    );
                }
                (ArmKey::Default, Vec::new())
            }
            _ => return Err(bug("an arm has an unexpected pattern", String::new())),
        };
        self.arm_scopes.push(ArmScope::Arm(i));
        self.frames.push(Frame::Arm { dst, key, binders });
        self.tasks.push(Task::Finish(i));
        self.tasks.push(Task::Visit(body_node));
        Ok(())
    }

    fn finish_arm(&mut self, i: usize) -> Result<(), LowerError> {
        if let Some(Frame::ChainArm(_)) = self.frames.last() {
            let Some(Frame::ChainArm(arm)) = self.frames.pop() else {
                unreachable!("the frame is a chain arm");
            };
            self.arm_scopes.pop();
            return self.finish_chain_arm(i, arm);
        }
        self.arm_scopes.pop();
        let Some(Frame::Arm {
            dst, key, binders, ..
        }) = self.frames.pop()
        else {
            return Err(bug("an arm ends without its frame", String::new()));
        };
        let val = self.pop_val()?;
        self.assign_result(dst, val.op, i);
        self.release_scope(i as u32, i)?;
        let region = self.close_region();
        let arm = ArmDef {
            key,
            binders,
            body: RegionId(region as u32),
        };
        match self.frames.last_mut() {
            Some(Frame::Match(frame)) => frame.arms.push(arm),
            _ => return Err(bug("an arm ends outside its match", String::new())),
        }
        Ok(())
    }

    fn finish_match(&mut self, i: usize) -> Result<(), LowerError> {
        let Some(Frame::Match(mut frame)) = self.frames.pop() else {
            return Err(bug("a match ends without its frame", String::new()));
        };
        self.arm_scopes.pop();
        if frame.chain {
            self.finish_chain_done(i, frame.done);
            return self.finish_match_releases(i, frame);
        }
        // An arm the match lacks is unreachable: a value nothing matches is a fault.
        let mut arms = std::mem::take(&mut frame.arms);
        if let Some(data) = frame.data {
            let range = self.m.datas[data.0 as usize].ctors;
            // Which of the type's constructors the arms name: one pass over the arms, then one
            // over the constructors, so the cost is linear in both.
            let mut covered = vec![false; range.len as usize];
            for a in &arms {
                if let ArmKey::Ctor(c) = a.key
                    && c.0 >= range.start
                    && c.0 < range.start + range.len
                {
                    covered[(c.0 - range.start) as usize] = true;
                }
            }
            for k in range.start..range.start + range.len {
                let cid = CtorId(k);
                if !covered[(k - range.start) as usize] {
                    let fields = self.m.ctors[k as usize].fields;
                    let region = self.new_region();
                    let mut binders = Vec::with_capacity(fields.len as usize);
                    for f in fields.start..fields.start + fields.len {
                        let fty = self.m.fields[f as usize].ty;
                        let name = self.tmp;
                        binders.push(self.declare(
                            region,
                            name,
                            fty,
                            LocalKind::Binder,
                            Roots::None,
                        ));
                    }
                    self.bufs[region].stmts.push((Stmt::Unreachable, None));
                    arms.push(ArmDef {
                        key: ArmKey::Ctor(cid),
                        binders,
                        body: RegionId(region as u32),
                    });
                }
            }
        } else if !arms.iter().any(|a| a.key == ArmKey::Default) {
            let region = self.new_region();
            self.bufs[region].stmts.push((Stmt::Unreachable, None));
            arms.push(ArmDef {
                key: ArmKey::Default,
                binders: Vec::new(),
                body: RegionId(region as u32),
            });
        }
        // The default arm comes last, as the verifier requires.
        arms.sort_by_key(|a| a.key == ArmKey::Default);
        let start = self.arms.len() as u32;
        for arm in arms {
            let binders = self.list(&arm.binders);
            self.arms.push(Arm {
                key: arm.key,
                binders,
                body: arm.body,
            });
        }
        let range = Range {
            start,
            len: self.arms.len() as u32 - start,
        };
        let scrut = frame
            .scrut
            .ok_or_else(|| bug("a match has no scrutinee", String::new()))?;
        self.emit(
            Stmt::Match {
                scrut,
                mode: frame.mode,
                arms: range,
            },
            i,
        );
        self.finish_match_releases(i, frame)
    }

    /// The end of a match, after its statements: the locals Own releases after it, the integer
    /// temporary and the reference a by-reference match consumed. Its value is pushed.
    fn finish_match_releases(&mut self, i: usize, frame: MatchFrame) -> Result<(), LowerError> {
        let body = self.body();
        // The released locals of Own's residue, and the integer temporary.
        let drops = &body.drops;
        let mut k = drops.partition_point(|d| (d.matched as usize) < i);
        while k < drops.len() && drops[k].matched as usize == i {
            let local = self.local_of[drops[k].local as usize]
                .ok_or_else(|| bug("a match releases an undeclared local", String::new()))?;
            self.emit(Stmt::Release(local), i);
            k += 1;
        }
        if let Some(s) = frame.int_temp {
            self.emit(Stmt::Release(s), i);
        }
        if let Some(local) = frame.consumed {
            self.emit(Stmt::Release(local), i);
        }
        if let Some(local) = frame.scrut_ref {
            self.emit(Stmt::Release(local), i);
        }
        let ty = self.locals[frame.dst.0 as usize].ty;
        self.vals.push(Val {
            op: Operand::Move(whole(frame.dst)),
            ty,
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
        let name = self.m.sym(name);
        Function {
            name,
            ret,
            params,
            locals: std::mem::take(&mut self.locals),
            regions,
            stmts,
            arms: std::mem::take(&mut self.arms),
            lists,
            operands: std::mem::take(&mut self.operands),
            steps: std::mem::take(&mut self.steps),
            spans,
            tail,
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

fn ref_mode(mode: CoreRef) -> RefMode {
    match mode {
        CoreRef::View => RefMode::View,
        CoreRef::Edit => RefMode::Edit,
    }
}
