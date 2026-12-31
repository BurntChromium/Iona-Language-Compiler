//! The SIR verifier: the checks of `docs/iona-implementation.md`, "## SIR", "### Verifier", in
//! one forward pass per function.
//!
//! The pass keeps one state per local. A place is empty, full, maybe-full (full on some paths and
//! empty on others) or partly full (a record whose fields differ). A maybe-full place may only be
//! released. Each arm of a match starts from the state at the match, and its changes are kept in
//! an undo log: an arm's end state is taken from the log and rolled back, and the states the arms
//! leave are joined per local. So the work is linear in the size of the arms' changes, not in the
//! number of locals.
//!
//! A reference local is valid while every root it borrows from has not been moved, dropped,
//! released or written since the reference was made. A clock counts those events; a root's
//! consumption time and a reference's creation time are compared, and the join keeps the latest
//! consumption and the earliest creation, so a reference killed on any path is dead after it.
//!
//! The verifier does not recompute which references die along paths: that is Own's job, and the
//! roots are its result. It checks what lowering can break.

use std::cell::RefCell;
use std::collections::BTreeSet;
use std::rc::Rc;

use iona_core::{Lang, Matcher, ShapeTypes, TyView};

use crate::model::{
    Arm, ArmKey, CtorId, DataId, Function, GlobalDef, GlobalId, LocalId, LocalKind, MatchMode,
    Module, Operand, Place, Range, RefMode, RegionId, Roots, Rvalue, Stmt, Ty, TyId, Witness,
};

/// The class of a verification error. Each has a short name for tests and reports.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Code {
    /// An operand, a result, a binder or a call has the wrong type or arity.
    Type,
    /// A copy of an owned value.
    CopyOwned,
    /// A move out of a reference, a write through a view, or a match of the wrong mode.
    Mode,
    /// A place is read, moved, dropped or replaced while not full, or assigned while not empty.
    PlaceState,
    /// A maybe-full place is used by something other than a release.
    MaybeFull,
    /// A region ends with a local still holding a value, or a local is used out of its region.
    Scope,
    /// A reference's root is not declared in a region that encloses the reference.
    Root,
    /// A reference is used after one of its roots was moved, dropped, released or written.
    DeadReference,
    /// A match has a constructor of another type, twice, or not at all.
    Match,
    /// The result is not full at the end of the function, or is a reference.
    Return,
    /// A data type has an owned field but is not owned: the capability is decided by the core,
    /// and the module must agree with it.
    Capability,
}

impl Code {
    /// The class's name.
    pub fn name(self) -> &'static str {
        match self {
            Code::Type => "type",
            Code::CopyOwned => "copy-owned",
            Code::Mode => "mode",
            Code::PlaceState => "place-state",
            Code::MaybeFull => "maybe-full",
            Code::Scope => "scope",
            Code::Root => "root",
            Code::DeadReference => "dead-reference",
            Code::Match => "match",
            Code::Return => "return",
            Code::Capability => "capability",
        }
    }
}

/// A verification error: its class, the function it is in and a message. SIR has no source
/// spans: a failure here is a compiler bug, reported as one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifyError {
    pub code: Code,
    pub function: String,
    pub message: String,
}

impl std::fmt::Display for VerifyError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "[{}] in `{}`: {}",
            self.code.name(),
            self.function,
            self.message
        )
    }
}

impl std::error::Error for VerifyError {}

/// The state of a place: its value is absent, present, present on some paths only, or present in
/// some fields of a record only. `Partial` holds one state per field, and is never all full or all
/// empty: [`normalize`] turns those into `Full` and `Empty`.
#[derive(Clone, Debug, PartialEq, Eq)]
enum St {
    Empty,
    Full,
    Maybe,
    Partial(Vec<St>),
}

/// The state of a local: its place state, the clock at its last consumption and the clock at its
/// last creation.
#[derive(Clone, Debug, PartialEq, Eq)]
struct LState {
    st: St,
    consumed: u32,
    made: u32,
}

/// A match in progress: the arms left to run, the undo-log position at the match, and the
/// changes each finished arm left.
struct MatchFrame {
    arms: Range,
    next: u32,
    base: usize,
    /// For each finished arm that is live: the locals it changed, with their states at its end.
    diffs: Vec<(LocalId, LState)>,
    /// The number of arms that finished on a path that reaches the match's end.
    live: u32,
}

/// A labelled block that some `Exit` names. Each path that leaves it, and its fall-through when
/// it ends, contributes the changes it made; the block's end joins them.
struct BlockFrame {
    id: RegionId,
    /// The region sequence number when the block began: the regions entered after it are above it.
    seq: u64,
    /// The log position when the block began. The changes of a path through the block are the
    /// log entries since this position, so a block records nothing of its own while it is open.
    base: usize,
    /// For each path that reaches the block's end: the locals it changed, with their states.
    diffs: Vec<(LocalId, LState)>,
    /// The number of paths that reach the block's end.
    live: u32,
}

enum Frame {
    Region { id: RegionId, pos: u32 },
    Match(MatchFrame),
    Block(BlockFrame),
}

/// The types of a module, as an intrinsic's signature check reads them.
struct Instances<'a>(&'a Module);

impl ShapeTypes for Instances<'_> {
    type Id = TyId;

    fn view(&self, ty: TyId) -> TyView<TyId> {
        match self.0.ty(ty) {
            Ty::Int => TyView::Int,
            Ty::Data(_) => TyView::Data,
            Ty::Param { index } => TyView::Param(index),
            Ty::Proj { .. } => unreachable!("an intrinsic's instance has no associated type"),
            Ty::Apply(f, a) => TyView::Apply(f, a),
            Ty::Ref(mode, inner) => TyView::Ref(
                match mode {
                    RefMode::View => iona_core::RefMode::View,
                    RefMode::Mut => iona_core::RefMode::Mut,
                },
                inner,
            ),
            Ty::Fn => TyView::Other,
        }
    }

    fn is_role(&self, ty: TyId, role: Lang) -> bool {
        matches!(self.0.ty(ty), Ty::Data(d) if self.0.datas[d.ix()].lang == Some(role))
    }

    /// An instance of a generic declaration is the declared type at its arguments, which it records.
    /// A declaration of a generic intrinsic applies its type to its parameters, so it is read as
    /// the chain of applications it is.
    fn applied(&self, ty: TyId) -> Option<(TyId, Vec<TyId>)> {
        match self.0.ty(ty) {
            Ty::Data(d) if !self.0.datas[d.ix()].args.is_empty() => {
                Some((ty, self.0.datas[d.ix()].args.clone()))
            }
            Ty::Apply(..) => {
                let mut args = Vec::new();
                let mut current = ty;
                while let TyView::Apply(f, a) = self.view(current) {
                    args.push(a);
                    current = f;
                }
                args.reverse();
                Some((current, args))
            }
            _ => None,
        }
    }
}

/// Verifies every function of a module. Returns the first error.
pub fn verify(m: &Module) -> Result<(), VerifyError> {
    // Every intrinsic is one of the runtime's, with the signature the table gives it. The element
    // type of an instance is whatever it was made at, so the check binds it and does not require
    // the declaration's parameter. A declaration of a generic intrinsic, before it is instantiated,
    // has its own parameter as the element, and is checked against that rigidly.
    let types = Instances(m);
    for decl in &m.intrinsics {
        let row = decl.prim.row();
        let generic = decl
            .elem
            .is_some_and(|elem| matches!(m.ty(elem), Ty::Param { .. }));
        let mut matcher = if generic {
            Matcher::declaration(&types)
        } else {
            Matcher::instance(&types)
        };
        if !matcher.signature(row, &decl.params, decl.ret) {
            return Err(VerifyError {
                code: Code::Type,
                function: row.name.to_owned(),
                message: format!("the intrinsic `{}` has the wrong signature", row.name),
            });
        }
    }
    // A data type is a tag type exactly when its constructors are all nullary: the lowering or
    // the parser sealed the flag from them, and this checks it.
    for (d, data) in m.datas.iter().enumerate() {
        if data.tag != m.expected_tag(DataId(d as u32)) {
            return Err(VerifyError {
                code: Code::Type,
                function: m.name(data.name).to_owned(),
                message: format!("data type {d} disagrees with its constructors about being a tag"),
            });
        }
    }
    // A recursive group names a data type, which is its own group. Any partition of the types into
    // groups is sound; the core's is the finest that keeps each cycle whole.
    for (d, data) in m.datas.iter().enumerate() {
        let g = data.group.ix();
        if g >= m.datas.len() {
            return Err(VerifyError {
                code: Code::Capability,
                function: m.name(data.name).to_owned(),
                message: format!("data type {d} is in group {g}, which is out of range"),
            });
        }
        if m.datas[g].group.ix() != g {
            return Err(VerifyError {
                code: Code::Capability,
                function: m.name(data.name).to_owned(),
                message: format!("data type {d} is in group {g}, which is not its own group"),
            });
        }
    }
    // A data type is owned when one of its fields is: the core decides it, and this checks it. A
    // data type with parameters has no capability of its own: each application has one.
    for (d, data) in m.datas.iter().enumerate() {
        if data.owned || !data.param_names.is_empty() {
            continue;
        }
        for ctor in &m.ctors[data.ctors.ix()] {
            for field in &m.fields[ctor.fields.ix()] {
                if m.is_owned(field.ty) {
                    return Err(VerifyError {
                        code: Code::Capability,
                        function: m.name(data.name).to_owned(),
                        message: format!(
                            "data type {d} has an owned field of type {}, so it must be owned",
                            m.show(field.ty)
                        ),
                    });
                }
            }
        }
    }
    // Each applied type is owned when one of its fields, with the arguments substituted, is. The
    // fields were sealed from the declarations; this checks the capabilities against them.
    for (&t, applied) in &m.applied {
        let (head, _) = m.spine(t);
        let Ty::Data(d) = m.ty(head) else {
            return Err(VerifyError {
                code: Code::Type,
                function: String::new(),
                message: format!("applied type {} has no data type at its head", m.show(t)),
            });
        };
        if applied.fields.len() != m.ctors_of(d).len() {
            return Err(VerifyError {
                code: Code::Type,
                function: m.name(m.datas[d.ix()].name).to_owned(),
                message: format!("applied type {} is not sealed", m.show(t)),
            });
        }
        if !applied.owned
            && applied
                .fields
                .iter()
                .flatten()
                .any(|&field| m.is_owned(field))
        {
            return Err(VerifyError {
                code: Code::Capability,
                function: m.name(m.datas[d.ix()].name).to_owned(),
                message: format!(
                    "applied type {} has an owned field, so it must be owned",
                    m.show(t)
                ),
            });
        }
    }
    for func in &m.fns {
        check_params_in_scope(m, func)?;
        Checker::new(m, func).run()?;
    }
    Ok(())
}

/// Whether every parameter a type mentions is one of the first `count` parameters in scope.
fn params_in_scope(m: &Module, ty: TyId, count: usize) -> bool {
    let mut stack = vec![ty];
    while let Some(t) = stack.pop() {
        match m.ty(t) {
            Ty::Param { index } => {
                if index as usize >= count {
                    return false;
                }
            }
            Ty::Apply(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            Ty::Ref(_, inner) => stack.push(inner),
            Ty::Proj { of, .. } => stack.push(of),
            Ty::Int | Ty::Data(_) | Ty::Fn => {}
        }
    }
    true
}

/// Checks that a function's types mention only its own type parameters, and that its type
/// arguments are not references, which no data can store.
fn check_params_in_scope(m: &Module, func: &Function) -> Result<(), VerifyError> {
    let count = func.type_names.len();
    let mut tys: Vec<TyId> = func.locals.iter().map(|l| l.ty).collect();
    tys.push(func.ret);
    tys.extend(func.type_args.iter().copied());
    for t in tys {
        if !params_in_scope(m, t, count) {
            return Err(err(
                Code::Type,
                func,
                m,
                "a type mentions a type parameter the function does not declare",
            ));
        }
    }
    for &t in &func.type_args {
        if matches!(m.ty(t), Ty::Ref(..)) {
            return Err(err(Code::Type, func, m, "a reference is a type argument"));
        }
    }
    Ok(())
}

struct Checker<'a> {
    m: &'a Module,
    f: &'a Function,
    states: Vec<LState>,
    /// Every change to `states`, with the state it replaced.
    log: Vec<(LocalId, LState)>,
    clock: u32,
    /// Whether each region is open: its locals are in scope.
    open: Vec<bool>,
    /// Whether each local is owned, and never the result: the locals an exit must find released.
    owned: Vec<bool>,
    /// For each region, how many of its owned locals hold a value now. An exit checks these counts
    /// rather than every local of the regions it leaves, so a body with many exits costs no more
    /// per exit than the regions it leaves hold open.
    held: Vec<u32>,
    /// The sequence number of each region when it was entered, and the open regions that hold a
    /// value, by sequence number. An exit's regions are those entered after its block, so the exit
    /// checks the first held region after the block's sequence number, not every frame above it.
    region_seq: Vec<u64>,
    seq: u64,
    held_open: BTreeSet<(u64, u32)>,
    /// The frame index of each open block, by its region, or `usize::MAX`.
    block_index: Vec<usize>,
    /// A stamp per local, to collect the locals an arm changed once each.
    stamp: Vec<u32>,
    stamp_now: u32,
    frames: Vec<Frame>,
    /// Set when an unreachable statement ends the function on every path.
    dead: bool,
    /// Whether each region is named by an `Exit`, so that its block needs a frame.
    targets: Vec<bool>,
    /// Each local's flat roots, once computed: they do not change within a function, and a
    /// local with many roots would otherwise be flattened again at every use.
    flat: RefCell<Vec<Option<Rc<[LocalId]>>>>,
}

fn err(code: Code, f: &Function, m: &Module, message: impl Into<String>) -> VerifyError {
    VerifyError {
        code,
        function: m.name(f.name).to_owned(),
        message: message.into(),
    }
}

/// Joins two place states. Maybe-full absorbs. Full and empty differ, so they join to maybe-full.
fn join_st(a: &St, b: &St) -> St {
    if a == b {
        return a.clone();
    }
    match (a, b) {
        (St::Maybe, _) | (_, St::Maybe) => St::Maybe,
        (St::Partial(x), St::Partial(y)) => {
            normalize(x.iter().zip(y).map(|(p, q)| join_st(p, q)).collect())
        }
        (St::Partial(x), whole) | (whole, St::Partial(x)) => {
            normalize(x.iter().map(|p| join_st(p, whole)).collect())
        }
        _ => St::Maybe,
    }
}

/// Turns a record's field states into a place state: all full is full, all empty is empty, all
/// maybe is maybe, and anything else stays partial.
fn normalize(kids: Vec<St>) -> St {
    if kids.iter().all(|k| *k == St::Full) {
        St::Full
    } else if kids.iter().all(|k| *k == St::Empty) {
        St::Empty
    } else if kids.iter().all(|k| *k == St::Maybe) {
        St::Maybe
    } else {
        St::Partial(kids)
    }
}

fn join_lstate(a: &LState, b: &LState) -> LState {
    LState {
        st: join_st(&a.st, &b.st),
        consumed: a.consumed.max(b.consumed),
        made: a.made.min(b.made),
    }
}

impl<'a> Checker<'a> {
    fn new(m: &'a Module, f: &'a Function) -> Checker<'a> {
        let mut states = vec![
            LState {
                st: St::Empty,
                consumed: 0,
                made: 0,
            };
            f.locals.len()
        ];
        for &p in &f.params {
            states[p.ix()].st = St::Full;
        }
        let owned: Vec<bool> = f
            .locals
            .iter()
            .enumerate()
            .map(|(i, l)| LocalId(i as u32) != f.result() && m.is_owned(l.ty))
            .collect();
        let mut held = vec![0u32; f.regions.len()];
        for (i, state) in states.iter().enumerate() {
            if owned[i] && state.st != St::Empty {
                held[f.locals[i].region.ix()] += 1;
            }
        }
        Checker {
            m,
            f,
            states,
            log: Vec::new(),
            clock: 0,
            open: vec![false; f.regions.len()],
            owned,
            held,
            region_seq: vec![0; f.regions.len()],
            seq: 0,
            held_open: BTreeSet::new(),
            block_index: vec![usize::MAX; f.regions.len()],
            stamp: vec![0; f.locals.len()],
            flat: RefCell::new(vec![None; f.locals.len()]),
            stamp_now: 0,
            frames: Vec::new(),
            dead: false,
            targets: {
                let mut targets = vec![false; f.regions.len()];
                for stmt in &f.stmts {
                    if let Stmt::Exit(id) = *stmt {
                        targets[id.ix()] = true;
                    }
                }
                targets
            },
        }
    }

    fn e(&self, code: Code, message: impl Into<String>) -> VerifyError {
        err(code, self.f, self.m, message)
    }

    fn local_name(&self, l: LocalId) -> &str {
        self.m.name(self.f.locals[l.ix()].name)
    }

    fn set(&mut self, l: LocalId, state: LState) {
        let old = std::mem::replace(&mut self.states[l.ix()], state);
        self.count_held(l, &old);
        self.log.push((l, old));
    }

    /// Counts a change of `l`'s state, which replaced `old`: the owned locals of its region that
    /// hold a value.
    fn count_held(&mut self, l: LocalId, old: &LState) {
        if !self.owned[l.ix()] {
            return;
        }
        let region = self.f.locals[l.ix()].region.ix();
        let was = old.st != St::Empty;
        let now = self.states[l.ix()].st != St::Empty;
        match (was, now) {
            (false, true) => self.held[region] += 1,
            (true, false) => self.held[region] -= 1,
            _ => return,
        }
        self.index_held(RegionId(region as u32));
    }

    /// Keeps `held_open` true for an open region that holds a value.
    fn index_held(&mut self, id: RegionId) {
        let key = (self.region_seq[id.ix()], id.0);
        if self.open[id.ix()] && self.held[id.ix()] > 0 {
            self.held_open.insert(key);
        } else {
            self.held_open.remove(&key);
        }
    }

    /// Opens or closes a region, keeping `held_open` in step.
    fn set_open(&mut self, id: RegionId, open: bool) {
        self.open[id.ix()] = open;
        self.index_held(id);
    }

    /// The locals an open block has changed on the current path, with their current states. The
    /// cost is the log entries since the block began, not the number of open blocks.
    fn block_changes(&mut self, index: usize) -> Vec<(LocalId, LState)> {
        let Frame::Block(block) = &self.frames[index] else {
            unreachable!("the frame is a block");
        };
        let base = block.base;
        self.changes_since(base)
    }

    /// Restores the states the log recorded after `base`.
    fn undo_to(&mut self, base: usize) {
        while self.log.len() > base {
            let (l, old) = self.log.pop().expect("the log is longer than the base");
            let current = std::mem::replace(&mut self.states[l.ix()], old);
            self.count_held(l, &current);
        }
    }

    fn ty_of(&self, l: LocalId) -> TyId {
        self.f.locals[l.ix()].ty
    }

    /// The type of a place: the local's type, dereferenced, then stepped through its fields.
    fn place_ty(&self, place: Place) -> TyId {
        let mut ty = self.ty_of(place.local);
        if let (true, Ty::Ref(_, target)) = (place.deref, self.m.ty(ty)) {
            ty = target;
        }
        for &step in self.f.steps_of(&place) {
            if let Some(d) = self.m.data_head(ty) {
                let ctor = CtorId(self.m.datas[d.ix()].ctors.start);
                ty = self.m.field_ty(ty, ctor, step as usize).unwrap_or(ty);
            }
        }
        ty
    }

    /// The state of a place's path, from its local's state.
    fn path_state(&self, place: Place) -> St {
        let mut cur = self.states[place.local.ix()].st.clone();
        for &step in self.f.steps_of(&place) {
            cur = match cur {
                St::Partial(kids) => kids[step as usize].clone(),
                whole => whole,
            };
        }
        cur
    }

    /// Replaces the state of a place's path, with records' field states kept.
    fn set_path(&self, st: &St, ty: TyId, path: &[u32], value: St) -> St {
        let Some((&step, rest)) = path.split_first() else {
            return value;
        };
        let Some(d) = self.m.data_head(ty) else {
            return value;
        };
        let ctor = CtorId(self.m.datas[d.ix()].ctors.start);
        let fields = self.m.fields_of(ctor);
        let mut kids: Vec<St> = match st {
            St::Partial(v) => v.clone(),
            whole => vec![whole.clone(); fields.len()],
        };
        let child_ty = self.m.field_ty(ty, ctor, step as usize).unwrap_or(ty);
        kids[step as usize] = self.set_path(&kids[step as usize], child_ty, rest, value);
        normalize(kids)
    }

    /// Sets the state of a place's path, logging the change.
    fn set_place(&mut self, place: Place, value: St) {
        let root = self.states[place.local.ix()].clone();
        let ty = self.ty_of(place.local);
        let path: Vec<u32> = self.f.steps_of(&place).to_vec();
        let st = self.set_path(&root.st, ty, &path, value);
        self.set(
            place.local,
            LState {
                st,
                consumed: root.consumed,
                made: root.made,
            },
        );
    }

    /// The roots of a reference local, as owned locals or reference parameters. A reference
    /// parameter is its own root, and a binder takes the roots of what it matches through.
    /// The locals a reference local ultimately borrows from, sorted and without repeats.
    fn flat_roots(&self, l: LocalId) -> Rc<[LocalId]> {
        if let Some(cached) = &self.flat.borrow()[l.ix()] {
            return cached.clone();
        }
        let roots: Rc<[LocalId]> = Rc::from(self.compute_flat_roots(l));
        self.flat.borrow_mut()[l.ix()] = Some(roots.clone());
        roots
    }

    fn compute_flat_roots(&self, l: LocalId) -> Vec<LocalId> {
        let mut out = Vec::new();
        let mut stack = vec![l];
        while let Some(x) = stack.pop() {
            let local = &self.f.locals[x.ix()];
            if !self.m.is_ref(local.ty) || local.kind == LocalKind::Param {
                out.push(x);
                continue;
            }
            match local.roots {
                Roots::None => {}
                Roots::List(r) => stack.extend_from_slice(&self.f.lists[r.ix()]),
                Roots::Inherit(b) => stack.push(b),
                Roots::Unknown => out.extend(self.all_roots()),
            }
        }
        // Sorted and without repeats, so a containment check is a search, not a scan.
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Every local a reference with unknown roots may borrow from: the owned locals and the
    /// reference parameters, which are the roots `flat_roots` stops at.
    fn all_roots(&self) -> Vec<LocalId> {
        (0..self.f.locals.len())
            .map(|i| LocalId(i as u32))
            .filter(|&x| {
                let local = &self.f.locals[x.ix()];
                !self.m.is_ref(local.ty) || local.kind == LocalKind::Param
            })
            .collect()
    }

    /// Checks that every root of a reference local is also a root of the reference it is
    /// copied into, or the result of a call with it as an argument.
    fn check_roots_carried(&self, src: LocalId, dst: LocalId) -> Result<(), VerifyError> {
        let have = self.flat_roots(dst);
        for &root in self.flat_roots(src).iter() {
            if have.binary_search(&root).is_err() {
                return Err(self.e(
                    Code::Root,
                    format!(
                        "`{}` is not among the roots of `{}`, which carries `{}`",
                        self.local_name(dst),
                        self.local_name(src),
                        self.local_name(root)
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Checks that a local is in scope.
    fn in_scope(&self, l: LocalId) -> Result<(), VerifyError> {
        let region = self.f.locals[l.ix()].region;
        if self.open[region.ix()] {
            Ok(())
        } else {
            Err(self.e(
                Code::Scope,
                format!("`{}` is used out of its region", self.local_name(l)),
            ))
        }
    }

    /// Checks that a reference local is valid: no root was consumed since it was made.
    fn check_live(&self, r: LocalId) -> Result<(), VerifyError> {
        let made = self.states[r.ix()].made;
        for &root in self.flat_roots(r).iter() {
            if self.states[root.ix()].consumed > made {
                return Err(self.e(
                    Code::DeadReference,
                    format!(
                        "`{}` is used after its root `{}` was moved, dropped or released",
                        self.local_name(r),
                        self.local_name(root)
                    ),
                ));
            }
        }
        Ok(())
    }

    /// Checks a place that is used: its local is in scope, and a dereferenced one is live.
    fn check_place_use(&self, place: Place) -> Result<(), VerifyError> {
        self.in_scope(place.local)?;
        if place.deref {
            self.check_live(place.local)?;
        }
        Ok(())
    }

    /// Checks that a place is full, for a read, a move, a drop or a replacement.
    fn require_full(&self, place: Place) -> Result<(), VerifyError> {
        self.check_place_use(place)?;
        if place.deref {
            return Ok(());
        }
        match self.path_state(place) {
            St::Full => Ok(()),
            St::Maybe => Err(self.e(
                Code::MaybeFull,
                format!(
                    "`{}` may be empty here, and only a release may act on it",
                    self.local_name(place.local)
                ),
            )),
            _ => Err(self.e(
                Code::PlaceState,
                format!("`{}` is not full here", self.local_name(place.local)),
            )),
        }
    }

    /// Checks that a place is empty, for an assignment. A field may be assigned only into a
    /// record that is partly full, so a record is built by moving it apart, not up.
    fn require_empty(&self, place: Place) -> Result<(), VerifyError> {
        self.check_place_use(place)?;
        if place.deref {
            return Err(self.e(
                Code::Mode,
                "a write through a reference is a replace, not an assignment",
            ));
        }
        let path = self.f.steps_of(&place);
        if !path.is_empty() {
            let parent = Place {
                path: Range {
                    start: place.path.start,
                    len: place.path.len - 1,
                },
                ..place
            };
            if !matches!(self.path_state(parent), St::Partial(_)) {
                return Err(self.e(
                    Code::PlaceState,
                    format!(
                        "a field of `{}` is assigned, but its record is not partly full",
                        self.local_name(place.local)
                    ),
                ));
            }
        }
        match self.path_state(place) {
            St::Empty => Ok(()),
            St::Maybe => Err(self.e(
                Code::MaybeFull,
                format!("`{}` may hold a value here", self.local_name(place.local)),
            )),
            _ => Err(self.e(
                Code::PlaceState,
                format!("`{}` is already full", self.local_name(place.local)),
            )),
        }
    }

    /// Consumes a place: its state becomes empty, and every reference into its local dies. A
    /// reference is not an owner, so consuming a reference local kills nothing: what it borrows
    /// from is its roots, and those are unaffected.
    fn consume(&mut self, place: Place) {
        self.clock += 1;
        self.set_place(place, St::Empty);
        if self.m.is_ref(self.ty_of(place.local)) {
            return;
        }
        let root = self.states[place.local.ix()].clone();
        self.set(
            place.local,
            LState {
                consumed: self.clock,
                ..root
            },
        );
    }

    /// Checks an operand against the type its construct requires, and applies its effect.
    /// `expected` may mention the type parameters of the callee, whose arguments are `targs`.
    fn operand(&mut self, op: Operand, expected: TyId, targs: &[TyId]) -> Result<(), VerifyError> {
        match op {
            Operand::Const(value) => {
                // A constant is a byte where a byte is expected and it fits in 8 bits; it is an integer
                // elsewhere.
                if self.m.is_byte(expected) && (0..=255).contains(&value) {
                    return Ok(());
                }
                let int = self.m.type_ids.get(&Ty::Int).copied();
                if !int.is_some_and(|int| self.m.is_instance(int, expected, targs)) {
                    return Err(self.e(
                        Code::Type,
                        "an integer constant where another type is required",
                    ));
                }
                Ok(())
            }
            Operand::Move(place) => {
                if place.deref {
                    return Err(self.e(Code::Mode, "a move out of a reference"));
                }
                self.require_full(place)?;
                if !self.m.is_instance(self.place_ty(place), expected, targs) {
                    return Err(self.e(Code::Type, "a moved place has the wrong type"));
                }
                self.consume(place);
                Ok(())
            }
            Operand::Copy(place) => {
                self.require_full(place)?;
                let ty = self.place_ty(place);
                if !self.m.is_instance(ty, expected, targs) {
                    return Err(self.e(Code::Type, "a copied place has the wrong type"));
                }
                if self.m.is_strict(ty) {
                    return Err(self.e(
                        Code::CopyOwned,
                        format!(
                            "`{}` is strict/move-only, and has no copy",
                            self.local_name(place.local)
                        ),
                    ));
                }
                Ok(())
            }
        }
    }

    /// Checks an rvalue against the type its destination requires, applying its effects. `dst` is
    /// the destination local when the destination is a whole local: a borrow needs its roots.
    fn rvalue(
        &mut self,
        rv: Rvalue,
        expected: TyId,
        dst: Option<LocalId>,
    ) -> Result<(), VerifyError> {
        match rv {
            Rvalue::Use(op) => {
                self.operand(op, expected, &[])?;
                if let (Some(dst), Ty::Ref(..)) = (dst, self.m.ty(expected)) {
                    let src = match op {
                        Operand::Move(p) | Operand::Copy(p) if !p.deref => Some(p.local),
                        _ => None,
                    };
                    if let Some(src) = src {
                        self.check_roots_carried(src, dst)?;
                    }
                }
                Ok(())
            }
            Rvalue::Borrow(mode, place) => {
                let Some(dst) = dst else {
                    return Err(self.e(Code::Type, "a reference is stored in a field"));
                };
                let Ty::Ref(dst_mode, target) = self.m.ty(expected) else {
                    return Err(self.e(Code::Type, "a borrow fills a non-reference"));
                };
                if dst_mode != mode {
                    return Err(self.e(Code::Mode, "a borrow's mode differs from its destination"));
                }
                if place.deref {
                    let Ty::Ref(src_mode, _) = self.m.ty(self.ty_of(place.local)) else {
                        unreachable!("the parser dereferences only references");
                    };
                    if mode == RefMode::Mut && src_mode == RefMode::View {
                        return Err(self.e(Code::Mode, "an edit borrow through a view reference"));
                    }
                }
                self.require_full(place)?;
                if self.place_ty(place) != target {
                    return Err(self.e(Code::Type, "a borrowed place has the wrong type"));
                }
                let need = self.flat_roots(place.local);
                let have = self.flat_roots(dst);
                for &root in need.iter() {
                    if have.binary_search(&root).is_err() {
                        return Err(self.e(
                            Code::Root,
                            format!(
                                "`{}` borrows from `{}`, which is not among its roots",
                                self.local_name(dst),
                                self.local_name(root)
                            ),
                        ));
                    }
                }
                Ok(())
            }
            Rvalue::Widen(w) => {
                let to = self.m.type_ids.get(&Ty::Data(w.to)).copied();
                let from = self.m.type_ids.get(&Ty::Data(w.from)).copied();
                if to != Some(expected) {
                    return Err(self.e(Code::Type, "a widening fills a value of another type"));
                }
                let members = self.m.datas[w.from.ix()].ctors;
                let union = self.m.datas[w.to.ix()].ctors;
                if w.remap.len == 0 {
                    let base = w.base as usize;
                    if base + members.count() > union.count() {
                        return Err(self.e(
                            Code::Type,
                            "a widening's tags are outside its union's constructors",
                        ));
                    }
                    // The member's constructors are the union's at the offset, with the same fields. The
                    // first and the last are checked here, which catches a misnumbered union.
                    if members.count() > 0 {
                        let last = members.count() - 1;
                        let pairs = [(0, base), (last, base + last)];
                        for (m, u) in pairs {
                            let member = crate::model::CtorId(members.start + m as u32);
                            let target = crate::model::CtorId(union.start + u as u32);
                            if self.m.fields_of(member) != self.m.fields_of(target) {
                                return Err(self.e(
                                    Code::Type,
                                    "a widening's constructors do not have the member's fields",
                                ));
                            }
                        }
                    }
                } else {
                    let end = (w.remap.start as usize).saturating_add(w.remap.len as usize);
                    if end > self.m.tag_remaps.len() {
                        return Err(self.e(
                            Code::Type,
                            "a widening's remap range is outside the module's tag remaps",
                        ));
                    }
                    for &(from_base, count, to_base) in &self.m.tag_remaps[w.remap.ix()] {
                        let fb = from_base as usize;
                        let cnt = count as usize;
                        let tb = to_base as usize;
                        if fb + cnt > members.count() || tb + cnt > union.count() {
                            return Err(self.e(
                                Code::Type,
                                "a widening's remap tags are outside its union's constructors",
                            ));
                        }
                        if cnt > 0 {
                            let last = cnt - 1;
                            for (m, u) in [(fb, tb), (fb + last, tb + last)] {
                                let member = crate::model::CtorId(members.start + m as u32);
                                let target = crate::model::CtorId(union.start + u as u32);
                                if self.m.fields_of(member) != self.m.fields_of(target) {
                                    return Err(self.e(
                                        Code::Type,
                                        "a widening's constructors do not have the member's fields",
                                    ));
                                }
                            }
                        }
                    }
                }
                match from {
                    Some(from) => self.operand(w.src, from, &[]),
                    None => Err(self.e(Code::Type, "a widening of a type with no value")),
                }
            }
            Rvalue::Construct(ctor, targs, args) => {
                let c = self.m.ctors[ctor.ix()];
                let targs = self.f.type_args[targs.ix()].to_vec();
                let (head, args_of_dst) = self.m.spine(expected);
                if self.m.type_ids.get(&Ty::Data(c.data)) != Some(&head)
                    || args_of_dst != targs
                    || targs.len() != self.m.datas[c.data.ix()].param_names.len()
                {
                    return Err(self.e(Code::Type, "a constructor fills a value of another type"));
                }
                let fields = self.m.fields_of(ctor).to_vec();
                let ops = self.f.operands_of(args).to_vec();
                if ops.len() != fields.len() {
                    return Err(self.e(
                        Code::Type,
                        "a constructor is applied to the wrong number of fields",
                    ));
                }
                // The declared field types, instantiated with the type arguments.
                for (op, field) in ops.into_iter().zip(fields) {
                    self.operand(op, field.ty, &targs)?;
                }
                Ok(())
            }
            Rvalue::HostCall(_resource, _op, args) => {
                for op in self.f.operands_of(args).to_vec() {
                    if let Operand::Move(place) = op {
                        if place.deref {
                            return Err(self.e(Code::Mode, "a move out of a reference"));
                        }
                        self.require_full(place)?;
                        self.consume(place);
                    }
                }
                Ok(())
            }
            Rvalue::Call(global, targs, args, witnesses) => {
                let targs = self.f.type_args[targs.ix()].to_vec();
                let Some(global) = self.call_target(global, witnesses)? else {
                    // A call through a bound names the trait's method, which this module does not declare: the
                    // implementation is the caller's evidence until monomorphization, so its signature and the
                    // types of its arguments are checked there. The moves of the arguments still happen here.
                    for op in self.f.operands_of(args).to_vec() {
                        if let Operand::Move(place) = op {
                            if place.deref {
                                return Err(self.e(Code::Mode, "a move out of a reference"));
                            }
                            self.require_full(place)?;
                            self.consume(place);
                        }
                    }
                    return Ok(());
                };
                let (params, ret): (Vec<TyId>, TyId) = match self.m.globals[global.ix()].def {
                    GlobalDef::Fn(fid) => {
                        let callee = &self.m.fns[fid.ix()];
                        let params = callee
                            .params
                            .iter()
                            .map(|&p| self.m.fns[fid.ix()].locals[p.ix()].ty)
                            .collect();
                        (params, callee.ret)
                    }
                    GlobalDef::Intrinsic(i) => {
                        let decl = &self.m.intrinsics[i as usize];
                        (decl.params.clone(), decl.ret)
                    }
                    GlobalDef::Method(_) => {
                        unreachable!("a trait method is resolved to its implementation")
                    }
                    GlobalDef::Undefined => unreachable!("the parser defines every global"),
                };
                if !self.m.is_instance(expected, ret, &targs) {
                    return Err(self.e(Code::Type, "a call fills a value of another type"));
                }
                let declared = match self.m.globals[global.ix()].def {
                    GlobalDef::Fn(fid) => self.m.fns[fid.ix()].type_names.len(),
                    GlobalDef::Intrinsic(i)
                        if self.m.intrinsics[i as usize].prim.is_buffer() && targs.len() <= 1 =>
                    {
                        targs.len()
                    }
                    _ => 0,
                };
                if declared != targs.len() {
                    return Err(self.e(
                        Code::Type,
                        "a call gives the wrong number of type arguments",
                    ));
                }
                let ops = self.f.operands_of(args).to_vec();
                if ops.len() != params.len() {
                    return Err(self.e(Code::Type, "a call has the wrong number of arguments"));
                }
                if let (Some(dst), Ty::Ref(..)) = (dst, self.m.ty(ret)) {
                    let roots = self.result_roots(global).map(|mut list| {
                        list.sort_unstable();
                        list
                    });
                    for (k, op) in ops.iter().enumerate() {
                        // Only an argument the callee's result may refer to flows into it.
                        let flows = match &roots {
                            None => true,
                            Some(list) => list.binary_search(&self.param_local(global, k)).is_ok(),
                        };
                        if let Operand::Move(p) | Operand::Copy(p) = *op
                            && !p.deref
                            && flows
                            && matches!(self.m.ty(self.ty_of(p.local)), Ty::Ref(..))
                        {
                            self.check_roots_carried(p.local, dst)?;
                        }
                    }
                }
                for (op, ty) in ops.into_iter().zip(params) {
                    self.operand(op, ty, &targs)?;
                }
                Ok(())
            }
            Rvalue::MakeClosure(global, caps) => {
                if global.ix() >= self.m.globals.len() {
                    return Err(self.e(Code::Type, "a closure references a missing global"));
                }
                for op in self.f.operands_of(caps).to_vec() {
                    if let Operand::Move(place) = op {
                        if place.deref {
                            return Err(self.e(Code::Mode, "a move out of a reference"));
                        }
                        self.require_full(place)?;
                        self.consume(place);
                    }
                }
                Ok(())
            }
            Rvalue::CallValue(callee, args) => {
                if let Operand::Move(place) = callee {
                    if place.deref {
                        return Err(self.e(Code::Mode, "a move out of a reference"));
                    }
                    self.require_full(place)?;
                    self.consume(place);
                }
                for op in self.f.operands_of(args).to_vec() {
                    if let Operand::Move(place) = op {
                        if place.deref {
                            return Err(self.e(Code::Mode, "a move out of a reference"));
                        }
                        self.require_full(place)?;
                        self.consume(place);
                    }
                }
                Ok(())
            }
        }
    }

    /// The parameters a call's reference result may refer to, as the callee's own locals. `None`
    /// for an intrinsic, or a callee with unknown roots, whose result may refer to every reference
    /// argument.
    fn result_roots(&self, global: GlobalId) -> Option<Vec<LocalId>> {
        match self.m.globals[global.ix()].def {
            GlobalDef::Fn(fid) => {
                let callee = &self.m.fns[fid.ix()];
                match callee.locals[0].roots {
                    Roots::List(r) => Some(callee.lists[r.ix()].to_vec()),
                    // Unknown roots may refer to any argument, as an intrinsic's result may.
                    Roots::Unknown => None,
                    _ => Some(Vec::new()),
                }
            }
            GlobalDef::Intrinsic(_) => None,
            GlobalDef::Method(_) => unreachable!("a method is resolved to its implementation"),
            GlobalDef::Undefined => unreachable!("the parser defines every global"),
        }
    }

    /// Checks the witnesses of a call, and returns the global it names when the module names one. A
    /// trait method names none until monomorphization, which takes its implementation from the first
    /// witness: the verifier checks that witness and its slot, and defers the method's signature there.
    fn call_target(
        &self,
        global: GlobalId,
        witnesses: Range,
    ) -> Result<Option<GlobalId>, VerifyError> {
        let pool = &self.f.witness_pool[witnesses.ix()];
        for witness in pool {
            let known = match witness {
                Witness::Param(k) => *k < self.f.witnesses,
                Witness::Impl { index, .. } => (*index as usize) < self.m.impls.len(),
            };
            if !known {
                return Err(self.e(Code::Type, "a witness names no bound or implementation"));
            }
        }
        match self.m.globals[global.ix()].def {
            GlobalDef::Method(slot) => match pool.first() {
                None => Err(self.e(
                    Code::Type,
                    "a trait method is called with no implementation",
                )),
                Some(Witness::Impl { index, .. }) => {
                    if self.m.impls[*index as usize].methods.len() <= slot as usize {
                        return Err(self.e(
                            Code::Type,
                            "a trait method has no implementation at its slot",
                        ));
                    }
                    Ok(None)
                }
                Some(Witness::Param(_)) => Ok(None),
            },
            GlobalDef::Fn(fid) => {
                if self.m.fns[fid.ix()].witnesses as usize != pool.len() {
                    return Err(self.e(Code::Type, "a call gives the wrong number of witnesses"));
                }
                Ok(Some(global))
            }
            GlobalDef::Intrinsic(_) => Ok(Some(global)),
            GlobalDef::Undefined => unreachable!("the parser defines every global"),
        }
    }

    /// The local of a callee's `k`th parameter. Only a function has parameter locals.
    fn param_local(&self, global: GlobalId, k: usize) -> LocalId {
        match self.m.globals[global.ix()].def {
            GlobalDef::Fn(fid) => self.m.fns[fid.ix()].params[k],
            _ => LocalId(u32::MAX),
        }
    }

    /// Checks an assignment: the operands first, then that the destination was empty.
    fn assign(&mut self, dst: Place, rv: Rvalue) -> Result<(), VerifyError> {
        self.check_place_use(dst)?;
        let dst_ty = self.place_ty(dst);
        let whole = (dst.path.len == 0 && !dst.deref).then_some(dst.local);
        // A value that holds references is built in a whole local, never in a place inside another
        // value, so no data stores it. Own decides which locals may hold one.
        if matches!(rv, Rvalue::Construct(..)) && self.m.holds_reference(dst_ty) && whole.is_none()
        {
            return Err(self.e(
                Code::Type,
                "a sum holding a reference is built in a part of a value",
            ));
        }
        self.rvalue(rv, dst_ty, whole)?;
        self.require_empty(dst)?;
        let made = self.clock;
        if dst.path.len == 0 {
            let root = self.states[dst.local.ix()].clone();
            self.set(
                dst.local,
                LState {
                    st: St::Full,
                    consumed: root.consumed,
                    made,
                },
            );
        } else {
            self.set_place(dst, St::Full);
        }
        Ok(())
    }

    /// Opens a region: its declared roots must be in scope, and it is marked open.
    fn enter_region(&mut self, id: RegionId) -> Result<(), VerifyError> {
        self.seq += 1;
        self.region_seq[id.ix()] = self.seq;
        self.set_open(id, true);
        for &l in &self.f.lists[self.f.regions[id.ix()].locals.ix()] {
            let local = &self.f.locals[l.ix()];
            if let Roots::List(r) = local.roots {
                for &root in &self.f.lists[r.ix()] {
                    let region = self.f.locals[root.ix()].region;
                    if !self.open[region.ix()] {
                        return Err(self.e(
                            Code::Root,
                            format!(
                                "the root `{}` of `{}` is not declared in an enclosing region",
                                self.local_name(root),
                                self.local_name(l)
                            ),
                        ));
                    }
                }
            }
        }
        self.frames.push(Frame::Region { id, pos: 0 });
        Ok(())
    }

    /// Ends a region: each local it declared must be empty, and it closes.
    fn leave_region(&mut self, id: RegionId) -> Result<(), VerifyError> {
        for &l in &self.f.lists[self.f.regions[id.ix()].locals.ix()] {
            if self.states[l.ix()].st != St::Empty {
                return Err(self.e(
                    Code::Scope,
                    format!(
                        "`{}` still holds a value at the end of its region (local {} of type {:?}, region {})",
                        self.local_name(l), l.0, self.f.locals[l.ix()].ty, id.0
                    ),
                ));
            }
        }
        self.set_open(id, false);
        Ok(())
    }

    /// Starts the next arm of a match: its binders are full, and the arm's region is entered.
    fn start_arm(&mut self, index: u32) -> Result<(), VerifyError> {
        let Some(Frame::Match(frame)) = self.frames.last_mut() else {
            unreachable!("an arm starts inside a match");
        };
        frame.next = index + 1;
        let arm: Arm = self.f.arms[frame.arms.ix().start + index as usize];
        let clock = self.clock;
        for &b in self.f.binders_of(&arm) {
            let made = if self.m.is_ref(self.ty_of(b)) {
                clock
            } else {
                0
            };
            self.set(
                b,
                LState {
                    st: St::Full,
                    consumed: 0,
                    made,
                },
            );
        }
        self.enter_region(arm.body)
    }

    /// Checks that a statement marked as a tail call is a call to a function that assigns the
    /// whole result. The lowering decides the marks; the verifier only checks that they are legal.
    fn check_tail(&self, stmt: Stmt) -> Result<(), VerifyError> {
        let Stmt::Assign {
            dst,
            rv: Rvalue::Call(global, _, _, _),
        } = stmt
        else {
            return Err(self.e(
                Code::Return,
                "a tail mark is on a statement that is not a call",
            ));
        };
        let whole_result = dst.local == LocalId(0) && dst.path.len == 0 && !dst.deref;
        // A trait method is a function once monomorphization has taken its implementation.
        let is_fn = matches!(
            self.m.globals[global.ix()].def,
            GlobalDef::Fn(_) | GlobalDef::Method(_)
        );
        if whole_result && is_fn {
            Ok(())
        } else {
            Err(self.e(
                Code::Return,
                "a tail call must assign the whole result from a function",
            ))
        }
    }

    /// Handles a statement of an open region.
    fn stmt(&mut self, stmt: Stmt) -> Result<(), VerifyError> {
        match stmt {
            Stmt::Assign { dst, rv } => self.assign(dst, rv),
            Stmt::Replace { dst, src, old } => {
                self.check_place_use(dst)?;
                if dst.deref && self.states_mode(dst.local) == Some(RefMode::View) {
                    return Err(self.e(Code::Mode, "a write through a view reference"));
                }
                self.require_full(dst)?;
                let dst_ty = self.place_ty(dst);
                self.operand(src, dst_ty, &[])?;
                self.require_full(dst)?;
                self.check_place_use(Place {
                    deref: false,
                    local: old,
                    path: Range::default(),
                })?;
                if self.ty_of(old) != dst_ty {
                    return Err(self.e(
                        Code::Type,
                        "the old value is kept in a local of another type",
                    ));
                }
                if self.states[old.ix()].st != St::Empty {
                    return Err(self.e(Code::PlaceState, "the old value's local is not empty"));
                }
                // A write does not kill references: Own has already judged them, and only a move,
                // drop or release of a root ends a reference's validity. The old value is a new
                // value in its local, made now.
                self.clock += 1;
                let clock = self.clock;
                let s = self.states[old.ix()].clone();
                self.set(
                    old,
                    LState {
                        st: St::Full,
                        consumed: s.consumed,
                        made: clock,
                    },
                );
                Ok(())
            }
            Stmt::Drop(place) => {
                if place.deref {
                    return Err(self.e(Code::Mode, "a drop through a reference"));
                }
                self.require_full(place)?;
                self.consume(place);
                Ok(())
            }
            Stmt::Release(l) => {
                self.in_scope(l)?;
                self.clock += 1;
                if self.m.is_ref(self.ty_of(l)) {
                    self.set(
                        l,
                        LState {
                            st: St::Empty,
                            ..self.states[l.ix()].clone()
                        },
                    );
                    return Ok(());
                }
                let s = self.states[l.ix()].clone();
                self.set(
                    l,
                    LState {
                        st: St::Empty,
                        consumed: self.clock,
                        made: s.made,
                    },
                );
                Ok(())
            }
            Stmt::Block(id) => {
                if self.targets[id.ix()] {
                    self.block_index[id.ix()] = self.frames.len();
                    self.frames.push(Frame::Block(BlockFrame {
                        id,
                        seq: self.seq,
                        base: self.log.len(),
                        diffs: Vec::new(),
                        live: 0,
                    }));
                }
                self.enter_region(id)
            }
            Stmt::For {
                var,
                start,
                end,
                body,
            } => {
                let int_ty = self.ty_of(var);
                if !matches!(self.m.ty(int_ty), Ty::Int) {
                    return Err(self.e(Code::Type, "a `for` loop variable must have type `Int`"));
                }
                self.operand(start, int_ty, &[])?;
                self.operand(end, int_ty, &[])?;
                self.enter_region(body)?;
                self.clock += 1;
                let made = self.clock;
                self.set(
                    var,
                    LState {
                        st: St::Full,
                        consumed: 0,
                        made,
                    },
                );
                Ok(())
            }
            Stmt::WithProvider {
                spec,
                provider,
                body,
            } => {
                if (spec as usize) >= self.f.providers.len() {
                    return Err(self.e(Code::Type, "provider spec index out of bounds"));
                }
                let _ = provider;
                self.enter_region(body)
            }
            Stmt::Exit(id) => self.exit(id),
            Stmt::Match { scrut, mode, arms } => self.match_stmt(scrut, mode, arms),
            Stmt::Unreachable => self.dead_path(),
        }
    }

    /// The path ends at an unreachable statement. The regions it is in are closed without the check
    /// that they are empty, up to the arm or block the path ends in: an arm then contributes nothing
    /// to its match, and a block takes the path as dead.
    fn dead_path(&mut self) -> Result<(), VerifyError> {
        loop {
            match self.frames.last() {
                Some(Frame::Region { id, .. }) => {
                    let id = *id;
                    self.set_open(id, false);
                    self.frames.pop();
                }
                Some(Frame::Match(_)) => return self.arm_done(true),
                Some(Frame::Block(_)) => return self.block_done(false),
                None => {
                    self.dead = true;
                    return Ok(());
                }
            }
        }
    }

    /// A path leaves the labelled block `target` by an exit. Its state is recorded for the block's
    /// end, and the path then ends as an unreachable path does, so the arms and blocks it leaves
    /// are closed without their checks. The regions it leaves may hold references, but no owned
    /// value: an exit must not drop anything.
    fn exit(&mut self, target: RegionId) -> Result<(), VerifyError> {
        let index = self.block_index[target.ix()];
        let Some(Frame::Block(block)) = self.frames.get(index) else {
            return Err(self.e(Code::Scope, "an exit names a block that is not open"));
        };
        let block_seq = block.seq;
        // The result is the value the exiting path delivers, so it is full, and is not counted. The
        // regions it leaves are the open ones entered after the block: the first that holds a value
        // is named.
        if let Some(&(_, id)) = self.held_open.range((block_seq + 1, 0)..).next() {
            let id = RegionId(id);
            let l = self
                .f
                .region_locals(id)
                .iter()
                .copied()
                .find(|l| self.owned[l.ix()] && self.states[l.ix()].st != St::Empty)
                .expect("a held count names a held local");
            return Err(self.e(
                Code::Scope,
                format!(
                    "`{}` still holds a value where the path exits its block",
                    self.local_name(l)
                ),
            ));
        }
        let ends = if self.f.exit_block == Some(target) {
            let result = self.f.result();
            vec![(result, self.states[result.ix()].clone())]
        } else {
            self.block_changes(index)
        };
        let Frame::Block(block) = &mut self.frames[index] else {
            unreachable!("the found frame is a block");
        };
        block.diffs.extend(ends);
        block.live += 1;
        self.dead_path()
    }

    /// The end of a labelled block, reached by its region's end (`fallthrough`) or by a path that
    /// ended dead. Its paths are joined, and the statements after it run, unless none reaches it.
    fn block_done(&mut self, fallthrough: bool) -> Result<(), VerifyError> {
        let index = self.frames.len() - 1;
        let ends = if fallthrough {
            self.block_changes(index)
        } else {
            Vec::new()
        };
        let Some(Frame::Block(mut block)) = self.frames.pop() else {
            unreachable!("the frame is a block");
        };
        self.block_index[block.id.ix()] = usize::MAX;
        if fallthrough {
            block.diffs.extend(ends);
            block.live += 1;
        }
        self.undo_to(block.base);
        if block.live == 0 {
            return self.dead_path();
        }
        // The body's block ends the function, and its locals (the result among them) are what the
        // paths deliver, so they stay in scope for the join.
        if block.id == RegionId(0) {
            self.set_open(RegionId(0), true);
        }
        self.join_paths(block.diffs, block.live);
        Ok(())
    }

    /// The locals changed since the log position `base`, each once, with their current states.
    /// A local whose state is the one it had at `base` was not changed (a local a nested match
    /// declared and released is back where it was), so it is left out: each join then costs the
    /// changes of its own paths, and a deep nest does not re-record every inner local.
    fn changes_since(&mut self, base: usize) -> Vec<(LocalId, LState)> {
        self.stamp_now += 1;
        let mut ends = Vec::new();
        // The first log entry of a local since `base` holds the state it had at `base`.
        for i in base..self.log.len() {
            let l = self.log[i].0;
            if self.stamp[l.ix()] == self.stamp_now {
                continue;
            }
            self.stamp[l.ix()] = self.stamp_now;
            if self.states[l.ix()] != self.log[i].1 {
                ends.push((l, self.states[l.ix()].clone()));
            }
        }
        ends
    }

    /// Joins the paths that reach a point: per local, the paths that changed it and the state at
    /// the point (which the caller has restored) for the `live` paths that did not.
    fn join_paths(&mut self, mut diffs: Vec<(LocalId, LState)>, live: u32) {
        // A local whose region has closed is out of scope, so its state after the join is not
        // observed. Leaving it out keeps a chain's arms from carrying each other's temporaries.
        diffs.retain(|(l, _)| self.open[self.f.locals[l.ix()].region.ix()]);
        diffs.sort_by_key(|(l, _)| *l);
        let mut i = 0;
        while i < diffs.len() {
            let l = diffs[i].0;
            let mut j = i;
            let mut joined: Option<LState> = None;
            while j < diffs.len() && diffs[j].0 == l {
                let s = &diffs[j].1;
                joined = Some(match joined {
                    None => s.clone(),
                    Some(acc) => join_lstate(&acc, s),
                });
                j += 1;
            }
            let mut result = joined.expect("a group has a path");
            if ((j - i) as u32) < live {
                // Some live path did not change the local, so it keeps the state at the point.
                result = join_lstate(&result, &self.states[l.ix()]);
            }
            self.set(l, result);
            i = j;
        }
    }

    /// The mode of a reference local's type.
    fn states_mode(&self, l: LocalId) -> Option<RefMode> {
        match self.m.ty(self.ty_of(l)) {
            Ty::Ref(mode, _) => Some(mode),
            _ => None,
        }
    }

    fn match_stmt(
        &mut self,
        scrut: Place,
        mode: MatchMode,
        arms: Range,
    ) -> Result<(), VerifyError> {
        self.check_place_use(scrut)?;
        let scrut_ty = self.place_ty(scrut);
        if self.m.ty(scrut_ty) == Ty::Int {
            return self.int_match(scrut, mode, arms);
        }
        let Some(data) = self.m.data_head(scrut_ty) else {
            return Err(self.e(Code::Type, "a match on a value that is not data"));
        };
        match mode {
            MatchMode::Move => {
                if scrut.deref {
                    return Err(self.e(Code::Mode, "a move match through a reference"));
                }
                self.require_full(scrut)?;
            }
            MatchMode::Ref(want) => {
                if scrut.deref {
                    if want == RefMode::Mut && self.states_mode(scrut.local) == Some(RefMode::View)
                    {
                        return Err(self.e(Code::Mode, "an edit match through a view reference"));
                    }
                    self.check_live(scrut.local)?;
                }
                self.require_full(scrut)?;
            }
        }
        // The arms cover the constructors of the matched type, each once.
        let kinds = self.m.ctors_of(data).len();
        let mut covered = vec![false; kinds];
        let arm_list = self.f.arms_of(arms).to_vec();
        let mut has_default = false;
        for (i, arm) in arm_list.iter().enumerate() {
            let ArmKey::Ctor(ctor) = arm.key else {
                // A default arm takes the constructors the others do not name, and comes last.
                if arm.key == ArmKey::Default && i + 1 == arm_list.len() {
                    if !self.f.binders_of(arm).is_empty() {
                        return Err(self.e(Code::Type, "a default arm binds nothing"));
                    }
                    has_default = true;
                    continue;
                }
                return Err(self.e(Code::Match, "a literal arm on a data type"));
            };
            let c = self.m.ctors[ctor.ix()];
            if c.data != data {
                return Err(self.e(Code::Match, "an arm has a constructor of another type"));
            }
            let slot = c.tag as usize;
            if covered[slot] {
                return Err(self.e(Code::Match, "an arm repeats a constructor"));
            }
            covered[slot] = true;
            self.check_binders(scrut, mode, arm)?;
        }
        if covered.iter().any(|&c| !c) && !has_default {
            return Err(self.e(Code::Match, "the arms do not cover every constructor"));
        }
        if let MatchMode::Move = mode {
            self.consume(scrut);
        }
        if arm_list.is_empty() {
            return Ok(());
        }
        let base = self.log.len();
        self.frames.push(Frame::Match(MatchFrame {
            arms,
            next: 0,
            base,
            diffs: Vec::new(),
            live: 0,
        }));
        self.start_arm(0)
    }

    /// A match on an integer: moved, with literal arms that are distinct and no binders, and a
    /// default arm last. The arms are checked as the arms of a data match are, by their joins.
    fn int_match(&mut self, scrut: Place, mode: MatchMode, arms: Range) -> Result<(), VerifyError> {
        if mode != MatchMode::Move {
            return Err(self.e(Code::Mode, "a match on an integer is by move"));
        }
        self.require_full(scrut)?;
        let arm_list = self.f.arms_of(arms).to_vec();
        let mut literals = Vec::new();
        for (i, arm) in arm_list.iter().enumerate() {
            if !self.f.binders_of(arm).is_empty() {
                return Err(self.e(Code::Type, "an arm of an integer match binds nothing"));
            }
            match arm.key {
                ArmKey::Int(v) => literals.push(v),
                ArmKey::Default if i + 1 == arm_list.len() => {}
                ArmKey::Default => {
                    return Err(self.e(
                        Code::Match,
                        "the default arm of an integer match is not last",
                    ));
                }
                ArmKey::Ctor(_) => {
                    return Err(self.e(Code::Match, "a constructor arm on an integer"));
                }
            }
        }
        if !matches!(arm_list.last().map(|a| a.key), Some(ArmKey::Default)) {
            return Err(self.e(Code::Match, "a match on an integer needs a default arm"));
        }
        literals.sort_unstable();
        if literals.windows(2).any(|w| w[0] == w[1]) {
            return Err(self.e(Code::Match, "an arm repeats a literal"));
        }
        self.consume(scrut);
        let base = self.log.len();
        self.frames.push(Frame::Match(MatchFrame {
            arms,
            next: 0,
            base,
            diffs: Vec::new(),
            live: 0,
        }));
        self.start_arm(0)
    }

    /// Checks the binders of an arm against the fields of its constructor and the match's mode.
    fn check_binders(&self, scrut: Place, mode: MatchMode, arm: &Arm) -> Result<(), VerifyError> {
        let ArmKey::Ctor(ctor) = arm.key else {
            return Err(self.e(Code::Match, "a literal or default arm on a data type"));
        };
        let scrut_ty = self.place_ty(scrut);
        let fields = self.m.fields_of(ctor).len();
        let binders = self.f.binders_of(arm);
        if binders.len() != fields {
            return Err(self.e(Code::Type, "an arm binds the wrong number of fields"));
        }
        for (k, &b) in binders.iter().enumerate() {
            let field_ty = self.m.field_ty(scrut_ty, ctor, k).unwrap_or(scrut_ty);
            let want = match mode {
                MatchMode::Move => field_ty,
                MatchMode::Ref(r) => self
                    .m
                    .type_ids
                    .get(&Ty::Ref(r, field_ty))
                    .copied()
                    .unwrap_or(TyId(u32::MAX)),
            };
            if self.ty_of(b) != want {
                return Err(self.e(Code::Type, "a binder has the wrong type"));
            }
            if matches!(mode, MatchMode::Ref(_))
                && self.f.locals[b.ix()].roots != Roots::Inherit(scrut.local)
            {
                return Err(self.e(
                    Code::Root,
                    "a reference binder does not take its match's roots",
                ));
            }
        }
        Ok(())
    }

    /// An arm has finished: its changes are kept, rolled back, and the next arm starts, or the
    /// arms are joined. A dead arm, one an unreachable statement ended, keeps nothing.
    fn arm_done(&mut self, dead: bool) -> Result<(), VerifyError> {
        let Some(Frame::Match(frame)) = self.frames.last_mut() else {
            unreachable!("an arm ends inside a match");
        };
        let base = frame.base;
        let arm_count = self.f.arms_of(frame.arms).len() as u32;
        let next = frame.next;
        if !dead {
            frame.live += 1;
        }
        // The locals this arm changed, with their states at its end; then the arm's changes are
        // rolled back, so the next arm starts from the state the match started from.
        let ends = if dead {
            Vec::new()
        } else {
            self.changes_since(base)
        };
        self.undo_to(base);
        let Some(Frame::Match(frame)) = self.frames.last_mut() else {
            unreachable!("an arm ends inside a match");
        };
        frame.diffs.extend(ends);
        if next < arm_count {
            return self.start_arm(next);
        }
        // Every arm has run: join, per local, the arms that changed it and the state at the match
        // for those that did not.
        let Some(Frame::Match(frame)) = self.frames.pop() else {
            unreachable!("the frame is a match");
        };
        let live = frame.live;
        if live == 0 {
            // Every arm ended on an unreachable path, so the path after the match does too.
            return self.dead_path();
        }
        self.join_paths(frame.diffs, live);
        Ok(())
    }

    /// Runs the statements of the frames until the body's region is closed.
    fn run(mut self) -> Result<(), VerifyError> {
        let body = RegionId(0);
        // The body is a labelled block when an exit names it: a tail call exits to its end, which
        // is the function's return, past the releases that follow in the body.
        if self.targets[body.ix()] {
            self.block_index[body.ix()] = self.frames.len();
            self.frames.push(Frame::Block(BlockFrame {
                id: body,
                seq: self.seq,
                base: self.log.len(),
                diffs: Vec::new(),
                live: 0,
            }));
        }
        self.enter_region(body)?;
        while let Some(frame) = self.frames.last() {
            match *frame {
                Frame::Region { id, pos } => {
                    let stmts = self.f.regions[id.ix()].stmts;
                    if (pos as usize) < stmts.count() {
                        let flat = stmts.ix().start + pos as usize;
                        let stmt = self.f.stmts[flat];
                        if self.f.tail.get(flat).copied().unwrap_or(false) {
                            self.check_tail(stmt)?;
                        }
                        if let Some(Frame::Region { pos, .. }) = self.frames.last_mut() {
                            *pos += 1;
                        }
                        self.stmt(stmt)?;
                    } else {
                        self.leave_region(id)?;
                        self.frames.pop();
                        match self.frames.last() {
                            Some(Frame::Match(_)) => self.arm_done(false)?,
                            Some(Frame::Block(_)) => self.block_done(true)?,
                            _ => {}
                        }
                    }
                }
                Frame::Match(_) | Frame::Block(_) => {
                    unreachable!("a match or block frame is popped by its last path")
                }
            }
        }
        if self.dead {
            return Ok(());
        }
        let result = self.f.result();
        if self.states[result.ix()].st != St::Full {
            return Err(self.e(
                Code::Return,
                "the result is not full at the end of the function",
            ));
        }
        if self.m.is_ref(self.f.locals[0].ty) {
            for &root in self.flat_roots(result).iter() {
                if self.f.locals[root.ix()].kind != LocalKind::Param {
                    return Err(self.e(
                        Code::Return,
                        format!(
                            "the returned reference borrows from `{}`, which is not a parameter",
                            self.local_name(root)
                        ),
                    ));
                }
            }
            self.check_live(result)?;
        }
        Ok(())
    }
}
