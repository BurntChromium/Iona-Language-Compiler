//! The check of one function body. The body is a postorder array, so one forward scan sees every
//! node after its children. A value stack carries the result of each expression; patterns are
//! bound from an explicit stack; a match keeps one frame open while its arms run.
//!
//! A match checks each arm from the state before the match, then rolls the state back. The
//! joined state keeps what every arm did: a local whose entries disagree is dead, a reference
//! whose arms agree keeps the union of their origins, and each arm's kills are applied again at
//! their own times, so every arm's effects reach the code after the match.

use std::rc::Rc;

use iona_base::{Diagnostic, Span};
use iona_core::{
    Body, DefId, DefKind, FUNCTION_SCOPE, Kind, MatchDrop, MoveWhy, Named, NodeRoots, Primitive,
    RefMode, RefRoots, ScopeDrop, Ty, TypeId, UseMode,
};

use super::borrow::{VPath, VStep};
use super::diag;
use super::env::Env;
use super::store::{CONTENTS, Cause, CauseKind, ELEMENT, Entry, RefPath, Store, dedup_paths};
use crate::terminate::{LE, LT, Matrix};

mod calls;
mod matches;
mod patterns;
mod places;
mod scopes;

/// What the check leaves for the layers after it: Own's residue of one body.
#[derive(Debug, Default)]
pub struct Residue {
    pub drops: Vec<MatchDrop>,
    pub scope_drops: Vec<ScopeDrop>,
    pub exit_locals: Vec<u32>,
    pub local_uniq: Vec<iona_core::Uniq>,
    pub node_roots: Vec<NodeRoots>,
    pub returns: Vec<u32>,
    pub assigns_full: Vec<u32>,
    /// The call matrices of the calls within the body's component, each with the callee's
    /// definition index. Terminate reads them; only the reporting pass fills them.
    pub calls: Vec<(usize, Matrix)>,
    /// The trait methods the body calls, each once per call, with an implementation: Terminate
    /// reaches their implementations through the method, not from each call.
    pub method_calls: Vec<usize>,
}

/// Where a value comes from, as far as termination is concerned: a parameter, and the path of
/// fields from it to the value. The value is a strict part of the parameter when the path is not
/// empty, and is the parameter itself when it is. A value with no origin is unrelated to every
/// parameter. The path is also the place the value is, so a write to an overlapping place changes
/// it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SizeOrigin {
    pub param: u32,
    pub path: Rc<[u32]>,
}

impl SizeOrigin {
    fn strict(&self) -> bool {
        !self.path.is_empty()
    }

    /// The origin of the part of this value in field `field`.
    fn part(&self, field: u32) -> SizeOrigin {
        let path: Vec<u32> = self.path.iter().copied().chain([field]).collect();
        SizeOrigin {
            param: self.param,
            path: Rc::from(path),
        }
    }
}

/// Per-parameter field-path trie recording written paths in `O(depth)` per insert and overlap check.
#[derive(Debug, Default)]
pub(super) struct WriteSet {
    roots: std::collections::HashMap<u32, WriteNode>,
}

#[derive(Debug, Default)]
struct WriteNode {
    written: bool,
    children: std::collections::HashMap<u32, WriteNode>,
}

impl WriteSet {
    pub(super) fn insert(&mut self, param: u32, path: &[u32]) {
        let mut node = self.roots.entry(param).or_default();
        if node.written {
            return;
        }
        for &field in path {
            node = node.children.entry(field).or_default();
            if node.written {
                return;
            }
        }
        node.written = true;
    }

    pub(super) fn overlaps(&self, param: u32, path: &[u32]) -> bool {
        let Some(mut node) = self.roots.get(&param) else {
            return false;
        };
        for &field in path {
            if node.written {
                return true;
            }
            match node.children.get(&field) {
                Some(next) => node = next,
                None => return false,
            }
        }
        node.written || !node.children.is_empty()
    }
}

/// Reference return provenance of a function: which parameter paths its result may refer to.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Contract {
    pub returns: Vec<(u32, Vec<VStep>)>,
}

impl Contract {
    pub fn record_return(&mut self, param: u32, steps: Vec<VStep>) {
        self.returns.push((param, steps));
    }

    /// The union of two contracts, in a fixed order so that equal contracts compare equal.
    pub fn union(&self, other: &Contract) -> Contract {
        let mut out = Contract {
            returns: self.returns.iter().chain(&other.returns).cloned().collect(),
        };
        out.returns.sort();
        out.returns.dedup();
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Plain,
    /// Inside a pattern, or the marker of an arm: nothing to do on its own.
    Skip,
    /// The top of a `let` pattern: binds the value on the stack.
    LetPattern,
    /// The top of an arm pattern: binds the scrutinee of the open match.
    ArmPattern,
    /// The marker of a match's first arm: opens the match.
    FirstArm,
}

/// The value of an expression, as far as the checks need it.
#[derive(Clone, Debug)]
enum Val {
    /// An integer or an owned value.
    Value,
    /// A reference. `local` is the local it was read from, when it was read from one.
    Ref {
        mode: RefMode,
        paths: Rc<[RefPath]>,
        span: Span,
    },
    /// The expression failed and its error was reported; nothing after it is checked.
    Error,
}

struct ArmOutcome {
    deltas: Vec<(u32, Option<Entry>)>,
    result: Val,
    /// Whether the arm's path left by an early exit.
    exited: bool,
}

struct MatchFrame {
    scrut: Val,
    /// The origin of the scrutinee, which each arm's pattern binds from.
    scrut_size: Option<SizeOrigin>,
    mark: (usize, usize),
    arms: Vec<ArmOutcome>,
}

/// A path occurrence, split into its root local and its fields.
struct Chain {
    root: u32,
    /// Each field: its index, its type, and the span of its name.
    fields: Vec<(u32, TypeId, Span)>,
    /// The span of the whole path.
    span: Span,
}

pub struct Walker<'a, 'e> {
    env: &'e Env<'a>,
    body: &'a Body,
    params: &'a [Named],
    store: Store,
    roles: Vec<Role>,
    local_ty: Vec<Option<TypeId>>,
    contracts: &'e [Contract],
    contract: Contract,
    diags: Vec<Diagnostic>,
    /// The releases after matches, which the residue lists.
    drops: Vec<MatchDrop>,
    /// The locals each scope drops at its end, and the roots of each reference-valued node.
    scope_drops: Vec<ScopeDrop>,
    node_roots: Vec<NodeRoots>,
    /// The assignments whose target held a value, so that the old value is dropped.
    assigns_full: Vec<u32>,
    /// The definitions of the component being checked, by index: the calls that stay within it.
    scc: &'e [bool],
    /// The origin of each local, and of each node's value, for the size relations of calls.
    size_local: Vec<Option<SizeOrigin>>,
    size_node: Vec<Option<SizeOrigin>>,
    /// Postorder index of the last `Kind::Local` occurrence of each local (outside enclosing `for`
    /// loops), used to emit V2 `endBorrow` as soon as a reference local's final read completes.
    last_use: Vec<u32>,
    /// The places the body has written, from the point the walk has reached: a parameter and a
    /// path into it. A value whose origin overlaps one of them is no longer what its origin says,
    /// so a call that passes it relates nothing to that parameter. A write to a place with no
    /// known origin sets `unknown_write`, which relates nothing at all.
    writes: WriteSet,
    unknown_write: bool,
    calls: Vec<(usize, Matrix)>,
    /// The trait methods with implementations that the body calls, one entry per call.
    method_calls: Vec<usize>,
    frames: Vec<MatchFrame>,
    /// Whether the path being checked has left by an early exit since its arm began. Such a path
    /// ends there: its arm contributes nothing to the state after its match.
    exited: bool,
    vals: Vec<Val>,
    /// The moves of the body, in the order they happen, with what moved and why: the reason a
    /// use-after-move diagnostic gives.
    move_reasons: Vec<MoveReason>,
}

/// A move: when it happened, why the body moves the value there, and the type moved.
pub(super) struct MoveReason {
    time: u32,
    why: MoveWhy,
    ty: TypeId,
}

/// Checks one function body under the contracts of the functions it calls, returning its contract,
/// diagnostics, and residue in a single pass.
pub fn check_body(
    env: &Env<'_>,
    params: &[Named],
    body: &Body,
    contracts: &[Contract],
    scc: &[bool],
) -> (Contract, Vec<Diagnostic>, Residue) {
    let mut walker = Walker::new(env, params, body, contracts, scc);
    walker.run();
    let mut drops = walker.drops;
    drops.sort_unstable_by_key(|d| (d.matched, d.local));
    let mut scope_drops = walker.scope_drops;
    scope_drops.sort_unstable_by_key(|d| (d.scope, std::cmp::Reverse(d.local)));
    let exit_locals = walker.store.owned_locals();
    let local_uniq = compute_local_uniq(env, params, body);
    let mut node_roots = walker.node_roots;
    node_roots.sort_unstable_by_key(|r| r.node);
    let mut assigns_full = walker.assigns_full;
    assigns_full.sort_unstable();
    let returns: Vec<u32> = walker
        .contract
        .returns
        .iter()
        .map(|r| r.0)
        .collect::<std::collections::BTreeSet<u32>>()
        .into_iter()
        .collect();
    check_boundary_quals(env, params, body, &local_uniq, &returns, &mut walker.diags);
    let residue = Residue {
        drops,
        scope_drops,
        exit_locals,
        local_uniq,
        node_roots,
        returns,
        assigns_full,
        calls: walker.calls,
        method_calls: walker.method_calls,
    };
    (walker.contract, walker.diags, residue)
}

/// Checks optional OxCaml-style `unique`/`local` boundary qualifiers (FQ1) in one linear pass.
fn check_boundary_quals(
    env: &Env<'_>,
    params: &[Named],
    body: &Body,
    local_uniq: &[iona_core::Uniq],
    returns: &[u32],
    diags: &mut Vec<Diagnostic>,
) {
    // 1. A `local` parameter may not escape via the returned reference roots or direct return.
    let mut escaped = vec![false; params.len()];
    for &p in returns {
        if (p as usize) < escaped.len() {
            escaped[p as usize] = true;
        }
    }
    if !body.is_empty() && body.kind[body.len() - 1] == Kind::Local {
        let l = body.payload[body.len() - 1] as usize;
        if l < escaped.len() {
            escaped[l] = true;
        }
    }
    for (p, &does_escape) in escaped.iter().enumerate() {
        if does_escape && !params[p].qual.may_escape() {
            diags.push(diag::local_escapes(&params[p].name, params[p].span));
        }
    }
    // 2. A call argument passed to a `unique` parameter must be statically `Uniq`.
    for i in 0..body.len() {
        if body.kind[i] != Kind::Call {
            continue;
        }
        let callee_idx = body.payload[i] as usize;
        let Some(DefKind::Fn {
            params: callee_params,
            ..
        }) = env.program.defs.get(callee_idx).map(|d| &d.kind)
        else {
            continue;
        };
        let args = body.children(i);
        for (arg_node, cp) in args.into_iter().zip(callee_params.iter()) {
            if cp.qual != iona_core::BoundaryQual::Unique {
                continue;
            }
            let actual = match body.kind[arg_node] {
                Kind::Local => {
                    let l = body.payload[arg_node] as usize;
                    local_uniq
                        .get(l)
                        .copied()
                        .unwrap_or(iona_core::Uniq::Shared)
                }
                Kind::Field => iona_core::Uniq::Shared,
                _ => iona_core::Uniq::Uniq,
            };
            if !cp.qual.accepts_uniq(actual) {
                let subject = match body.kind[arg_node] {
                    Kind::Local => {
                        let l = body.payload[arg_node] as usize;
                        let name = body
                            .local_names
                            .get(l)
                            .map(String::as_str)
                            .unwrap_or("value");
                        diag::local_subject(name, body.is_temporary(l))
                    }
                    _ => "this value".to_string(),
                };
                diags.push(diag::unique_required(
                    &subject,
                    &cp.name,
                    body.origin[arg_node],
                ));
            }
        }
    }
}

/// Computes static uniqueness (`Uniq` vs `Shared`) for every local in one linear pass.
///
/// A local is statically `Uniq` (allowing branchless in-place CoW mutation in MIR) only when:
/// - It is initialized by a fresh value (e.g. `buf_new`, constructor, literal) or a `unique` param;
/// - It is never copied (`UseMode::Copy`), never sliced (a `Slice` retains the backing buffer),
///   and never assigned from a `Shared` local.
fn compute_local_uniq(env: &Env<'_>, params: &[Named], body: &Body) -> Vec<iona_core::Uniq> {
    use iona_core::{BoundaryQual, Uniq};
    let n = body.local_count as usize;
    let mut uses = vec![0u32; n];
    for i in 0..body.len() {
        if body.kind[i] == Kind::Local {
            let l = body.payload[i] as usize;
            if l < n && body.mode[i].is_some() {
                uses[l] += 1;
            }
        }
    }
    let mut uniq = vec![Uniq::Uniq; n];
    // Parameters start Shared unless explicitly annotated `unique`.
    for (i, p) in params.iter().enumerate() {
        if i < n && p.qual != BoundaryQual::Unique {
            uniq[i] = Uniq::Shared;
        }
    }
    // Single pass: mark copied (when used > 1 time), sliced, or shared-initialized locals as Shared.
    for i in 0..body.len() {
        match body.kind[i] {
            Kind::Local => {
                let l = body.payload[i] as usize;
                if l < n && body.mode[i] == Some(UseMode::Copy) && uses[l] > 1 {
                    uniq[l] = Uniq::Shared;
                }
            }
            Kind::Call => {
                let def_index = body.payload[i] as usize;
                if let Some(DefKind::Intrinsic {
                    prim: Some(Primitive::BufSlice | Primitive::BufSliceEdit),
                    ..
                }) = env.program.defs.get(def_index).map(|d| &d.kind)
                {
                    let args = body.children(i);
                    if let Some(&arg) = args.first()
                        && body.kind[arg] == Kind::Local
                    {
                        let l = body.payload[arg] as usize;
                        if l < n {
                            uniq[l] = Uniq::Shared;
                        }
                    }
                }
            }
            Kind::Let => {
                let kids = body.children(i);
                if kids.len() == 4 {
                    let (val, pat) = (kids[1], kids[2]);
                    if body.kind[pat] == Kind::PVar {
                        let dst = body.payload[pat] as usize;
                        if dst < n {
                            let val_shared = match body.kind[val] {
                                Kind::Local => {
                                    let src = body.payload[val] as usize;
                                    src >= n || uniq[src] == Uniq::Shared
                                }
                                Kind::Field => true,
                                _ => false,
                            };
                            if val_shared {
                                uniq[dst] = Uniq::Shared;
                            }
                        }
                    }
                }
            }
            Kind::Arm => {
                // Match binders conservatively start Shared unless proven unique.
                let offset = body.payload[i];
                for &local in body.list(offset) {
                    if (local as usize) < n {
                        uniq[local as usize] = Uniq::Shared;
                    }
                }
            }
            _ => {}
        }
    }
    uniq
}

impl<'a, 'e> Walker<'a, 'e> {
    fn new(
        env: &'e Env<'a>,
        params: &'a [Named],
        body: &'a Body,
        contracts: &'e [Contract],
        scc: &'e [bool],
    ) -> Self {
        let local_count = body.local_count;
        let mut walker = Walker {
            env,
            body,
            params,
            store: Store::new(local_count),
            roles: roles(body),
            local_ty: vec![None; local_count as usize],
            contracts,
            contract: Contract::default(),
            diags: Vec::new(),
            drops: Vec::new(),
            scc,
            size_local: (0..local_count)
                .map(|p| {
                    (p < body.param_count).then_some(SizeOrigin {
                        param: p,
                        path: Rc::from([]),
                    })
                })
                .collect(),
            size_node: vec![None; body.len()],
            last_use: {
                let mut last = vec![u32::MAX; local_count as usize];
                for i in 0..body.len() {
                    if body.kind[i] == Kind::Local {
                        let l = body.payload[i] as usize;
                        if l < last.len() {
                            last[l] = i as u32;
                        }
                    }
                }
                last
            },
            writes: WriteSet::default(),
            unknown_write: false,
            calls: Vec::new(),
            method_calls: Vec::new(),
            scope_drops: Vec::new(),
            node_roots: Vec::new(),
            assigns_full: Vec::new(),
            frames: Vec::new(),
            exited: false,
            vals: Vec::new(),
            move_reasons: Vec::new(),
        };
        walker.enter_params();
        walker
    }

    /// Each parameter starts owned, or as a reference to its own abstract root.
    fn enter_params(&mut self) {
        for (i, param) in self
            .params
            .iter()
            .enumerate()
            .take(self.body.param_count as usize)
        {
            let Some(ty) = param.ty else { continue };
            self.local_ty[i] = Some(ty);
            match self.env.deref(ty) {
                Some((mode, _)) => {
                    let root = self.store.param_root(i as u32);
                    let rp = RefPath {
                        path: VPath::root(root),
                        time: 0,
                    };
                    // A reference parameter is the root binding for `param_root(i)` inside this
                    // body, not an active borrow competing with reborrows derived from it.
                    self.store.locals[i] = Some(Entry::Ref {
                        mode,
                        paths: Rc::from([rp]),
                        span: param.span,
                    });
                }
                None => self.store.set_local(i as u32, Entry::Owned),
            }
        }
    }

    fn run(&mut self) {
        for i in 0..self.body.len() {
            if self.body.kind[i] == Kind::For {
                let local = self.body.payload[i] as usize;
                if local < self.store.locals.len() {
                    self.store.locals[local] = Some(Entry::Owned);
                }
            }
        }
        for i in 0..self.body.len() {
            match self.roles[i] {
                Role::Skip => {}
                Role::FirstArm => self.open_match(i),
                Role::LetPattern => {
                    let value = self.pop();
                    let source = self.size_before_pattern(i);
                    self.bind(i, value, source);
                }
                Role::ArmPattern => {
                    let scrut = self.frames.last().map_or(Val::Error, |f| f.scrut.clone());
                    let source = self.frames.last().and_then(|f| f.scrut_size.clone());
                    self.bind(i, scrut, source);
                }
                Role::Plain => self.node(i),
            }
        }
        let result = self.pop();
        self.check_return(result);
        // The parameters the body still holds are dropped when it ends, after its result is taken.
        for p in 0..self.body.param_count {
            if matches!(
                self.store.locals[p as usize],
                Some(Entry::Owned | Entry::Ref { .. })
            ) {
                self.scope_drops.push(ScopeDrop {
                    scope: FUNCTION_SCOPE,
                    local: p,
                });
            }
        }
    }

    fn node(&mut self, i: usize) {
        let body = self.body;
        // A node that leaves a value on the stack has its roots recorded, when it is a reference.
        let leaves_value = match body.kind[i] {
            Kind::Local | Kind::Field => body.mode[i].is_some(),
            Kind::Call | Kind::Let | Kind::Seq | Kind::Match => true,
            _ => false,
        };
        self.node_step(i);
        if leaves_value && let Some(Val::Ref { paths, .. }) = self.vals.last() {
            let roots = self.roots_of(paths);
            self.node_roots.push(NodeRoots {
                node: i as u32,
                roots,
            });
        }
        // V2 endBorrow: once a reference local's final read yields a plain value (e.g. the copy
        // emitted by `bind_copies` on arm entry), release its borrow immediately so a subsequent
        // write in the same block does not falsely conflict with it.
        if body.kind[i] == Kind::Local
            && matches!(self.vals.last(), Some(Val::Value))
            && body.mode[i] == Some(UseMode::Copy)
        {
            let l = body.payload[i] as usize;
            if self.last_use.get(l).copied() == Some(i as u32)
                && matches!(self.store.locals[l], Some(Entry::Ref { .. }))
            {
                self.store.release_active_borrow(l as u32);
            }
        }
    }

    /// The roots of a reference's paths: the root locals, sorted and without repeats.
    fn roots_of(&self, paths: &[RefPath]) -> RefRoots {
        let mut locals = Vec::with_capacity(paths.len());
        for rp in paths {
            let root = rp.path.root;
            // An abstract root is a parameter's place: parameters are the first locals.
            let local = if root >= self.body.local_count {
                root - self.body.local_count
            } else {
                root
            };
            locals.push(local);
        }
        locals.sort_unstable();
        locals.dedup();
        RefRoots::Locals(locals)
    }

    fn node_step(&mut self, i: usize) {
        let body = self.body;
        match body.kind[i] {
            Kind::Lit => self.vals.push(Val::Value),
            Kind::Local => {
                self.size_node[i] = self
                    .size_local
                    .get(body.payload[i] as usize)
                    .cloned()
                    .flatten();
                if body.mode[i].is_some() {
                    self.occurrence(i);
                }
            }
            Kind::Field => {
                // A field has one child, the record just before it in the postorder array.
                if body.size[i] == 2 {
                    let field = body.payload[i];
                    self.size_node[i] = self.size_node[i - 1].as_ref().map(|o| o.part(field));
                }
                if body.mode[i].is_some() {
                    self.occurrence(i);
                }
            }
            Kind::Call => {
                self.call(i);
                self.record_call(i);
                if !self.sum_guard(i) {
                    self.vals.pop();
                    self.vals.push(Val::Error);
                }
            }
            Kind::Construct => {
                let n = self.body.children(i).len();
                let args = self.pop_n(n);
                let ty = self.body.ty[i];
                if !self.env.holds_reference(ty) {
                    self.vals.push(Val::Value);
                } else if matches!(self.env.ty(ty), Ty::Data(_)) {
                    // A data type that holds a reference in a field is reported where it is
                    // declared; building one adds no further error.
                    self.vals.push(Val::Error);
                } else if self.sum_guard(i) {
                    // The sum holds the references its arguments give, so it refers to what they do.
                    let mut paths = Vec::new();
                    for arg in &args {
                        match arg {
                            Val::Ref { paths: from, .. } => paths.extend(from.iter().cloned()),
                            Val::Error => {
                                self.vals.push(Val::Error);
                                return;
                            }
                            Val::Value => {}
                        }
                    }
                    let mode = self.env.sum_mode(self.body.ty[i]);
                    self.vals.push(Val::Ref {
                        mode,
                        paths: dedup_paths(paths),
                        span: self.body.origin[i],
                    });
                } else {
                    self.vals.push(Val::Error);
                }
            }
            Kind::LetIntro | Kind::ArmIntro | Kind::PVar | Kind::PLit | Kind::PCtor => {}
            Kind::Let => self.scope_end(i),
            Kind::Assign => {
                // A write of an `Int` changes no part of a data value, so it breaks no relation.
                let value_top = i - 1;
                let target_top = value_top - body.size[value_top] as usize;
                let target = body.ty[target_top];
                let place = self.env.deref(target).map_or(target, |(_, inner)| inner);
                if !matches!(self.env.ty(place), Ty::Int) {
                    let origin = self.size_node[target_top].clone();
                    self.write_at(origin);
                }
                self.assign(i);
            }
            Kind::Seq => {
                let second = self.pop();
                self.pop();
                self.vals.push(second);
            }
            Kind::Exit => {
                // The value is the function's result, and the path leaves the function here, so
                // the value is checked as the result is: it may refer to no local and must be live.
                // The placeholder stands for the value that no path after the exit ever uses.
                let value = self.pop();
                self.check_return(value);
                self.exited = true;
                self.vals.push(Val::Value);
            }
            Kind::For => {
                let _body = self.pop();
                let _end = self.pop();
                let _start = self.pop();
                self.vals.push(Val::Value);
            }
            Kind::With => {
                let body = self.pop();
                let _provider = self.pop();
                self.vals.push(body);
            }
            Kind::FnRef => {
                self.vals.push(Val::Value);
            }
            Kind::Closure => {
                let kids = body.children(i);
                let is_once = match self.env.ty(body.ty[i]) {
                    Ty::Fn(sig_id) => self.env.program.types.fn_sig(sig_id).once,
                    _ => false,
                };
                for &cap in &kids {
                    let _ = self.pop();
                    if !is_once {
                        let cap_ty = body.ty[cap];
                        let is_ref = matches!(self.env.ty(cap_ty), Ty::Ref(..));
                        let is_strict = self.env.program.cap_of(cap_ty).is_strict();
                        if is_ref || is_strict {
                            let reason = if is_ref {
                                "a reusable closure cannot capture a borrowed reference"
                            } else {
                                "a reusable closure cannot capture a linear (strict) value"
                            };
                            self.diags.push(
                                iona_base::Diagnostic::new(iona_base::Code::NotCopyable, reason)
                                    .with_primary(
                                        body.origin[cap],
                                        "captured here by a reusable closure",
                                    )
                                    .with_help(
                                        "capture a non-strict value instead, or mark the closure `once fn`",
                                    ),
                            );
                        }
                    }
                }
                self.vals.push(Val::Value);
            }
            Kind::CallValue => {
                let count = body.children(i).len();
                for _ in 0..count {
                    let _ = self.pop();
                }
                self.vals.push(Val::Value);
            }
            Kind::Arm => self.arm_end(i),
            Kind::Match => self.match_end(i),
            // Only desugared programs contain these, and inference replaces each before Own runs.
            Kind::Member | Kind::Method | Kind::PipeName | Kind::CtorChoice | Kind::PCtorChoice => {
                unreachable!("a selector reached Own before inference resolved it")
            }
        }
    }

    /// V2 allows first-class references in sums/records (no `stored-reference` restriction).
    fn sum_guard(&mut self, _i: usize) -> bool {
        true
    }

    fn pop(&mut self) -> Val {
        self.vals.pop().unwrap_or(Val::Error)
    }

    fn pop_n(&mut self, n: usize) -> Vec<Val> {
        let at = self.vals.len().saturating_sub(n);
        let mut out = self.vals.split_off(at);
        while out.len() < n {
            out.insert(0, Val::Error);
        }
        out
    }

    fn error(&mut self, diagnostic: Diagnostic) {
        self.diags.push(diagnostic);
    }

    /// A local as a message shows it: its name in backticks, or a temporary value.
    fn shown_local(&self, id: u32) -> String {
        diag::local_subject(&self.local_name(id), self.body.is_temporary(id as usize))
    }

    fn local_name(&self, id: u32) -> String {
        if let Some(param) = self
            .params
            .get(id as usize)
            .filter(|_| id < self.body.param_count)
        {
            return param.name.clone();
        }
        self.body
            .local_names
            .get(id as usize)
            .cloned()
            .unwrap_or_else(|| "value".to_string())
    }
}

/// The roles of the nodes: which are patterns, which are arm markers, and where a match opens.
fn roles(body: &Body) -> Vec<Role> {
    let n = body.len();
    let mut roles = vec![Role::Plain; n];
    let size = |j: usize| body.size[j] as usize;
    let mark_pattern = |roles: &mut Vec<Role>, top: usize, role: Role| {
        let start = top + 1 - size(top);
        for r in roles.iter_mut().take(top).skip(start) {
            *r = Role::Skip;
        }
        roles[top] = role;
    };
    for (i, kind) in body.kind.iter().enumerate() {
        match kind {
            Kind::Let => {
                let body_top = i - 1;
                let pat_top = body_top - size(body_top);
                mark_pattern(&mut roles, pat_top, Role::LetPattern);
            }
            Kind::Arm => {
                let body_top = i - 1;
                let pat_top = body_top - size(body_top);
                mark_pattern(&mut roles, pat_top, Role::ArmPattern);
                let marker = pat_top + 1 - size(pat_top) - 1;
                roles[marker] = Role::Skip;
            }
            _ => {}
        }
    }
    for i in 0..n {
        if body.kind[i] == Kind::Match {
            let arms = body.payload[i] as usize;
            let mut top = i - 1;
            for _ in 1..arms {
                top -= size(top);
            }
            let marker = top + 1 - size(top);
            roles[marker] = Role::FirstArm;
        }
    }
    roles
}

impl<'a, 'e> Walker<'a, 'e> {
    /// The reason the body moves the value at `node`, if the body gives one.
    pub(super) fn move_why(&self, node: usize) -> Option<MoveWhy> {
        let at = self
            .body
            .move_why
            .binary_search_by_key(&(node as u32), |&(n, _)| n)
            .ok()?;
        Some(self.body.move_why[at].1)
    }

    /// Records a move of a value of type `ty` at `time`, for the diagnostic of a later use.
    pub(super) fn note_move(&mut self, time: u32, why: Option<MoveWhy>, ty: TypeId) {
        if let Some(why) = why {
            self.move_reasons.push(MoveReason { time, why, ty });
        }
    }

    /// The label text of a move: why it happened, and why the value cannot be copied instead.
    pub(super) fn move_reason_text(&self, time: u32) -> Option<String> {
        let at = self
            .move_reasons
            .binary_search_by_key(&time, |reason| reason.time)
            .ok()?;
        let reason = &self.move_reasons[at];
        let program = self.env.program;
        let name = |def: DefId| program.defs[def.index()].name.as_str();
        let how = match reason.why {
            MoveWhy::Argument { callee } => format!("passed by value to `{}`", name(callee)),
            MoveWhy::Field { ctor } => format!("stored in a field of `{}`", name(ctor)),
            MoveWhy::LetValue => "bound by `let`".to_string(),
            MoveWhy::Result => "returned from the function".to_string(),
            MoveWhy::Assigned => "assigned to a place".to_string(),
            MoveWhy::Discarded => "discarded".to_string(),
            MoveWhy::Scrutinee => "matched by value".to_string(),
        };
        let ty = program
            .types
            .show(reason.ty, &program.defs, &program.symbols);
        Some(format!("{how}, and `{ty}` is not copyable"))
    }
}
