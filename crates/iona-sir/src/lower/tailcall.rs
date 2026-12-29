//! Tail calls. Lowering decides, once, which calls are tail calls and what each one releases
//! before it; the back end reads the decision from the tail column and decides nothing itself.
//!
//! A call is a tail call when it is in tail position of the function and its callee is in the
//! caller's recursive group, and it passes no reference that borrows from this frame. Such a call
//! must release every droppable local that the path still holds, since the path ends at the call.
//! The droppable locals are of three kinds:
//!
//! - the owned `let` binders, which are hoisted to the body's region, so that any site can release
//!   them through one place;
//! - the parameters, which live in the body's region too;
//! - the owned binders of match arms, and the locals a match releases after it, which are local to
//!   the arms and released at the site before it exits.
//!
//! When a callee has one call in its group, its tail call releases everything at the call and
//! exits the body. When it has several, they share one block: each site moves its arguments into
//! the callee's parameter temporaries, releases its own arm locals and exits to the block, and the
//! block releases the hoisted locals and the parameters once, then makes the tail call. So the
//! releases of a body's locals are written once per callee, not once per site.

use std::collections::{HashMap, HashSet};

use iona_core::{DefKind, FUNCTION_SCOPE, Kind};

use super::{Body, Frame, LowerError, Lowering, bug, whole};
use crate::model::{GlobalId, LocalId, LocalKind, Operand, Range, RegionId, Roots, Rvalue, Stmt};
use iona_core::NO_INST;

/// An arm, or a match, whose droppable locals a tail call inside it releases at the call. A chain
/// arm, a chain match and a destructuring `let` with open levels are scopes of this kind too.
#[derive(Clone, Copy)]
pub(super) enum ArmScope {
    /// An arm: its binders, and the locals its scope drops. Also a destructuring `let`, by its node.
    Arm(usize),
    /// A match: the locals it releases after the match, which an arm may leave owned.
    Match(usize),
}

/// The callee and the static parts of a call: its global, its type arguments and its evidence.
#[derive(Clone, Copy)]
pub(super) struct Callee {
    pub(super) global: GlobalId,
    pub(super) targs: Range,
    pub(super) witnesses: Range,
}

/// Whether a call can share its callee's tail block: it has no type arguments and no evidence, so
/// every site of the block makes the same call.
fn shareable(body: &Body, node: usize) -> bool {
    body.inst[node] == NO_INST && !body.has_evidence(node)
}

/// A node a shared block wraps, and where its statements begin: in `region`, at `index`.
#[derive(Clone, Copy)]
pub(super) struct Mark {
    pub(super) node: usize,
    region: usize,
    index: usize,
}

/// The shared tail block of one callee: the block its sites exit to, the parameter temporaries
/// they fill, and the hoisted locals released before the call.
pub(super) struct Shared {
    global: GlobalId,
    /// The block's region. Its sites exit to it.
    region: usize,
    /// One temporary per parameter of the callee, the same for every site.
    temps: Vec<LocalId>,
    /// The hoisted `let` binders in scope at some site, innermost first as each site found them.
    released: Vec<LocalId>,
    /// The binders in `released`, so that each is recorded once.
    seen: HashSet<LocalId>,
}

impl Lowering<'_> {
    /// Counts the calls in the body to callees of the caller's group. A callee with one such call
    /// is released at that call; one with more shares a block.
    pub(super) fn count_group_calls(&mut self, body: &Body) {
        for i in 0..body.len() {
            if body.kind[i] == Kind::Call {
                self.group_calls[body.payload[i] as usize] = 0;
            }
        }
        let caller_group = self.group[self.caller];
        for i in 0..body.len() {
            // A call of a generic callee, or one with evidence, is never shared: each site releases its
            // own scopes, so a shared block needs no type arguments or evidence.
            if body.kind[i] == Kind::Call && shareable(body, i) {
                let callee = body.payload[i] as usize;
                if self.group[callee] == caller_group {
                    self.group_calls[callee] += 1;
                }
            }
        }
    }

    /// Marks the droppable parameters live. They are declared before the body is lowered.
    pub(super) fn mark_param_drops(&mut self) -> Result<(), LowerError> {
        let mut params = Vec::new();
        self.scope_locals(FUNCTION_SCOPE, &mut params)?;
        self.param_drops = params.len();
        for l in params {
            self.set_live(l, true);
        }
        Ok(())
    }

    /// Records a `let` binder that is droppable: it joins the lets in scope, and is released at
    /// the `let`'s end or by a tail call that leaves it.
    pub(super) fn begin_let_binder(&mut self, core: u32, local: LocalId) -> Result<(), LowerError> {
        let Some(Frame::Let { node, .. }) = self.frames.last() else {
            return Err(bug("a let binder has no let", String::new()));
        };
        if self.scope_has(*node as u32, core) {
            self.lets.push(local);
            self.set_live(local, true);
        }
        Ok(())
    }

    /// Ends the lets in scope down to `mark`, the count when the `let` began.
    pub(super) fn end_lets(&mut self, mark: usize) {
        while self.lets.len() > mark {
            if let Some(l) = self.lets.pop() {
                self.set_live(l, false);
            }
        }
    }

    /// Decides a call in tail position to a callee of the caller's group. Returns whether the call
    /// was lowered as a tail call; when it was not, nothing has been emitted, and the caller
    /// lowers an ordinary call. The call's evidence is its own: a call that takes evidence is
    /// released at its site, never at a shared block.
    pub(super) fn tail_call(
        &mut self,
        node: usize,
        callee: usize,
        call: Callee,
        args: &[Operand],
    ) -> Result<bool, LowerError> {
        let (global, witnesses) = (call.global, call.witnesses);
        if !self.call_args_ok(args) {
            return Ok(false);
        }
        let inner = self.inner_pending()?;
        // The owned locals the call moves: they are the callee's, not released here. A partial
        // move, or a copy, of a local that is still pending keeps the call ordinary.
        let mut moved = Vec::new();
        for op in args {
            let (Operand::Move(p) | Operand::Copy(p)) = *op else {
                continue;
            };
            if p.deref || self.m.is_ref(self.locals[p.local.ix()].ty) {
                continue;
            }
            if inner.contains(&p.local) || self.is_live(p.local) {
                if !matches!(op, Operand::Move(_)) || p.path.len != 0 {
                    return Ok(false);
                }
                moved.push(p.local);
            }
        }
        let inner: Vec<LocalId> = inner.into_iter().filter(|l| !moved.contains(l)).collect();
        let live_moved = moved.iter().filter(|&&l| self.is_live(l)).count();
        let needs = !inner.is_empty() || self.lets.len() + self.param_drops > live_moved;
        if !needs {
            self.emit_tail_call(node, call, args);
            return Ok(true);
        }
        let shared = witnesses.count() == 0
            && self.planned.contains(&callee)
            && self.no_ref_params(callee)?;
        if !shared {
            // The only call: its releases are written here, and it exits the body.
            for l in inner {
                self.emit(Stmt::Release(l), node);
            }
            let lets: Vec<LocalId> = self.lets.iter().rev().copied().collect();
            for l in lets.into_iter().filter(|l| !moved.contains(l)) {
                self.emit(Stmt::Release(l), node);
            }
            let mut params = Vec::new();
            self.scope_locals(FUNCTION_SCOPE, &mut params)?;
            for l in params.into_iter().filter(|l| !moved.contains(l)) {
                self.emit(Stmt::Release(l), node);
            }
            self.emit_tail_call(node, call, args);
            self.emit(Stmt::Exit(RegionId(0)), node);
            return Ok(true);
        }
        // Several calls: this one moves its arguments into the shared parameters, releases its own
        // arm locals, and exits to the callee's block.
        let s = self.shared_slot(callee, global)?;
        let temps = self.shared[s].temps.clone();
        for (k, op) in args.iter().enumerate() {
            self.emit(
                Stmt::Assign {
                    dst: whole(temps[k]),
                    rv: Rvalue::Use(*op),
                },
                node,
            );
        }
        // The lets of this site's own scopes are released here: another site does not have them.
        // Only the lets enclosing the block are released by the block.
        let common = self
            .common_lets
            .get(&callee)
            .copied()
            .unwrap_or(0)
            .min(self.lets.len());
        let own: Vec<LocalId> = self.lets[common..]
            .iter()
            .rev()
            .copied()
            .filter(|l| !moved.contains(l))
            .collect();
        for l in inner.into_iter().chain(own) {
            self.emit(Stmt::Release(l), node);
        }
        self.note_released(s, common);
        let region = self.shared[s].region;
        self.emit(Stmt::Exit(RegionId(region as u32)), node);
        Ok(true)
    }

    /// Leaves the function at an early exit: the value is already the result, and the path releases
    /// what enclosing expressions have pending before it leaves the body's labelled block. Those
    /// temporaries are on the value stack, and each release is conditional, so a temporary that an
    /// earlier step moved out of is not dropped twice. The locals the body may hold are released by
    /// the exit chain after the block, which every exit reaches once.
    pub(super) fn release_exit(&mut self, node: usize) -> Result<(), LowerError> {
        // A value on the stack is a temporary that holds what its expression made. A copyable one is
        // a value too, and a constructed one is an object, so every temporary that is not a reference
        // is released; releasing one that holds nothing is a no-op.
        let mut order: Vec<LocalId> = self
            .vals
            .iter()
            .rev()
            .filter_map(|v| match v.op {
                Operand::Move(p)
                    if !p.deref
                        && p.path.len == 0
                        && !self.m.is_ref(v.ty)
                        && self.m.is_heap(v.ty) =>
                {
                    Some(p.local)
                }
                _ => None,
            })
            .collect();
        let mut seen: HashSet<LocalId> = HashSet::new();
        order.retain(|&l| seen.insert(l));
        for l in order {
            self.emit(Stmt::Release(l), node);
        }
        Ok(())
    }

    /// The shared exit chain: the releases of the body's owned locals, written once after the
    /// labelled block that holds the body. An exit leaves the block and runs them. Each local is
    /// released only if it holds a value, so a local the exit's path never bound, or already moved
    /// or released, is a no-op. That covers a local declared after the exit: the path has not bound
    /// it, so it holds nothing here.
    pub(super) fn release_exit_chain(&mut self) -> Result<(), LowerError> {
        let body = self.body();
        for &core in body.exit_locals.iter().rev() {
            // Own lists every local that held a value. A reference holds none, and every other
            // binder lives in the body's region (see `binder_region`), so it is in scope here.
            let Some(l) = self.local_of[core as usize] else {
                continue;
            };
            let ty = self.locals[l.ix()].ty;
            if self.m.is_ref(ty) || !self.m.is_heap(ty) {
                continue;
            }
            if self.locals[l.ix()].region != RegionId(0) {
                return Err(bug(
                    "an exit chain releases a local out of the body's region",
                    String::new(),
                ));
            }
            self.emit_here(Stmt::Release(l));
        }
        Ok(())
    }

    /// Emits the tail call: the assignment of the result, which the back end may make a tail call.
    fn emit_tail_call(&mut self, node: usize, call: Callee, args: &[Operand]) {
        let range = self.operand_range(args);
        self.emit_tail(
            Stmt::Assign {
                dst: whole(self.result_local()),
                rv: Rvalue::Call(call.global, call.targs, range, call.witnesses),
            },
            node,
        );
    }

    /// The index of the callee's shared block, made on its first site.
    fn shared_slot(&mut self, callee: usize, global: GlobalId) -> Result<usize, LowerError> {
        if let Some(&s) = self.shared_of.get(&callee) {
            return Ok(s);
        }
        let program = self.program;
        let DefKind::Fn { params, .. } = &program.defs[callee].kind else {
            return Err(bug("a tail call names a non-function", String::new()));
        };
        let mut temps = Vec::with_capacity(params.len());
        for named in params.iter() {
            let ty = self.field_ty(named)?;
            let tmp = self.tmp;
            temps.push(self.declare(0, tmp, ty, LocalKind::Decl, Roots::None));
        }
        let region = self.new_region();
        self.shared.push(Shared {
            global,
            region,
            temps,
            released: Vec::new(),
            seen: HashSet::new(),
        });
        let s = self.shared.len() - 1;
        self.shared_of.insert(callee, s);
        Ok(s)
    }

    /// Whether the callee has no reference parameter. A reference cannot be held in a shared
    /// temporary, whose roots are not known, so a callee that has one is released at each site.
    fn no_ref_params(&mut self, callee: usize) -> Result<bool, LowerError> {
        let program = self.program;
        let DefKind::Fn { params, .. } = &program.defs[callee].kind else {
            return Ok(false);
        };
        for named in params.iter() {
            let ty = self.field_ty(named)?;
            if self.m.is_ref(ty) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Adds the lets enclosing a shared block to its released locals: the first `common` of the
    /// lets in scope. A let already recorded has its enclosing lets recorded too, so the walk stops
    /// there: each let is visited once.
    fn note_released(&mut self, s: usize, common: usize) {
        let mut k = common;
        while k > 0 {
            k -= 1;
            let l = self.lets[k];
            if !self.shared[s].seen.insert(l) {
                break;
            }
            self.shared[s].released.push(l);
        }
    }

    /// Plans the shared blocks of the body: each callee with several calls in the caller's group
    /// is wrapped at the lowest common ancestor of its calls, the node that contains all of them.
    /// Its sites exit to a block there, so an exit crosses only the scopes between the site and
    /// that node. A node that is in a chain is not wrapped, since a chain's statements go to
    /// several regions; the ancestor that is not is used instead. Uses binary-lifting LCA and a
    /// precomputed `nearest_ok` table so planning runs in O(N log N) worst case.
    pub(super) fn plan_shared(&mut self, body: &Body) {
        self.wrap_at.clear();
        self.common_lets.clear();
        self.planned.clear();
        let Some(root) = body.root() else {
            return;
        };
        let n = body.len();
        let mut parent = vec![usize::MAX; n];
        let mut depth = vec![0usize; n];
        let mut pre = vec![0usize; n];
        // Whether a node is a chain or in one: such a node is not wrapped.
        let mut excluded = vec![false; n];
        let mut nearest_ok = vec![root; n];
        let mut stack = vec![root];
        let mut order = 0usize;
        while let Some(v) = stack.pop() {
            pre[v] = order;
            order += 1;
            if !excluded[v] {
                nearest_ok[v] = v;
            }
            for &c in body.children(v).iter().rev() {
                parent[c] = v;
                depth[c] = depth[v] + 1;
                excluded[c] = excluded[v] || (body.kind[c] == Kind::Match && !body.flat[c]);
                nearest_ok[c] = if excluded[c] { nearest_ok[v] } else { c };
                stack.push(c);
            }
        }
        // The first and last call of each callee in the caller's group, in preorder: the lowest
        // common ancestor of all of them is that of these two.
        let caller_group = self.group[self.caller];
        let mut span: HashMap<usize, (usize, usize)> = HashMap::new();
        for i in 0..n {
            if body.kind[i] != Kind::Call || !shareable(body, i) {
                continue;
            }
            let callee = body.payload[i] as usize;
            if self.group[callee] != caller_group {
                continue;
            }
            let e = span.entry(callee).or_insert((i, i));
            if pre[i] < pre[e.0] {
                e.0 = i;
            }
            if pre[i] > pre[e.1] {
                e.1 = i;
            }
        }
        // In callee order, so that the plan does not depend on the hash map's order.
        let mut spans: Vec<(usize, (usize, usize))> = span.into_iter().collect();
        spans.sort_unstable();
        spans.retain(|&(callee, _)| self.group_calls[callee] >= 2);
        if spans.is_empty() {
            return;
        }
        // Build binary-lifting ancestor table lazily only when there is at least one shared callee.
        let max_depth = depth.iter().copied().max().unwrap_or(0);
        let log = usize::BITS as usize - max_depth.leading_zeros() as usize;
        let mut up = vec![vec![usize::MAX; n]; log.max(1)];
        up[0].copy_from_slice(&parent);
        for k in 1..up.len() {
            for v in 0..n {
                let mid = up[k - 1][v];
                up[k][v] = if mid == usize::MAX {
                    usize::MAX
                } else {
                    up[k - 1][mid]
                };
            }
        }
        let lca = |mut x: usize, mut y: usize| -> usize {
            if depth[x] < depth[y] {
                std::mem::swap(&mut x, &mut y);
            }
            let mut diff = depth[x] - depth[y];
            let mut bit = 0;
            while diff > 0 {
                if diff & 1 != 0 {
                    x = up[bit][x];
                }
                diff >>= 1;
                bit += 1;
            }
            if x == y {
                return x;
            }
            for k in (0..up.len()).rev() {
                if up[k][x] != up[k][y] {
                    x = up[k][x];
                    y = up[k][y];
                }
            }
            parent[x]
        };
        for (callee, (first, last)) in spans {
            let anchor = nearest_ok[lca(first, last)];
            if excluded[anchor] {
                continue;
            }
            self.wrap_at.entry(anchor).or_default().push(callee);
            self.planned.insert(callee);
        }
    }

    /// Marks where a node's statements begin, when a shared block wraps the node.
    pub(super) fn note_mark(&mut self, node: usize) {
        if let Some(callees) = self.wrap_at.get(&node).cloned() {
            for callee in callees {
                self.common_lets.insert(callee, self.lets.len());
            }
            let region = self.cur();
            let index = self.bufs[region].stmts.len();
            self.marks.push(Mark {
                node,
                region,
                index,
            });
        }
    }

    /// Wraps a node's statements in the shared blocks planned for it, once the node is lowered.
    pub(super) fn finish_marks(&mut self, node: usize) -> Result<(), LowerError> {
        if self.marks.last().is_none_or(|m| m.node != node) {
            return Ok(());
        }
        let Some(mark) = self.marks.pop() else {
            return Ok(());
        };
        let Some(callees) = self.wrap_at.get(&node).cloned() else {
            return Ok(());
        };
        for callee in callees {
            if let Some(&s) = self.shared_of.get(&callee) {
                self.wrap_subtree(mark, s)?;
            }
        }
        Ok(())
    }

    /// Wraps the statements of a region from a mark to its end in shared block `s`. The block
    /// `Y` holds the statements that follow `X`: the releases and the tail call. `X` holds the
    /// statements, then leaves `Y` on a normal end, so that the normal path skips the tail call. The
    /// region is left with `Y` alone, which a normal end then continues after.
    fn wrap_subtree(&mut self, mark: Mark, s: usize) -> Result<(), LowerError> {
        let x = self.shared[s].region;
        let y = self.new_region();
        let region = mark.region;
        let stmts = self.bufs[region].stmts.split_off(mark.index);
        let split = self.bufs[region].tails.partition_point(|&t| t < mark.index);
        let tails: Vec<usize> = self.bufs[region]
            .tails
            .split_off(split)
            .into_iter()
            .map(|t| t - mark.index)
            .collect();
        let mut body = stmts;
        body.push((Stmt::Exit(RegionId(y as u32)), None));
        self.bufs[x].stmts = body;
        self.bufs[x].tails = tails;
        self.bufs[region]
            .stmts
            .push((Stmt::Block(RegionId(y as u32)), None));

        let mut after = vec![(Stmt::Block(RegionId(x as u32)), None)];
        let mut params = Vec::new();
        self.scope_locals(FUNCTION_SCOPE, &mut params)?;
        let released: Vec<LocalId> = self.shared[s]
            .released
            .iter()
            .chain(params.iter())
            .copied()
            .collect();
        for l in released {
            after.push((Stmt::Release(l), None));
        }
        let ops: Vec<Operand> = self.shared[s]
            .temps
            .iter()
            .map(|&t| Operand::Move(whole(t)))
            .collect();
        let range = self.operand_range(&ops);
        let call = Stmt::Assign {
            dst: whole(self.result_local()),
            rv: Rvalue::Call(
                self.shared[s].global,
                Range::default(),
                range,
                Range::default(),
            ),
        };
        after.push((call, None));
        let tail_at = after.len() - 1;
        // The call ends the body's path, as a direct tail call does.
        after.push((Stmt::Exit(RegionId(0)), None));
        self.bufs[y].stmts = after;
        self.bufs[y].tails = vec![tail_at];
        Ok(())
    }

    /// The droppable locals of the enclosing arms and matches, innermost first. The cost is the
    /// number of enclosing arms and matches, not the number of locals in the body.
    fn inner_pending(&self) -> Result<Vec<LocalId>, LowerError> {
        let mut out = Vec::new();
        for scope in self.arm_scopes.iter().rev() {
            match *scope {
                ArmScope::Arm(node) => self.scope_locals(node as u32, &mut out)?,
                ArmScope::Match(node) => self.match_drop_locals(node, &mut out)?,
            }
        }
        Ok(out)
    }

    /// The locals a match releases after it, which an arm leaves to the match.
    fn match_drop_locals(&self, node: usize, out: &mut Vec<LocalId>) -> Result<(), LowerError> {
        let body = self.body();
        let drops = &body.drops;
        let mut k = drops.partition_point(|d| (d.matched as usize) < node);
        while k < drops.len() && drops[k].matched as usize == node {
            out.push(
                self.local_of[drops[k].local as usize]
                    .ok_or_else(|| bug("a match releases an undeclared local", String::new()))?,
            );
            k += 1;
        }
        Ok(())
    }

    /// Whether a scope drops the given body local.
    fn scope_has(&self, scope: u32, core: u32) -> bool {
        let drops = &self.body().scope_drops;
        let mut k = drops.partition_point(|d| d.scope < scope);
        while k < drops.len() && drops[k].scope == scope {
            if drops[k].local == core {
                return true;
            }
            k += 1;
        }
        false
    }

    fn set_live(&mut self, l: LocalId, live: bool) {
        if self.live.len() <= l.ix() {
            self.live.resize(l.ix() + 1, false);
        }
        self.live[l.ix()] = live;
    }

    fn is_live(&self, l: LocalId) -> bool {
        self.live.get(l.ix()).copied().unwrap_or(false)
    }

    /// Whether no reference argument borrows from this frame: from a local of this function that
    /// is not a parameter. Such a reference points into a slot of the frame, which a tail call
    /// would free.
    fn call_args_ok(&self, args: &[Operand]) -> bool {
        for op in args {
            let (Operand::Move(p) | Operand::Copy(p)) = *op else {
                continue;
            };
            if !p.deref
                && self.m.is_ref(self.locals[p.local.ix()].ty)
                && self.borrows_frame(p.local)
            {
                return false;
            }
        }
        true
    }

    /// Whether a reference local borrows from this frame: its roots, followed through references,
    /// include a local that is not a parameter and is not a reference, or unknown roots.
    fn borrows_frame(&self, l: LocalId) -> bool {
        let mut work = vec![l];
        while let Some(x) = work.pop() {
            let local = &self.locals[x.ix()];
            if local.kind == LocalKind::Param {
                continue;
            }
            if !self.m.is_ref(local.ty) {
                return true;
            }
            match local.roots {
                Roots::None => {}
                Roots::List(r) => work
                    .extend_from_slice(&self.lists[r.start as usize..(r.start + r.len) as usize]),
                Roots::Inherit(b) => work.push(b),
                Roots::Unknown => return true,
            }
        }
        false
    }
}
