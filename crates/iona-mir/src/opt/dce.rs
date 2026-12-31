//! Linear dead-code elimination for pure MIR instructions.
//!
//! Only side-effect-free, non-faulting instructions (`Const`, `FuncAddr`, `Bin`, `Ovf`, `Un`,
//! `SlotAddr`) are removed when none of their results are used. `PtrAdd`, memory ops, RC ops,
//! calls, and intrinsics are preserved.

use crate::model::{Function, Inst, Op, Range, Term, ValueId};

/// Eliminates unused pure instructions in linear time using a reverse block/instruction walk.
pub fn run(func: &mut Function) -> bool {
    let mut used = vec![false; func.values.len()];

    // Mark all terminator operand uses first.
    for block in &func.blocks {
        match block.term {
            Term::Jump(t) => mark_list(&mut used, &func.lists, t.args),
            Term::Branch {
                cond,
                then,
                otherwise,
            } => {
                used[cond.ix()] = true;
                mark_list(&mut used, &func.lists, then.args);
                mark_list(&mut used, &func.lists, otherwise.args);
            }
            Term::Switch {
                sel,
                cases,
                default,
            } => {
                used[sel.ix()] = true;
                for case in &func.cases[cases.ix()] {
                    mark_list(&mut used, &func.lists, case.target.args);
                }
                mark_list(&mut used, &func.lists, default.args);
            }
            Term::Return(args) | Term::Tail { args, .. } => mark_list(&mut used, &func.lists, args),
            Term::Unreachable => {}
        }
    }

    // Compute reverse-postorder (RPO) from entry block 0 so that walking it backwards visits
    // every use before its dominating definition regardless of block storage order (e.g. after
    // multi-block inlining appends continuation blocks).
    let rpo = block_rpo(func);

    // Walk blocks in postorder (reverse RPO) and instructions backwards so chains of dead pure
    // instructions die in one linear pass.
    let mut keep = vec![true; func.insts.len()];
    let mut removed = false;

    for &block_idx in rpo.iter().rev() {
        let range = func.blocks[block_idx].insts.ix();
        for inst_idx in range.rev() {
            let inst = func.insts[inst_idx];
            if is_pure_removable(&inst.op) && !any_used(&used, &func.lists, inst.results) {
                keep[inst_idx] = false;
                removed = true;
            } else {
                mark_op_uses(&mut used, &func.lists, &inst.op);
            }
        }
    }

    if !removed {
        return false;
    }

    // Rebuild packed `insts` array preserving each block's slice range.
    let mut new_insts: Vec<Inst> = Vec::with_capacity(func.insts.len());
    for block_idx in 0..func.blocks.len() {
        let start = new_insts.len() as u32;
        let range = func.blocks[block_idx].insts.ix();
        for inst_idx in range {
            if keep[inst_idx] {
                new_insts.push(func.insts[inst_idx]);
            }
        }
        let len = new_insts.len() as u32 - start;
        func.blocks[block_idx].insts = Range { start, len };
    }
    func.insts = new_insts;
    compact_values(func);
    true
}

/// Iterative O(blocks + edges) reverse-postorder traversal starting at entry block 0.
pub(super) fn block_rpo(func: &Function) -> Vec<usize> {
    let n = func.blocks.len();
    if n == 0 {
        return Vec::new();
    }
    let mut seen = vec![false; n];
    let mut postorder = Vec::with_capacity(n);
    let mut stack: Vec<(usize, bool)> = vec![(0, false)];
    seen[0] = true;
    while let Some((b, done)) = stack.pop() {
        if done {
            postorder.push(b);
            continue;
        }
        stack.push((b, true));
        let mut push_succ = |succ: usize| {
            if succ < n && !seen[succ] {
                seen[succ] = true;
                stack.push((succ, false));
            }
        };
        match func.blocks[b].term {
            Term::Jump(t) => push_succ(t.block.ix()),
            Term::Branch {
                then, otherwise, ..
            } => {
                push_succ(otherwise.block.ix());
                push_succ(then.block.ix());
            }
            Term::Switch { cases, default, .. } => {
                push_succ(default.block.ix());
                for case in func.cases[cases.ix()].iter().rev() {
                    push_succ(case.target.block.ix());
                }
            }
            Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }
    postorder.reverse();
    postorder
}

/// Compacts `func.values` to only defined values (block params + surviving instruction results)
/// and remaps every `ValueId` reference in O(N) time.
pub(super) fn compact_values(func: &mut Function) {
    let mut defined = vec![false; func.values.len()];
    for block in &func.blocks {
        for &p in &func.lists[block.params.ix()] {
            defined[p.ix()] = true;
        }
    }
    for inst in &func.insts {
        for &r in &func.lists[inst.results.ix()] {
            defined[r.ix()] = true;
        }
    }
    if defined.iter().all(|&d| d) {
        return;
    }

    let mut remap = vec![ValueId(u32::MAX); func.values.len()];
    let mut new_values = Vec::with_capacity(func.values.len());
    for (old_idx, def) in func.values.drain(..).enumerate() {
        if defined[old_idx] {
            remap[old_idx] = ValueId(new_values.len() as u32);
            new_values.push(def);
        }
    }
    func.values = new_values;

    remap_lists(func, &remap);
    for inst in &mut func.insts {
        remap_op(&mut inst.op, &remap);
    }
    for block in &mut func.blocks {
        match &mut block.term {
            Term::Branch { cond, .. } => *cond = remap[cond.ix()],
            Term::Switch { sel, .. } => *sel = remap[sel.ix()],
            Term::Jump(_) | Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }
}

/// Remaps only live `ValueId` slices in `func.lists` (at most once per slot), ignoring orphaned
/// slices left behind by previously deleted instructions.
pub(super) fn remap_lists(func: &mut Function, remap: &[ValueId]) {
    let mut remapped = vec![false; func.lists.len()];
    let mut remap_range = |range: Range, lists: &mut [ValueId]| {
        for idx in range.ix() {
            if !remapped[idx] {
                remapped[idx] = true;
                lists[idx] = remap[lists[idx].ix()];
            }
        }
    };
    for block in &func.blocks {
        remap_range(block.params, &mut func.lists);
        match &block.term {
            Term::Jump(t) => remap_range(t.args, &mut func.lists),
            Term::Branch {
                then, otherwise, ..
            } => {
                remap_range(then.args, &mut func.lists);
                remap_range(otherwise.args, &mut func.lists);
            }
            Term::Switch { cases, default, .. } => {
                for case in &func.cases[cases.ix()] {
                    remap_range(case.target.args, &mut func.lists);
                }
                remap_range(default.args, &mut func.lists);
            }
            Term::Return(args) | Term::Tail { args, .. } => remap_range(*args, &mut func.lists),
            Term::Unreachable => {}
        }
    }
    for inst in &func.insts {
        remap_range(inst.results, &mut func.lists);
        match &inst.op {
            Op::Call { args, .. }
            | Op::Intrinsic { args, .. }
            | Op::HostCall { args, .. }
            | Op::MakeClosure { captures: args, .. }
            | Op::CallClo { args, .. } => remap_range(*args, &mut func.lists),
            _ => {}
        }
    }
}

pub(super) fn remap_op(op: &mut Op, remap: &[ValueId]) {
    match op {
        Op::Const { .. } | Op::FuncAddr(_) | Op::SlotAddr(_) | Op::Alloc(_) => {}
        Op::Bin { a, b, .. } | Op::Ovf { a, b, .. } => {
            *a = remap[a.ix()];
            *b = remap[b.ix()];
        }
        Op::Un { a, .. } => *a = remap[a.ix()],
        Op::PtrAdd { p, n } => {
            *p = remap[p.ix()];
            *n = remap[n.ix()];
        }
        Op::Load { base, .. } => *base = remap[base.ix()],
        Op::Store { base, value, .. } => {
            *base = remap[base.ix()];
            *value = remap[value.ix()];
        }
        Op::Free(v) | Op::Retain(v) | Op::Cow(v) | Op::Reuse { value: v, .. } => *v = remap[v.ix()],
        Op::Release { value, .. } => *value = remap[value.ix()],
        Op::Call { .. } | Op::Intrinsic { .. } | Op::PopProv | Op::HostCall { .. } => {}
        Op::PushProv { provider, .. } => *provider = remap[provider.ix()],
        Op::MakeClosure { .. } => {}
        Op::CallClo { callee, .. } => *callee = remap[callee.ix()],
    }
}

fn is_pure_removable(op: &Op) -> bool {
    matches!(
        op,
        Op::Const { .. }
            | Op::FuncAddr(_)
            | Op::Bin { .. }
            | Op::Ovf { .. }
            | Op::Un { .. }
            | Op::SlotAddr(_)
    )
}

fn any_used(used: &[bool], lists: &[ValueId], range: Range) -> bool {
    lists[range.ix()].iter().any(|v| used[v.ix()])
}

fn mark_list(used: &mut [bool], lists: &[ValueId], range: Range) {
    for v in &lists[range.ix()] {
        used[v.ix()] = true;
    }
}

fn mark_op_uses(used: &mut [bool], lists: &[ValueId], op: &Op) {
    match *op {
        Op::Const { .. } | Op::FuncAddr(_) | Op::SlotAddr(_) | Op::Alloc(_) => {}
        Op::Bin { a, b, .. } | Op::Ovf { a, b, .. } => {
            used[a.ix()] = true;
            used[b.ix()] = true;
        }
        Op::Un { a, .. } => used[a.ix()] = true,
        Op::PtrAdd { p, n } => {
            used[p.ix()] = true;
            used[n.ix()] = true;
        }
        Op::Load { base, .. } => used[base.ix()] = true,
        Op::Store { base, value, .. } => {
            used[base.ix()] = true;
            used[value.ix()] = true;
        }
        Op::Free(v) | Op::Retain(v) | Op::Cow(v) | Op::Reuse { value: v, .. } => {
            used[v.ix()] = true
        }
        Op::Release { value, .. } => used[value.ix()] = true,
        Op::Call { args, .. }
        | Op::Intrinsic { args, .. }
        | Op::HostCall { args, .. }
        | Op::MakeClosure { captures: args, .. }
        | Op::CallClo { args, .. } => mark_list(used, lists, args),
        Op::PushProv { provider, .. } => {
            used[provider.ix()] = true;
        }
        Op::PopProv => {}
    }
}
