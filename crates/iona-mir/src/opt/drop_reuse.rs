//! Linear same-block drop-to-reuse fusion for known-unique heap allocations.
//!
//! When a fresh `Op::Alloc(layout)` defined in the current basic block never escapes and is never
//! retained, and is freed by `Op::Free(p)` or a trivial `Op::Release { value: p, drop }` (no child
//! drops or side effects), a subsequent `Op::Alloc(layout)` in the same block reuses `p` directly:
//! the free/release and second allocation are both removed, and the second result is replaced with
//! `p`.
//!
//! Runs in O(instructions + values) expected time. Cross-origin / dynamic `rc == 1` reuse requires
//! a future runtime `Reuse` opcode.

use std::collections::HashMap;

use crate::model::{Function, LayoutId, Op, Range, Term, ValueId};

/// Fuses same-block free/trivial-release + same-layout allocation pairs for known-unique locals.
pub fn run(func: &mut Function, trivial_free: &[bool]) -> bool {
    let n_vals = func.values.len();
    if func.insts.is_empty() || n_vals == 0 {
        return false;
    }

    let mut unique_layout: Vec<Option<LayoutId>> = vec![None; n_vals];
    let mut freed: HashMap<LayoutId, Vec<(usize, ValueId)>> = HashMap::new();
    let mut pending_reuse: Vec<(usize, ValueId)> = Vec::new();
    let mut keep = vec![true; func.insts.len()];
    let mut replace: Vec<Option<ValueId>> = vec![None; n_vals];
    let mut rewrite_op: Vec<Option<Op>> = vec![None; func.insts.len()];
    let mut changed = false;

    for block in &func.blocks {
        freed.clear();
        pending_reuse.clear();
        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            match inst.op {
                Op::Alloc(layout) if inst.results.count() == 1 => {
                    let out = func.lists[inst.results.start as usize];
                    if let Some(pool) = freed.get_mut(&layout)
                        && let Some((free_idx, reused)) = pool.pop()
                    {
                        keep[free_idx] = false;
                        keep[inst_idx] = false;
                        replace[out.ix()] = Some(reused);
                        // The reused handle is unique again for further chained reuse in this block.
                        unique_layout[reused.ix()] = Some(layout);
                        changed = true;
                    } else if let Some((rel_idx, rel_val)) = pending_reuse.pop() {
                        // Fuse trivial `Release(rel_val)` + `Alloc(layout)` into runtime `Reuse`.
                        keep[rel_idx] = false;
                        rewrite_op[inst_idx] = Some(Op::Reuse {
                            value: rel_val,
                            layout,
                        });
                        unique_layout[out.ix()] = Some(layout);
                        changed = true;
                    } else {
                        unique_layout[out.ix()] = Some(layout);
                    }
                }
                Op::Free(v) => {
                    if let Some(layout) = unique_layout[v.ix()].take() {
                        freed.entry(layout).or_default().push((inst_idx, v));
                    }
                }
                Op::Release { value, drop } => {
                    let is_trivial = trivial_free.get(drop.ix()).copied().unwrap_or(false);
                    if is_trivial {
                        if let Some(layout) = unique_layout[value.ix()].take() {
                            freed.entry(layout).or_default().push((inst_idx, value));
                        } else {
                            pending_reuse.push((inst_idx, value));
                        }
                    } else {
                        // A non-trivial drop may run arbitrary code, so stop tracking freed handles.
                        unique_layout[value.ix()] = None;
                        freed.clear();
                        pending_reuse.clear();
                    }
                }
                // Any operation that could alias or expose a pointer disqualifies it from reuse.
                Op::Retain(v) | Op::Cow(v) | Op::Reuse { value: v, .. } => {
                    unique_layout[v.ix()] = None;
                    pending_reuse.clear();
                }
                Op::Store { value, .. } => {
                    unique_layout[value.ix()] = None;
                }
                Op::PushProv { provider, .. } => {
                    unique_layout[provider.ix()] = None;
                }
                Op::Call { args, .. } | Op::Intrinsic { args, .. } | Op::HostCall { args, .. } => {
                    for &arg in &func.lists[args.ix()] {
                        unique_layout[arg.ix()] = None;
                    }
                    pending_reuse.clear();
                }
                Op::MakeClosure { captures, .. } => {
                    for &cap in &func.lists[captures.ix()] {
                        unique_layout[cap.ix()] = None;
                    }
                }
                Op::CallClo { callee, args } => {
                    unique_layout[callee.ix()] = None;
                    for &arg in &func.lists[args.ix()] {
                        unique_layout[arg.ix()] = None;
                    }
                    pending_reuse.clear();
                }
                _ => {}
            }
        }
    }

    if !changed {
        return false;
    }

    let remap: Vec<ValueId> = (0..n_vals)
        .map(|i| {
            let mut v = ValueId(i as u32);
            while let Some(next) = replace[v.ix()] {
                v = next;
            }
            v
        })
        .collect();

    let mut new_insts = Vec::with_capacity(func.insts.len());
    for block in &mut func.blocks {
        let start = new_insts.len() as u32;
        for inst_idx in block.insts.ix() {
            if !keep[inst_idx] {
                continue;
            }
            let mut inst = func.insts[inst_idx];
            if let Some(op) = rewrite_op[inst_idx] {
                inst.op = op;
            }
            super::dce::remap_op(&mut inst.op, &remap);
            new_insts.push(inst);
        }
        let len = new_insts.len() as u32 - start;
        block.insts = Range { start, len };
    }
    func.insts = new_insts;
    super::dce::remap_lists(func, &remap);
    for block in &mut func.blocks {
        match &mut block.term {
            Term::Branch { cond, .. } => *cond = remap[cond.ix()],
            Term::Switch { sel, .. } => *sel = remap[sel.ix()],
            Term::Jump(_) | Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }
    super::dce::compact_values(func);
    true
}
