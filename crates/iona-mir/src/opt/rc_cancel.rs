//! Linear same-block `Retain`/`Release` pair cancellation (Perceus retain-to-move).
//!
//! Within each basic block, cancels an `Op::Retain(x)` followed by an `Op::Release { value: x, .. }`
//! when no intervening instruction can observe `rc(x)` (such as `Op::Cow(x)`, calls, host calls,
//! intrinsics, or releasing another value whose drop function could run arbitrary code).
//!
//! Because `Retain(x)` ensures `rc(x) >= 2` at the matching `Release(x)`, cancelling the pair
//! preserves both the live reference count after the pair and the fact that no destructor fires.
//! When `x` was stored into a new container between the two ops, cancelling turns the copy+release
//! into a zero-RC move.

use std::collections::HashMap;

use crate::model::{Function, Op, Range, ValueId};

/// Cancels safe same-block `Retain`/`Release` pairs in O(instructions) expected time.
pub fn run(func: &mut Function) -> bool {
    if func.insts.is_empty() {
        return false;
    }

    let mut keep = vec![true; func.insts.len()];
    let mut pending: HashMap<ValueId, Vec<usize>> = HashMap::new();
    let mut changed = false;

    for block in &func.blocks {
        pending.clear();
        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            match inst.op {
                Op::Retain(v) => {
                    pending.entry(v).or_default().push(inst_idx);
                }
                Op::Release { value, .. } => {
                    if let Some(stack) = pending.get_mut(&value)
                        && let Some(retain_idx) = stack.pop()
                    {
                        keep[retain_idx] = false;
                        keep[inst_idx] = false;
                        changed = true;
                        continue;
                    }
                    // An unmatched Release may execute a drop function that observes `rc` or
                    // mutates memory via `Cow`, so stop cancelling across it.
                    pending.clear();
                }
                Op::Cow(v) | Op::Free(v) | Op::Reuse { value: v, .. } => {
                    pending.remove(&v);
                }
                // Calls, intrinsics, and host calls may inspect `rc` (via `Cow`) or run destructors.
                Op::Call { .. }
                | Op::CallClo { .. }
                | Op::Intrinsic { .. }
                | Op::HostCall { .. } => {
                    pending.clear();
                }
                _ => {}
            }
        }
    }

    if !changed {
        return false;
    }

    let mut new_insts = Vec::with_capacity(func.insts.len());
    for block in &mut func.blocks {
        let start = new_insts.len() as u32;
        for inst_idx in block.insts.ix() {
            if keep[inst_idx] {
                new_insts.push(func.insts[inst_idx]);
            }
        }
        let len = new_insts.len() as u32 - start;
        block.insts = Range { start, len };
    }
    func.insts = new_insts;
    true
}
