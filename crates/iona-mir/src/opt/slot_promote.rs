//! Linear stack-slot-to-value promotion (local forwarding).
//!
//! Identifies stack slots whose `Op::SlotAddr` values are used exclusively as the `base` of
//! `offset == 0`, `Width::W64` loads and stores (never escaping to calls, `PtrAdd`, stores-as-
//! values, or terminators). Within each basic block, forwards the most recently stored `ValueId`
//! directly to matching loads of the same type and drops the redundant load/store instructions.
//!
//! Runs in O(blocks + insts + values) time and preserves MIR SSA dominance invariants.

use crate::model::{Function, Inst, Op, Range, Term, ValueId, Width};

/// Runs local slot-to-value promotion, returning `true` if the function changed.
pub fn run(func: &mut Function) -> bool {
    if func.slots.is_empty() {
        return false;
    }

    let n_vals = func.values.len();
    let n_slots = func.slots.len();

    // Map each value produced by `Op::SlotAddr(slot)` to its `slot`.
    let mut val_slot: Vec<Option<usize>> = vec![None; n_vals];
    let mut slot_eligible = vec![true; n_slots];
    let mut any_slot_addr = false;

    for inst in &func.insts {
        if let Op::SlotAddr(slot) = inst.op
            && inst.results.count() == 1
        {
            let v = func.lists[inst.results.start as usize];
            val_slot[v.ix()] = Some(slot.ix());
            any_slot_addr = true;
        }
    }
    if !any_slot_addr {
        return false;
    }

    // Disqualify any slot whose address is used for anything other than offset-0 W64 Load/Store base.
    for inst in &func.insts {
        match inst.op {
            Op::Load {
                width,
                base,
                offset,
                ..
            } => {
                if let Some(slot) = val_slot[base.ix()]
                    && (width != Width::W64 || offset != 0)
                {
                    slot_eligible[slot] = false;
                }
            }
            Op::Store {
                width,
                base,
                offset,
                value,
                ..
            } => {
                if let Some(slot) = val_slot[base.ix()]
                    && (width != Width::W64 || offset != 0)
                {
                    slot_eligible[slot] = false;
                }
                if let Some(slot) = val_slot[value.ix()] {
                    slot_eligible[slot] = false;
                }
            }
            Op::SlotAddr(_) | Op::Const { .. } | Op::FuncAddr(_) | Op::Alloc(_) => {}
            Op::Bin { a, b, .. } | Op::Ovf { a, b, .. } => {
                disqualify(&mut slot_eligible, &val_slot, a);
                disqualify(&mut slot_eligible, &val_slot, b);
            }
            Op::Un { a, .. } => disqualify(&mut slot_eligible, &val_slot, a),
            Op::PtrAdd { p, n } => {
                disqualify(&mut slot_eligible, &val_slot, p);
                disqualify(&mut slot_eligible, &val_slot, n);
            }
            Op::Free(v) | Op::Retain(v) | Op::Cow(v) | Op::Reuse { value: v, .. } => {
                disqualify(&mut slot_eligible, &val_slot, v);
            }
            Op::Release { value, .. } => disqualify(&mut slot_eligible, &val_slot, value),
            Op::Call { args, .. }
            | Op::Intrinsic { args, .. }
            | Op::HostCall { args, .. }
            | Op::MakeClosure { captures: args, .. } => {
                for &v in &func.lists[args.ix()] {
                    disqualify(&mut slot_eligible, &val_slot, v);
                }
            }
            Op::PushProv { provider, .. } => {
                disqualify(&mut slot_eligible, &val_slot, provider);
            }
            Op::PopProv => {}
            Op::CallClo { callee, args } => {
                disqualify(&mut slot_eligible, &val_slot, callee);
                for &v in &func.lists[args.ix()] {
                    disqualify(&mut slot_eligible, &val_slot, v);
                }
            }
        }
    }
    for block in &func.blocks {
        match block.term {
            Term::Jump(t) => disqualify_list(&mut slot_eligible, &val_slot, &func.lists, t.args),
            Term::Branch {
                cond,
                then,
                otherwise,
            } => {
                disqualify(&mut slot_eligible, &val_slot, cond);
                disqualify_list(&mut slot_eligible, &val_slot, &func.lists, then.args);
                disqualify_list(&mut slot_eligible, &val_slot, &func.lists, otherwise.args);
            }
            Term::Switch {
                sel,
                cases,
                default,
            } => {
                disqualify(&mut slot_eligible, &val_slot, sel);
                for case in &func.cases[cases.ix()] {
                    disqualify_list(&mut slot_eligible, &val_slot, &func.lists, case.target.args);
                }
                disqualify_list(&mut slot_eligible, &val_slot, &func.lists, default.args);
            }
            Term::Return(args) | Term::Tail { args, .. } => {
                disqualify_list(&mut slot_eligible, &val_slot, &func.lists, args);
            }
            Term::Unreachable => {}
        }
    }

    if !slot_eligible.iter().any(|&ok| ok) {
        return false;
    }

    // Partition eligible slots into:
    // - single-block slots (handled by per-block forwarding below), and
    // - multi-block immutable slots stored exactly once in entry block 0 (block 0 dominates all
    //   other blocks, so every load of matching type can be replaced directly with that stored value).
    let mut slot_block: Vec<Option<usize>> = vec![None; n_slots];
    let mut multi_block = vec![false; n_slots];
    let mut entry_store: Vec<Option<(usize, ValueId)>> = vec![None; n_slots];
    let mut store_count = vec![0usize; n_slots];
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            let base = match inst.op {
                Op::Load { base, .. } => base,
                Op::Store { base, value, .. } => {
                    if let Some(slot) = val_slot[base.ix()] {
                        store_count[slot] += 1;
                        if b_idx == 0 && entry_store[slot].is_none() {
                            entry_store[slot] = Some((inst_idx, value));
                        }
                    }
                    base
                }
                _ => continue,
            };
            if let Some(slot) = val_slot[base.ix()] {
                match slot_block[slot] {
                    None => slot_block[slot] = Some(b_idx),
                    Some(prev) if prev != b_idx => multi_block[slot] = true,
                    Some(_) => {}
                }
            }
        }
    }

    // Track multi-block immutable slots that are stored exactly once in entry block 0.
    let mut entry_imm = vec![false; n_slots];
    for slot in 0..n_slots {
        if slot_eligible[slot]
            && multi_block[slot]
            && store_count[slot] == 1
            && entry_store[slot].is_some()
        {
            entry_imm[slot] = true;
            slot_eligible[slot] = false; // Handled separately below.
        } else if multi_block[slot] {
            slot_eligible[slot] = false;
        }
    }

    // Check type consistency and forward stores to loads within each single-block slot.
    let mut replace: Vec<Option<ValueId>> = vec![None; n_vals];
    let mut remove = vec![false; func.insts.len()];
    let mut changed = false;

    // Validate multi-block entry-immutable slots: every load must have matching type and occur
    // after the store if it is in block 0.
    for slot in 0..n_slots {
        if !entry_imm[slot] {
            continue;
        }
        let Some((store_idx, src)) = entry_store[slot] else {
            entry_imm[slot] = false;
            continue;
        };
        let src_ty = func.values[src.ix()].ty;
        let mut ok = true;
        for (b_idx, block) in func.blocks.iter().enumerate() {
            for inst_idx in block.insts.ix() {
                if let Op::Load { base, .. } = func.insts[inst_idx].op
                    && val_slot[base.ix()] == Some(slot)
                {
                    if b_idx == 0 && inst_idx < store_idx {
                        ok = false;
                        break;
                    }
                    if func.insts[inst_idx].results.count() != 1 {
                        ok = false;
                        break;
                    }
                    let dst = func.lists[func.insts[inst_idx].results.start as usize];
                    if func.values[dst.ix()].ty != src_ty {
                        ok = false;
                        break;
                    }
                }
            }
            if !ok {
                break;
            }
        }
        if !ok {
            entry_imm[slot] = false;
            continue;
        }
        remove[store_idx] = true;
        changed = true;
        for block in &func.blocks {
            for inst_idx in block.insts.ix() {
                if let Op::Load { base, .. } = func.insts[inst_idx].op
                    && val_slot[base.ix()] == Some(slot)
                {
                    let dst = func.lists[func.insts[inst_idx].results.start as usize];
                    replace[dst.ix()] = Some(src);
                    remove[inst_idx] = true;
                }
            }
        }
    }

    for block in &func.blocks {
        let mut current: Vec<Option<ValueId>> = vec![None; n_slots];
        let mut slot_stores: Vec<Vec<usize>> = vec![Vec::new(); n_slots];
        let mut slot_has_unforwarded_load = vec![false; n_slots];

        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            match inst.op {
                Op::Store { base, value, .. } => {
                    if let Some(slot) = val_slot[base.ix()]
                        && slot_eligible[slot]
                    {
                        let resolved = follow(&replace, value);
                        current[slot] = Some(resolved);
                        slot_stores[slot].push(inst_idx);
                    }
                }
                Op::Load { base, .. } => {
                    if let Some(slot) = val_slot[base.ix()]
                        && slot_eligible[slot]
                        && inst.results.count() == 1
                    {
                        let dst = func.lists[inst.results.start as usize];
                        if let Some(src) = current[slot]
                            && func.values[src.ix()].ty == func.values[dst.ix()].ty
                        {
                            replace[dst.ix()] = Some(src);
                            remove[inst_idx] = true;
                            changed = true;
                        } else {
                            slot_has_unforwarded_load[slot] = true;
                        }
                    }
                }
                _ => {}
            }
        }

        // Remove stores of single-block slots that had no unforwarded loads.
        for slot in 0..n_slots {
            if slot_eligible[slot]
                && !slot_has_unforwarded_load[slot]
                && !slot_stores[slot].is_empty()
            {
                for &idx in &slot_stores[slot] {
                    remove[idx] = true;
                }
                changed = true;
            }
        }
    }

    if !changed {
        return false;
    }

    // Apply value replacements in O(N) time across lists, instructions, and terminators.
    let remap: Vec<ValueId> = (0..n_vals)
        .map(|i| follow(&replace, ValueId(i as u32)))
        .collect();

    super::dce::remap_lists(func, &remap);
    let mut new_insts: Vec<Inst> = Vec::with_capacity(func.insts.len());
    for block_idx in 0..func.blocks.len() {
        let start = new_insts.len() as u32;
        for inst_idx in func.blocks[block_idx].insts.ix() {
            if !remove[inst_idx] {
                let mut inst = func.insts[inst_idx];
                super::dce::remap_op(&mut inst.op, &remap);
                new_insts.push(inst);
            }
        }
        let len = new_insts.len() as u32 - start;
        func.blocks[block_idx].insts = Range { start, len };
    }
    func.insts = new_insts;
    for block in &mut func.blocks {
        match &mut block.term {
            Term::Branch { cond, .. } => *cond = remap[cond.ix()],
            Term::Switch { sel, .. } => *sel = remap[sel.ix()],
            Term::Jump(_) | Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }

    // Compact dead value IDs left behind by removed loads so downstream passes stay dense.
    super::dce::compact_values(func);
    true
}

fn disqualify(eligible: &mut [bool], val_slot: &[Option<usize>], v: ValueId) {
    if let Some(slot) = val_slot[v.ix()] {
        eligible[slot] = false;
    }
}

fn disqualify_list(
    eligible: &mut [bool],
    val_slot: &[Option<usize>],
    lists: &[ValueId],
    range: Range,
) {
    for &v in &lists[range.ix()] {
        disqualify(eligible, val_slot, v);
    }
}

fn follow(replace: &[Option<ValueId>], mut v: ValueId) -> ValueId {
    while let Some(next) = replace[v.ix()] {
        v = next;
    }
    v
}
