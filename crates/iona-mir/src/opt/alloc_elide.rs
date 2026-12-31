//! Linear non-escaping heap-allocation elision (scalar replacement of aggregates).
//!
//! Identifies `Op::Alloc` results whose pointers never escape the function and are only ever:
//! - written via `Width::W64` `Op::Store` in the allocating block `D`,
//! - read via `Width::W64` `Op::Load` (in `D` or any dominated block) at initialized offsets
//!   whose types match the stored values,
//! - managed via `Op::Retain`, `Op::Free`, or `Op::Release` whose `drop` function is a trivial
//!   `Free(param); Return` with no child drops or side effects.
//!
//! For every surviving allocation, each `Op::Load` is replaced directly by the stored `ValueId`
//! and the `Alloc`, `Store`, `Load`, `Retain`, `Free`, and `Release` instructions are removed.
//! Subsequent `dce` cleans up any now-unused tag constants.
//!
//! Runs in O(blocks + insts + values) time and preserves MIR SSA dominance invariants.

use std::collections::HashMap;

use crate::model::{FuncId, Function, Inst, Module, Op, Range, Term, ValueId, Width};

/// Computes for each function in `module` whether it is a trivial free wrapper
/// (`Free(param0)` followed immediately by `Return` with zero child drops or other ops).
pub(super) fn trivial_free_table(module: &Module) -> Vec<bool> {
    module.functions.iter().map(is_trivial_free).collect()
}

fn is_trivial_free(func: &Function) -> bool {
    if func.blocks.len() != 1 {
        return false;
    }
    let block = &func.blocks[0];
    let params = &func.lists[block.params.ix()];
    if params.len() != 1 {
        return false;
    }
    let p0 = params[0];
    let insts = &func.insts[block.insts.ix()];
    let empty_return = insts.is_empty();
    let single_free = insts.len() == 1 && matches!(insts[0].op, Op::Free(v) if v == p0);
    (empty_return || single_free) && matches!(block.term, Term::Return(args) if args.count() == 0)
}

/// Runs non-escaping allocation elision over a single function.
pub fn run(func: &mut Function, trivial_free: &[bool]) -> bool {
    let n_vals = func.values.len();
    if func.insts.is_empty() || n_vals == 0 {
        return false;
    }

    // 1. Identify `Op::Alloc` candidates and their defining block.
    let mut val_alloc: Vec<Option<usize>> = vec![None; n_vals];
    let mut alloc_block: Vec<usize> = Vec::new();
    let mut alloc_inst: Vec<usize> = Vec::new();
    let mut eligible: Vec<bool> = Vec::new();

    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            if let Op::Alloc(_) = inst.op
                && inst.results.count() == 1
            {
                let v = func.lists[inst.results.start as usize];
                let cid = eligible.len();
                val_alloc[v.ix()] = Some(cid);
                alloc_block.push(b_idx);
                alloc_inst.push(inst_idx);
                eligible.push(true);
            }
        }
    }
    if eligible.is_empty() {
        return false;
    }

    // 2. Disqualify any allocation that escapes, is stored outside its defining block,
    //    uses non-W64 accesses, stores itself, or is released with a non-trivial drop function.
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            match inst.op {
                Op::Alloc(_) | Op::Const { .. } | Op::FuncAddr(_) | Op::SlotAddr(_) => {}
                Op::Store {
                    width, base, value, ..
                } => {
                    if let Some(cid) = val_alloc[base.ix()]
                        && (width != Width::W64 || b_idx != alloc_block[cid] || value == base)
                    {
                        eligible[cid] = false;
                    }
                    disqualify(&mut eligible, &val_alloc, value);
                }
                Op::Load { width, base, .. } => {
                    if let Some(cid) = val_alloc[base.ix()]
                        && (width != Width::W64 || inst.results.count() != 1)
                    {
                        eligible[cid] = false;
                    }
                }
                Op::Retain(v) | Op::Free(v) => {
                    let _ = v;
                }
                Op::Release { value, drop } => {
                    if let Some(cid) = val_alloc[value.ix()]
                        && !is_drop_trivial(trivial_free, drop)
                    {
                        eligible[cid] = false;
                    }
                }
                Op::Cow(v) | Op::Reuse { value: v, .. } => disqualify(&mut eligible, &val_alloc, v),
                Op::Bin { a, b, .. } | Op::Ovf { a, b, .. } => {
                    disqualify(&mut eligible, &val_alloc, a);
                    disqualify(&mut eligible, &val_alloc, b);
                }
                Op::Un { a, .. } => disqualify(&mut eligible, &val_alloc, a),
                Op::PtrAdd { p, n } => {
                    disqualify(&mut eligible, &val_alloc, p);
                    disqualify(&mut eligible, &val_alloc, n);
                }
                Op::Call { callee, args, .. } => {
                    if let crate::model::Callee::Indirect { value, .. } = callee {
                        disqualify(&mut eligible, &val_alloc, value);
                    }
                    disqualify_list(&mut eligible, &val_alloc, &func.lists, args);
                }
                Op::Intrinsic { args, .. }
                | Op::HostCall { args, .. }
                | Op::MakeClosure { captures: args, .. } => {
                    disqualify_list(&mut eligible, &val_alloc, &func.lists, args);
                }
                Op::PushProv { provider, .. } => {
                    disqualify(&mut eligible, &val_alloc, provider);
                }
                Op::PopProv => {}
                Op::CallClo { callee, args } => {
                    disqualify(&mut eligible, &val_alloc, callee);
                    disqualify_list(&mut eligible, &val_alloc, &func.lists, args);
                }
            }
        }

        match block.term {
            Term::Jump(t) => disqualify_list(&mut eligible, &val_alloc, &func.lists, t.args),
            Term::Branch {
                cond,
                then,
                otherwise,
            } => {
                disqualify(&mut eligible, &val_alloc, cond);
                disqualify_list(&mut eligible, &val_alloc, &func.lists, then.args);
                disqualify_list(&mut eligible, &val_alloc, &func.lists, otherwise.args);
            }
            Term::Switch {
                sel,
                cases,
                default,
            } => {
                disqualify(&mut eligible, &val_alloc, sel);
                for case in &func.cases[cases.ix()] {
                    disqualify_list(&mut eligible, &val_alloc, &func.lists, case.target.args);
                }
                disqualify_list(&mut eligible, &val_alloc, &func.lists, default.args);
            }
            Term::Return(args) | Term::Tail { args, .. } => {
                disqualify_list(&mut eligible, &val_alloc, &func.lists, args);
            }
            Term::Unreachable => {}
        }
    }

    if !eligible.iter().any(|&ok| ok) {
        return false;
    }

    // 3. Collect final stores per `(cid, offset)` in each candidate's defining block and verify
    //    that every load (in `def_block` or any other block) hits an initialized offset of matching type.
    //    For `def_block`, track `current` as we scan so stores and loads stay strictly ordered.
    let mut final_store: HashMap<(usize, u32), ValueId> = HashMap::new();
    let mut load_source: HashMap<usize, ValueId> = HashMap::new();
    let mut loaded_in_def: HashMap<(usize, u32), bool> = HashMap::new();

    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            match inst.op {
                Op::Store {
                    base,
                    offset,
                    value,
                    ..
                } => {
                    if let Some(cid) = val_alloc[base.ix()]
                        && eligible[cid]
                        && b_idx == alloc_block[cid]
                    {
                        // Conservatively disallow overwriting an offset that was already loaded
                        // inside the defining block if another block might also read it.
                        if loaded_in_def.contains_key(&(cid, offset)) {
                            eligible[cid] = false;
                        } else {
                            final_store.insert((cid, offset), value);
                        }
                    }
                }
                Op::Load { base, offset, .. } => {
                    if let Some(cid) = val_alloc[base.ix()]
                        && eligible[cid]
                        && b_idx == alloc_block[cid]
                    {
                        let dst = func.lists[inst.results.start as usize];
                        if let Some(&src) = final_store.get(&(cid, offset))
                            && func.values[src.ix()].ty == func.values[dst.ix()].ty
                        {
                            load_source.insert(inst_idx, src);
                            loaded_in_def.insert((cid, offset), true);
                        } else {
                            eligible[cid] = false;
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Now validate loads in non-defining blocks against `final_store` from `def_block`.
    for (b_idx, block) in func.blocks.iter().enumerate() {
        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            if let Op::Load { base, offset, .. } = inst.op
                && let Some(cid) = val_alloc[base.ix()]
                && eligible[cid]
                && b_idx != alloc_block[cid]
            {
                let dst = func.lists[inst.results.start as usize];
                if let Some(&src) = final_store.get(&(cid, offset))
                    && func.values[src.ix()].ty == func.values[dst.ix()].ty
                {
                    load_source.insert(inst_idx, src);
                } else {
                    eligible[cid] = false;
                }
            }
        }
    }

    if !eligible.iter().any(|&ok| ok) {
        return false;
    }

    // 4. Rewrite: forward loads of surviving allocations and remove their Alloc/Store/Load/RC ops.
    let mut replace: Vec<Option<ValueId>> = vec![None; n_vals];
    let mut remove = vec![false; func.insts.len()];

    for (cid, &ok) in eligible.iter().enumerate() {
        if ok {
            remove[alloc_inst[cid]] = true;
        }
    }

    for (inst_idx, inst) in func.insts.iter().enumerate() {
        match inst.op {
            Op::Store { base, .. }
            | Op::Retain(base)
            | Op::Free(base)
            | Op::Release { value: base, .. } => {
                if let Some(cid) = val_alloc[base.ix()]
                    && eligible[cid]
                {
                    remove[inst_idx] = true;
                }
            }
            Op::Load { base, .. } => {
                if let Some(cid) = val_alloc[base.ix()]
                    && eligible[cid]
                    && let Some(&src) = load_source.get(&inst_idx)
                {
                    let dst = func.lists[inst.results.start as usize];
                    replace[dst.ix()] = Some(src);
                    remove[inst_idx] = true;
                }
            }
            _ => {}
        }
    }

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

    super::dce::compact_values(func);
    true
}

fn is_drop_trivial(trivial_free: &[bool], drop: FuncId) -> bool {
    trivial_free.get(drop.ix()).copied().unwrap_or(false)
}

fn disqualify(eligible: &mut [bool], val_alloc: &[Option<usize>], v: ValueId) {
    if let Some(cid) = val_alloc[v.ix()] {
        eligible[cid] = false;
    }
}

fn disqualify_list(
    eligible: &mut [bool],
    val_alloc: &[Option<usize>],
    lists: &[ValueId],
    range: Range,
) {
    for &v in &lists[range.ix()] {
        disqualify(eligible, val_alloc, v);
    }
}

fn follow(replace: &[Option<ValueId>], mut v: ValueId) -> ValueId {
    while let Some(next) = replace[v.ix()] {
        v = next;
    }
    v
}
