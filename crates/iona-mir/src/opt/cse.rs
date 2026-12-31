//! Linear per-block common subexpression elimination (CSE) for pure MIR instructions.
//!
//! Deduplicates single-result, side-effect-free, non-faulting instructions (`Const`, `FuncAddr`,
//! `SlotAddr`, `Bin`, `Un`) within each basic block using a hash map cleared per block.
//! - Commutative integer `BinOp`s canonicalize operand order so `a + b` matches `b + a`.
//! - Float operations are matched strictly on exact op and operand IDs (no algebraic rules).
//! - Memory, RC, host, call, and `PtrAdd` instructions are never deduplicated.

use std::collections::HashMap;

use crate::model::{BinOp, FuncId, Function, Op, Range, SlotId, Term, Ty, UnOp, ValueId};

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ExprKey {
    Const(Ty, u64),
    FuncAddr(FuncId),
    SlotAddr(SlotId),
    Bin(BinOp, ValueId, ValueId),
    Un(UnOp, ValueId),
}

fn is_commutative_int(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add | BinOp::Mul | BinOp::And | BinOp::Or | BinOp::Xor | BinOp::Eq | BinOp::Ne
    )
}

fn expr_key(op: Op, resolve: impl Fn(ValueId) -> ValueId) -> Option<ExprKey> {
    match op {
        Op::Const { ty, bits } => Some(ExprKey::Const(ty, bits)),
        Op::FuncAddr(fid) => Some(ExprKey::FuncAddr(fid)),
        Op::SlotAddr(sid) => Some(ExprKey::SlotAddr(sid)),
        Op::Bin { op, a, b } => {
            let mut a = resolve(a);
            let mut b = resolve(b);
            if is_commutative_int(op) && a.0 > b.0 {
                std::mem::swap(&mut a, &mut b);
            }
            Some(ExprKey::Bin(op, a, b))
        }
        Op::Un { op, a } => Some(ExprKey::Un(op, resolve(a))),
        _ => None,
    }
}

/// Runs local (per-block) pure scalar CSE in O(instructions) expected time.
pub fn run(func: &mut Function) -> bool {
    let mut replace: Vec<Option<ValueId>> = vec![None; func.values.len()];
    let mut table: HashMap<ExprKey, ValueId> = HashMap::new();
    let mut changed = false;

    for b_idx in 0..func.blocks.len() {
        table.clear();
        let inst_range = func.blocks[b_idx].insts.ix();
        for inst_idx in inst_range {
            let inst = func.insts[inst_idx];
            if inst.results.count() != 1 {
                continue;
            }
            let out = func.lists[inst.results.start as usize];
            let Some(key) = expr_key(inst.op, |mut v| {
                while let Some(next) = replace[v.ix()] {
                    v = next;
                }
                v
            }) else {
                continue;
            };
            if let Some(&existing) = table.get(&key) {
                if existing != out {
                    replace[out.ix()] = Some(existing);
                    changed = true;
                }
            } else {
                table.insert(key, out);
            }
        }
    }

    if !changed {
        return false;
    }

    let remap: Vec<ValueId> = (0..func.values.len())
        .map(|i| {
            let mut v = ValueId(i as u32);
            while let Some(next) = replace[v.ix()] {
                v = next;
            }
            v
        })
        .collect();

    let mut new_insts = Vec::with_capacity(func.insts.len());
    for b_idx in 0..func.blocks.len() {
        let start = new_insts.len() as u32;
        for inst_idx in func.blocks[b_idx].insts.ix() {
            let mut inst = func.insts[inst_idx];
            if inst.results.count() == 1
                && replace[func.lists[inst.results.start as usize].ix()].is_some()
            {
                continue;
            }
            super::dce::remap_op(&mut inst.op, &remap);
            new_insts.push(inst);
        }
        let len = new_insts.len() as u32 - start;
        func.blocks[b_idx].insts = Range { start, len };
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
