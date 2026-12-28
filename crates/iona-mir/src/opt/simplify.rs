//! Linear constant folding and dead constant-branch simplification.
//!
//! All operator semantics come from [`iona_bc::eval`] (Rule 1: one owner per fact).
//! - No algebraic float rules (`x + 0.0` is not `x` for `-0.0`).
//! - Never folds a float operation whose result is NaN (its bits are visible through `float_bits`).
//! - Leaves `unreachable` terminators untouched.

use iona_bc::eval;
use iona_bc::op::Op as BcOp;

use crate::emit::code::bin_opcode;
use crate::model::{BinOp, Function, Op, Term, Ty, UnOp};

/// Runs constant folding and dead constant-branch folding in one linear pass over blocks.
pub fn run(func: &mut Function) -> bool {
    let mut consts: Vec<Option<(Ty, u64)>> = vec![None; func.values.len()];
    let mut changed = false;

    for block_idx in 0..func.blocks.len() {
        let inst_range = func.blocks[block_idx].insts.ix();
        for inst_idx in inst_range {
            let inst = func.insts[inst_idx];
            match inst.op {
                Op::Const { ty, bits } => {
                    if inst.results.count() == 1 {
                        let out = func.lists[inst.results.start as usize];
                        consts[out.ix()] = Some((ty, bits));
                    }
                }
                Op::Bin { op, a, b } => {
                    if let (Some((_, x)), Some((_, y))) = (consts[a.ix()], consts[b.ix()])
                        && inst.results.count() == 1
                    {
                        let out = func.lists[inst.results.start as usize];
                        let out_ty = func.values[out.ix()].ty;
                        let bc_op = bin_opcode(op);
                        let bits = eval::binary(bc_op, x, y);
                        if is_float_bin_result(op) && f64::from_bits(bits).is_nan() {
                            continue;
                        }
                        func.insts[inst_idx].op = Op::Const { ty: out_ty, bits };
                        consts[out.ix()] = Some((out_ty, bits));
                        changed = true;
                    }
                }
                Op::Un { op, a } => {
                    if let Some((_, x)) = consts[a.ix()]
                        && inst.results.count() == 1
                    {
                        let out = func.lists[inst.results.start as usize];
                        let out_ty = func.values[out.ix()].ty;
                        let folded = match op {
                            UnOp::Neg => Some(eval::unary(BcOp::Neg, x)),
                            UnOp::Not => Some(eval::unary(BcOp::Not, x)),
                            UnOp::FNeg => {
                                let bits = eval::unary(BcOp::FNeg, x);
                                (!f64::from_bits(bits).is_nan()).then_some(bits)
                            }
                            UnOp::I2F => {
                                let bits = eval::unary(BcOp::I2F, x);
                                (!f64::from_bits(bits).is_nan()).then_some(bits)
                            }
                            UnOp::F2I => Some(eval::unary(BcOp::F2I, x)),
                            UnOp::FBits | UnOp::BitsF => Some(x),
                        };
                        if let Some(bits) = folded {
                            if op == UnOp::BitsF && f64::from_bits(bits).is_nan() {
                                continue;
                            }
                            func.insts[inst_idx].op = Op::Const { ty: out_ty, bits };
                            consts[out.ix()] = Some((out_ty, bits));
                            changed = true;
                        }
                    }
                }
                _ => {}
            }
        }

        // Fold constant conditional branches to direct jumps.
        if let Term::Branch {
            cond,
            then,
            otherwise,
        } = func.blocks[block_idx].term
            && let Some((_, bits)) = consts[cond.ix()]
        {
            let target = if bits != 0 { then } else { otherwise };
            func.blocks[block_idx].term = Term::Jump(target);
            changed = true;
        }
    }

    if changed {
        compact_unreachable_blocks(func);
    }

    changed
}

/// Removes blocks unreachable from block 0 in O(blocks + edges) time and remaps `BlockId`s.
fn compact_unreachable_blocks(func: &mut Function) {
    let n = func.blocks.len();
    if n <= 1 {
        return;
    }
    let mut reachable = vec![false; n];
    let mut stack = vec![0usize];
    reachable[0] = true;
    while let Some(b) = stack.pop() {
        match func.blocks[b].term {
            Term::Jump(t) => {
                let ix = t.block.ix();
                if !reachable[ix] {
                    reachable[ix] = true;
                    stack.push(ix);
                }
            }
            Term::Branch {
                then, otherwise, ..
            } => {
                for ix in [then.block.ix(), otherwise.block.ix()] {
                    if !reachable[ix] {
                        reachable[ix] = true;
                        stack.push(ix);
                    }
                }
            }
            Term::Switch { cases, default, .. } => {
                for case in &func.cases[cases.ix()] {
                    let ix = case.target.block.ix();
                    if !reachable[ix] {
                        reachable[ix] = true;
                        stack.push(ix);
                    }
                }
                let ix = default.block.ix();
                if !reachable[ix] {
                    reachable[ix] = true;
                    stack.push(ix);
                }
            }
            Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }
    if reachable.iter().all(|&r| r) {
        return;
    }

    let mut remap = vec![crate::model::BlockId(u32::MAX); n];
    let mut new_blocks = Vec::with_capacity(n);
    for (old_idx, block) in func.blocks.drain(..).enumerate() {
        if reachable[old_idx] {
            remap[old_idx] = crate::model::BlockId(new_blocks.len() as u32);
            new_blocks.push(block);
        }
    }
    for block in &mut new_blocks {
        match &mut block.term {
            Term::Jump(t) => t.block = remap[t.block.ix()],
            Term::Branch {
                then, otherwise, ..
            } => {
                then.block = remap[then.block.ix()];
                otherwise.block = remap[otherwise.block.ix()];
            }
            Term::Switch { cases, default, .. } => {
                for case in &mut func.cases[cases.ix()] {
                    case.target.block = remap[case.target.block.ix()];
                }
                default.block = remap[default.block.ix()];
            }
            Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }
    func.blocks = new_blocks;
}

fn is_float_bin_result(op: BinOp) -> bool {
    matches!(op, BinOp::FAdd | BinOp::FSub | BinOp::FMul | BinOp::FDiv)
}
