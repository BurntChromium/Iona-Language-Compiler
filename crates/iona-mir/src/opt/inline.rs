//! Size-budgeted MIR function inliner.
//!
//! Inlines small, non-recursive direct calls (`Op::Call { callee: Callee::Direct(cid), .. }`)
//! into their callers so downstream passes (`slot-promote`, `simplify`, `join-unbox`,
//! `alloc-elide`, `dce`) can eliminate cross-function wrapper overhead and ephemeral
//! `Option`/`Result` boxes.
//!
//! Supports both:
//! - **Single-block callees**: spliced directly in place with zero CFG changes.
//! - **Small multi-block callees**: caller block is split at the call site, callee blocks are
//!   cloned with remapped IDs, and every `Term::Return` jumps to the continuation block carrying
//!   the call's results as block parameters.
//!
//! Skips recursive callees, callees using `Tail`, `PushProv`, `PopProv`, `HostCall`, or `borrows`
//! results, and caps per-callee size and per-caller instruction growth so compile time stays
//! linear in program size.

use crate::model::{
    Block, BlockId, Callee, Case, Effect, FuncId, Function, Inst, Module, Op, Range, SigId, SlotId,
    Target, Term, ValueId,
};
use crate::opt::OptLevel;

/// Maximum instructions in a callee eligible for inlining.
fn max_callee_insts(level: OptLevel) -> usize {
    match level {
        OptLevel::O0 => 0,
        OptLevel::O1 => 24,
        OptLevel::O2 => 48,
    }
}

/// Maximum basic blocks in a callee eligible for inlining.
fn max_callee_blocks(level: OptLevel) -> usize {
    match level {
        OptLevel::O0 => 0,
        OptLevel::O1 => 6,
        OptLevel::O2 => 12,
    }
}

/// Maximum instructions added to a single caller by inlining.
const MAX_CALLER_GROWTH: usize = 256;

/// Runs the inliner over every function in `module`, returning `true` if any function changed.
pub fn run(module: &mut Module, level: OptLevel) -> bool {
    let max_insts = max_callee_insts(level);
    let max_blocks = max_callee_blocks(level);
    if max_insts == 0 {
        return false;
    }

    // Precompute eligibility once per function from an immutable snapshot before rewriting.
    let n_funcs = module.functions.len();
    let eligible: Vec<bool> = (0..n_funcs)
        .map(|i| {
            is_eligible(
                FuncId(i as u32),
                &module.functions[i],
                max_insts,
                max_blocks,
            )
        })
        .collect();
    if !eligible.iter().any(|&ok| ok) {
        return false;
    }

    let mut any_changed = false;
    for caller_idx in 0..n_funcs {
        let caller_id = FuncId(caller_idx as u32);
        let mut growth = 0usize;
        let mut caller_changed = false;

        // Walk blocks in order, tracking index since multi-block inlining appends split blocks.
        let mut b_idx = 0usize;
        while b_idx < module.functions[caller_idx].blocks.len() && growth < MAX_CALLER_GROWTH {
            let range = module.functions[caller_idx].blocks[b_idx].insts.ix();
            let mut found: Option<(usize, FuncId)> = None;
            for inst_idx in range {
                if let Op::Call {
                    callee: Callee::Direct(cid),
                    ..
                } = module.functions[caller_idx].insts[inst_idx].op
                    && cid != caller_id
                    && eligible[cid.ix()]
                    && growth + module.functions[cid.ix()].insts.len() <= MAX_CALLER_GROWTH
                {
                    // Guard against mutual recursion: skip if callee already has more insts
                    // only? We only inline eligible callees whose body does not call `caller_id`.
                    if !calls_direct(&module.functions[cid.ix()], caller_id) {
                        found = Some((inst_idx, cid));
                        break;
                    }
                }
            }
            let Some((call_inst_idx, callee_id)) = found else {
                b_idx += 1;
                continue;
            };
            let callee = module.functions[callee_id.ix()].clone();
            let added = callee.insts.len();
            if inline_call(
                &mut module.functions[caller_idx],
                b_idx,
                call_inst_idx,
                &callee,
            ) {
                growth += added;
                caller_changed = true;
                // Re-scan `b_idx` so back-to-back calls (and newly spliced single-block calls)
                // are handled without skipping.
            } else {
                b_idx += 1;
            }
        }

        if caller_changed {
            super::dce::compact_values(&mut module.functions[caller_idx]);
            any_changed = true;
        }
    }

    any_changed
}

fn is_eligible(fid: FuncId, func: &Function, max_insts: usize, max_blocks: usize) -> bool {
    if func.blocks.is_empty()
        || func.blocks.len() > max_blocks
        || func.insts.len() > max_insts
        || func.borrows
    {
        return false;
    }
    // Disallow self-recursion, tail calls, host provider ops, and `SlotAddr` (to keep frame
    // layout & drop cleanup strictly sound across split blocks).
    if !func.slots.is_empty() {
        return false;
    }
    for inst in &func.insts {
        match inst.op {
            Op::PushProv { .. } | Op::PopProv | Op::HostCall { .. } | Op::SlotAddr(_) => {
                return false;
            }
            Op::Call {
                callee: Callee::Direct(cid),
                ..
            } if cid == fid => return false,
            _ => {}
        }
    }
    for block in &func.blocks {
        if matches!(block.term, Term::Tail { .. }) {
            return false;
        }
    }
    // Callee must have at least one Return terminator so result types match the call.
    func.blocks
        .iter()
        .any(|b| matches!(b.term, Term::Return(_)))
}

fn calls_direct(func: &Function, target: FuncId) -> bool {
    func.insts.iter().any(|inst| {
        matches!(
            inst.op,
            Op::Call {
                callee: Callee::Direct(cid),
                ..
            } if cid == target
        )
    })
}

/// Clones `callee`'s instructions (and blocks if multi-block) into `caller` at
/// `(block_idx, call_inst_idx)`. Returns `true` if the rewrite succeeded.
fn inline_call(
    caller: &mut Function,
    block_idx: usize,
    call_inst_idx: usize,
    callee: &Function,
) -> bool {
    let call_inst = caller.insts[call_inst_idx];
    let Op::Call { args, .. } = call_inst.op else {
        return false;
    };
    let call_args: Vec<ValueId> = caller.lists[args.ix()].to_vec();
    let call_results: Vec<ValueId> = caller.lists[call_inst.results.ix()].to_vec();
    let callee_params = callee.params();
    if call_args.len() != callee_params.len() || call_results.len() != callee.results.len() {
        return false;
    }

    // Check callee return arity matches call results.
    for block in &callee.blocks {
        if let Term::Return(r) = block.term
            && r.count() != call_results.len()
        {
            return false;
        }
    }

    // Copy callee's sigs & aliases with offsets.
    let sig_base = caller.sigs.len() as u32;
    caller.sigs.extend(callee.sigs.iter().cloned());
    let alias_base = caller.aliases.len() as u32;
    caller.aliases.extend_from_slice(&callee.aliases);

    // Map callee ValueIds to caller ValueIds (entry params map directly to `call_args`).
    let mut val_map: Vec<ValueId> = vec![ValueId(u32::MAX); callee.values.len()];
    for (k, &p) in callee_params.iter().enumerate() {
        val_map[p.ix()] = call_args[k];
    }
    for (i, def) in callee.values.iter().enumerate() {
        if val_map[i] == ValueId(u32::MAX) {
            let new_id = ValueId(caller.values.len() as u32);
            caller.values.push(*def);
            val_map[i] = new_id;
        }
    }

    // Fast path: single-block callee spliced straight into `block_idx`!
    if callee.blocks.len() == 1 {
        let c_block = &callee.blocks[0];
        let Term::Return(ret_range) = c_block.term else {
            return false;
        };
        let ret_vals: Vec<ValueId> = callee.lists[ret_range.ix()]
            .iter()
            .map(|v| val_map[v.ix()])
            .collect();

        let mut spliced: Vec<Inst> = Vec::with_capacity(callee.insts.len());
        for inst in &callee.insts[c_block.insts.ix()] {
            spliced.push(clone_inst(
                caller, callee, inst, &val_map, sig_base, alias_base,
            ));
        }

        // Replace every use of `call_results[k]` with `ret_vals[k]`.
        let mut remap: Vec<ValueId> = (0..caller.values.len())
            .map(|i| ValueId(i as u32))
            .collect();
        for (k, &res) in call_results.iter().enumerate() {
            remap[res.ix()] = ret_vals[k];
        }

        // Rebuild `caller.insts`, splicing `spliced` in place of `call_inst_idx`.
        let mut new_insts = Vec::with_capacity(caller.insts.len() + spliced.len());
        for b in 0..caller.blocks.len() {
            let start = new_insts.len() as u32;
            for idx in caller.blocks[b].insts.ix() {
                if idx == call_inst_idx {
                    new_insts.extend(spliced.iter().copied());
                } else {
                    new_insts.push(caller.insts[idx]);
                }
            }
            let len = new_insts.len() as u32 - start;
            caller.blocks[b].insts = Range { start, len };
        }
        caller.insts = new_insts;
        apply_remap(caller, &remap);
        return true;
    }

    // Multi-block callee: split `block_idx` at `call_inst_idx` into prefix + continuation block.
    // The continuation block receives `call_results` as its block parameters.
    let cont_id = BlockId(caller.blocks.len() as u32);
    let orig_range = caller.blocks[block_idx].insts.ix();
    let orig_term = caller.blocks[block_idx].term;
    let orig_term_span = caller.blocks[block_idx].term_span;
    let orig_name = caller.blocks[block_idx].name;

    let cont_params_start = caller.lists.len() as u32;
    caller.lists.extend_from_slice(&call_results);
    let cont_params = Range {
        start: cont_params_start,
        len: call_results.len() as u32,
    };

    // Clone callee blocks after `cont_id`.
    let callee_block_base = (caller.blocks.len() + 1) as u32;
    let mut new_insts = Vec::with_capacity(caller.insts.len() + callee.insts.len());

    // Keep all existing blocks' instructions up to `block_idx`, splitting `block_idx`.
    let mut prefix_range = Range::default();
    let mut suffix_insts: Vec<Inst> = Vec::new();
    for b in 0..caller.blocks.len() {
        let start = new_insts.len() as u32;
        if b == block_idx {
            for idx in orig_range.clone() {
                if idx < call_inst_idx {
                    new_insts.push(caller.insts[idx]);
                } else if idx > call_inst_idx {
                    suffix_insts.push(caller.insts[idx]);
                }
            }
            let len = new_insts.len() as u32 - start;
            prefix_range = Range { start, len };
            caller.blocks[b].insts = prefix_range;
        } else {
            for idx in caller.blocks[b].insts.ix() {
                new_insts.push(caller.insts[idx]);
            }
            let len = new_insts.len() as u32 - start;
            caller.blocks[b].insts = Range { start, len };
        }
    }
    let _ = prefix_range;

    // Emit continuation block holding `suffix_insts` and original terminator.
    let cont_start = new_insts.len() as u32;
    new_insts.extend(suffix_insts);
    let cont_len = new_insts.len() as u32 - cont_start;
    caller.blocks.push(Block {
        name: orig_name,
        params: cont_params,
        insts: Range {
            start: cont_start,
            len: cont_len,
        },
        term: orig_term,
        term_span: orig_term_span,
    });

    // Prefix block jumps unconditionally to the cloned callee entry block.
    caller.blocks[block_idx].term = Term::Jump(Target {
        block: BlockId(callee_block_base),
        args: Range::default(),
    });
    caller.blocks[block_idx].term_span = call_inst.span;

    // Clone every callee block with remapped IDs, rewriting `Return` -> `Jump(cont_id, vals)`.
    let map_block = |bid: BlockId| BlockId(callee_block_base + bid.0);
    let map_list = |caller: &mut Function, range: Range| -> Range {
        let start = caller.lists.len() as u32;
        for &v in &callee.lists[range.ix()] {
            caller.lists.push(val_map[v.ix()]);
        }
        Range {
            start,
            len: range.len,
        }
    };
    let map_target = |caller: &mut Function, t: Target| Target {
        block: map_block(t.block),
        args: map_list(caller, t.args),
    };

    for (cb_idx, cb) in callee.blocks.iter().enumerate() {
        let params = if cb_idx == 0 {
            Range::default()
        } else {
            map_list(caller, cb.params)
        };
        let start = new_insts.len() as u32;
        for inst in &callee.insts[cb.insts.ix()] {
            new_insts.push(clone_inst(
                caller, callee, inst, &val_map, sig_base, alias_base,
            ));
        }
        let len = new_insts.len() as u32 - start;
        let term = match cb.term {
            Term::Jump(t) => Term::Jump(map_target(caller, t)),
            Term::Branch {
                cond,
                then,
                otherwise,
            } => Term::Branch {
                cond: val_map[cond.ix()],
                then: map_target(caller, then),
                otherwise: map_target(caller, otherwise),
            },
            Term::Switch {
                sel,
                cases,
                default,
            } => {
                let c_start = caller.cases.len() as u32;
                for case in &callee.cases[cases.ix()] {
                    let target = map_target(caller, case.target);
                    caller.cases.push(Case {
                        key: case.key,
                        target,
                    });
                }
                let cases_range = Range {
                    start: c_start,
                    len: cases.len,
                };
                Term::Switch {
                    sel: val_map[sel.ix()],
                    cases: cases_range,
                    default: map_target(caller, default),
                }
            }
            Term::Return(vals) => Term::Jump(Target {
                block: cont_id,
                args: map_list(caller, vals),
            }),
            Term::Tail { .. } => unreachable!("eligible callee has no Tail"),
            Term::Unreachable => Term::Unreachable,
        };
        caller.blocks.push(Block {
            name: orig_name,
            params,
            insts: Range { start, len },
            term,
            term_span: cb.term_span,
        });
    }

    caller.insts = new_insts;
    true
}

fn clone_inst(
    caller: &mut Function,
    callee: &Function,
    inst: &Inst,
    val_map: &[ValueId],
    sig_base: u32,
    alias_base: u32,
) -> Inst {
    let r_start = caller.lists.len() as u32;
    for &v in &callee.lists[inst.results.ix()] {
        caller.lists.push(val_map[v.ix()]);
    }
    let results = Range {
        start: r_start,
        len: inst.results.len,
    };
    let copy_list = |caller: &mut Function, range: Range| -> Range {
        let start = caller.lists.len() as u32;
        for &v in &callee.lists[range.ix()] {
            caller.lists.push(val_map[v.ix()]);
        }
        Range {
            start,
            len: range.len,
        }
    };
    let op = match inst.op {
        Op::Const { ty, bits } => Op::Const { ty, bits },
        Op::FuncAddr(f) => Op::FuncAddr(f),
        Op::Bin { op, a, b } => Op::Bin {
            op,
            a: val_map[a.ix()],
            b: val_map[b.ix()],
        },
        Op::Ovf { op, a, b } => Op::Ovf {
            op,
            a: val_map[a.ix()],
            b: val_map[b.ix()],
        },
        Op::Un { op, a } => Op::Un {
            op,
            a: val_map[a.ix()],
        },
        Op::PtrAdd { p, n } => Op::PtrAdd {
            p: val_map[p.ix()],
            n: val_map[n.ix()],
        },
        Op::SlotAddr(s) => Op::SlotAddr(SlotId(s.0)),
        Op::Load {
            width,
            base,
            offset,
            alias,
        } => Op::Load {
            width,
            base: val_map[base.ix()],
            offset,
            alias,
        },
        Op::Store {
            width,
            base,
            offset,
            alias,
            value,
        } => Op::Store {
            width,
            base: val_map[base.ix()],
            offset,
            alias,
            value: val_map[value.ix()],
        },
        Op::Alloc(l) => Op::Alloc(l),
        Op::Free(v) => Op::Free(val_map[v.ix()]),
        Op::Retain(v) => Op::Retain(val_map[v.ix()]),
        Op::Cow(v) => Op::Cow(val_map[v.ix()]),
        Op::Reuse { value, layout } => Op::Reuse {
            value: val_map[value.ix()],
            layout,
        },
        Op::Release { value, drop } => Op::Release {
            value: val_map[value.ix()],
            drop,
        },
        Op::Call {
            callee: c,
            args,
            effect,
        } => {
            let new_callee = match c {
                Callee::Direct(f) => Callee::Direct(f),
                Callee::Indirect { value, sig } => Callee::Indirect {
                    value: val_map[value.ix()],
                    sig: SigId(sig_base + sig.0),
                },
            };
            let new_effect = match effect {
                Effect::Pure => Effect::Pure,
                Effect::Host => Effect::Host,
                Effect::Reads(r) => Effect::Reads(Range {
                    start: alias_base + r.start,
                    len: r.len,
                }),
                Effect::Writes(r) => Effect::Writes(Range {
                    start: alias_base + r.start,
                    len: r.len,
                }),
            };
            Op::Call {
                callee: new_callee,
                args: copy_list(caller, args),
                effect: new_effect,
            }
        }
        Op::Intrinsic { id, args } => Op::Intrinsic {
            id,
            args: copy_list(caller, args),
        },
        Op::PushProv { .. } | Op::PopProv | Op::HostCall { .. } => {
            unreachable!("eligible callee has no host provider ops")
        }
        Op::MakeClosure { func, captures } => Op::MakeClosure {
            func,
            captures: copy_list(caller, captures),
        },
        Op::CallClo { callee, args } => Op::CallClo {
            callee: val_map[callee.ix()],
            args: copy_list(caller, args),
        },
    };
    Inst {
        op,
        results,
        span: inst.span,
    }
}

fn apply_remap(func: &mut Function, remap: &[ValueId]) {
    super::dce::remap_lists(func, remap);
    for inst in &mut func.insts {
        super::dce::remap_op(&mut inst.op, remap);
    }
    for block in &mut func.blocks {
        match &mut block.term {
            Term::Branch { cond, .. } => *cond = remap[cond.ix()],
            Term::Switch { sel, .. } => *sel = remap[sel.ix()],
            Term::Jump(_) | Term::Return(_) | Term::Tail { .. } | Term::Unreachable => {}
        }
    }
}
