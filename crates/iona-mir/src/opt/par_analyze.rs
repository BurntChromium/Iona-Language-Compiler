//! Linear analysis for finding independent, commuting call pairs eligible for fork-join
//! parallelism.
//!
//! This slice performs *discovery only* (no IR rewriting). It leaves explicit policy hooks
//! ([`ParPolicy`]) for future front-end hints (`@hint[NoOptimize]`, sequential hints),
//! `Secret[T]` opt-outs, `hint.black_box`, and the static cost model.
//!
//! Runs in O(blocks + instructions + values) time per function using a generation-stamped
//! data-dependency vector (no quadratic pairwise scanning).

use crate::model::{BlockId, Callee, Effect, FuncId, Function, Inst, Op};

/// Policy hooks restricting automatic parallelism for a candidate call or enclosing function.
///
/// Until the front end lowers hints, `Secret[T]`, and the cost model into MIR metadata, callers
/// pass [`ParPolicy::default()`] (permissive) or supply custom restrictions through
/// [`find_pairs_with_policy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParPolicy {
    /// Set when the enclosing function carries `@hint[NoOptimize]` or an explicit sequential hint.
    pub fn_forbids_parallel: bool,
    /// Set when a callee is opaque (`hint.black_box`, `NoOptimize`, FFI, or host wrapper).
    pub callee_is_opaque: bool,
    /// Set when any argument or result involves `Secret[T]` (hard opt-out for timing safety).
    pub touches_secret: bool,
    /// Set by the future static cost model when the callee is expected to amortize fork overhead.
    pub meets_cost_threshold: bool,
}

impl Default for ParPolicy {
    fn default() -> Self {
        Self {
            fn_forbids_parallel: false,
            callee_is_opaque: false,
            touches_secret: false,
            meets_cost_threshold: true,
        }
    }
}

impl ParPolicy {
    /// Whether this policy permits automatic parallelization of the candidate call.
    pub fn allows_parallel(self) -> bool {
        !self.fn_forbids_parallel
            && !self.callee_is_opaque
            && !self.touches_secret
            && self.meets_cost_threshold
    }
}

/// A pair of independent, commuting direct calls in the same basic block.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParPair {
    pub block: BlockId,
    /// Instruction index of the earlier call in `Function::insts`.
    pub left: usize,
    /// Instruction index of the later call in `Function::insts`.
    pub right: usize,
    pub left_callee: FuncId,
    pub right_callee: FuncId,
}

/// Finds independent, effect-free direct call pairs using the default permissive [`ParPolicy`].
pub fn find_pairs(func: &Function) -> Vec<ParPair> {
    find_pairs_with_policy(func, |_, _, _| ParPolicy::default())
}

/// Finds independent, effect-free direct call pairs in `func`, consulting `policy_of` for each
/// candidate direct call `(callee, inst_idx, inst)`.
pub fn find_pairs_with_policy(
    func: &Function,
    mut policy_of: impl FnMut(FuncId, usize, &Inst) -> ParPolicy,
) -> Vec<ParPair> {
    let n_vals = func.values.len();
    if func.insts.is_empty() || n_vals == 0 {
        return Vec::new();
    }

    // `dep[v] == tag` means value `v` transitively depends on the currently open `left` call
    // tagged with `tag`. Incrementing `tag` per candidate avoids clearing the whole vector.
    let mut dep = vec![0u32; n_vals];
    let mut tag: u32 = 0;
    let mut pairs = Vec::new();
    let mut scratch = Vec::new();

    for (b_idx, block) in func.blocks.iter().enumerate() {
        let mut left: Option<(usize, FuncId, u32)> = None;

        for inst_idx in block.insts.ix() {
            let inst = func.insts[inst_idx];
            match inst.op {
                Op::Call {
                    callee: Callee::Direct(fid),
                    args,
                    effect: Effect::Pure,
                } => {
                    if !policy_of(fid, inst_idx, &inst).allows_parallel() {
                        // A restricted/opaque/secret call acts as an ordering barrier.
                        left = None;
                        continue;
                    }
                    if let Some((left_idx, left_fid, left_tag)) = left {
                        let depends = func.lists[args.ix()]
                            .iter()
                            .any(|v| dep[v.ix()] == left_tag);
                        if !depends {
                            pairs.push(ParPair {
                                block: BlockId(b_idx as u32),
                                left: left_idx,
                                right: inst_idx,
                                left_callee: left_fid,
                                right_callee: fid,
                            });
                            left = None;
                            continue;
                        }
                    }
                    tag = tag.wrapping_add(1);
                    if tag == 0 {
                        dep.fill(0);
                        tag = 1;
                    }
                    for &res in &func.lists[inst.results.ix()] {
                        dep[res.ix()] = tag;
                    }
                    left = Some((inst_idx, fid, tag));
                }
                // Effectful calls, memory writes, RC ops that may drop/observe, host/provider ops,
                // and indirect calls break commutation assumptions and close the open pair.
                Op::Call { .. }
                | Op::CallClo { .. }
                | Op::Intrinsic { .. }
                | Op::HostCall { .. }
                | Op::PushProv { .. }
                | Op::PopProv
                | Op::Store { .. }
                | Op::Free(_)
                | Op::Release { .. }
                | Op::Cow(_)
                | Op::Reuse { .. } => {
                    left = None;
                }
                // Pure scalar/address/load ops may forward a dependency from `left`.
                _ => {
                    if let Some((_, _, left_tag)) = left {
                        scratch.clear();
                        crate::model::inst_operands(func, &inst.op, &mut scratch);
                        if scratch.iter().any(|v| dep[v.ix()] == left_tag) {
                            for &res in &func.lists[inst.results.ix()] {
                                dep[res.ix()] = left_tag;
                            }
                        }
                    }
                }
            }
        }
    }

    pairs
}
