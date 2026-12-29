//! Register planning: positions, live intervals and linear-scan allocation.
//!
//! **Positions.** Blocks are numbered in reverse postorder. A block takes a header position, one
//! position per instruction, and a terminator position. Positions are doubled so a use reads at
//! `2p` and a definition writes at `2p + 1`; a block's live-in region starts at `2h + 1` and its
//! live-out region ends at `2t + 1`.
//!
//! **Intervals.** Each value gets one interval `[start, end]`: the convex hull of its definition,
//! every use, and the end of any outermost loop containing a use but not the definition (via
//! `cfg.loops.live_across_rpo`). No per-block liveness bitset is computed. Reverse postorder makes
//! every live point lie between the definition and the maximum the hull records.
//!
//! **Allocation.** Linear scan over the intervals in start order, with the lowest free register
//! first and no splitting. When no register is free, the interval that ends last is spilled,
//! which gives it a stack slot for its whole life. The pool is `[n + 4, 256 - W)`, where `n` is
//! the parameter count (the registers `n .. n + 4` are the emitter's scratch registers, and `W`
//! is the widest call window). Above the pool sit the call windows, so no live value is ever
//! inside a window.
//!
//! **Call windows.** A call's window starts just above every register that holds a value live
//! across the call, so the callee's frame, which starts at the window, clobbers nothing live.
//! The window of each call is computed during the sweep, from the values alive across it.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use crate::cfg::Cfg;
use crate::model::{Callee, Function, Op, Term, inst_operands};

/// Where a value lives for its whole life: a register of the frame, or a stack slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Loc {
    Reg(u8),
    /// A slot of the unit's function, by its index in the slot list.
    Mem(u32),
}

/// The registers the emitter needs before the allocator's pool: scratch registers.
pub const SCRATCH: usize = iona_base::limits::SCRATCH_REGISTERS;

/// The plan for one function: where each value lives, the window of each call, and the frame.
#[derive(Clone, Debug)]
pub struct Plan {
    /// The location of each value.
    pub loc: Vec<Loc>,
    /// The window base of each instruction that is a call or an intrinsic, by the instruction's
    /// index in the function's instruction array. Other instructions have zero.
    pub window: Vec<u8>,
    /// The number of spilled values, whose slots follow the function's own slots.
    pub spills: u32,
    /// The number of registers the frame needs.
    pub regs: usize,
}

/// The first register of the pool and the first register of the windows, for a function with
/// `params` parameters.
pub fn pool_base(params: usize) -> usize {
    params + SCRATCH
}

/// Plans the registers of one function.
pub fn plan(func: &Function, cfg: &Cfg) -> Plan {
    let nb = func.blocks.len();
    let nv = func.values.len();
    let params = func.params().len();
    let lo = pool_base(params);

    // Positions, in reverse postorder.
    let mut header = vec![0u32; nb];
    let mut term = vec![0u32; nb];
    let mut counter = 0u32;
    for &b in &cfg.rpo {
        let block = &func.blocks[b.ix()];
        header[b.ix()] = counter;
        counter += 1 + block.insts.len;
        term[b.ix()] = counter;
        counter += 1;
    }

    // Definition positions (doubled), and the uses of each value with their block and position.
    let mut def_block = vec![u32::MAX; nv];
    let mut def_pos2 = vec![0u32; nv];
    for &b in &cfg.rpo {
        let block = &func.blocks[b.ix()];
        for &p in func.list(block.params) {
            def_block[p.ix()] = b.0;
            def_pos2[p.ix()] = 2 * header[b.ix()] + 1;
        }
        for (k, inst) in func.block_insts(b).iter().enumerate() {
            let pos = header[b.ix()] + 1 + k as u32;
            for &r in func.list(inst.results) {
                def_block[r.ix()] = b.0;
                def_pos2[r.ix()] = 2 * pos + 1;
            }
        }
    }

    let mut use_count = vec![0u32; nv + 1];
    let mut use_entries: Vec<(u32, u32, u32)> = Vec::new();
    let mut operands = Vec::new();
    for &b in &cfg.rpo {
        let block = &func.blocks[b.ix()];
        for (k, inst) in func.block_insts(b).iter().enumerate() {
            let pos2 = 2 * (header[b.ix()] + 1 + k as u32);
            operands.clear();
            inst_operands(func, &inst.op, &mut operands);
            for &v in &operands {
                use_entries.push((v.0, b.0, pos2));
            }
        }
        operands.clear();
        term_operands(func, &block.term, &mut operands);
        for &v in &operands {
            use_entries.push((v.0, b.0, 2 * term[b.ix()]));
        }
    }
    for &(v, _, _) in &use_entries {
        use_count[v as usize + 1] += 1;
    }
    for i in 0..nv {
        use_count[i + 1] += use_count[i];
    }
    let mut fill = use_count.clone();
    let mut uses = vec![(0u32, 0u32); use_entries.len()];
    for &(v, b, p2) in &use_entries {
        uses[fill[v as usize] as usize] = (b, p2);
        fill[v as usize] += 1;
    }
    drop(use_entries);

    // Intervals: the hull of the definition, every use, and, for a use in a loop that does not
    // contain the definition, the end of the outermost such loop: the value is carried around
    // that loop. No per-block liveness is computed.
    let mut start = vec![0u32; nv];
    let mut end = vec![0u32; nv];
    // A hull must reach the last block of every loop the value is live across, even one laid
    // out after a use (see `Loops::live_across_rpo`).
    let across = cfg.loops.live_across_rpo(cfg);
    for v in 0..nv {
        let s2 = def_pos2[v];
        let mut e = s2;
        for &(_, p2) in &uses[use_count[v] as usize..use_count[v + 1] as usize] {
            e = e.max(p2);
        }
        let pos = across[def_block[v] as usize];
        if pos > 0 {
            let last = cfg.rpo[pos as usize];
            e = e.max(2 * term[last.ix()] + 1);
        }
        start[v] = s2;
        end[v] = e;
    }
    drop(uses);

    // The calls, in position order: each with its position and its instruction index.
    let mut calls: Vec<(u32, u32)> = Vec::new();
    let mut window_width = 0usize;
    for &b in &cfg.rpo {
        let block = &func.blocks[b.ix()];
        for (k, inst) in func.block_insts(b).iter().enumerate() {
            let index = block.insts.start + k as u32;
            match inst.op {
                Op::Call { .. }
                | Op::Intrinsic { .. }
                | Op::HostCall { .. }
                | Op::MakeClosure { .. }
                | Op::CallClo { .. } => {
                    window_width = window_width.max(inst.window_width());
                    calls.push((2 * (header[b.ix()] + 1 + k as u32), index));
                }
                _ => {}
            }
        }
    }
    let hi = iona_base::limits::FRAME_REGISTERS
        .saturating_sub(window_width)
        .max(lo);

    // Linear scan.
    let mut order: Vec<u32> = (0..nv as u32).collect();
    order.sort_unstable_by_key(|&v| (start[v as usize], v));
    let mut loc = vec![Loc::Mem(u32::MAX); nv];
    let mut reg_of = vec![0u8; nv];
    let mut window = vec![0u8; func.insts.len()];
    let mut free: BinaryHeap<Reverse<u8>> = (lo..hi).map(|r| Reverse(r as u8)).collect();
    let mut active: BTreeSet<(u32, u32)> = BTreeSet::new();
    let mut live: BinaryHeap<Reverse<(u32, u8, u32)>> = BinaryHeap::new();
    let mut live_count: BTreeMap<u8, u32> = BTreeMap::new();
    let mut spilled = vec![false; nv];
    let mut next_call = 0usize;
    let mut regs_used = lo;

    let process_call = |next_call: &mut usize,
                        live: &mut BinaryHeap<Reverse<(u32, u8, u32)>>,
                        live_count: &mut BTreeMap<u8, u32>,
                        spilled: &[bool],
                        window: &mut [u8]| {
        let (pos2, index) = calls[*next_call];
        while let Some(&Reverse((e, r, u))) = live.peek() {
            if spilled[u as usize] {
                live.pop();
                continue;
            }
            if e >= pos2 + 2 {
                break;
            }
            live.pop();
            let count = live_count.get_mut(&r).expect("a live register is counted");
            *count -= 1;
            if *count == 0 {
                live_count.remove(&r);
            }
        }
        let above = live_count
            .keys()
            .next_back()
            .map_or(lo, |&r| r as usize + 1);
        window[index as usize] = above.max(lo) as u8;
        *next_call += 1;
    };

    for &v in &order {
        let s = start[v as usize];
        while next_call < calls.len() && calls[next_call].0 < s {
            process_call(
                &mut next_call,
                &mut live,
                &mut live_count,
                &spilled,
                &mut window,
            );
        }
        while let Some(&(e, u)) = active.first() {
            if e >= s {
                break;
            }
            active.pop_first();
            free.push(Reverse(reg_of[u as usize]));
        }
        let e = end[v as usize];
        let assign = |r: u8,
                      active: &mut BTreeSet<(u32, u32)>,
                      live: &mut BinaryHeap<Reverse<(u32, u8, u32)>>,
                      live_count: &mut BTreeMap<u8, u32>,
                      reg_of: &mut Vec<u8>,
                      loc: &mut Vec<Loc>| {
            reg_of[v as usize] = r;
            loc[v as usize] = Loc::Reg(r);
            active.insert((e, v));
            live.push(Reverse((e, r, v)));
            *live_count.entry(r).or_insert(0) += 1;
        };
        if let Some(Reverse(r)) = free.pop() {
            assign(
                r,
                &mut active,
                &mut live,
                &mut live_count,
                &mut reg_of,
                &mut loc,
            );
            regs_used = regs_used.max(r as usize + 1);
        } else if let Some(&(ce, c)) = active.last().filter(|&&(ce, _)| ce > e) {
            // The interval that ends last gives up its register and lives in a slot.
            active.remove(&(ce, c));
            let r = reg_of[c as usize];
            loc[c as usize] = Loc::Mem(u32::MAX);
            spilled[c as usize] = true;
            // Drop the evicted interval's register count immediately so later calls do not stay
            // pinned above it; its stale entry in `live` is skipped via `spilled` when popped.
            let count = live_count.get_mut(&r).expect("a live register is counted");
            *count -= 1;
            if *count == 0 {
                live_count.remove(&r);
            }
            assign(
                r,
                &mut active,
                &mut live,
                &mut live_count,
                &mut reg_of,
                &mut loc,
            );
        } else {
            loc[v as usize] = Loc::Mem(u32::MAX);
            spilled[v as usize] = true;
        }
    }
    while next_call < calls.len() {
        process_call(
            &mut next_call,
            &mut live,
            &mut live_count,
            &spilled,
            &mut window,
        );
    }

    // Spill slots follow the function's own slots; expired slots are reused across non-overlapping
    // spilled intervals in start order.
    let mut spills = 0u32;
    let slot_count = func.slots.len() as u32;
    let mut active_spills: BinaryHeap<Reverse<(u32, u32)>> = BinaryHeap::new();
    let mut free_spills: Vec<u32> = Vec::new();
    for &v in &order {
        if !matches!(loc[v as usize], Loc::Mem(_)) {
            continue;
        }
        let s = start[v as usize];
        while let Some(&Reverse((se, slot))) = active_spills.peek() {
            if se >= s {
                break;
            }
            active_spills.pop();
            free_spills.push(slot);
        }
        let slot = match free_spills.pop() {
            Some(reused) => reused,
            None => {
                let fresh = spills;
                spills += 1;
                fresh
            }
        };
        loc[v as usize] = Loc::Mem(slot_count + slot);
        active_spills.push(Reverse((end[v as usize], slot)));
    }

    // The frame: the pool, the scratch registers, and the widest window or return and tail
    // argument list.
    let mut regs = lo.max(regs_used);
    for &b in &cfg.rpo {
        let block = &func.blocks[b.ix()];
        match block.term {
            Term::Return(values) => regs = regs.max(lo + values.count()),
            // A tail call always names its base register, even with no arguments.
            Term::Tail { args, .. } => regs = regs.max(lo + args.count().max(1)),
            _ => {}
        }
    }
    for (index, inst) in func.insts.iter().enumerate() {
        if let Op::Call { .. }
        | Op::Intrinsic { .. }
        | Op::HostCall { .. }
        | Op::MakeClosure { .. }
        | Op::CallClo { .. } = inst.op
        {
            regs = regs.max(window[index] as usize + inst.window_width());
        }
    }
    Plan {
        loc,
        window,
        spills,
        regs,
    }
}

/// Pushes the operands of a terminator onto `out`.
pub fn term_operands(func: &Function, term: &Term, out: &mut Vec<crate::model::ValueId>) {
    match *term {
        Term::Jump(t) => out.extend_from_slice(func.list(t.args)),
        Term::Branch {
            cond,
            then,
            otherwise,
        } => {
            out.push(cond);
            out.extend_from_slice(func.list(then.args));
            out.extend_from_slice(func.list(otherwise.args));
        }
        Term::Switch {
            sel,
            cases,
            default,
        } => {
            out.push(sel);
            for case in &func.cases[cases.ix()] {
                out.extend_from_slice(func.list(case.target.args));
            }
            out.extend_from_slice(func.list(default.args));
        }
        Term::Return(values) => out.extend_from_slice(func.list(values)),
        Term::Tail { callee, args } => {
            if let Callee::Indirect { value: v, .. } = callee {
                out.push(v);
            }
            out.extend_from_slice(func.list(args));
        }
        Term::Unreachable => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cfg::Cfg;
    use crate::parse::parse;
    use crate::verify::verify;

    /// Returns a function with two non-overlapping waves of `n` simultaneously live values that
    /// force spilling in each wave, plus calls between/after them.
    fn two_spill_waves(n: usize) -> String {
        let mut src = String::from(
            "module waves\nentry main main\nfn leaf(%x: i64) -> (i64) {\n  ^entry():\n    return %x\n}\nfn main() -> (i64) {\n  ^entry():\n",
        );
        // Wave 1: n values all live until the sum.
        for i in 0..n {
            src.push_str(&format!("    %a{i} = const i64 {};\n", i + 1));
        }
        src.push_str("    %sa0 = add %a0, %a1;\n");
        for i in 2..n {
            src.push_str(&format!("    %sa{} = add %sa{}, %a{i};\n", i - 1, i - 2));
        }
        src.push_str(&format!("    %r1 = call leaf(%sa{});\n", n - 2));
        // Wave 2: another n values live only after wave 1 is dead.
        for i in 0..n {
            src.push_str(&format!("    %b{i} = const i64 {};\n", i + 10));
        }
        src.push_str("    %sb0 = add %b0, %b1;\n");
        for i in 2..n {
            src.push_str(&format!("    %sb{} = add %sb{}, %b{i};\n", i - 1, i - 2));
        }
        src.push_str(&format!("    %r2 = call leaf(%sb{});\n", n - 2));
        src.push_str("    %tot = add %r1, %r2;\n    return %tot\n}\n");
        src
    }

    #[test]
    fn spilled_long_interval_does_not_inflate_later_call_window() {
        // Fill the register pool (256 - 4 scratch - 1 window = 251) so the highest-numbered
        // register is assigned to a long-lived value `%v{last}`, then trigger a spill of that
        // interval by a short-lived `%short`. After all other values die, call `leaf` while
        // `%v{last}` is still live (in memory). With the stale `live_count` bug, the call window
        // stays pinned above the spilled register even though no live value resides in it.
        let pool = iona_base::limits::FRAME_REGISTERS - SCRATCH - 1;
        let last = pool - 1;
        let mut src = String::from(
            "module spill_window\nentry main main\n\
             fn leaf(%x: i64) -> (i64) {\n  ^entry():\n    return %x\n}\n\
             fn main() -> (i64) {\n  ^entry():\n",
        );
        // %v0..%v{last-1} end right at the sum before the call; %v{last} lives past the call.
        for i in 0..pool {
            src.push_str(&format!("    %v{i} = const i64 {i};\n"));
        }
        // Trigger a spill: `%short` ends before the call, while `%v{last}` ends after the call,
        // so `%v{last}` (assigned the highest register `pool_base + pool - 1`) is evicted.
        src.push_str("    %short = const i64 999;\n");
        src.push_str("    %use_short = add %short, %short;\n");
        // Consume all %v0..%v{last-1} before the call so no register >= pool_base + 1 is live.
        src.push_str("    %s0 = add %v0, %v1;\n");
        for i in 2..last {
            src.push_str(&format!("    %s{} = add %s{}, %v{i};\n", i - 1, i - 2));
        }
        src.push_str(&format!("    %pre = add %s{}, %use_short;\n", last - 2));
        src.push_str("    %c1 = call leaf(%pre);\n");
        // Use `%v{last}` after the call so it stays live across the call (in its spill slot).
        src.push_str(&format!(
            "    %out = add %c1, %v{last};\n    return %out\n}}\n"
        ));

        let module = parse("spill_window.mir", &src).unwrap();
        let verified = verify(module).unwrap();
        let main = &verified.module.functions[1];
        let cfg = Cfg::build(main);
        let p = plan(main, &cfg);

        assert!(p.spills >= 1, "expected at least one spill");
        let call_idx = main
            .insts
            .iter()
            .position(|inst| matches!(inst.op, Op::Call { .. }))
            .unwrap();
        // At the call, only `%pre` (1 register) is live in a register, so the window must not
        // sit at the top of the pool (`pool_base + pool`).
        let lo = pool_base(main.params().len());
        assert!(
            (p.window[call_idx] as usize) < lo + pool,
            "call window {} was inflated to the top of the pool ({}) by a spilled interval",
            p.window[call_idx],
            lo + pool
        );
    }

    #[test]
    fn spill_slots_are_reused_across_non_overlapping_waves() {
        let one_wave = {
            let src = two_spill_waves(280);
            let module = parse("waves.mir", &src).unwrap();
            let verified = verify(module).unwrap();
            let main = &verified.module.functions[1];
            let cfg = Cfg::build(main);
            plan(main, &cfg)
        };
        assert!(one_wave.spills > 0);
        // Without reuse, two waves of 280 values spill ~60 slots; with reuse, peak spills
        // stay around one wave (~30-35 slots), strictly less than 1.5x one wave's excess.
        let pool = iona_base::limits::FRAME_REGISTERS - SCRATCH - 1;
        let single_wave_excess = 280 - pool;
        assert!(
            (one_wave.spills as usize) <= single_wave_excess + 8,
            "expected spill slots to be reused across waves, got {} spills (excess ~{})",
            one_wave.spills,
            single_wave_excess
        );
    }
}
