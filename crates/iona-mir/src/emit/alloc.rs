//! Register planning: positions, live intervals and linear-scan allocation.
//!
//! **Positions.** Blocks are numbered in reverse postorder. A block takes a header position, one
//! position per instruction, and a terminator position. Positions are doubled so a use reads at
//! `2p` and a definition writes at `2p + 1`; a block's live-in region starts at `2h + 1` and its
//! live-out region ends at `2t + 1`.
//!
//! **Intervals.** Each value gets one interval `[start, end]`: its definition to the last point
//! it is live, as a convex hull. Liveness is found the way the design allows, by a backward walk
//! from each use through the predecessors, stopping at the definition. A block is visited once
//! per value, so the cost is the number of (value, block) pairs where the value is live, not
//! the product of blocks and values. Reverse postorder makes every live point lie between the
//! definition and the maximum the walk records.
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
use crate::model::{BlockId, Callee, Function, Op, Term};

/// Where a value lives for its whole life: a register of the frame, or a stack slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Loc {
    Reg(u8),
    /// A slot of the unit's function, by its index in the slot list.
    Mem(u32),
}

/// The registers the emitter needs before the allocator's pool: scratch registers.
pub const SCRATCH: usize = 4;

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
        counter += 1 + block.insts.len as u32;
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

    // Intervals: the convex hull of the definition, the uses, and the blocks where the value is
    // live. A block is marked once per value, with the value's index plus one as the stamp.
    let mut start = vec![0u32; nv];
    let mut end = vec![0u32; nv];
    let mut stamp = vec![0u32; nb];
    let mut stack: Vec<u32> = Vec::new();
    for v in 0..nv {
        let d = def_block[v];
        let s2 = def_pos2[v];
        let mut e = s2;
        let mark = v as u32 + 1;
        for &(b, p2) in &uses[use_count[v] as usize..use_count[v + 1] as usize] {
            e = e.max(p2);
            if b != d && stamp[b as usize] != mark {
                stamp[b as usize] = mark;
                e = e.max(2 * header[b as usize] + 1);
                stack.push(b);
            }
        }
        while let Some(b) = stack.pop() {
            for &p in cfg.preds_of(BlockId(b)) {
                e = e.max(2 * term[p.ix()] + 1);
                if p.0 != d && stamp[p.ix()] != mark {
                    stamp[p.ix()] = mark;
                    e = e.max(2 * header[p.ix()] + 1);
                    stack.push(p.0);
                }
            }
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
                Op::Call { args, .. } => {
                    window_width = window_width.max(args.count().max(inst.results.count()));
                    calls.push((2 * (header[b.ix()] + 1 + k as u32), index));
                }
                Op::Intrinsic { args, .. } => {
                    window_width = window_width.max(args.count().max(inst.results.count()));
                    calls.push((2 * (header[b.ix()] + 1 + k as u32), index));
                }
                _ => {}
            }
        }
    }
    let hi = 256usize.saturating_sub(window_width).max(lo);

    // Linear scan.
    let mut order: Vec<u32> = (0..nv as u32).collect();
    order.sort_unstable_by_key(|&v| (start[v as usize], v));
    let mut loc = vec![Loc::Mem(u32::MAX); nv];
    let mut reg_of = vec![0u8; nv];
    let mut window = vec![0u8; func.insts.len()];
    let mut free: BinaryHeap<Reverse<u8>> = (lo..hi).map(|r| Reverse(r as u8)).collect();
    let mut active: BTreeSet<(u32, u32)> = BTreeSet::new();
    let mut live: BinaryHeap<Reverse<(u32, u8)>> = BinaryHeap::new();
    let mut live_count: BTreeMap<u8, u32> = BTreeMap::new();
    let mut next_call = 0usize;
    let mut regs_used = lo;

    let process_call = |next_call: &mut usize,
                        live: &mut BinaryHeap<Reverse<(u32, u8)>>,
                        live_count: &mut BTreeMap<u8, u32>,
                        window: &mut [u8]| {
        let (pos2, index) = calls[*next_call];
        while let Some(&Reverse((e, r))) = live.peek() {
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

    let mut spilled_any = false;
    for &v in &order {
        let s = start[v as usize];
        while next_call < calls.len() && calls[next_call].0 < s {
            process_call(&mut next_call, &mut live, &mut live_count, &mut window);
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
                      live: &mut BinaryHeap<Reverse<(u32, u8)>>,
                      live_count: &mut BTreeMap<u8, u32>,
                      reg_of: &mut Vec<u8>,
                      loc: &mut Vec<Loc>| {
            reg_of[v as usize] = r;
            loc[v as usize] = Loc::Reg(r);
            active.insert((e, v));
            live.push(Reverse((e, r)));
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
            spilled_any = true;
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
            spilled_any = true;
        }
    }
    while next_call < calls.len() {
        process_call(&mut next_call, &mut live, &mut live_count, &mut window);
    }
    let _ = spilled_any;

    // Spill slots follow the function's own slots.
    let mut spills = 0u32;
    let slot_count = func.slots.len() as u32;
    for l in loc.iter_mut() {
        if let Loc::Mem(_) = l {
            *l = Loc::Mem(slot_count + spills);
            spills += 1;
        }
    }

    // The frame: the pool, the scratch registers, and the widest window or return and tail
    // argument list.
    let mut regs = lo.max(regs_used);
    for &b in &cfg.rpo {
        let block = &func.blocks[b.ix()];
        match block.term {
            Term::Return(values) => regs = regs.max(lo + values.count()),
            Term::Tail { args, .. } => regs = regs.max(lo + args.count()),
            _ => {}
        }
    }
    for (index, inst) in func.insts.iter().enumerate() {
        if let Op::Call { args, .. } | Op::Intrinsic { args, .. } = inst.op {
            let width = args.count().max(inst.results.count());
            regs = regs.max(window[index] as usize + width);
        }
    }
    Plan {
        loc,
        window,
        spills,
        regs,
    }
}

/// Pushes the operands of an instruction (not its results) onto `out`.
pub fn inst_operands(func: &Function, op: &Op, out: &mut Vec<crate::model::ValueId>) {
    match *op {
        Op::Const { .. } | Op::FuncAddr(_) | Op::SlotAddr(_) | Op::Alloc(_) => {}
        Op::Bin { a, b, .. } | Op::Ovf { a, b, .. } => out.extend([a, b]),
        Op::Un { a, .. } => out.push(a),
        Op::PtrAdd { p, n } => out.extend([p, n]),
        Op::Load { base, .. } => out.push(base),
        Op::Store { base, value, .. } => out.extend([base, value]),
        Op::Free(x) | Op::Retain(x) => out.push(x),
        Op::Release { value, .. } => out.push(value),
        Op::Call { callee, args, .. } => {
            if let Callee::Indirect(v) = callee {
                out.push(v);
            }
            out.extend_from_slice(func.list(args));
        }
        Op::Intrinsic { args, .. } => out.extend_from_slice(func.list(args)),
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
            if let Callee::Indirect(v) = callee {
                out.push(v);
            }
            out.extend_from_slice(func.list(args));
        }
        Term::Unreachable => {}
    }
}
