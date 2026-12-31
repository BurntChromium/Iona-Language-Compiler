//! Instruction selection: each function's MIR, with its register plan, as bytecode items.
//!
//! **Scratch registers.** Four registers after the parameters are never allocated. `S0` holds a
//! spilled operand or a callee, `S1` a second operand or a cycle-breaking temporary, `S2` a
//! result, a `PADD` offset or a moved word, and `S3` an address for a spill store or the second
//! half of an overflow pair. A spilled value is read by `slot` and a load, and written by a
//! `slot` and a store, through a scratch register.
//!
//! **Parallel moves.** Block arguments, call arguments, call results and returns are all
//! parallel moves, emitted in time linear in their number. A move is emitted once no pending
//! move still reads its destination, and each move is queued once. When only cycles remain, one
//! source is saved in `S1` and its one reader is redirected there, which breaks the cycle. Only
//! one temporary is needed: the saved value's reader finishes the cycle before another cycle can
//! be broken.
//!
//! **Calls.** The callee's frame starts at the call's window. Arguments are moved into the
//! window and results read back from it. A call through a function value first copies the value
//! to `S0`, which lies outside every window.
//!
//! **Edges.** A branch or switch edge that passes arguments goes to a stub, emitted after all the
//! blocks, that performs the moves and jumps to the block. A jump with arguments performs them
//! in place. So a block's code never needs a moves-then-fall-through sequence on a shared path.

use std::collections::HashMap;

use iona_bc::insn::Insn;
use iona_bc::op::Op as BcOp;

use crate::cfg::Cfg;
use crate::emit::alloc::{Loc, Plan, SCRATCH, pool_base};
use crate::model::{
    BinOp, BlockId, Callee, Case, Function, Inst, Module, Op, SpanId, Target, Term, Ty, UnOp,
    ValueId, Width,
};

/// One instruction or jump of a function, before its words are placed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Item {
    Insn(Insn),
    /// A jump to a label. `op` is `Jmp`, `Jt` or `Jf`; `a` is its register, or zero.
    Jump {
        op: BcOp,
        a: u8,
        label: u32,
    },
}

/// The constants of the unit, shared by all its functions.
#[derive(Default)]
pub struct ConstPool {
    index: HashMap<u64, u32>,
    pub values: Vec<u64>,
}

impl ConstPool {
    /// The index of a constant, adding it if it is new.
    pub fn index(&mut self, bits: u64) -> u32 {
        if let Some(&i) = self.index.get(&bits) {
            return i;
        }
        let i = self.values.len() as u32;
        self.values.push(bits);
        self.index.insert(bits, i);
        i
    }
}

/// An edge stub: moves, then a jump to a block.
struct Stub {
    label: u32,
    moves: Vec<(Loc, Loc)>,
    target: u32,
}

/// The code of one function, before its words are placed.
pub struct Code {
    pub items: Vec<Item>,
    /// Each span to attach to the item at the given index, in increasing index order.
    pub spans: Vec<(u32, SpanId)>,
    /// The item index of each label.
    pub label_at: Vec<u32>,
    /// The jump tables of the function: the labels of their entries, and the default label.
    pub tables: Vec<(Vec<u32>, u32)>,
}

const NONE: u32 = u32::MAX;

struct Selector<'a> {
    module: &'a Module,
    func: &'a Function,
    plan: &'a Plan,
    cfg: &'a Cfg,
    consts: &'a mut ConstPool,
    /// The number of parameters: the scratch registers start here.
    params: usize,
    /// The index of this function's first jump table in the unit.
    table_base: usize,
    items: Vec<Item>,
    spans: Vec<(u32, SpanId)>,
    label_at: Vec<u32>,
    stubs: Vec<Stub>,
    tables: Vec<(Vec<u32>, u32)>,
}

/// Selects the instructions of one function.
pub fn select(
    module: &Module,
    func: &Function,
    cfg: &Cfg,
    plan: &Plan,
    consts: &mut ConstPool,
    table_base: usize,
) -> Code {
    let nb = func.blocks.len();
    let mut sel = Selector {
        module,
        func,
        plan,
        cfg,
        consts,
        params: func.params().len(),
        table_base,
        items: Vec::new(),
        spans: Vec::new(),
        label_at: vec![NONE; nb],
        stubs: Vec::new(),
        tables: Vec::new(),
    };
    sel.function();
    Code {
        items: sel.items,
        spans: sel.spans,
        label_at: sel.label_at,
        tables: sel.tables,
    }
}

pub(crate) fn bin_opcode(op: BinOp) -> BcOp {
    match op {
        BinOp::Add => BcOp::Add,
        BinOp::Sub => BcOp::Sub,
        BinOp::Mul => BcOp::Mul,
        BinOp::Div => BcOp::Div,
        BinOp::Rem => BcOp::Rem,
        BinOp::And => BcOp::And,
        BinOp::Or => BcOp::Or,
        BinOp::Xor => BcOp::Xor,
        BinOp::Shl => BcOp::Shl,
        BinOp::Shr => BcOp::Shr,
        BinOp::Sar => BcOp::Sar,
        BinOp::Eq => BcOp::Eq,
        BinOp::Ne => BcOp::Ne,
        BinOp::Lt => BcOp::Lt,
        BinOp::Le => BcOp::Le,
        BinOp::Ltu => BcOp::Ltu,
        BinOp::Leu => BcOp::Leu,
        BinOp::FAdd => BcOp::FAdd,
        BinOp::FSub => BcOp::FSub,
        BinOp::FMul => BcOp::FMul,
        BinOp::FDiv => BcOp::FDiv,
        BinOp::FEq => BcOp::FEq,
        BinOp::FLt => BcOp::FLt,
        BinOp::FLe => BcOp::FLe,
    }
}

fn load_opcode(width: Width) -> BcOp {
    match width {
        Width::U8 => BcOp::Ld8U,
        Width::I8 => BcOp::Ld8S,
        Width::U16 => BcOp::Ld16U,
        Width::I16 => BcOp::Ld16S,
        Width::U32 => BcOp::Ld32U,
        Width::I32 => BcOp::Ld32S,
        Width::W64 => BcOp::Ld64,
    }
}

fn store_opcode(width: Width) -> BcOp {
    match width {
        Width::U8 | Width::I8 => BcOp::St8,
        Width::U16 | Width::I16 => BcOp::St16,
        Width::U32 | Width::I32 => BcOp::St32,
        Width::W64 => BcOp::St64,
    }
}

/// The distinct locations of one parallel move, numbered in the order they are first seen.
#[derive(Default)]
struct Locations {
    ids: HashMap<Loc, usize>,
    locs: Vec<Loc>,
}

impl Locations {
    /// The index of a location, numbering it if it is new.
    fn id(&mut self, loc: Loc) -> usize {
        let next = self.locs.len();
        let id = *self.ids.entry(loc).or_insert(next);
        if id == next {
            self.locs.push(loc);
        }
        id
    }

    fn loc(&self, id: usize) -> Loc {
        self.locs[id]
    }

    fn len(&self) -> usize {
        self.locs.len()
    }
}

impl<'a> Selector<'a> {
    fn loc(&self, v: ValueId) -> Loc {
        self.plan.loc[v.ix()]
    }

    fn scratch(&self, i: usize) -> u8 {
        (self.params + i) as u8
    }

    fn push(&mut self, op: BcOp, a: u8, b: u8, x: i64) {
        let insn = Insn::new(op, a, b, x);
        self.items.push(Item::Insn(insn));
    }

    fn label(&mut self) -> u32 {
        self.label_at.push(NONE);
        (self.label_at.len() - 1) as u32
    }

    fn place(&mut self, label: u32) {
        self.label_at[label as usize] = self.items.len() as u32;
    }

    fn jump(&mut self, op: BcOp, a: u8, label: u32) {
        self.items.push(Item::Jump { op, a, label });
    }

    /// Jumps to a label, unless it is the label of the block that follows.
    fn jump_unless_next(&mut self, label: u32, next: Option<BlockId>) {
        if next.map(|b| b.0) != Some(label) {
            self.jump(BcOp::Jmp, 0, label);
        }
    }

    /// Loads a constant into a register. Values that fit an immediate are written directly.
    fn load_const(&mut self, reg: u8, value: i64) {
        if i32::try_from(value).is_ok() {
            self.push(BcOp::LoadI, reg, 0, value);
        } else {
            let index = self.consts.index(value as u64);
            self.push(BcOp::LoadK, reg, 0, i64::from(index));
        }
    }

    /// The register that holds a value. A spilled value is loaded into `scratch`.
    fn operand(&mut self, v: ValueId, scratch: u8) -> u8 {
        match self.loc(v) {
            Loc::Reg(r) => r,
            Loc::Mem(slot) => {
                self.push(BcOp::Slot, scratch, 0, i64::from(slot));
                self.push(BcOp::Ld64, scratch, scratch, 0);
                scratch
            }
        }
    }

    /// The register a result is computed into before [`Self::finish`] stores it.
    fn dest(&self, v: ValueId) -> u8 {
        match self.loc(v) {
            Loc::Reg(r) => r,
            Loc::Mem(_) => self.scratch(2),
        }
    }

    /// Stores a computed result into its location. A spilled result is stored through `S0`,
    /// which must not hold the value.
    fn finish(&mut self, v: ValueId, reg: u8) {
        match self.loc(v) {
            Loc::Reg(r) => {
                if r != reg {
                    self.push(BcOp::Mov, r, reg, 0);
                }
            }
            Loc::Mem(slot) => {
                let addr = self.scratch(0);
                self.push(BcOp::Slot, addr, 0, i64::from(slot));
                self.push(BcOp::St64, addr, reg, 0);
            }
        }
    }

    /// The base register and element index for an access of `width` bytes at `offset` bytes
    /// from `base`. An offset that is not a multiple of the width is added with `PADD`, into
    /// `temp`.
    fn access(&mut self, base: u8, offset: u32, width: u32, temp: u8) -> (u8, i64) {
        if offset.is_multiple_of(width) {
            (base, i64::from(offset / width))
        } else {
            self.load_const(temp, i64::from(offset));
            self.push(BcOp::PAdd, temp, base, i64::from(temp));
            (temp, 0)
        }
    }

    /// The label of a jump target's edge. A target with arguments goes to a stub that moves them.
    fn edge(&mut self, target: &Target) -> u32 {
        let args = self.func.list(target.args);
        if args.is_empty() {
            return target.block.0;
        }
        let params = self.func.list(self.func.blocks[target.block.ix()].params);
        let moves: Vec<(Loc, Loc)> = args
            .iter()
            .zip(params)
            .map(|(&a, &p)| (self.loc(a), self.loc(p)))
            .collect();
        let label = self.label();
        self.stubs.push(Stub {
            label,
            moves,
            target: target.block.0,
        });
        label
    }

    /// Performs a parallel move: every destination receives its source's value as it was before
    /// the move. The work is linear in the number of moves: each move is emitted once, and a
    /// cycle is broken in constant time. See the module documentation.
    fn parallel(&mut self, moves: &[(Loc, Loc)]) {
        let mut table = Locations::default();
        let temp = Loc::Reg(self.scratch(1));
        let temp_id = table.id(temp);
        // A move is (source, destination) by location index. A move to itself does nothing.
        let mut pending: Vec<(usize, usize)> = Vec::with_capacity(moves.len());
        for &(s, d) in moves {
            if s != d {
                pending.push((table.id(s), table.id(d)));
            }
        }
        if pending.is_empty() {
            return;
        }
        let count = table.len();
        // `readers[l]` holds the pending moves that read location `l`. A move is in its source's
        // list exactly while it is pending, and `at[m]` is its position there, so that removing it
        // is constant time. `writer[l]` is the move that writes `l`: each location is written once.
        let mut readers: Vec<Vec<usize>> = vec![Vec::new(); count];
        let mut at = vec![0usize; pending.len()];
        let mut writer: Vec<Option<usize>> = vec![None; count];
        for (m, &(s, d)) in pending.iter().enumerate() {
            at[m] = readers[s].len();
            readers[s].push(m);
            debug_assert!(
                writer[d].is_none(),
                "a parallel move writes each location once"
            );
            writer[d] = Some(m);
        }
        // A move is ready when no pending move reads its destination. Each move enters the
        // worklist once: initially, or when the last reader of its destination is emitted.
        let mut ready: Vec<usize> = (0..pending.len())
            .filter(|&m| readers[pending[m].1].is_empty())
            .collect();
        let mut done = vec![false; pending.len()];
        let mut left = pending.len();
        // The scan for a cycle's move only moves forward, past the moves already emitted.
        let mut scan = 0;
        while left > 0 {
            if let Some(m) = ready.pop() {
                let (s, d) = pending[m];
                self.move_one(table.loc(s), table.loc(d));
                done[m] = true;
                left -= 1;
                // `m` no longer reads `s`. When nothing reads `s`, the move that writes it is ready.
                let position = at[m];
                readers[s].swap_remove(position);
                if let Some(&moved) = readers[s].get(position) {
                    at[moved] = position;
                }
                if let Some(w) = writer[s].filter(|_| readers[s].is_empty()) {
                    ready.push(w);
                }
                continue;
            }
            // Only cycles remain. Each pending move's destination is read by a pending move, so
            // each source is read by exactly one pending move, and the pending moves form disjoint
            // cycles. Save one move's source in the temporary, and let that move read the
            // temporary instead: the cycle then unwinds through the worklist. The temporary is no
            // move's destination, and `move_one` writes only S2 and S3, so the saved value survives
            // until its reader runs.
            while done[scan] {
                scan += 1;
            }
            let m = scan;
            let (s, _) = pending[m];
            debug_assert_eq!(readers[s].as_slice(), &[m], "one reader per cycle source");
            debug_assert!(readers[temp_id].is_empty(), "the temporary is not yet read");
            self.move_one(table.loc(s), temp);
            readers[s].clear();
            pending[m].0 = temp_id;
            at[m] = 0;
            readers[temp_id].push(m);
            if let Some(w) = writer[s] {
                debug_assert!(!done[w], "the writer of a cycle source is still pending");
                ready.push(w);
            }
        }
    }

    /// Moves one word between two locations. Memory to memory goes through `S2` and `S3`.
    fn move_one(&mut self, src: Loc, dst: Loc) {
        match (src, dst) {
            (Loc::Reg(a), Loc::Reg(b)) => self.push(BcOp::Mov, b, a, 0),
            (Loc::Mem(x), Loc::Reg(b)) => {
                self.push(BcOp::Slot, b, 0, i64::from(x));
                self.push(BcOp::Ld64, b, b, 0);
            }
            (Loc::Reg(a), Loc::Mem(x)) => {
                let addr = self.scratch(3);
                self.push(BcOp::Slot, addr, 0, i64::from(x));
                self.push(BcOp::St64, addr, a, 0);
            }
            (Loc::Mem(x), Loc::Mem(y)) => {
                let addr = self.scratch(3);
                let value = self.scratch(2);
                self.push(BcOp::Slot, addr, 0, i64::from(x));
                self.push(BcOp::Ld64, value, addr, 0);
                self.push(BcOp::Slot, addr, 0, i64::from(y));
                self.push(BcOp::St64, addr, value, 0);
            }
        }
    }

    fn function(&mut self) {
        let func = self.func;
        let plan = self.plan;
        let rpo = self.cfg.rpo.clone();
        // The entry moves: the parameters arrive in the first registers.
        let entry_moves: Vec<(Loc, Loc)> = func
            .params()
            .iter()
            .enumerate()
            .map(|(i, &p)| (Loc::Reg(i as u8), plan.loc[p.ix()]))
            .collect();
        self.parallel(&entry_moves);

        for (position, &b) in rpo.iter().enumerate() {
            let next = rpo.get(position + 1).copied();
            self.place(b.0);
            let block = &func.blocks[b.ix()];
            for (k, inst) in func.block_insts(b).iter().enumerate() {
                let index = block.insts.start as usize + k;
                if let Some(span) = inst.span {
                    self.spans.push((self.items.len() as u32, span));
                }
                self.inst(index, inst);
            }
            if let Some(span) = block.term_span {
                self.spans.push((self.items.len() as u32, span));
            }
            self.terminator(b, &block.term, next);
        }
        let mut i = 0;
        while i < self.stubs.len() {
            let label = self.stubs[i].label;
            let target = self.stubs[i].target;
            let moves = std::mem::take(&mut self.stubs[i].moves);
            self.place(label);
            self.parallel(&moves);
            self.jump(BcOp::Jmp, 0, target);
            i += 1;
        }
        let _ = self.module;
    }

    fn inst(&mut self, index: usize, inst: &Inst) {
        let func = self.func;
        let res = func.list(inst.results);
        match inst.op {
            Op::Const { ty, bits } => {
                let rd = self.dest(res[0]);
                let value = match ty {
                    Ty::Ptr => 0,
                    _ => bits as i64,
                };
                self.load_const(rd, value);
                self.finish(res[0], rd);
            }
            Op::FuncAddr(g) => {
                let rd = self.dest(res[0]);
                self.push(BcOp::Func, rd, 0, i64::from(g.0));
                self.finish(res[0], rd);
            }
            Op::Bin { op, a, b } => {
                let ra = self.operand(a, self.scratch(0));
                let rb = self.operand(b, self.scratch(1));
                let rd = self.dest(res[0]);
                self.push(bin_opcode(op), rd, ra, i64::from(rb));
                self.finish(res[0], rd);
            }
            Op::Ovf { op, a, b } => {
                let ra = self.operand(a, self.scratch(0));
                let rb = self.operand(b, self.scratch(1));
                let opcode = match op {
                    crate::model::OvfOp::Add => BcOp::AddO,
                    crate::model::OvfOp::Sub => BcOp::SubO,
                    crate::model::OvfOp::Mul => BcOp::MulO,
                };
                let pair = self.scratch(2);
                self.push(opcode, pair, ra, i64::from(rb));
                self.finish(res[1], pair + 1);
                self.finish(res[0], pair);
            }
            Op::Un { op, a } => {
                let ra = self.operand(a, self.scratch(0));
                let rd = self.dest(res[0]);
                match op {
                    UnOp::FBits | UnOp::BitsF => self.push(BcOp::Mov, rd, ra, 0),
                    UnOp::Neg => self.push(BcOp::Neg, rd, ra, 0),
                    UnOp::Not => self.push(BcOp::Not, rd, ra, 0),
                    UnOp::FNeg => self.push(BcOp::FNeg, rd, ra, 0),
                    UnOp::I2F => self.push(BcOp::I2F, rd, ra, 0),
                    UnOp::F2I => self.push(BcOp::F2I, rd, ra, 0),
                }
                self.finish(res[0], rd);
            }
            Op::PtrAdd { p, n } => {
                let rp = self.operand(p, self.scratch(0));
                let rn = self.operand(n, self.scratch(1));
                let rd = self.dest(res[0]);
                self.push(BcOp::PAdd, rd, rp, i64::from(rn));
                self.finish(res[0], rd);
            }
            Op::SlotAddr(s) => {
                let rd = self.dest(res[0]);
                self.push(BcOp::Slot, rd, 0, i64::from(s.0));
                self.finish(res[0], rd);
            }
            Op::Load {
                width,
                base,
                offset,
                ..
            } => {
                let rb = self.operand(base, self.scratch(0));
                let rd = self.dest(res[0]);
                let (b, index) = self.access(rb, offset, width.bytes(), self.scratch(1));
                self.push(load_opcode(width), rd, b, index);
                self.finish(res[0], rd);
            }
            Op::Store {
                width,
                base,
                offset,
                value,
                ..
            } => {
                let rb = self.operand(base, self.scratch(0));
                let rv = self.operand(value, self.scratch(1));
                let (b, index) = self.access(rb, offset, width.bytes(), self.scratch(2));
                self.push(store_opcode(width), b, rv, index);
            }
            Op::Alloc(l) => {
                let rd = self.dest(res[0]);
                self.push(BcOp::Alloc, rd, 0, i64::from(l.0));
                self.finish(res[0], rd);
            }
            Op::Free(x) => {
                let rx = self.operand(x, self.scratch(0));
                self.push(BcOp::Free, rx, 0, 0);
            }
            Op::Retain(x) => {
                let rx = self.operand(x, self.scratch(0));
                self.push(BcOp::Retain, rx, 0, 0);
            }
            Op::Cow(x) => {
                let rx = self.operand(x, self.scratch(0));
                let rd = self.dest(res[0]);
                self.push(BcOp::Cow, rd, rx, 0);
                self.finish(res[0], rd);
            }
            Op::Reuse { value, layout } => {
                let rx = self.operand(value, self.scratch(0));
                let rd = self.dest(res[0]);
                self.push(BcOp::Reuse, rd, rx, i64::from(layout.0));
                self.finish(res[0], rd);
            }
            Op::Release { value, drop } => {
                let rv = self.operand(value, self.scratch(0));
                self.push(BcOp::Release, rv, 0, i64::from(drop.0));
            }
            Op::Call { callee, args, .. } => {
                let window = self.plan.window[index] as usize;
                let args = func.list(args);
                if let Callee::Indirect { value: v, .. } = callee {
                    let r = self.operand(v, self.scratch(0));
                    if r != self.scratch(0) {
                        self.push(BcOp::Mov, self.scratch(0), r, 0);
                    }
                }
                let moves: Vec<(Loc, Loc)> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| (self.loc(a), Loc::Reg((window + i) as u8)))
                    .collect();
                self.parallel(&moves);
                match callee {
                    Callee::Direct(g) => self.push(BcOp::Call, window as u8, 0, i64::from(g.0)),
                    Callee::Indirect { .. } => {
                        let fp = self.scratch(0);
                        self.push(BcOp::CallR, window as u8, fp, 0);
                    }
                }
                self.results_from_window(res, window);
            }
            Op::Intrinsic { id, args } => {
                let window = self.plan.window[index] as usize;
                let args = func.list(args);
                let moves: Vec<(Loc, Loc)> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| (self.loc(a), Loc::Reg((window + i) as u8)))
                    .collect();
                self.parallel(&moves);
                self.push(BcOp::Intr, window as u8, 0, i64::from(id.0));
                self.results_from_window(res, window);
            }
            Op::PushProv { table, provider } => {
                let reg = self.operand(provider, self.scratch(0));
                self.push(BcOp::PushProv, reg, 0, i64::from(table));
            }
            Op::PopProv => {
                self.push(BcOp::PopProv, 0, 0, 0);
            }
            Op::HostCall { resource, op, args } => {
                let window = self.plan.window[index] as usize;
                let args = func.list(args);
                let moves: Vec<(Loc, Loc)> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| (self.loc(a), Loc::Reg((window + i) as u8)))
                    .collect();
                self.parallel(&moves);
                let imm = (u64::from(resource) << 16) | u64::from(op & 0xffff);
                self.push(BcOp::HostCall, window as u8, 0, imm as i64);
                self.results_from_window(res, window);
            }
            Op::MakeClosure {
                func: target,
                captures,
            } => {
                let window = self.plan.window[index] as usize;
                let caps = func.list(captures);
                let moves: Vec<(Loc, Loc)> = caps
                    .iter()
                    .enumerate()
                    .map(|(i, &c)| (self.loc(c), Loc::Reg((window + 1 + i) as u8)))
                    .collect();
                self.parallel(&moves);
                let imm = (u64::from(caps.len() as u32) << 16) | u64::from(target.0 & 0xffff);
                self.push(BcOp::MkClo, window as u8, 0, imm as i64);
                self.results_from_window(res, window);
            }
            Op::CallClo { callee, args } => {
                let window = self.plan.window[index] as usize;
                let args = func.list(args);
                let mut moves = Vec::with_capacity(1 + args.len());
                moves.push((self.loc(callee), Loc::Reg(window as u8)));
                for (i, &a) in args.iter().enumerate() {
                    moves.push((self.loc(a), Loc::Reg((window + 1 + i) as u8)));
                }
                self.parallel(&moves);
                self.push(BcOp::CallClo, window as u8, 0, args.len() as i64);
                self.results_from_window(res, window);
            }
        }
    }

    /// Reads a call's results from its window into their locations.
    fn results_from_window(&mut self, res: &[ValueId], window: usize) {
        let moves: Vec<(Loc, Loc)> = res
            .iter()
            .enumerate()
            .map(|(i, &r)| (Loc::Reg((window + i) as u8), self.loc(r)))
            .collect();
        self.parallel(&moves);
    }

    fn terminator(&mut self, block: BlockId, term: &Term, next: Option<BlockId>) {
        let func = self.func;
        let lo = pool_base(self.params) as u8;
        match *term {
            Term::Jump(t) => {
                let args = func.list(t.args);
                let params = func.list(func.blocks[t.block.ix()].params);
                let moves: Vec<(Loc, Loc)> = args
                    .iter()
                    .zip(params)
                    .map(|(&a, &p)| (self.loc(a), self.loc(p)))
                    .collect();
                self.parallel(&moves);
                self.jump_unless_next(t.block.0, next);
            }
            Term::Branch {
                cond,
                then,
                otherwise,
            } => {
                let rc = self.operand(cond, self.scratch(0));
                let lt = self.edge(&then);
                let lf = self.edge(&otherwise);
                let next_label = next.map(|b| b.0);
                if Some(lf) == next_label {
                    self.jump(BcOp::Jt, rc, lt);
                } else if Some(lt) == next_label {
                    self.jump(BcOp::Jf, rc, lf);
                } else {
                    self.jump(BcOp::Jt, rc, lt);
                    self.jump(BcOp::Jmp, 0, lf);
                }
            }
            Term::Switch {
                sel,
                cases,
                default,
            } => {
                let rs = self.operand(sel, self.scratch(0));
                let cases: Vec<Case> = func.cases[cases.ix()].to_vec();
                let labels: Vec<u32> = cases.iter().map(|c| self.edge(&c.target)).collect();
                let default_label = self.edge(&default);
                if cases.is_empty() {
                    self.jump_unless_next(default_label, next);
                    return;
                }
                let min = cases
                    .iter()
                    .map(|c| c.key)
                    .min()
                    .expect("the cases are not empty");
                let max = cases
                    .iter()
                    .map(|c| c.key)
                    .max()
                    .expect("the cases are not empty");
                let range = (i128::from(max) - i128::from(min) + 1) as u128;
                let n = cases.len() as u128;
                if range <= 4 * n + 8 && range <= 1 << 20 {
                    let sel_reg = if min == 0 {
                        rs
                    } else {
                        let t = self.scratch(1);
                        self.load_const(t, min.wrapping_neg());
                        self.push(BcOp::Add, t, rs, i64::from(t));
                        t
                    };
                    let mut table = vec![default_label; range as usize];
                    for (case, &label) in cases.iter().zip(&labels) {
                        table[(i128::from(case.key) - i128::from(min)) as usize] = label;
                    }
                    let local = self.tables.len();
                    self.tables.push((table, default_label));
                    self.push(BcOp::Switch, sel_reg, 0, (self.table_base + local) as i64);
                    self.jump_unless_next(default_label, next);
                } else {
                    for (case, &label) in cases.iter().zip(&labels) {
                        let t = self.scratch(1);
                        self.load_const(t, case.key);
                        let flag = self.scratch(2);
                        self.push(BcOp::Eq, flag, rs, i64::from(t));
                        self.jump(BcOp::Jt, flag, label);
                    }
                    self.jump_unless_next(default_label, next);
                }
            }
            Term::Return(values) => {
                let values = func.list(values);
                let moves: Vec<(Loc, Loc)> = values
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| (self.loc(v), Loc::Reg(lo + i as u8)))
                    .collect();
                self.parallel(&moves);
                self.push(BcOp::Ret, lo, values.len() as u8, 0);
            }
            Term::Tail { callee, args } => {
                let args = func.list(args);
                if let Callee::Indirect { value: v, .. } = callee {
                    let r = self.operand(v, self.scratch(0));
                    if r != self.scratch(0) {
                        self.push(BcOp::Mov, self.scratch(0), r, 0);
                    }
                }
                let moves: Vec<(Loc, Loc)> = args
                    .iter()
                    .enumerate()
                    .map(|(i, &a)| (self.loc(a), Loc::Reg(lo + i as u8)))
                    .collect();
                self.parallel(&moves);
                match callee {
                    Callee::Direct(g) => self.push(BcOp::Tail, lo, 0, i64::from(g.0)),
                    Callee::Indirect { .. } => {
                        let fp = self.scratch(0);
                        self.push(BcOp::TailR, lo, fp, 0);
                    }
                }
            }
            Term::Unreachable => self.push(BcOp::Unreachable, 0, 0, 0),
        }
        let _ = block;
    }
}

/// The number of scratch registers, re-exported for the driver's register count.
pub const SCRATCH_REGISTERS: usize = SCRATCH;
