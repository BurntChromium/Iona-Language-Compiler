//! Lowering of one SIR function to MIR.
//!
//! A first pass counts, for each local, how many times it is filled, whether it is borrowed or
//! released, and which matches it is the destination of. The counts decide storage. A local that
//! is filled once, and never borrowed or released, is an SSA value. A match destination is an SSA
//! value too, and each arm's fill becomes an argument of the join block. Every other local lives in
//! a stack slot, and a released one has a flag word beside it, set while it holds a value. The
//! pass is linear: each statement and each arm's fills are looked at a constant number of times.
//!
//! The second pass walks the regions with an explicit stack, so nesting costs heap, not Rust
//! stack. A match opens its arms and its join, and a region's end is the end of its frame.

use std::collections::HashMap;

use crate::build::emit::Emit;
use crate::build::{BuildError, Ctx, field_offset, is_heap, repr};
use crate::model::{
    BinOp, BlockId, Callee, Case, Effect, FuncId, Function, Op, SlotId, Term, Ty, UnOp, ValueId,
    Width,
};
use iona_sir as sir;
use sir::{
    Arm, ArmKey, LocalId, LocalKind, MatchMode, Operand, Place, Primitive, Range, Rvalue, Stmt,
    Ty as STy,
};

/// Where a local lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Store {
    /// An SSA value, defined where its single fill is.
    Ssa,
    /// A stack slot, and a flag word if the local is released.
    Slot { slot: SlotId, flag: Option<SlotId> },
}

/// A place's location: an SSA value (a whole SSA local), or an address `base + offset`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Loc {
    Val(ValueId),
    Addr(ValueId, u32),
}

/// What the statement walk is in: a region, a match's arms, or a labelled block that an exit names.
enum WFrame {
    Region { id: sir::RegionId, pos: u32 },
    Arms(ArmsFrame),
    Block(BlockFrame),
}

/// A labelled block: the join its paths reach, made by the first path that reaches it. A join no
/// path reaches is never made, since the verifier rejects a block that nothing enters.
struct BlockFrame {
    id: sir::RegionId,
    join: Option<BlockId>,
}

struct ArmsFrame {
    arms: Range,
    /// Whether some arm reached the join, so the join is reached.
    live: bool,
    mode: MatchMode,
    /// The matched object, for a heap scrutinee. Its fields are read in each arm.
    obj: Option<ValueId>,
    arm_blocks: Vec<BlockId>,
    /// The join, made by the first arm that reaches it.
    join: Option<BlockId>,
    dests: Vec<LocalId>,
    join_params: Vec<ValueId>,
    /// The next arm to start.
    next: usize,
}

/// The storage and destinations of one function, from the first pass.
struct Plan {
    /// Whether each local lives in a stack slot.
    slot: Vec<bool>,
    /// Whether each local is released, and so has a flag beside its slot.
    released: Vec<bool>,
    /// The destinations of each match, by its index in the function's statements.
    dests: HashMap<usize, Vec<LocalId>>,
}

/// Whether a statement only clears a frame flag: a release of a local that holds no heap value.
/// Nothing observable follows a tail call, so such a release may come after one.
/// The operation an intrinsic primitive lowers to, or `None` when the argument count is not the
/// primitive's. This is the one place that decides what each intrinsic computes; the reader has
/// already checked the names and signatures, and every later layer carries the primitive.
fn intrinsic_op(prim: Primitive, args: &[ValueId]) -> Option<Op> {
    let bin = |op: BinOp| match *args {
        [a, b] => Some(Op::Bin { op, a, b }),
        _ => None,
    };
    let un = |op: UnOp| match *args {
        [a] => Some(Op::Un { op, a }),
        _ => None,
    };
    match prim {
        Primitive::Add => bin(BinOp::Add),
        Primitive::Sub => bin(BinOp::Sub),
        Primitive::Mul => bin(BinOp::Mul),
        Primitive::Div => bin(BinOp::Div),
        Primitive::Rem => bin(BinOp::Rem),
        Primitive::Neg => un(UnOp::Neg),
        Primitive::And => bin(BinOp::And),
        Primitive::Or => bin(BinOp::Or),
        Primitive::Xor => bin(BinOp::Xor),
        Primitive::Not => un(UnOp::Not),
        Primitive::Shl => bin(BinOp::Shl),
        Primitive::Shr => bin(BinOp::Shr),
        Primitive::Sar => bin(BinOp::Sar),
        Primitive::Eq => bin(BinOp::Eq),
        Primitive::Ne => bin(BinOp::Ne),
        Primitive::Lt => bin(BinOp::Lt),
        Primitive::Le => bin(BinOp::Le),
        Primitive::Ltu => bin(BinOp::Ltu),
        Primitive::Leu => bin(BinOp::Leu),
    }
}

fn is_plain_release(m: &sir::Module, f: &sir::Function, stmt: Stmt) -> bool {
    match stmt {
        Stmt::Release(l) => !is_heap(m, f.locals[l.ix()].ty),
        _ => false,
    }
}

/// The statements in tail position: those after which, on their path, nothing that matters runs
/// before the function returns. A tail call's result is the function's, so nothing that matters
/// may follow it. A region's paths continue into what follows it, and an exit continues at the
/// end of its block, so a statement before an exit to a block that ends the function is in tail
/// position too.
fn tail_statements(m: &sir::Module, f: &sir::Function) -> Vec<bool> {
    let mut tail = vec![false; f.stmts.len()];
    // Whether the end of each block is in tail position, once its `Block` statement is seen. An
    // exit reaches the end of its block, which is seen before any exit to it.
    let mut block_end = vec![false; f.regions.len()];
    let mut work = vec![(sir::RegionId(0), true)];
    while let Some((id, cont)) = work.pop() {
        let stmts = f.regions[id.ix()].stmts;
        let start = stmts.ix().start;
        // What runs after the statement being visited, walking the region backwards.
        let mut after = cont;
        for k in (0..stmts.count()).rev() {
            let g = start + k;
            match f.stmts[g] {
                Stmt::Assign { .. } => {
                    tail[g] = after;
                    after = false;
                }
                Stmt::Block(b) => {
                    block_end[b.ix()] = after;
                    work.push((b, after));
                    after = false;
                }
                Stmt::Match { arms, .. } => {
                    for arm in f.arms_of(arms) {
                        work.push((arm.body, after));
                    }
                    after = false;
                }
                Stmt::Exit(target) => after = block_end[target.ix()],
                Stmt::Unreachable => {}
                Stmt::Replace { .. } | Stmt::Drop(_) => after = false,
                Stmt::Release(_) => {
                    if !is_plain_release(m, f, f.stmts[g]) {
                        after = false;
                    }
                }
            }
        }
    }
    tail
}

/// Lowers one function. The SIR must have been verified.
pub fn lower<'a>(cx: &mut Ctx<'a>, f: &'a sir::Function) -> Result<Function, BuildError> {
    let name = cx.sym(cx.sir.name(f.name));
    let ret = repr(cx.sir, f.ret);
    let plan = plan(cx.sir, f);
    let mut e = Emit::new(name, vec![ret]);
    let mut store = Vec::with_capacity(plan.slot.len());
    for (l, &in_slot) in plan.slot.iter().enumerate() {
        store.push(if in_slot {
            let slot = e.slot(8);
            let flag = plan.released[l].then(|| e.slot(8));
            Store::Slot { slot, flag }
        } else {
            Store::Ssa
        });
    }
    let tail = tail_statements(cx.sir, f);
    let mut targets = vec![false; f.regions.len()];
    for stmt in &f.stmts {
        if let Stmt::Exit(id) = *stmt {
            targets[id.ix()] = true;
        }
    }
    let mut lw = Lower {
        cx,
        f,
        e,
        store,
        dests: plan.dests,
        cur: vec![None; f.locals.len()],
        block: BlockId(0),
        frames: Vec::new(),
        targets,
        tail,
        done: false,
    };
    lw.body()?;
    let Lower { cx, e, .. } = lw;
    Ok(e.finish(&mut |t| cx.fresh(t)))
}

/// The locals a labelled block fills without declaring them: a local of an enclosing region that
/// a region inside an exit target assigns. Such a local is stored in a slot.
fn forced_slots(f: &sir::Function) -> Vec<bool> {
    let mut forced = vec![false; f.locals.len()];
    let mut inside = vec![false; f.regions.len()];
    let mut work: Vec<sir::RegionId> = Vec::new();
    for stmt in &f.stmts {
        if let Stmt::Exit(id) = *stmt {
            work.push(id);
        }
    }
    // Every region under an exit target, each once.
    while let Some(id) = work.pop() {
        if std::mem::replace(&mut inside[id.ix()], true) {
            continue;
        }
        for stmt in f.region_stmts(id) {
            match *stmt {
                Stmt::Block(b) => work.push(b),
                Stmt::Match { arms, .. } => work.extend(f.arms_of(arms).iter().map(|a| a.body)),
                _ => {}
            }
        }
    }
    for (r, region_inside) in inside.iter().enumerate() {
        if !region_inside {
            continue;
        }
        for stmt in f.region_stmts(sir::RegionId(r as u32)) {
            let dst = match *stmt {
                Stmt::Assign { dst, .. } | Stmt::Replace { dst, .. } => dst,
                _ => continue,
            };
            let declared = f.locals[dst.local.ix()].region.ix();
            if !inside[declared] {
                forced[dst.local.ix()] = true;
            }
        }
    }
    forced
}

/// The first pass: fills, borrows and releases per local, match destinations, and storage.
fn plan(sir: &sir::Module, f: &sir::Function) -> Plan {
    let n = f.locals.len();
    let mut fills = vec![0u32; n];
    let mut borrowed = vec![false; n];
    let mut released = vec![false; n];
    for &p in &f.params {
        fills[p.ix()] += 1;
    }
    for (l, local) in f.locals.iter().enumerate() {
        if local.kind == LocalKind::Binder {
            fills[l] += 1;
        }
    }
    for stmt in &f.stmts {
        match *stmt {
            Stmt::Assign { dst, rv } => {
                if dst.path.len == 0 && !dst.deref {
                    fills[dst.local.ix()] += 1;
                }
                if let Rvalue::Borrow(_, p) = rv
                    && !p.deref
                    && p.path.len == 0
                {
                    borrowed[p.local.ix()] = true;
                }
            }
            Stmt::Replace { dst, old, .. } => {
                if dst.path.len == 0 && !dst.deref {
                    fills[dst.local.ix()] += 1;
                }
                fills[old.ix()] += 1;
            }
            Stmt::Release(l) => released[l.ix()] = true,
            Stmt::Drop(_)
            | Stmt::Block(_)
            | Stmt::Match { .. }
            | Stmt::Unreachable
            | Stmt::Exit(_) => {}
        }
    }

    // A local that a labelled block fills and that the block does not declare is stored in a slot:
    // its value reaches the code after the block by any of the block's exits, not by one join.
    let forced = forced_slots(f);

    // Destinations: a local that every arm of a match fills once, and that is filled nowhere
    // else, is passed to the join block instead of being stored. The counting is per match.
    let mut dests = HashMap::new();
    let mut count = vec![0u32; n];
    let mut mark = vec![0u32; n];
    let mut stamp = 0u32;
    let mut is_dest = vec![false; n];
    for (g, stmt) in f.stmts.iter().enumerate() {
        let Stmt::Match { arms, .. } = *stmt else {
            continue;
        };
        let arm_list = f.arms_of(arms);
        let mut cands: Vec<LocalId> = Vec::new();
        for arm in arm_list {
            stamp += 1;
            for inner in f.region_stmts(arm.body) {
                if let Stmt::Assign { dst, .. } = *inner
                    && dst.path.len == 0
                    && !dst.deref
                    && mark[dst.local.ix()] != stamp
                {
                    let l = dst.local.ix();
                    mark[l] = stamp;
                    count[l] += 1;
                    if count[l] == 1 {
                        cands.push(dst.local);
                    }
                }
            }
        }
        let want = arm_list.len() as u32;
        let mut chosen = Vec::new();
        for &l in &cands {
            let i = l.ix();
            if count[i] == want && fills[i] == want && !borrowed[i] && !released[i] && !forced[i] {
                chosen.push(l);
                is_dest[i] = true;
            }
        }
        for &l in &cands {
            count[l.ix()] = 0;
        }
        if !chosen.is_empty() {
            dests.insert(g, chosen);
        }
    }

    // A reference owns nothing, so releasing one only empties it: it needs no slot and no flag.
    // Storing a reference in a slot would be storing a pointer into the frame, which the MIR
    // verifier forbids when the reference borrows a slot local.
    let is_ref: Vec<bool> = f
        .locals
        .iter()
        .map(|local| matches!(sir.ty(local.ty), STy::Ref(..)))
        .collect();
    let released: Vec<bool> = (0..n).map(|l| released[l] && !is_ref[l]).collect();
    let slot = (0..n)
        .map(|l| borrowed[l] || released[l] || forced[l] || (fills[l] > 1 && !is_dest[l]))
        .collect();
    Plan {
        slot,
        released,
        dests,
    }
}

struct Lower<'c, 'a> {
    cx: &'c mut Ctx<'a>,
    f: &'a sir::Function,
    e: Emit,
    store: Vec<Store>,
    dests: HashMap<usize, Vec<LocalId>>,
    /// The SSA value of each SSA local, set at its fill.
    cur: Vec<Option<ValueId>>,
    block: BlockId,
    frames: Vec<WFrame>,
    /// Whether each region is named by an exit, so that it is a labelled block with a join.
    targets: Vec<bool>,
    /// Whether each statement is in tail position (see `tail_statements`).
    tail: Vec<bool>,
    /// Whether the current block already ends in a tail call, so no jump or return follows.
    done: bool,
}

impl<'c, 'a> Lower<'c, 'a> {
    fn sir(&self) -> &'a sir::Module {
        self.cx.sir
    }

    fn err<T>(&self, message: impl Into<String>) -> Result<T, BuildError> {
        Err(BuildError {
            message: format!("in `{}`: {}", self.sir().name(self.f.name), message.into()),
        })
    }

    fn ty_of(&self, l: LocalId) -> sir::TyId {
        self.f.locals[l.ix()].ty
    }

    /// The type a place has, after its dereference and field steps.
    fn place_ty(&self, p: Place) -> sir::TyId {
        let mut ty = self.ty_of(p.local);
        if let (true, STy::Ref(_, target)) = (p.deref, self.sir().ty(ty)) {
            ty = target;
        }
        for &step in self.f.steps_of(&p) {
            if let STy::Data(d) = self.sir().ty(ty) {
                let ctor = sir::CtorId(self.sir().datas[d.ix()].ctors.start);
                ty = self.sir().fields_of(ctor)[step as usize].ty;
            }
        }
        ty
    }

    fn const_i64(&mut self, v: u64) -> ValueId {
        self.e.op1(
            self.block,
            Ty::I64,
            Op::Const {
                ty: Ty::I64,
                bits: v,
            },
        )
    }

    fn slot_addr(&mut self, slot: SlotId) -> ValueId {
        self.e.op1(self.block, Ty::Ptr, Op::SlotAddr(slot))
    }

    fn load(&mut self, base: ValueId, offset: u32, ty: Ty) -> ValueId {
        self.e.op1(
            self.block,
            ty,
            Op::Load {
                width: Width::W64,
                base,
                offset,
                alias: None,
            },
        )
    }

    fn store(&mut self, base: ValueId, offset: u32, value: ValueId) {
        self.e.op0(
            self.block,
            Op::Store {
                width: Width::W64,
                base,
                offset,
                alias: None,
                value,
            },
        );
    }

    /// The heap effect of a call: a call may allocate or free, and the alias class is the heap.
    fn heap_effect(&mut self) -> Effect {
        let heap = self.cx.sym("heap");
        Effect::Writes(self.e.alias_run(&[heap]))
    }

    /// The slot of a local, if it has one. The slots are made at the start of the function.
    fn slot_of(&self, l: LocalId) -> Option<(SlotId, Option<SlotId>)> {
        match self.store[l.ix()] {
            Store::Slot { slot, flag } => Some((slot, flag)),
            Store::Ssa => None,
        }
    }

    fn local_loc(&mut self, l: LocalId) -> Result<Loc, BuildError> {
        match self.slot_of(l) {
            Some((slot, _)) => {
                let a = self.slot_addr(slot);
                Ok(Loc::Addr(a, 0))
            }
            None => match self.cur[l.ix()] {
                Some(v) => Ok(Loc::Val(v)),
                None => self.err(format!(
                    "`{}` is read before it is filled",
                    self.sir().name(self.f.locals[l.ix()].name)
                )),
            },
        }
    }

    /// The value at a location, loaded if it is in memory.
    fn value_of(&mut self, loc: Loc, ty: Ty) -> ValueId {
        match loc {
            Loc::Val(v) => v,
            Loc::Addr(base, offset) => self.load(base, offset, ty),
        }
    }

    fn store_loc(&mut self, loc: Loc, value: ValueId) -> Result<(), BuildError> {
        match loc {
            Loc::Addr(base, offset) => {
                self.store(base, offset, value);
                Ok(())
            }
            Loc::Val(_) => self.err("a write to a value that is not in memory"),
        }
    }

    /// Fills a whole local: an SSA local takes the value, a slot local stores it, and a released
    /// local also sets its flag.
    fn fill_local(&mut self, l: LocalId, value: ValueId) {
        match self.slot_of(l) {
            None => self.cur[l.ix()] = Some(value),
            Some((slot, flag)) => {
                let a = self.slot_addr(slot);
                self.store(a, 0, value);
                if let Some(flag) = flag {
                    let fa = self.slot_addr(flag);
                    let one = self.const_i64(1);
                    self.store(fa, 0, one);
                }
            }
        }
    }

    /// Clears the flag of a released local that a statement consumes.
    fn clear_flag(&mut self, l: LocalId) {
        if let Some((_, Some(flag))) = self.slot_of(l) {
            let fa = self.slot_addr(flag);
            let zero = self.const_i64(0);
            self.store(fa, 0, zero);
        }
    }

    /// The location of a place. A field is at its record's pointer plus its offset.
    fn place_loc(&mut self, p: Place) -> Result<Loc, BuildError> {
        let mut loc = if p.deref {
            let r = self.local_loc(p.local)?;
            let target = self.value_of(r, Ty::Ptr);
            Loc::Addr(target, 0)
        } else {
            self.local_loc(p.local)?
        };
        let mut ty = self.ty_of(p.local);
        if let (true, STy::Ref(_, target)) = (p.deref, self.sir().ty(ty)) {
            ty = target;
        }
        for &step in self.f.steps_of(&p) {
            let STy::Data(d) = self.sir().ty(ty) else {
                return self.err("a field step on a value that is not a record");
            };
            let ctor = sir::CtorId(self.sir().datas[d.ix()].ctors.start);
            let field = self.sir().fields_of(ctor)[step as usize];
            let obj = self.value_of(loc, Ty::Ptr);
            loc = Loc::Addr(obj, field_offset(step as usize));
            ty = field.ty;
        }
        Ok(loc)
    }

    /// Consumes a place: a released local loses its flag, and a moved or dropped field is set to
    /// null, so that the record's drop skips it.
    fn consume(&mut self, p: Place, loc: Loc, ty: sir::TyId) -> Result<(), BuildError> {
        if p.path.len == 0 && !p.deref {
            self.clear_flag(p.local);
        } else if is_heap(self.sir(), ty) {
            let zero = self.const_i64(0);
            self.store_loc(loc, zero)?;
        }
        Ok(())
    }

    fn glue(&self, ty: sir::TyId) -> Result<crate::build::GlueOf, BuildError> {
        match self.sir().ty(ty) {
            STy::Data(d) => match self.cx.glue[d.ix()] {
                Some(g) => Ok(g),
                None => self.err("a heap value has no glue"),
            },
            _ => self.err("only a heap value has glue"),
        }
    }

    fn operand(&mut self, op: Operand) -> Result<ValueId, BuildError> {
        match op {
            Operand::Const(c) => Ok(self.const_i64(c as u64)),
            Operand::Move(p) => {
                let ty = self.place_ty(p);
                let loc = self.place_loc(p)?;
                let v = self.value_of(loc, repr(self.sir(), ty));
                self.consume(p, loc, ty)?;
                Ok(v)
            }
            Operand::Copy(p) => {
                let ty = self.place_ty(p);
                let loc = self.place_loc(p)?;
                let v = self.value_of(loc, repr(self.sir(), ty));
                self.copy_value(ty, v)
            }
        }
    }

    /// A copy of a value: a heap value is copied by its type's copy function, and a word is
    /// itself.
    fn copy_value(&mut self, ty: sir::TyId, v: ValueId) -> Result<ValueId, BuildError> {
        if !is_heap(self.sir(), ty) {
            return Ok(v);
        }
        let g = self.glue(ty)?;
        let out = self.e.value(Ty::Ptr);
        let args = self.e.list(&[v]);
        let effect = self.heap_effect();
        self.e.inst(
            self.block,
            Op::Call {
                callee: Callee::Direct(g.copy),
                args,
                effect,
            },
            &[out],
        );
        Ok(out)
    }

    fn operands(&mut self, range: Range) -> Result<Vec<ValueId>, BuildError> {
        let ops: Vec<Operand> = self.f.operands_of(range).to_vec();
        let mut out = Vec::with_capacity(ops.len());
        for op in ops {
            out.push(self.operand(op)?);
        }
        Ok(out)
    }

    fn rvalue(&mut self, rv: Rvalue) -> Result<ValueId, BuildError> {
        match rv {
            Rvalue::Use(op) => self.operand(op),
            Rvalue::Borrow(_, p) => {
                let loc = self.place_loc(p)?;
                match loc {
                    Loc::Addr(base, 0) => Ok(base),
                    Loc::Addr(base, offset) => {
                        let n = self.const_i64(u64::from(offset));
                        Ok(self.e.op1(self.block, Ty::Ptr, Op::PtrAdd { p: base, n }))
                    }
                    Loc::Val(_) => self.err("a borrow of a value that is not in memory"),
                }
            }
            Rvalue::Construct(ctor, args) => {
                let c = self.sir().ctors[ctor.ix()];
                let vals = self.operands(args)?;
                if self.sir().is_tag_type(c.data) {
                    return Ok(self.const_i64(u64::from(c.tag)));
                }
                let layout =
                    self.cx.ctor_layout[ctor.ix()].expect("a heap constructor has a layout");
                let n = self.e.op1(self.block, Ty::Ptr, Op::Alloc(layout));
                let tag = self.const_i64(u64::from(c.tag));
                self.store(n, crate::layout::TAG_OFFSET, tag);
                for (k, v) in vals.into_iter().enumerate() {
                    self.store(n, field_offset(k), v);
                }
                Ok(n)
            }
            Rvalue::Call(global, args) => {
                let def = self.sir().globals[global.ix()].def;
                let vals = self.operands(args)?;
                match def {
                    sir::GlobalDef::Fn(fid) => {
                        let callee = &self.sir().fns[fid.ix()];
                        let ret = repr(self.sir(), callee.ret);
                        let out = self.e.value(ret);
                        let list = self.e.list(&vals);
                        let effect = self.heap_effect();
                        self.e.inst(
                            self.block,
                            Op::Call {
                                callee: Callee::Direct(FuncId(fid.0)),
                                args: list,
                                effect,
                            },
                            &[out],
                        );
                        Ok(out)
                    }
                    sir::GlobalDef::Intrinsic(i) => {
                        let prim = self.sir().intrinsics[i as usize].prim;
                        let out = self.e.value(Ty::I64);
                        let Some(op) = intrinsic_op(prim, &vals) else {
                            return self.err(format!(
                                "`{}` is called with the wrong number of arguments",
                                prim.name()
                            ));
                        };
                        self.e.inst(self.block, op, &[out]);
                        Ok(out)
                    }
                    sir::GlobalDef::Undefined => self.err("a call of an undefined global"),
                }
            }
        }
    }

    fn stmt(&mut self, gidx: usize, stmt: Stmt) -> Result<(), BuildError> {
        match stmt {
            Stmt::Assign { dst, rv } => {
                if self.tail[gidx] && self.try_tail(dst, rv)? {
                    return Ok(());
                }
                let v = self.rvalue(rv)?;
                if dst.path.len == 0 && !dst.deref {
                    self.fill_local(dst.local, v);
                } else {
                    let loc = self.place_loc(dst)?;
                    self.store_loc(loc, v)?;
                }
            }
            Stmt::Replace { dst, src, old } => {
                let ty = self.place_ty(dst);
                let loc = self.place_loc(dst)?;
                let old_v = self.value_of(loc, repr(self.sir(), ty));
                let v = self.operand(src)?;
                self.store_loc(loc, v)?;
                self.fill_local(old, old_v);
            }
            Stmt::Drop(p) => {
                let ty = self.place_ty(p);
                let loc = self.place_loc(p)?;
                if is_heap(self.sir(), ty) {
                    let v = self.value_of(loc, Ty::Ptr);
                    self.consume(p, loc, ty)?;
                    self.drop_value(ty, v)?;
                } else {
                    self.consume(p, loc, ty)?;
                }
            }
            Stmt::Release(l) => self.release(l)?,
            Stmt::Block(id) => {
                if self.targets[id.ix()] {
                    self.frames
                        .push(WFrame::Block(BlockFrame { id, join: None }));
                }
                self.frames.push(WFrame::Region { id, pos: 0 });
            }
            Stmt::Exit(id) => self.exit(id)?,
            Stmt::Match { scrut, mode, arms } => self.start_match(gidx, scrut, mode, arms)?,
            Stmt::Unreachable => {
                self.e.term(self.block, Term::Unreachable);
                self.done = true;
            }
        }
        Ok(())
    }

    /// Whether a reference local borrows from this frame's own storage: a reference rooted in a
    /// local that is not a parameter. Such a reference points into a slot, so it may not be passed
    /// to a tail call.
    fn borrows_frame(&self, l: LocalId) -> bool {
        let mut stack = vec![l];
        while let Some(x) = stack.pop() {
            let local = &self.f.locals[x.ix()];
            if local.kind == LocalKind::Param {
                continue;
            }
            if !matches!(self.sir().ty(local.ty), STy::Ref(..)) {
                return true;
            }
            match local.roots {
                sir::Roots::None => {}
                sir::Roots::List(r) => stack.extend_from_slice(&self.f.lists[r.ix()]),
                sir::Roots::Inherit(b) => stack.push(b),
                // Unknown roots may be a frame local, so the reference is taken to borrow one.
                sir::Roots::Unknown => return true,
            }
        }
        false
    }

    /// Emits `_0 = call f(...)` as a tail call when it is in tail position, calls a function, and
    /// passes no reference into this frame. Returns whether it did; the caller lowers it as an
    /// ordinary call otherwise.
    fn try_tail(&mut self, dst: Place, rv: Rvalue) -> Result<bool, BuildError> {
        let Rvalue::Call(global, args) = rv else {
            return Ok(false);
        };
        if dst.path.len != 0 || dst.deref || dst.local != LocalId(0) {
            return Ok(false);
        }
        let sir::GlobalDef::Fn(fid) = self.sir().globals[global.ix()].def else {
            return Ok(false);
        };
        let ops: Vec<Operand> = self.f.operands_of(args).to_vec();
        for op in ops {
            if let Operand::Move(p) | Operand::Copy(p) = op
                && !p.deref
                && matches!(self.sir().ty(self.ty_of(p.local)), STy::Ref(..))
                && self.borrows_frame(p.local)
            {
                return Ok(false);
            }
        }
        let vals = self.operands(args)?;
        let list = self.e.list(&vals);
        self.e.tail_call(self.block, FuncId(fid.0), list);
        self.done = true;
        Ok(true)
    }

    /// Calls the drop function of a heap type on a value.
    fn drop_value(&mut self, ty: sir::TyId, v: ValueId) -> Result<(), BuildError> {
        let g = self.glue(ty)?;
        let args = self.e.list(&[v]);
        let effect = self.heap_effect();
        self.e.op0(
            self.block,
            Op::Call {
                callee: Callee::Direct(g.drop),
                args,
                effect,
            },
        );
        Ok(())
    }

    /// A release: if the flag is set, the local's value is dropped and the flag cleared. A local
    /// of a type with nothing to drop only clears its flag.
    fn release(&mut self, l: LocalId) -> Result<(), BuildError> {
        let Some((slot, Some(flag))) = self.slot_of(l) else {
            if matches!(self.sir().ty(self.ty_of(l)), STy::Ref(..)) {
                return Ok(());
            }
            return self.err("a released local has no flag");
        };
        let ty = self.ty_of(l);
        let fa = self.slot_addr(flag);
        let set = self.load(fa, 0, Ty::I64);
        if !is_heap(self.sir(), ty) {
            let zero = self.const_i64(0);
            self.store(fa, 0, zero);
            return Ok(());
        }
        let rel = self.e.block();
        let cont = self.e.block();
        let then = self.e.target(rel, &[]);
        let otherwise = self.e.target(cont, &[]);
        let at = self.block;
        self.e.term(
            at,
            Term::Branch {
                cond: set,
                then,
                otherwise,
            },
        );
        self.block = rel;
        let sa = self.slot_addr(slot);
        let v = self.load(sa, 0, Ty::Ptr);
        let fa = self.slot_addr(flag);
        let zero = self.const_i64(0);
        self.store(fa, 0, zero);
        self.drop_value(ty, v)?;
        self.e.jump(self.block, cont, &[]);
        self.block = cont;
        Ok(())
    }

    /// A match: a switch on the tag, one block per arm, and a join that takes the destinations.
    fn start_match(
        &mut self,
        gidx: usize,
        scrut: Place,
        mode: MatchMode,
        arms: Range,
    ) -> Result<(), BuildError> {
        let sty = self.place_ty(scrut);
        let data = match self.sir().ty(sty) {
            STy::Int => None,
            STy::Data(d) => Some(d),
            _ => return self.err("a match on a value that is not data or an integer"),
        };
        let sloc = self.place_loc(scrut)?;
        let obj = match data {
            Some(d) if !self.sir().is_tag_type(d) => Some(self.value_of(sloc, Ty::Ptr)),
            _ => None,
        };
        let tag = match obj {
            None => self.value_of(sloc, Ty::I64),
            Some(o) => self.load(o, 0, Ty::I64),
        };
        if mode == MatchMode::Move {
            self.consume(scrut, sloc, sty)?;
        }
        let arm_list: Vec<Arm> = self.f.arms_of(arms).to_vec();
        let arm_blocks: Vec<BlockId> = arm_list.iter().map(|_| self.e.block()).collect();
        let dests = self.dests.get(&gidx).cloned().unwrap_or_default();
        if arm_list.len() == 1 {
            self.e.jump(self.block, arm_blocks[0], &[]);
        } else {
            let mut cases = Vec::new();
            for (i, arm) in arm_list.iter().enumerate().take(arm_list.len() - 1) {
                let key = match arm.key {
                    ArmKey::Ctor(c) => i64::from(self.sir().ctors[c.ix()].tag),
                    ArmKey::Int(v) => v,
                    ArmKey::Default => return self.err("a default arm is not last"),
                };
                let target = self.e.target(arm_blocks[i], &[]);
                cases.push(Case { key, target });
            }
            let cases = self.e.cases(&cases);
            let last = arm_blocks[arm_list.len() - 1];
            let default = self.e.target(last, &[]);
            self.e.term(
                self.block,
                Term::Switch {
                    sel: tag,
                    cases,
                    default,
                },
            );
        }
        self.frames.push(WFrame::Arms(ArmsFrame {
            arms,
            live: false,
            mode,
            obj,
            arm_blocks,
            join: None,
            dests,
            join_params: Vec::new(),
            next: 0,
        }));
        self.start_arm(0)
    }

    /// Starts an arm: its binders take the fields, and the arm's region is entered.
    fn start_arm(&mut self, index: usize) -> Result<(), BuildError> {
        let (arm, mode, obj, block) = {
            let Some(WFrame::Arms(frame)) = self.frames.last_mut() else {
                unreachable!("an arm starts inside a match");
            };
            frame.next = index + 1;
            let arm: Arm = self.f.arms_of(frame.arms)[index];
            (arm, frame.mode, frame.obj, frame.arm_blocks[index])
        };
        self.block = block;
        self.done = false;
        let fields: Vec<sir::Field> = match arm.key {
            ArmKey::Ctor(c) => self.sir().fields_of(c).to_vec(),
            ArmKey::Int(_) | ArmKey::Default => Vec::new(),
        };
        let binders: Vec<LocalId> = self.f.binders_of(&arm).to_vec();
        for (k, (&b, field)) in binders.iter().zip(&fields).enumerate() {
            let Some(o) = obj else { continue };
            let off = field_offset(k);
            let v = match mode {
                MatchMode::Move => self.load(o, off, repr(self.sir(), field.ty)),
                MatchMode::Ref(_) => {
                    let n = self.const_i64(u64::from(off));
                    self.e.op1(self.block, Ty::Ptr, Op::PtrAdd { p: o, n })
                }
            };
            self.fill_local(b, v);
        }
        if let (MatchMode::Move, Some(o)) = (mode, obj) {
            self.e.op0(self.block, Op::Free(o));
        }
        self.frames.push(WFrame::Region {
            id: arm.body,
            pos: 0,
        });
        Ok(())
    }

    /// An arm has ended in the current block: it jumps to the join with the destinations, and the
    /// next arm starts, or the join becomes current.
    fn arm_end(&mut self) -> Result<(), BuildError> {
        let index = self.frames.len() - 1;
        let Some(WFrame::Arms(frame)) = self.frames.last() else {
            unreachable!("an arm ends inside a match");
        };
        let dests = frame.dests.clone();
        let next = frame.next;
        let count = self.f.arms_of(frame.arms).len();
        if !self.done {
            let join = self.join_at(index);
            let mut args = Vec::with_capacity(dests.len());
            for &d in &dests {
                match self.cur[d.ix()] {
                    Some(v) => args.push(v),
                    None => return self.err("a match destination is not filled by an arm"),
                }
            }
            self.e.jump(self.block, join, &args);
            if let Some(WFrame::Arms(frame)) = self.frames.last_mut() {
                frame.live = true;
            }
        }
        self.done = false;
        if next < count {
            return self.start_arm(next);
        }
        let Some(WFrame::Arms(frame)) = self.frames.pop() else {
            unreachable!("the frame is an arms frame");
        };
        if !frame.live {
            // Every arm ended on an unreachable path: so does the code after the match.
            self.done = true;
            return self.unwind_dead();
        }
        let join = frame.join.expect("a live arm made the join");
        self.block = join;
        for (&d, &p) in dests.iter().zip(&frame.join_params) {
            self.cur[d.ix()] = Some(p);
        }
        Ok(())
    }

    /// The join of the arms frame at `index`, made with its destination parameters the first time
    /// a path reaches it.
    fn join_at(&mut self, index: usize) -> BlockId {
        let Some(WFrame::Arms(frame)) = self.frames.get(index) else {
            unreachable!("the frame is an arms frame");
        };
        if let Some(join) = frame.join {
            return join;
        }
        let dests = frame.dests.clone();
        let join = self.e.block();
        let mut params = Vec::with_capacity(dests.len());
        for &dl in &dests {
            let ty = repr(self.sir(), self.ty_of(dl));
            params.push(self.e.param(join, ty));
        }
        if let Some(WFrame::Arms(frame)) = self.frames.get_mut(index) {
            frame.join = Some(join);
            frame.join_params = params;
        }
        join
    }

    /// An unreachable statement ended the path: the regions it is in are left without their ends,
    /// up to the arm it ends in, which then ends as an arm does. The regions of a function that
    /// has no match are simply left.
    fn unwind_dead(&mut self) -> Result<(), BuildError> {
        loop {
            match self.frames.last() {
                Some(WFrame::Region { .. }) => {
                    self.frames.pop();
                }
                Some(WFrame::Arms(_)) => return self.arm_end(),
                Some(WFrame::Block(_)) => {
                    if self.block_end(false)? {
                        return Ok(());
                    }
                }
                None => return Ok(()),
            }
        }
    }

    /// A path leaves the labelled block `target`: it jumps to the block's join, and its path is
    /// then dead, as an unreachable path is.
    fn exit(&mut self, target: sir::RegionId) -> Result<(), BuildError> {
        let index = self
            .frames
            .iter()
            .rposition(|f| matches!(f, WFrame::Block(b) if b.id == target));
        let Some(index) = index else {
            return self.err("an exit names a block that is not open");
        };
        let join = self.join_block_at(index);
        self.e.jump(self.block, join, &[]);
        self.done = true;
        Ok(())
    }

    /// The join of the labelled block at `index`, made the first time a path reaches it.
    fn join_block_at(&mut self, index: usize) -> BlockId {
        let Some(WFrame::Block(frame)) = self.frames.get(index) else {
            unreachable!("the frame is a block");
        };
        if let Some(join) = frame.join {
            return join;
        }
        let join = self.e.block();
        if let Some(WFrame::Block(frame)) = self.frames.get_mut(index) {
            frame.join = Some(join);
        }
        join
    }

    /// The end of a labelled block, by its region's end (`fallthrough`) or by a dead path. If a
    /// path reached its join, the join becomes current and the code after the block runs; the
    /// return says whether it did. Otherwise the path after the block is dead too.
    fn block_end(&mut self, fallthrough: bool) -> Result<bool, BuildError> {
        let index = self.frames.len() - 1;
        if fallthrough && !self.done {
            let join = self.join_block_at(index);
            self.e.jump(self.block, join, &[]);
        }
        let Some(WFrame::Block(frame)) = self.frames.pop() else {
            unreachable!("the frame is a block");
        };
        self.done = false;
        let Some(join) = frame.join else {
            self.done = true;
            return Ok(false);
        };
        self.block = join;
        Ok(true)
    }

    /// The whole function: its entry block, its statements, and its return.
    fn body(&mut self) -> Result<(), BuildError> {
        let f = self.f;
        let entry = self.e.block();
        self.block = entry;
        // The flags of released locals start empty.
        for l in 0..f.locals.len() {
            if let Some((_, Some(flag))) = self.slot_of(LocalId(l as u32)) {
                let fa = self.slot_addr(flag);
                let zero = self.const_i64(0);
                self.store(fa, 0, zero);
            }
        }
        for &p in &f.params {
            let ty = repr(self.sir(), self.ty_of(p));
            let v = self.e.param(entry, ty);
            self.fill_local(p, v);
        }
        self.frames.push(WFrame::Region {
            id: sir::RegionId(0),
            pos: 0,
        });
        while let Some(top) = self.frames.last() {
            let WFrame::Region { id, pos } = *top else {
                unreachable!("an arms frame is never on top between statements");
            };
            let stmts = f.regions[id.ix()].stmts;
            if (pos as usize) < stmts.count() {
                let gidx = stmts.ix().start + pos as usize;
                if let Some(WFrame::Region { pos, .. }) = self.frames.last_mut() {
                    *pos += 1;
                }
                // After a tail call the rest of the path is dead: its frames are walked, not lowered.
                if self.done {
                    continue;
                }
                let stmt = f.stmts[gidx];
                self.e.span = f.spans[gidx].map(|s| self.cx.span_of(s));
                self.stmt(gidx, stmt)?;
                self.e.span = None;
                if matches!(stmt, Stmt::Unreachable | Stmt::Exit(_)) {
                    self.unwind_dead()?;
                }
            } else {
                self.frames.pop();
                match self.frames.last() {
                    Some(WFrame::Arms(_)) => self.arm_end()?,
                    Some(WFrame::Block(_)) => {
                        let live = self.block_end(true)?;
                        if !live {
                            self.unwind_dead()?;
                        }
                    }
                    _ => {}
                }
            }
        }
        if self.done {
            return Ok(());
        }
        let ret = self.ty_of(LocalId(0));
        let loc = self.local_loc(LocalId(0))?;
        let v = self.value_of(loc, repr(self.sir(), ret));
        self.e.ret(self.block, &[v]);
        Ok(())
    }
}
