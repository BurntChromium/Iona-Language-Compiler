//! Lowering of one SIR function to MIR.
//!
//! A first pass counts, for each local, how many times it is filled, whether it is borrowed or
//! released, and which matches it is the destination of. The counts decide storage. A local that
//! is filled once, and never borrowed or released, is an SSA value. A match destination is an SSA
//! value too, and each arm's fill becomes an argument of the join block. Every other local lives in
//! a stack slot, and a released one has a flag word beside it, set while it holds a value. Only a
//! local whose type has heap parts is released at all: a release of any other local is dropped
//! in the first pass, so a scalar never costs a slot or a flag. The
//! pass is linear: each statement and each arm's fills are looked at a constant number of times.
//!
//! The second pass walks the regions with an explicit stack, so nesting costs heap, not Rust
//! stack. A match opens its arms and its join, and a region's end is the end of its frame.

use std::collections::HashMap;

use crate::build::emit::Emit;
use crate::build::{
    BuildError, Ctx, SLICE_BUFFER, SLICE_LEN, SLICE_START, field_offset, is_heap,
    is_intrinsic_int_view_param, repr,
};
use crate::layout::TAG_OFFSET;
use crate::model::{
    BinOp, BlockId, Callee, Case, Effect, FuncId, Function, Op, SlotId, Term, Ty, UnOp, ValueId,
    Width,
};
use iona_bc::runtime::Runtime;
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
    For(ForFrame),
    With,
}

struct ForFrame {
    i_val: ValueId,
    end_v: ValueId,
    header: BlockId,
    exit_blk: BlockId,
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
    /// Whether each local is released and has heap parts, so that it has a flag beside its slot.
    released: Vec<bool>,
    /// Whether each local's value has heap parts.
    heap: Vec<bool>,
    /// The destinations of each match, by its index in the function's statements.
    dests: HashMap<usize, Vec<LocalId>>,
    /// Each local that is a view borrow of a place, used once as an argument of an intrinsic at a
    /// view of an `Int`: the borrow is not made, and the call reads the place's value itself. The
    /// view reads its referent when the intrinsic runs, so the place is read after the operands
    /// before it are evaluated, which is what a view means.
    views: Vec<Option<Place>>,
}

/// Whether a value of type `ty` carries a Perceus reference count at runtime: heap data types
/// and `Int` (unboxed `i63` fast path, heap `BigInt` cold path).
fn needs_rc(m: &sir::Module, ty: sir::TyId) -> bool {
    is_heap(m, ty) || matches!(m.ty(ty), STy::Int)
}

/// The runtime intrinsic for an arbitrary-precision `Int` operator, if `prim` is one.
fn int_runtime(prim: Primitive) -> Option<Runtime> {
    match prim {
        Primitive::Add => Some(Runtime::IntAdd),
        Primitive::Sub => Some(Runtime::IntSub),
        Primitive::Mul => Some(Runtime::IntMul),
        Primitive::Div => Some(Runtime::IntDiv),
        Primitive::Rem => Some(Runtime::IntRem),
        Primitive::Neg => Some(Runtime::IntNeg),
        Primitive::Eq => Some(Runtime::IntEq),
        Primitive::Lt => Some(Runtime::IntLt),
        Primitive::Le => Some(Runtime::IntLe),
        _ => None,
    }
}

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
        Primitive::Lt => bin(BinOp::Lt),
        Primitive::Le => bin(BinOp::Le),
        Primitive::Ltu => bin(BinOp::Ltu),
        // The buffer operations are runtime calls, and are not lowered yet.
        Primitive::BufNew
        | Primitive::BufCapacity
        | Primitive::BufLen
        | Primitive::BufPush
        | Primitive::BufPop
        | Primitive::BufGrow
        | Primitive::BufDelete
        | Primitive::BufAt
        | Primitive::BufAtEdit
        | Primitive::BufSlice
        | Primitive::BufSliceEdit
        | Primitive::SliceLen
        | Primitive::SliceAt
        | Primitive::SliceAtEdit
        | Primitive::SliceSwap
        | Primitive::SliceCopy
        | Primitive::SliceSplitMut
        | Primitive::BytesCompare
        | Primitive::ByteToInt
        | Primitive::ByteFromInt
        | Primitive::U64FromInt
        | Primitive::U64ToInt
        | Primitive::IntToBytes
        | Primitive::U64WrappingAdd
        | Primitive::U64WrappingSub
        | Primitive::U64WrappingMul
        | Primitive::U64And
        | Primitive::U64Or
        | Primitive::U64Xor
        | Primitive::U64Not
        | Primitive::U64Shl
        | Primitive::U64Shr
        | Primitive::U64FoldMul
        | Primitive::U64Eq
        | Primitive::U64Lt
        | Primitive::ChanSpawn
        | Primitive::ChanSend
        | Primitive::ChanRecv
        | Primitive::ChanChoose
        | Primitive::ChanOffer
        | Primitive::ChanClose
        | Primitive::TimerNew => None,
    }
}

/// Lowers one function. The SIR must have been verified.
pub fn lower<'a>(cx: &mut Ctx<'a>, f: &'a sir::Function) -> Result<Function, BuildError> {
    let name = cx.sym(cx.sir.name(f.name));
    let ret = repr(cx.sir, f.ret);
    let plan = plan(cx.sir, f);
    let mut e = Emit::new(name, vec![ret]);
    e.borrows = matches!(cx.sir.ty(f.ret), STy::Ref(..));
    let mut store = Vec::with_capacity(plan.slot.len());
    for (l, &in_slot) in plan.slot.iter().enumerate() {
        store.push(if in_slot {
            let slot = e.slot(8);
            // `Int` locals are self-tagged (`LSB = 1` = tagged i63 zero, no-op release), so they
            // need no separate 8-byte drop flag slot.
            let flag = (plan.released[l] && !matches!(cx.sir.ty(f.locals[l].ty), STy::Int))
                .then(|| e.slot(8));
            Store::Slot { slot, flag }
        } else {
            Store::Ssa
        });
    }
    let tail = f.tail.clone();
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
        heap: plan.heap,
        released: plan.released,
        dests: plan.dests,
        views: plan.views,
        cur: vec![None; f.locals.len()],
        block: BlockId(0),
        frames: Vec::new(),
        block_index: vec![usize::MAX; f.regions.len()],
        targets,
        tail,
        done: false,
        reuse_pool: Vec::new(),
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
            // An exit to the body ends the function: its join returns `_0`, which the paths that
            // reach it fill from different blocks, so `_0` lives in a slot.
            // The body is not a block inside the function: its locals are not stored in slots
            // for that reason.
            if id == sir::RegionId(0) {
                forced[0] = true;
                continue;
            }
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
                Stmt::For { body, .. } => work.push(body),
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

/// Counts one use of the local a value operand reads.
fn count_use(uses: &mut [u32], op: Operand) {
    if let Operand::Copy(p) | Operand::Move(p) = op {
        uses[p.local.ix()] += 1;
    }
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
            Stmt::Assign { dst, .. } => {
                if dst.path.len == 0 && !dst.deref {
                    fills[dst.local.ix()] += 1;
                }
            }
            Stmt::Replace { dst, old, .. } => {
                if dst.path.len == 0 && !dst.deref {
                    fills[dst.local.ix()] += 1;
                }
                fills[old.ix()] += 1;
            }
            Stmt::Release(l) => released[l.ix()] = true,
            Stmt::For { var, .. } => fills[var.ix()] += 2,
            Stmt::WithProvider { provider, .. } => borrowed[provider.ix()] = true,
            Stmt::Drop(_)
            | Stmt::Block(_)
            | Stmt::Match { .. }
            | Stmt::Unreachable
            | Stmt::Exit(_) => {}
        }
    }

    // Each local's uses: every place that names it other than its own whole fill. A local used
    // once, as an `Int` view argument of an intrinsic, is read at that call (see `views`).
    let mut uses = vec![0u32; n];
    let mut int_view_arg = vec![false; n];
    for stmt in &f.stmts {
        match *stmt {
            Stmt::Assign { dst, rv } => {
                if dst.path.len > 0 || dst.deref {
                    uses[dst.local.ix()] += 1;
                }
                match rv {
                    Rvalue::Use(op) => count_use(&mut uses, op),
                    Rvalue::Widen(w) => count_use(&mut uses, w.src),
                    Rvalue::Borrow(_, p) => uses[p.local.ix()] += 1,
                    Rvalue::Construct(_, _, args)
                    | Rvalue::HostCall(_, _, args)
                    | Rvalue::MakeClosure(_, args) => {
                        for &op in f.operands_of(args) {
                            count_use(&mut uses, op);
                        }
                    }
                    Rvalue::CallValue(callee, args) => {
                        count_use(&mut uses, callee);
                        for &op in f.operands_of(args) {
                            count_use(&mut uses, op);
                        }
                    }
                    Rvalue::Call(global, _, args, _) => {
                        let intrinsic = match sir.globals[global.ix()].def {
                            sir::GlobalDef::Intrinsic(i) => Some(i),
                            _ => None,
                        };
                        for (k, &op) in f.operands_of(args).iter().enumerate() {
                            count_use(&mut uses, op);
                            let view_int =
                                intrinsic.is_some_and(|i| is_intrinsic_int_view_param(sir, i, k));
                            if let Operand::Copy(p) | Operand::Move(p) = op
                                && view_int
                                && p.path.len == 0
                                && !p.deref
                            {
                                int_view_arg[p.local.ix()] = true;
                            }
                        }
                    }
                }
            }
            Stmt::Replace { dst, src, .. } => {
                if dst.path.len > 0 || dst.deref {
                    uses[dst.local.ix()] += 1;
                }
                count_use(&mut uses, src);
            }
            Stmt::Drop(p) => uses[p.local.ix()] += 1,
            Stmt::Release(l) => uses[l.ix()] += 1,
            Stmt::Match { scrut, .. } => uses[scrut.local.ix()] += 1,
            Stmt::For { start, end, .. } => {
                count_use(&mut uses, start);
                count_use(&mut uses, end);
            }
            Stmt::WithProvider { provider, .. } => uses[provider.ix()] += 1,
            Stmt::Block(_) | Stmt::Exit(_) | Stmt::Unreachable => {}
        }
    }
    let mut views: Vec<Option<Place>> = vec![None; n];
    for stmt in &f.stmts {
        if let Stmt::Assign {
            dst,
            rv: Rvalue::Borrow(sir::RefMode::View, p),
        } = *stmt
            && dst.path.len == 0
            && !dst.deref
        {
            let l = dst.local.ix();
            if fills[l] == 1 && uses[l] == 1 && int_view_arg[l] {
                views[l] = Some(p);
            }
        }
    }
    // A borrow that is made marks its place as borrowed, so the place lives in memory.
    for stmt in &f.stmts {
        if let Stmt::Assign { dst, rv } = *stmt
            && let Rvalue::Borrow(_, p) = rv
            && !p.deref
            && p.path.len == 0
            && !(dst.path.len == 0 && !dst.deref && views[dst.local.ix()].is_some())
        {
            borrowed[p.local.ix()] = true;
        }
    }

    // A local that a labelled block fills and that the block does not declare is stored in a slot:
    // its value reaches the code after the block by any of the block's exits, not by one join.
    let forced = forced_slots(f);

    // Whether each local's value has heap parts: its type has a heap field or is one. This is
    // decided once per local, here, and the lowering reads it from the plan. A scalar, a tag and a
    // reference own nothing, so a release of one does nothing, and it needs neither a flag nor a
    // slot. Storing a reference in a slot would also be storing a pointer into the frame, which the
    // MIR verifier forbids when the reference borrows a slot local. A record or enum with a heap
    // field is heap, so it keeps its flag.
    let heap: Vec<bool> = f
        .locals
        .iter()
        .map(|local| needs_rc(sir, local.ty))
        .collect();
    for (l, &h) in heap.iter().enumerate() {
        released[l] &= h;
    }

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
            if count[i] == want
                && fills[i] == want
                && !borrowed[i]
                && !released[i]
                && !forced[i]
                && views[i].is_none()
            {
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

    let slot = (0..n)
        .map(|l| borrowed[l] || released[l] || forced[l] || (fills[l] > 1 && !is_dest[l]))
        .collect();
    Plan {
        slot,
        released,
        heap,
        dests,
        views,
    }
}

struct Lower<'c, 'a> {
    cx: &'c mut Ctx<'a>,
    f: &'a sir::Function,
    e: Emit,
    store: Vec<Store>,
    /// Whether each local's value has heap parts or `Int`, as the plan decided.
    heap: Vec<bool>,
    /// Whether each local is ever released by `Stmt::Release`.
    released: Vec<bool>,
    dests: HashMap<usize, Vec<LocalId>>,
    /// The view borrows that are read at their call, see [`Plan::views`].
    views: Vec<Option<Place>>,
    /// The SSA value of each SSA local, set at its fill.
    cur: Vec<Option<ValueId>>,
    block: BlockId,
    frames: Vec<WFrame>,
    /// The frame index of each open labelled block, by its region, or `usize::MAX`: an exit finds
    /// its block in constant time, not by scanning the frames above it.
    block_index: Vec<usize>,
    /// Whether each region is named by an exit, so that it is a labelled block with a join.
    targets: Vec<bool>,
    /// Whether each statement is in tail position, as the SIR sealed it.
    tail: Vec<bool>,
    /// Whether the current block already ends in a tail call, so no jump or return follows.
    done: bool,
    /// Deferred `Op::Free(o)` from `MatchMode::Move` arms in the current block, paired with their
    /// `LayoutId` so a subsequent same-layout constructor allocation can reuse `o` in place.
    reuse_pool: Vec<(crate::model::LayoutId, ValueId)>,
}

impl<'c, 'a> Lower<'c, 'a> {
    fn sir(&self) -> &'a sir::Module {
        self.cx.sir
    }

    fn flush_reuse(&mut self) {
        if !self.reuse_pool.is_empty() {
            let pending = std::mem::take(&mut self.reuse_pool);
            for (_, o) in pending {
                self.e.op0(self.block, Op::Free(o));
            }
        }
    }

    fn alloc_or_reuse(&mut self, block: BlockId, layout: crate::model::LayoutId) -> ValueId {
        if block == self.block
            && let Some(pos) = self.reuse_pool.iter().rposition(|&(l, _)| l == layout)
        {
            return self.reuse_pool.swap_remove(pos).1;
        }
        self.e.op1(block, Ty::Ptr, Op::Alloc(layout))
    }

    /// A call of a buffer operation, at the current block, which is left at the block where the call's
    /// value is ready. The buffer runs as runtime calls on words, one word for each element. The
    /// `Option` and `Result` it returns are built here, from the constructors of the instance the
    /// intrinsic returns, after a branch on the runtime's flag.
    fn buffer_call(
        &mut self,
        i: u32,
        prim: Primitive,
        vals: &[ValueId],
        recv_uniq: bool,
    ) -> Result<ValueId, BuildError> {
        // The element was decided when the intrinsic was made, so it is read here, not worked out.
        let ret = self.sir().intrinsics[i as usize].ret;
        let elem = self.sir().intrinsics[i as usize]
            .elem
            .ok_or_else(|| BuildError {
                message: format!("`{}` names no buffer element", prim.name()),
            })?;
        let word = repr(self.sir(), elem);
        let block = self.block;
        // A buffer taken by reference is a pointer to the place that holds the buffer's object.
        let mut vals = vals.to_vec();
        if matches!(
            prim,
            Primitive::BufCapacity
                | Primitive::BufLen
                | Primitive::BufPush
                | Primitive::BufPop
                | Primitive::BufGrow
                | Primitive::BufAt
                | Primitive::BufAtEdit
                | Primitive::BufSlice
                | Primitive::BufSliceEdit
                | Primitive::SliceLen
                | Primitive::SliceAt
                | Primitive::SliceAtEdit
                | Primitive::SliceSwap
                | Primitive::SliceCopy
                | Primitive::SliceSplitMut
        ) {
            let slot_ptr = vals[0];
            let loaded = self.load(slot_ptr, 0, Ty::Ptr);
            vals[0] = if !recv_uniq
                && matches!(
                    prim,
                    Primitive::BufPush | Primitive::BufPop | Primitive::BufGrow
                ) {
                // Perceus CoW guard: no-op when rc == 1, clones when shared.
                let uniq = self.e.op1(block, Ty::Ptr, Op::Cow(loaded));
                self.store(slot_ptr, 0, uniq);
                uniq
            } else {
                loaded
            };
            if prim == Primitive::SliceCopy {
                vals[1] = self.load(vals[1], 0, Ty::Ptr);
            }
        }
        let vals = &vals[..];
        match prim {
            Primitive::BufNew => {
                // The element's width in bytes is the buffer's, recorded in its header.
                let max = self.const_i64(i64::MAX as u64);
                let cap = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::IntClampLen,
                    &[vals[0], max],
                    Ty::I64,
                )[0];
                self.release_int(vals[0]);
                let width = self.const_i64(crate::build::elem_width(self.sir(), elem) as u64);
                let out = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::BufNew,
                    &[cap, width],
                    word,
                )[0];
                Ok(out)
            }
            Primitive::BufCapacity | Primitive::BufLen => {
                let runtime = if prim == Primitive::BufLen {
                    Runtime::BufLen
                } else {
                    Runtime::BufCapacity
                };
                let raw = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    runtime,
                    vals,
                    word,
                )[0];
                Ok(self.tag_raw_i64(raw))
            }
            Primitive::BufGrow => {
                let max = self.const_i64(i64::MAX as u64);
                let cap = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::IntClampLen,
                    &[vals[1], max],
                    Ty::I64,
                )[0];
                self.release_int(vals[1]);
                crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::BufGrow,
                    &[vals[0], cap],
                    word,
                );
                Ok(self.const_i64(0))
            }
            Primitive::BufPush => {
                let outs = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::BufPush,
                    vals,
                    word,
                );
                // Ok(()) when the flag is set; otherwise Err with the element given back.
                let (ok_ctor, err_ctor) = self.two_ctors(ret, "Result")?;
                let unit = self.e.op1(
                    block,
                    Ty::I64,
                    Op::Const {
                        ty: Ty::I64,
                        bits: 0,
                    },
                );
                self.branch_join(
                    outs[0],
                    |s, b| s.alloc_ctor(b, ok_ctor, &[unit]),
                    |s, b| s.alloc_ctor(b, err_ctor, &[outs[1]]),
                )
            }
            Primitive::BufPop => {
                let outs = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::BufPop,
                    vals,
                    word,
                );
                let (some, none) = self.two_ctors(ret, "Option")?;
                self.branch_join(
                    outs[0],
                    |s, b| s.alloc_ctor(b, some, &[outs[1]]),
                    |s, b| s.alloc_ctor(b, none, &[]),
                )
            }
            Primitive::BufAt | Primitive::BufAtEdit => {
                // Some(reference) when the index is below the fill mark, otherwise None.
                let idx = self.int_index_or_oob(vals[1])?;
                let outs = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    self.block,
                    Runtime::BufAt,
                    &[vals[0], idx],
                    word,
                );
                let (some, none) = self.two_ctors(ret, "Option")?;
                self.branch_join(
                    outs[0],
                    |s, b| s.alloc_ctor(b, some, &[outs[1]]),
                    |s, b| s.alloc_ctor(b, none, &[]),
                )
            }
            Primitive::BufSlice | Primitive::BufSliceEdit => {
                // Heap-allocate the slice header so Slice[T] is first-class, retain the backing
                // buffer so it outlives CoW mutations and resizes. The returned Slice[T] is owned,
                // so normal local/value drop glue handles its Op::Release.
                let len = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::BufLen,
                    vals,
                    word,
                )[0];
                let p = self.e.op1(block, Ty::Ptr, Op::Alloc(self.cx.slice_header));
                self.e.op0(block, Op::Retain(vals[0]));
                let first = self.const_i64(0);
                self.store(p, SLICE_BUFFER, vals[0]);
                self.store(p, SLICE_START, first);
                self.store(p, SLICE_LEN, len);
                Ok(p)
            }
            Primitive::SliceLen => {
                let raw = self.load(vals[0], SLICE_LEN, Ty::I64);
                Ok(self.tag_raw_i64(raw))
            }
            Primitive::SliceAt | Primitive::SliceAtEdit => {
                // The element at `start + i` when `i` is below the length, which the buffer's own
                // check then confirms; otherwise none.
                let idx = self.int_index_or_oob(vals[1])?;
                let buffer = self.load(vals[0], SLICE_BUFFER, Ty::Ptr);
                let start = self.load(vals[0], SLICE_START, Ty::I64);
                let len = self.load(vals[0], SLICE_LEN, Ty::I64);
                let b = self.block;
                let inside = self.e.op1(
                    b,
                    Ty::I64,
                    Op::Bin {
                        op: BinOp::Ltu,
                        a: idx,
                        b: len,
                    },
                );
                let at = self.e.op1(
                    b,
                    Ty::I64,
                    Op::Bin {
                        op: BinOp::Add,
                        a: start,
                        b: idx,
                    },
                );
                let outs = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    b,
                    Runtime::BufAt,
                    &[buffer, at],
                    word,
                );
                let found = self.e.op1(
                    b,
                    Ty::I64,
                    Op::Bin {
                        op: BinOp::And,
                        a: outs[0],
                        b: inside,
                    },
                );
                let (some, none) = self.two_ctors(ret, "Option")?;
                self.branch_join(
                    found,
                    |s, b| s.alloc_ctor(b, some, &[outs[1]]),
                    |s, b| s.alloc_ctor(b, none, &[]),
                )
            }
            Primitive::SliceSwap => {
                let (buffer, start, len) = self.slice_fields(vals[0]);
                let i = self.int_index_or_oob(vals[1])?;
                let j = self.int_index_or_oob(vals[2])?;
                let out = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    self.block,
                    Runtime::SliceSwap,
                    &[buffer, start, len, i, j],
                    word,
                )[0];
                Ok(out)
            }
            Primitive::SliceCopy => {
                let (from, from_start, from_len) = self.slice_fields(vals[0]);
                let (to, to_start, to_len) = self.slice_fields(vals[1]);
                let out = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::SliceCopy,
                    &[from, from_start, from_len, to, to_start, to_len],
                    word,
                )[0];
                Ok(out)
            }
            Primitive::SliceSplitMut => {
                let (buffer, start, len) = self.slice_fields(vals[0]);
                let b = self.block;
                // Clamp mid to [0, len] via Runtime::IntClampLen (handles negative/huge BigInts).
                let mid = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    b,
                    Runtime::IntClampLen,
                    &[vals[1], len],
                    Ty::I64,
                )[0];
                self.release_int(vals[1]);
                let r_start = self.e.op1(
                    b,
                    Ty::I64,
                    Op::Bin {
                        op: BinOp::Add,
                        a: start,
                        b: mid,
                    },
                );
                let r_len = self.e.op1(
                    b,
                    Ty::I64,
                    Op::Bin {
                        op: BinOp::Sub,
                        a: len,
                        b: mid,
                    },
                );
                let left = self.e.op1(b, Ty::Ptr, Op::Alloc(self.cx.slice_header));
                self.e.op0(b, Op::Retain(buffer));
                self.store(left, SLICE_BUFFER, buffer);
                self.store(left, SLICE_START, start);
                self.store(left, SLICE_LEN, mid);
                let right = self.e.op1(b, Ty::Ptr, Op::Alloc(self.cx.slice_header));
                self.e.op0(b, Op::Retain(buffer));
                self.store(right, SLICE_BUFFER, buffer);
                self.store(right, SLICE_START, r_start);
                self.store(right, SLICE_LEN, r_len);
                let split_ctor = match self.sir().ty(ret) {
                    sir::Ty::Data(d) => {
                        let ctors = self.sir().datas[d.ix()].ctors;
                        if ctors.len == 1 {
                            sir::CtorId(ctors.start)
                        } else {
                            return self
                                .err("`Split` must have exactly one constructor".to_owned());
                        }
                    }
                    _ => return self.err("`slice_split_mut` must return `Split[T]`".to_owned()),
                };
                self.alloc_ctor(b, split_ctor, &[left, right])
            }
            Primitive::BufDelete => {
                let outs = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    block,
                    Runtime::BufDelete,
                    vals,
                    word,
                );
                let (ok_ctor, err_ctor) = self.two_ctors(ret, "Result")?;
                let unit = self.e.op1(
                    block,
                    Ty::I64,
                    Op::Const {
                        ty: Ty::I64,
                        bits: 0,
                    },
                );
                self.branch_join(
                    outs[0],
                    |s, b| s.alloc_ctor(b, ok_ctor, &[unit]),
                    |s, b| s.alloc_ctor(b, err_ctor, &[vals[0]]),
                )
            }
            _ => Err(BuildError {
                message: format!("`{}` is not a buffer operation", prim.name()),
            }),
        }
    }

    /// Branches on a flag and joins the two arms' heap values in a block of their own, which becomes
    /// the current block. Each arm builds its value in the block it is given.
    fn branch_join(
        &mut self,
        flag: ValueId,
        yes: impl FnOnce(&mut Self, BlockId) -> Result<ValueId, BuildError>,
        no: impl FnOnce(&mut Self, BlockId) -> Result<ValueId, BuildError>,
    ) -> Result<ValueId, BuildError> {
        self.branch_join_ty(flag, Ty::Ptr, yes, no)
    }

    fn branch_join_ty(
        &mut self,
        flag: ValueId,
        ty: Ty,
        yes: impl FnOnce(&mut Self, BlockId) -> Result<ValueId, BuildError>,
        no: impl FnOnce(&mut Self, BlockId) -> Result<ValueId, BuildError>,
    ) -> Result<ValueId, BuildError> {
        let head = self.block;
        let then = self.e.block();
        let otherwise = self.e.block();
        let join = self.e.block();
        let result = self.e.param(join, ty);
        let (t, o) = (self.e.target(then, &[]), self.e.target(otherwise, &[]));
        self.e.term(
            head,
            Term::Branch {
                cond: flag,
                then: t,
                otherwise: o,
            },
        );
        // Each arm builds its value in its own block, which does not open another.
        let yes_value = yes(self, then)?;
        self.e.jump(then, join, &[yes_value]);
        let no_value = no(self, otherwise)?;
        self.e.jump(otherwise, join, &[no_value]);
        self.block = join;
        Ok(result)
    }

    /// Builds a heap constructor's object in a block: its layout, its tag, and its fields in order.
    fn alloc_ctor(
        &mut self,
        block: BlockId,
        ctor: sir::CtorId,
        fields: &[ValueId],
    ) -> Result<ValueId, BuildError> {
        let layout = self.cx.ctor_layout[ctor.ix()].ok_or_else(|| BuildError {
            message: "a buffer's result constructor has no layout".to_owned(),
        })?;
        let tag = self.sir().ctors[ctor.ix()].tag;
        let n = self.e.op1(block, Ty::Ptr, Op::Alloc(layout));
        let tag = self.e.op1(
            block,
            Ty::I64,
            Op::Const {
                ty: Ty::I64,
                bits: u64::from(tag),
            },
        );
        self.e.op0(
            block,
            Op::Store {
                width: Width::W64,
                base: n,
                offset: TAG_OFFSET,
                alias: None,
                value: tag,
            },
        );
        for (k, &v) in fields.iter().enumerate() {
            self.e.op0(
                block,
                Op::Store {
                    width: Width::W64,
                    base: n,
                    offset: field_offset(k),
                    alias: None,
                    value: v,
                },
            );
        }
        Ok(n)
    }

    /// The two constructors of a data instance, in declaration order.
    fn two_ctors(
        &self,
        ty: sir::TyId,
        role: &str,
    ) -> Result<(sir::CtorId, sir::CtorId), BuildError> {
        let d = match self.sir().ty(ty) {
            STy::Data(d) => d,
            _ => {
                return Err(BuildError {
                    message: format!("a buffer's {role} result is not a data type"),
                });
            }
        };
        let range = self.sir().datas[d.ix()].ctors;
        if range.len != 2 {
            return Err(BuildError {
                message: format!("a buffer's {role} result has {} constructors", range.len),
            });
        }
        Ok((sir::CtorId(range.start), sir::CtorId(range.start + 1)))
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
    /// Whether a place's value has heap parts. A whole local is decided once, by the plan; any
    /// other place has the type of its field or referent, which is asked of the type.
    fn place_is_heap(&self, p: Place, ty: sir::TyId) -> bool {
        if p.path.len == 0 && !p.deref {
            self.heap[p.local.ix()]
        } else {
            is_heap(self.sir(), ty)
        }
    }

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

    /// Encodes a source `Int` literal as a tagged `i63`, or calls `Runtime::IntFromI64` if it
    /// lies outside `[I63_MIN, I63_MAX]`.
    fn const_tagged_int(&mut self, c: i64) -> ValueId {
        match iona_bc::eval::tag_i63(c) {
            Some(tagged) => self.const_i64(tagged),
            None => {
                let raw = self.const_i64(c as u64);
                crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    self.block,
                    Runtime::IntFromI64,
                    &[raw],
                    Ty::I64,
                )[0]
            }
        }
    }

    /// Tags a raw machine integer known to fit in `[I63_MIN, I63_MAX]` as `LSB = 1` tagged `i63`.
    fn tag_raw_i64(&mut self, raw: ValueId) -> ValueId {
        let one = self.const_i64(1);
        let shifted = self.e.op1(
            self.block,
            Ty::I64,
            Op::Bin {
                op: BinOp::Shl,
                a: raw,
                b: one,
            },
        );
        self.e.op1(
            self.block,
            Ty::I64,
            Op::Bin {
                op: BinOp::Or,
                a: shifted,
                b: one,
            },
        )
    }

    fn retain_int(&mut self, v: ValueId) {
        crate::build::glue::intrinsic_call(
            self.cx,
            &mut self.e,
            self.block,
            Runtime::IntRetain,
            &[v],
            Ty::I64,
        );
    }

    fn release_int(&mut self, v: ValueId) {
        crate::build::glue::intrinsic_call(
            self.cx,
            &mut self.e,
            self.block,
            Runtime::IntRelease,
            &[v],
            Ty::I64,
        );
    }

    /// Converts an owned tagged `Int` index to a raw `u64` index, or `u64::MAX` (out-of-bounds) if
    /// it does not fit in `i64`. Releases the `Int` operand after decoding.
    fn int_index_or_oob(&mut self, v: ValueId) -> Result<ValueId, BuildError> {
        let outs = crate::build::glue::intrinsic_call(
            self.cx,
            &mut self.e,
            self.block,
            Runtime::IntToI64,
            &[v],
            Ty::I64,
        );
        self.release_int(v);
        let (fits, raw) = (outs[0], outs[1]);
        self.branch_join_ty(
            fits,
            Ty::I64,
            |_, _| Ok(raw),
            |s, _| Ok(s.const_i64(u64::MAX)),
        )
    }

    /// The buffer, first slot and length of a slice header, read from the reference to it.
    /// Compares the bytes of two slices, given as pointers to their headers.
    fn bytes_compare_call(&mut self, vals: &[ValueId]) -> ValueId {
        let a = self.load(vals[0], 0, Ty::Ptr);
        let b = self.load(vals[1], 0, Ty::Ptr);
        let (x, xs, xl) = self.slice_fields(a);
        let (y, ys, yl) = self.slice_fields(b);
        let raw = crate::build::glue::intrinsic_call(
            self.cx,
            &mut self.e,
            self.block,
            Runtime::BytesCompare,
            &[x, xs, xl, y, ys, yl],
            Ty::I64,
        )[0];
        self.tag_raw_i64(raw)
    }

    fn slice_fields(&mut self, header: ValueId) -> (ValueId, ValueId, ValueId) {
        let buffer = self.load(header, SLICE_BUFFER, Ty::Ptr);
        let start = self.load(header, SLICE_START, Ty::I64);
        let len = self.load(header, SLICE_LEN, Ty::I64);
        (buffer, start, len)
    }

    fn slot_addr(&mut self, slot: SlotId) -> ValueId {
        self.e.op1(self.block, Ty::Ptr, Op::SlotAddr(slot))
    }

    fn load(&mut self, base: ValueId, offset: u32, ty: Ty) -> ValueId {
        self.load_width(base, offset, ty, Width::W64)
    }

    fn load_width(&mut self, base: ValueId, offset: u32, ty: Ty, width: Width) -> ValueId {
        self.e.op1(
            self.block,
            ty,
            Op::Load {
                width,
                base,
                offset,
                alias: None,
            },
        )
    }

    fn store(&mut self, base: ValueId, offset: u32, value: ValueId) {
        self.store_width(base, offset, value, Width::W64);
    }

    fn store_width(&mut self, base: ValueId, offset: u32, value: ValueId, width: Width) {
        self.e.op0(
            self.block,
            Op::Store {
                width,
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

    /// The value of a place of SIR type `ty` at a location, loaded in the width the type takes in
    /// memory: a byte is loaded as one byte, since a buffer packs its bytes.
    fn value_at(&mut self, loc: Loc, ty: sir::TyId) -> ValueId {
        let width = crate::build::access_width(self.sir(), ty);
        match loc {
            Loc::Val(v) => v,
            Loc::Addr(base, offset) => self.load_width(base, offset, repr(self.sir(), ty), width),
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

    /// Stores a value of SIR type `ty` at a location, in the width the type takes in memory.
    fn store_at(&mut self, loc: Loc, ty: sir::TyId, value: ValueId) -> Result<(), BuildError> {
        let width = crate::build::access_width(self.sir(), ty);
        match loc {
            Loc::Addr(base, offset) => {
                self.store_width(base, offset, value, width);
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
        match self.slot_of(l) {
            Some((_, Some(flag))) => {
                let fa = self.slot_addr(flag);
                let zero = self.const_i64(0);
                self.store(fa, 0, zero);
            }
            Some((slot, None))
                if self.released[l.ix()] && matches!(self.sir().ty(self.ty_of(l)), STy::Int) =>
            {
                let sa = self.slot_addr(slot);
                let zero = self.const_i64(iona_bc::eval::tag_i63(0).expect("0 fits in i63"));
                self.store(sa, 0, zero);
            }
            _ => {}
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
        } else if matches!(self.sir().ty(ty), STy::Int) {
            // Write tagged `i63` zero (1) so field drop sees a non-heap no-op.
            let zero = self.const_i64(iona_bc::eval::tag_i63(0).expect("0 fits in i63"));
            self.store_loc(loc, zero)?;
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

    /// The place a view-borrow local reads, when the operand is one (see [`Plan::views`]).
    fn elided_view(&self, op: Operand) -> Option<Place> {
        match op {
            Operand::Copy(p) | Operand::Move(p) if p.path.len == 0 && !p.deref => {
                self.views[p.local.ix()]
            }
            _ => None,
        }
    }

    fn operand(&mut self, op: Operand) -> Result<ValueId, BuildError> {
        self.operand_as(op, None)
    }

    fn operand_as(
        &mut self,
        op: Operand,
        expected: Option<sir::TyId>,
    ) -> Result<ValueId, BuildError> {
        if let Some(place) = self.elided_view(op) {
            let ty = self.place_ty(place);
            let loc = self.place_loc(place)?;
            return Ok(self.value_at(loc, ty));
        }
        match op {
            Operand::Const(c) => {
                if expected.is_some_and(|t| self.sir().is_byte(t)) {
                    Ok(self.const_i64(c as u64))
                } else {
                    Ok(self.const_tagged_int(c))
                }
            }
            Operand::Move(p) => {
                let ty = self.place_ty(p);
                let loc = self.place_loc(p)?;
                let v = self.value_at(loc, ty);
                self.consume(p, loc, ty)?;
                Ok(v)
            }
            Operand::Copy(p) => {
                let ty = self.place_ty(p);
                let loc = self.place_loc(p)?;
                let v = self.value_at(loc, ty);
                self.copy_value(ty, v)
            }
        }
    }

    /// A member's value as its error union's: the tag moves by the member's offset. A tag word stays
    /// a word, or becomes a one-word object when the union is a heap object. A heap object keeps its
    /// fields, which sit at the same offsets in the union's constructor, so only its tag word is
    /// rewritten. Constant work, whatever the member's size.
    fn widen(&mut self, w: sir::Widening) -> Result<ValueId, BuildError> {
        let v = self.operand(w.src)?;
        let from_is_tag = self.sir().is_tag_type(w.from);
        if w.remap.len > 0 {
            let runs = self.sir().tag_remaps[w.remap.ix()].to_vec();
            let old = if from_is_tag {
                v
            } else {
                self.load(v, crate::layout::TAG_OFFSET, Ty::I64)
            };
            let tag = self.remap_tag(old, &runs);
            if from_is_tag {
                if self.sir().is_tag_type(w.to) {
                    return Ok(tag);
                }
                return Err(BuildError {
                    message: "a remapped tag widening targets a heap union".to_string(),
                });
            }
            self.store(v, crate::layout::TAG_OFFSET, tag);
            return Ok(v);
        }
        let offset = self.const_i64(u64::from(w.base));
        if from_is_tag {
            let tag = self.e.op1(
                self.block,
                Ty::I64,
                Op::Bin {
                    op: BinOp::Add,
                    a: v,
                    b: offset,
                },
            );
            if self.sir().is_tag_type(w.to) {
                return Ok(tag);
            }
            let ctor = sir::CtorId(self.sir().datas[w.to.ix()].ctors.start + w.base);
            let layout = self.cx.ctor_layout[ctor.ix()].ok_or_else(|| BuildError {
                message: "a widened constructor has no layout".to_string(),
            })?;
            let n = self.e.op1(self.block, Ty::Ptr, Op::Alloc(layout));
            self.store(n, crate::layout::TAG_OFFSET, tag);
            return Ok(n);
        }
        let old = self.load(v, crate::layout::TAG_OFFSET, Ty::I64);
        let tag = self.e.op1(
            self.block,
            Ty::I64,
            Op::Bin {
                op: BinOp::Add,
                a: old,
                b: offset,
            },
        );
        self.store(v, crate::layout::TAG_OFFSET, tag);
        Ok(v)
    }

    /// Maps `old` through a non-empty sorted list of `(from_base, count, to_base)` tag runs using
    /// an inline branch chain.
    fn remap_tag(&mut self, old: ValueId, runs: &[(u32, u32, u32)]) -> ValueId {
        let shift = |this: &mut Self, block: BlockId, from_base: u32, to_base: u32| -> ValueId {
            if to_base == from_base {
                return old;
            }
            let (op, delta) = if to_base > from_base {
                (BinOp::Add, to_base - from_base)
            } else {
                (BinOp::Sub, from_base - to_base)
            };
            let d = this.const_i64(u64::from(delta));
            this.e.op1(block, Ty::I64, Op::Bin { op, a: old, b: d })
        };
        if runs.len() == 1 {
            let (from_base, _, to_base) = runs[0];
            return shift(self, self.block, from_base, to_base);
        }
        let join = self.e.block();
        let result = self.e.param(join, Ty::I64);
        for &(from_base, count, to_base) in &runs[..runs.len() - 1] {
            let limit = self.const_i64(u64::from(from_base + count));
            let cond = self.e.op1(
                self.block,
                Ty::I64,
                Op::Bin {
                    op: BinOp::Ltu,
                    a: old,
                    b: limit,
                },
            );
            let then_bb = self.e.block();
            let next_bb = self.e.block();
            let (t, o) = (self.e.target(then_bb, &[]), self.e.target(next_bb, &[]));
            self.flush_reuse();
            self.e.term(
                self.block,
                Term::Branch {
                    cond,
                    then: t,
                    otherwise: o,
                },
            );
            let mapped = shift(self, then_bb, from_base, to_base);
            self.e.jump(then_bb, join, &[mapped]);
            self.block = next_bb;
        }
        let (from_base, _, to_base) = runs[runs.len() - 1];
        let mapped = shift(self, self.block, from_base, to_base);
        self.flush_reuse();
        self.e.jump(self.block, join, &[mapped]);
        self.block = join;
        result
    }

    /// A copy of a value: a heap value is copied by its type's copy function, and a word is
    /// itself.
    fn copy_value(&mut self, ty: sir::TyId, v: ValueId) -> Result<ValueId, BuildError> {
        if matches!(self.sir().ty(ty), STy::Int) {
            self.retain_int(v);
            return Ok(v);
        }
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
        self.operands_as(range, &[])
    }

    fn operands_as(
        &mut self,
        range: Range,
        expected: &[sir::TyId],
    ) -> Result<Vec<ValueId>, BuildError> {
        let ops: Vec<Operand> = self.f.operands_of(range).to_vec();
        let mut out = Vec::with_capacity(ops.len());
        for (k, op) in ops.into_iter().enumerate() {
            out.push(self.operand_as(op, expected.get(k).copied())?);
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
            Rvalue::Widen(w) => self.widen(w),
            Rvalue::Construct(ctor, _, args) => {
                let c = self.sir().ctors[ctor.ix()];
                let field_tys: Vec<sir::TyId> =
                    self.sir().fields_of(ctor).iter().map(|f| f.ty).collect();
                let vals = self.operands_as(args, &field_tys)?;
                if self.sir().is_tag_type(c.data) {
                    return Ok(self.const_i64(u64::from(c.tag)));
                }
                let layout =
                    self.cx.ctor_layout[ctor.ix()].expect("a heap constructor has a layout");
                let n = self.alloc_or_reuse(self.block, layout);
                let tag = self.const_i64(u64::from(c.tag));
                self.store(n, crate::layout::TAG_OFFSET, tag);
                for (k, v) in vals.into_iter().enumerate() {
                    self.store(n, field_offset(k), v);
                }
                Ok(n)
            }
            Rvalue::Call(global, _, args, _) => {
                let def = self.sir().globals[global.ix()].def;
                let param_tys: Vec<sir::TyId> = match def {
                    sir::GlobalDef::Fn(fid) => {
                        let callee = &self.sir().fns[fid.ix()];
                        callee
                            .params
                            .iter()
                            .map(|p| callee.locals[p.ix()].ty)
                            .collect()
                    }
                    sir::GlobalDef::Intrinsic(i) => {
                        self.sir().intrinsics[i as usize].params.clone()
                    }
                    _ => Vec::new(),
                };
                let vals = self.operands_as(args, &param_tys)?;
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
                        // A view of an `Int` parameter is read here: the intrinsic takes the `Int`.
                        let ops: Vec<Operand> = self.f.operands_of(args).to_vec();
                        let mut vals = vals;
                        for (k, (val, op)) in vals.iter_mut().zip(ops.iter().copied()).enumerate() {
                            // An elided view already holds the `Int` the call reads.
                            if is_intrinsic_int_view_param(self.sir(), i, k)
                                && self.elided_view(op).is_none()
                            {
                                *val = self.load(*val, 0, Ty::I64);
                            }
                        }
                        if prim.is_buffer() {
                            let recv_uniq = ops.first().is_some_and(|op| match *op {
                                Operand::Move(p) | Operand::Copy(p) => self
                                    .f
                                    .uniq_locals
                                    .get(p.local.ix())
                                    .copied()
                                    .unwrap_or(false),
                                Operand::Const(_) => false,
                            });
                            return self.buffer_call(i, prim, &vals, recv_uniq);
                        }
                        if prim == Primitive::BytesCompare {
                            return Ok(self.bytes_compare_call(&vals));
                        }
                        if prim == Primitive::ByteToInt {
                            let mask = self.const_i64(0xff);
                            let raw = self.e.op1(
                                self.block,
                                Ty::I64,
                                Op::Bin {
                                    op: BinOp::And,
                                    a: vals[0],
                                    b: mask,
                                },
                            );
                            return Ok(self.tag_raw_i64(raw));
                        }
                        if prim == Primitive::ByteFromInt {
                            let out = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                Runtime::IntToByte,
                                &[vals[0]],
                                Ty::I64,
                            )[0];
                            self.release_int(vals[0]);
                            return Ok(out);
                        }
                        if prim == Primitive::U64FromInt {
                            let out = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                Runtime::IntToU64,
                                &[vals[0]],
                                Ty::I64,
                            )[0];
                            self.release_int(vals[0]);
                            return Ok(out);
                        }
                        if prim == Primitive::U64ToInt {
                            let out = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                Runtime::IntFromU64,
                                &[vals[0]],
                                Ty::I64,
                            )[0];
                            return Ok(out);
                        }
                        if prim == Primitive::IntToBytes {
                            let out = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                Runtime::IntToBytes,
                                &[vals[0]],
                                Ty::Ptr,
                            )[0];
                            self.release_int(vals[0]);
                            return Ok(out);
                        }
                        if prim == Primitive::U64FoldMul {
                            let out = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                Runtime::U64FoldMul,
                                &[vals[0], vals[1]],
                                Ty::I64,
                            )[0];
                            return Ok(out);
                        }
                        if let Some(rt) = match prim {
                            Primitive::ChanSpawn => Some(Runtime::ChanSpawn),
                            Primitive::ChanSend => Some(Runtime::ChanSend),
                            Primitive::ChanChoose => Some(Runtime::ChanChoose),
                            Primitive::TimerNew => Some(Runtime::TimerNew),
                            _ => None,
                        } {
                            let out = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                rt,
                                &vals,
                                Ty::I64,
                            )[0];
                            return Ok(out);
                        }
                        if prim == Primitive::ChanClose {
                            let _ = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                Runtime::ChanClose,
                                &vals,
                                Ty::I64,
                            );
                            return Ok(self.const_i64(0));
                        }
                        if let Some(rt) = match prim {
                            Primitive::ChanRecv => Some(Runtime::ChanRecv),
                            Primitive::ChanOffer => Some(Runtime::ChanOffer),
                            _ => None,
                        } {
                            let pair_vals = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                rt,
                                &vals,
                                Ty::I64,
                            );
                            return Ok(pair_vals[0]);
                        }
                        if prim == Primitive::U64Not {
                            return Ok(self.e.op1(
                                self.block,
                                Ty::I64,
                                Op::Un {
                                    op: UnOp::Not,
                                    a: vals[0],
                                },
                            ));
                        }
                        let u64_bin = match prim {
                            Primitive::U64WrappingAdd => Some(BinOp::Add),
                            Primitive::U64WrappingSub => Some(BinOp::Sub),
                            Primitive::U64WrappingMul => Some(BinOp::Mul),
                            Primitive::U64And => Some(BinOp::And),
                            Primitive::U64Or => Some(BinOp::Or),
                            Primitive::U64Xor => Some(BinOp::Xor),
                            Primitive::U64Shl => Some(BinOp::Shl),
                            Primitive::U64Shr => Some(BinOp::Shr),
                            Primitive::U64Eq => Some(BinOp::Eq),
                            Primitive::U64Lt => Some(BinOp::Ltu),
                            _ => None,
                        };
                        if let Some(op) = u64_bin {
                            return Ok(self.e.op1(
                                self.block,
                                Ty::I64,
                                Op::Bin {
                                    op,
                                    a: vals[0],
                                    b: vals[1],
                                },
                            ));
                        }
                        if let Some(rt) = int_runtime(prim) {
                            let out = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                rt,
                                &vals,
                                Ty::I64,
                            )[0];
                            return Ok(out);
                        }
                        // Bitwise/shift/unsigned-compare intrinsics operate on raw 64-bit words.
                        let mut raw_vals = Vec::with_capacity(vals.len());
                        for v in vals {
                            let raw = crate::build::glue::intrinsic_call(
                                self.cx,
                                &mut self.e,
                                self.block,
                                Runtime::IntToI64,
                                &[v],
                                Ty::I64,
                            )[1];
                            self.release_int(v);
                            raw_vals.push(raw);
                        }
                        let raw_out = self.e.value(Ty::I64);
                        let Some(op) = intrinsic_op(prim, &raw_vals) else {
                            return self.err(format!(
                                "`{}` is called with the wrong number of arguments",
                                prim.name()
                            ));
                        };
                        self.e.inst(self.block, op, &[raw_out]);
                        if prim == Primitive::Ltu {
                            return Ok(raw_out);
                        }
                        let out = crate::build::glue::intrinsic_call(
                            self.cx,
                            &mut self.e,
                            self.block,
                            Runtime::IntFromI64,
                            &[raw_out],
                            Ty::I64,
                        )[0];
                        Ok(out)
                    }
                    sir::GlobalDef::Undefined => self.err("a call of an undefined global"),
                    sir::GlobalDef::Method(_) => {
                        self.err("a call of a trait method that is not resolved")
                    }
                }
            }
            Rvalue::HostCall(_, _, _) | Rvalue::MakeClosure(_, _) | Rvalue::CallValue(_, _) => {
                unreachable!(
                    "HostCall/MakeClosure/CallValue are lowered in Stmt::Assign with dst type"
                )
            }
        }
    }

    fn stmt(&mut self, gidx: usize, stmt: Stmt) -> Result<(), BuildError> {
        match stmt {
            Stmt::Assign { dst, rv } => {
                // A view borrow that is read at its call is not made.
                if dst.path.len == 0 && !dst.deref && self.views[dst.local.ix()].is_some() {
                    return Ok(());
                }
                if self.tail[gidx] {
                    return self.tail_call(rv);
                }
                let v = if let Rvalue::HostCall(resource, op, args) = rv {
                    let vals = self.operands(args)?;
                    let ret = repr(self.sir(), self.place_ty(dst));
                    let out = self.e.value(ret);
                    let list = self.e.list(&vals);
                    self.e.inst(
                        self.block,
                        Op::HostCall {
                            resource,
                            op,
                            args: list,
                        },
                        &[out],
                    );
                    out
                } else if let Rvalue::MakeClosure(global, caps) = rv {
                    let vals = self.operands(caps)?;
                    let func = match self.sir().globals[global.ix()].def {
                        sir::GlobalDef::Fn(fid) => FuncId(fid.0),
                        _ => return self.err("a closure references a non-function global"),
                    };
                    let out = self.e.value(Ty::Ptr);
                    let list = self.e.list(&vals);
                    self.e.inst(
                        self.block,
                        Op::MakeClosure {
                            func,
                            captures: list,
                        },
                        &[out],
                    );
                    out
                } else if let Rvalue::CallValue(callee_op, args) = rv {
                    let callee = self.operand_as(callee_op, None)?;
                    let vals = self.operands(args)?;
                    let ret = repr(self.sir(), self.place_ty(dst));
                    let out = self.e.value(ret);
                    let list = self.e.list(&vals);
                    self.e
                        .inst(self.block, Op::CallClo { callee, args: list }, &[out]);
                    out
                } else if let Rvalue::Use(op) = rv {
                    let dst_ty = self.place_ty(dst);
                    self.operand_as(op, Some(dst_ty))?
                } else {
                    self.rvalue(rv)?
                };
                if dst.path.len == 0 && !dst.deref {
                    self.fill_local(dst.local, v);
                } else {
                    let ty = self.place_ty(dst);
                    let loc = self.place_loc(dst)?;
                    self.store_at(loc, ty, v)?;
                }
            }
            Stmt::Replace { dst, src, old } => {
                let ty = self.place_ty(dst);
                let loc = self.place_loc(dst)?;
                let old_v = self.value_at(loc, ty);
                let v = self.operand_as(src, Some(ty))?;
                self.store_at(loc, ty, v)?;
                self.fill_local(old, old_v);
            }
            Stmt::Drop(p) => {
                let ty = self.place_ty(p);
                let loc = self.place_loc(p)?;
                if matches!(self.sir().ty(ty), STy::Int) {
                    let v = self.value_of(loc, Ty::I64);
                    self.consume(p, loc, ty)?;
                    self.drop_value(ty, v)?;
                } else if self.place_is_heap(p, ty) {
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
                    self.block_index[id.ix()] = self.frames.len();
                    self.frames
                        .push(WFrame::Block(BlockFrame { id, join: None }));
                }
                self.frames.push(WFrame::Region { id, pos: 0 });
            }
            Stmt::For {
                var,
                start,
                end,
                body,
            } => {
                let start_v = self.operand(start)?;
                let end_v = self.operand(end)?;
                let header = self.e.block();
                let body_blk = self.e.block();
                let exit_blk = self.e.block();
                let i_val = self.e.param(header, Ty::I64);
                self.flush_reuse();
                self.e.jump(self.block, header, &[start_v]);
                let cond = crate::build::glue::intrinsic_call(
                    self.cx,
                    &mut self.e,
                    header,
                    Runtime::IntLt,
                    &[i_val, end_v],
                    Ty::I64,
                )[0];
                self.e.term(
                    header,
                    Term::Branch {
                        cond,
                        then: crate::model::Target {
                            block: body_blk,
                            args: crate::model::Range::default(),
                        },
                        otherwise: crate::model::Target {
                            block: exit_blk,
                            args: crate::model::Range::default(),
                        },
                    },
                );
                self.block = body_blk;
                self.retain_int(i_val);
                let loc = self.local_loc(var)?;
                let var_ty = self.ty_of(var);
                self.store_at(loc, var_ty, i_val)?;
                self.frames.push(WFrame::For(ForFrame {
                    i_val,
                    end_v,
                    header,
                    exit_blk,
                }));
                self.frames.push(WFrame::Region { id: body, pos: 0 });
            }
            Stmt::WithProvider {
                spec,
                provider,
                body,
            } => {
                let pspec = &self.f.providers[spec as usize];
                let methods: Vec<FuncId> = pspec
                    .methods
                    .iter()
                    .map(|g| match self.sir().globals[g.ix()].def {
                        sir::GlobalDef::Fn(fid) => FuncId(fid.0),
                        _ => FuncId(0),
                    })
                    .collect();
                let self_is_ref = methods.first().is_some_and(|fid| {
                    let mf = &self.sir().fns[fid.0 as usize];
                    mf.params.first().is_some_and(|p| {
                        matches!(self.sir().ty(mf.locals[p.ix()].ty), sir::Ty::Ref(..))
                    })
                });
                let table = self.cx.providers.len() as u32;
                self.cx.providers.push(crate::model::ProviderTable {
                    resource: pspec.resource,
                    methods,
                });
                let loc = self.local_loc(provider)?;
                let pty = self.ty_of(provider);
                let pval =
                    if self_is_ref && let Store::Slot { slot, .. } = self.store[provider.ix()] {
                        self.slot_addr(slot)
                    } else {
                        self.value_of(loc, repr(self.sir(), pty))
                    };
                self.e.inst(
                    self.block,
                    Op::PushProv {
                        table,
                        provider: pval,
                    },
                    &[],
                );
                self.frames.push(WFrame::With);
                self.frames.push(WFrame::Region { id: body, pos: 0 });
            }
            Stmt::Exit(id) => self.exit(id)?,
            Stmt::Match { scrut, mode, arms } => self.start_match(gidx, scrut, mode, arms)?,
            Stmt::Unreachable => {
                self.flush_reuse();
                self.e.term(self.block, Term::Unreachable);
                self.done = true;
            }
        }
        Ok(())
    }

    /// Emits a statement marked as a tail call as a tail call. The SIR verifier has checked the mark:
    /// the statement assigns the whole result from a call of a function. The mark is the lowering's
    /// decision, and the marked statements are the ones this lowers; a statement that breaks that
    /// contract is a broken invariant of the SIR, reported as a build error.
    fn tail_call(&mut self, rv: Rvalue) -> Result<(), BuildError> {
        let Rvalue::Call(global, _, args, _) = rv else {
            return self.err("a tail mark on a statement that is not a call");
        };
        let sir::GlobalDef::Fn(fid) = self.sir().globals[global.ix()].def else {
            return self.err("a tail mark on a call of something that is not a function");
        };
        let vals = self.operands(args)?;
        let list = self.e.list(&vals);
        self.flush_reuse();
        self.e.tail_call(self.block, FuncId(fid.0), list);
        self.done = true;
        Ok(())
    }

    /// Calls the drop function of a heap type on a value, or `Runtime::IntRelease` for `Int`.
    fn drop_value(&mut self, ty: sir::TyId, v: ValueId) -> Result<(), BuildError> {
        if matches!(self.sir().ty(ty), STy::Int) {
            self.release_int(v);
            return Ok(());
        }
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

    /// Releases a flagged slot: if `flag` is set, clears it, loads the value from `slot` with
    /// `load_ty`, and calls `emit_drop`.
    fn release_if_flagged(
        &mut self,
        slot: SlotId,
        flag: SlotId,
        load_ty: Ty,
        emit_drop: impl FnOnce(&mut Self, ValueId) -> Result<(), BuildError>,
    ) -> Result<(), BuildError> {
        let fa = self.slot_addr(flag);
        let set = self.load(fa, 0, Ty::I64);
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
        let v = self.load(sa, 0, load_ty);
        let fa = self.slot_addr(flag);
        let zero = self.const_i64(0);
        self.store(fa, 0, zero);
        emit_drop(self, v)?;
        self.flush_reuse();
        self.e.jump(self.block, cont, &[]);
        self.block = cont;
        Ok(())
    }

    /// A release: if the flag is set, the local's value is dropped and the flag cleared. Only a
    /// local with heap parts or `Int` (`needs_rc`) has a flag (`plan` decides it), so a release
    /// of any other local has nothing to do.
    fn release(&mut self, l: LocalId) -> Result<(), BuildError> {
        let ty = self.ty_of(l);
        match self.slot_of(l) {
            Some((slot, Some(flag))) => {
                let load_ty = repr(self.sir(), ty);
                self.release_if_flagged(slot, flag, load_ty, |s, v| s.drop_value(ty, v))
            }
            Some((slot, None))
                if self.released[l.ix()] && matches!(self.sir().ty(ty), STy::Int) =>
            {
                let sa = self.slot_addr(slot);
                let v = self.load(sa, 0, Ty::I64);
                let zero = self.const_i64(iona_bc::eval::tag_i63(0).expect("0 fits in i63"));
                self.store(sa, 0, zero);
                self.release_int(v);
                Ok(())
            }
            _ => Ok(()),
        }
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
            if matches!(self.sir().ty(sty), STy::Int) {
                self.release_int(tag);
            }
        }
        let arm_list: Vec<Arm> = self.f.arms_of(arms).to_vec();
        let arm_blocks: Vec<BlockId> = arm_list.iter().map(|_| self.e.block()).collect();
        let dests = self.dests.get(&gidx).cloned().unwrap_or_default();
        if arm_list.len() == 1 {
            self.flush_reuse();
            self.e.jump(self.block, arm_blocks[0], &[]);
        } else {
            let mut cases = Vec::new();
            for (i, arm) in arm_list.iter().enumerate().take(arm_list.len() - 1) {
                let key = match arm.key {
                    ArmKey::Ctor(c) => i64::from(self.sir().ctors[c.ix()].tag),
                    ArmKey::Int(v) => match iona_bc::eval::tag_i63(v) {
                        Some(tagged) => tagged as i64,
                        None => continue,
                    },
                    ArmKey::Default => return self.err("a default arm is not last"),
                };
                let target = self.e.target(arm_blocks[i], &[]);
                cases.push(Case { key, target });
            }
            let cases = self.e.cases(&cases);
            let last = arm_blocks[arm_list.len() - 1];
            let default = self.e.target(last, &[]);
            self.flush_reuse();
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
            if let ArmKey::Ctor(c) = arm.key
                && let Some(layout) = self.cx.ctor_layout[c.ix()]
            {
                self.reuse_pool.push((layout, o));
            } else {
                self.e.op0(self.block, Op::Free(o));
            }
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
            self.flush_reuse();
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
                Some(WFrame::For(_)) => {
                    self.for_end(false);
                    return Ok(());
                }
                Some(WFrame::With) => {
                    self.frames.pop();
                }
                None => return Ok(()),
            }
        }
    }

    fn for_end(&mut self, live: bool) {
        let Some(WFrame::For(frame)) = self.frames.pop() else {
            return;
        };
        if live && !self.done {
            let tagged_one = self.const_i64(iona_bc::eval::tag_i63(1).expect("1 fits in i63"));
            let next = crate::build::glue::intrinsic_call(
                self.cx,
                &mut self.e,
                self.block,
                Runtime::IntAdd,
                &[frame.i_val, tagged_one],
                Ty::I64,
            )[0];
            self.flush_reuse();
            self.e.jump(self.block, frame.header, &[next]);
        }
        self.block = frame.exit_blk;
        self.release_int(frame.i_val);
        self.release_int(frame.end_v);
        self.done = false;
    }

    /// A path leaves the labelled block `target`: it jumps to the block's join, and its path is
    /// then dead, as an unreachable path is.
    fn exit(&mut self, target: sir::RegionId) -> Result<(), BuildError> {
        let index = self.block_index[target.ix()];
        if index == usize::MAX {
            return self.err("an exit names a block that is not open");
        }
        let join = self.join_block_at(index);
        self.flush_reuse();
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
            self.flush_reuse();
            self.e.jump(self.block, join, &[]);
        }
        let Some(WFrame::Block(frame)) = self.frames.pop() else {
            unreachable!("the frame is a block");
        };
        self.block_index[frame.id.ix()] = usize::MAX;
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
        // The flags of released locals start empty; self-tagged `Int` slots start at tagged `0`.
        for l in 0..f.locals.len() {
            let local = LocalId(l as u32);
            match self.slot_of(local) {
                Some((_, Some(flag))) => {
                    let fa = self.slot_addr(flag);
                    let zero = self.const_i64(0);
                    self.store(fa, 0, zero);
                }
                Some((slot, None))
                    if self.released[l] && matches!(self.sir().ty(self.ty_of(local)), STy::Int) =>
                {
                    let sa = self.slot_addr(slot);
                    let zero = self.const_i64(iona_bc::eval::tag_i63(0).expect("0 fits in i63"));
                    self.store(sa, 0, zero);
                }
                _ => {}
            }
        }
        for &p in &f.params {
            let ty = repr(self.sir(), self.ty_of(p));
            let v = self.e.param(entry, ty);
            self.fill_local(p, v);
        }
        // A body that an exit names is a labelled block: its end is the return.
        if self.targets[0] {
            self.block_index[0] = self.frames.len();
            self.frames.push(WFrame::Block(BlockFrame {
                id: sir::RegionId(0),
                join: None,
            }));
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
                    Some(WFrame::For(_)) => self.for_end(true),
                    Some(WFrame::With) => {
                        self.frames.pop();
                        if !self.done {
                            self.e.inst(self.block, Op::PopProv, &[]);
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
        let ret_repr = repr(self.sir(), ret);
        let v = self.value_of(loc, ret_repr);
        self.flush_reuse();
        self.e.ret(self.block, &[v]);
        Ok(())
    }
}
