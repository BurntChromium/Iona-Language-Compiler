//! The generated functions of a heap type: its drop, its copy, and the loops that walk them.
//!
//! `T.drop(p)` drops the object `p` (a null pointer is an empty field, and drops nothing).
//! `T.copy(p)` allocates a one-word hole in its frame and calls `T.copy_into(p, hole)`, which
//! builds the copy and stores its pointer into the hole.
//!
//! A field is *walked* when it is a heap field of a type in the same recursive group as the type
//! being walked. The group is decided by the core. A loop takes its last walked field as its next
//! object, so a list is walked with no allocation. Every other walked field is pushed onto a
//! worklist: a linked stack of heap cells, freed as it is popped. So a value of any shape is walked
//! in constant frame space. The frames of the glue are bounded by the nesting of groups, which form
//! a DAG. A drop of a branching structure allocates one cell per pending subtree, so it can stop
//! with heap-exhausted.
//!
//! A group of one type is walked by a loop in `T.drop` or `T.copy_into` itself. A larger group has
//! one shared loop per operation, which selects a member's head by the member's position. Each
//! member's function passes its position to the shared loop.
//!
//! Loop back-edges carry only heap pointers, never addresses into a frame. A cell's hole is an
//! address into a heap object. Each function has one slot, which tests a pointer for null.

use crate::build::emit::Emit;
use crate::build::{Ctx, field_offset, is_heap};
use crate::layout::TAG_OFFSET;
use crate::model::{
    BinOp, BlockId, Callee, Case, Effect, FuncId, Function, Op, SlotId, Target, Term, Ty, ValueId,
    Width,
};
use iona_bc::runtime::{Runtime, Word};
use iona_sir as sir;

/// The heap effect of a call: a drop frees and a copy allocates, so every call writes the heap.
/// The alias class is the heap, named once for the whole module.
fn heap_effect(cx: &mut Ctx<'_>, e: &mut Emit) -> Effect {
    let heap = cx.sym("heap");
    Effect::Writes(e.alias_run(&[heap]))
}

/// The name of a glue function, for printing: the type's name and the operation's.
pub fn glue_name(cx: &Ctx<'_>, data: sir::DataId, what: &str) -> String {
    format!("{}.{what}", cx.sir.name(cx.sir.datas[data.ix()].name))
}

/// The data type's constructors.
fn ctors(cx: &Ctx<'_>, data: sir::DataId) -> Vec<sir::CtorId> {
    let range = cx.sir.datas[data.ix()].ctors;
    (range.start..range.start + range.len)
        .map(sir::CtorId)
        .collect()
}

/// The data type of a field that a loop walks: a heap field of a type in `group`.
fn walked(cx: &Ctx<'_>, group: sir::DataId, ty: sir::TyId) -> Option<sir::DataId> {
    if !is_heap(cx.sir, ty) {
        return None;
    }
    match cx.sir.ty(ty) {
        sir::Ty::Data(d) if cx.sir.datas[d.ix()].group == group => Some(d),
        _ => None,
    }
}

/// The glue of a heap field's type. Only heap fields have glue.
fn field_glue(cx: &Ctx<'_>, ty: sir::TyId) -> crate::build::GlueOf {
    match cx.sir.ty(ty) {
        sir::Ty::Data(d) => cx.glue[d.ix()].expect("a heap field's type has glue"),
        _ => unreachable!("only heap fields have glue"),
    }
}

fn konst(e: &mut Emit, b: BlockId, ty: Ty, bits: u64) -> ValueId {
    e.op1(b, ty, Op::Const { ty, bits })
}

fn load(e: &mut Emit, b: BlockId, ty: Ty, base: ValueId, offset: u32) -> ValueId {
    e.op1(
        b,
        ty,
        Op::Load {
            width: Width::W64,
            base,
            offset,
            alias: None,
        },
    )
}

fn store(e: &mut Emit, b: BlockId, base: ValueId, offset: u32, value: ValueId) {
    e.op0(
        b,
        Op::Store {
            width: Width::W64,
            base,
            offset,
            alias: None,
            value,
        },
    );
}

/// The address `n + off` inside an object: the hole of a walked field.
fn interior(e: &mut Emit, b: BlockId, n: ValueId, off: u32) -> ValueId {
    let offc = konst(e, b, Ty::I64, u64::from(off));
    e.op1(b, Ty::Ptr, Op::PtrAdd { p: n, n: offc })
}

/// Whether a pointer is null. A slot round-trips the pointer, so it is tested as a word.
fn is_null(e: &mut Emit, b: BlockId, slot: SlotId, p: ValueId) -> ValueId {
    let sa = e.op1(b, Ty::Ptr, Op::SlotAddr(slot));
    store(e, b, sa, 0, p);
    let x = load(e, b, Ty::I64, sa, 0);
    let zero = konst(e, b, Ty::I64, 0);
    e.op1(
        b,
        Ty::I64,
        Op::Bin {
            op: BinOp::Eq,
            a: x,
            b: zero,
        },
    )
}

/// Ends a block with a switch: each arm is a key and its target, and the last arm is the default.
/// A single arm is a jump.
fn dispatch(e: &mut Emit, from: BlockId, sel: ValueId, mut arms: Vec<(i64, Target)>) {
    let (_, default) = arms.pop().expect("a switch has an arm");
    if arms.is_empty() {
        e.term(from, Term::Jump(default));
        return;
    }
    let cases: Vec<Case> = arms
        .into_iter()
        .map(|(key, target)| Case { key, target })
        .collect();
    let cases = e.cases(&cases);
    e.term(
        from,
        Term::Switch {
            sel,
            cases,
            default,
        },
    );
}

/// The blocks of a loop over a group's members. A group of one type is a loop with one head. A
/// larger group has a top block, which takes the member's position and selects its head. Every
/// jump into the loop goes through the top, so the loop has one entry and its control flow is
/// reducible.
struct Loop {
    /// The top block, for a group of several members.
    top: Option<BlockId>,
    /// Each member's head.
    heads: Vec<BlockId>,
    /// Each head's parameters.
    head_params: Vec<Vec<ValueId>>,
}

/// Creates a group's loop, whose heads take values of the given types.
fn new_loop(e: &mut Emit, members: usize, args: &[Ty]) -> Loop {
    let heads: Vec<BlockId> = (0..members).map(|_| e.block()).collect();
    let head_params: Vec<Vec<ValueId>> = heads
        .iter()
        .map(|&h| args.iter().map(|&t| e.param(h, t)).collect())
        .collect();
    if members == 1 {
        return Loop {
            top: None,
            heads,
            head_params,
        };
    }
    let top = e.block();
    let kind = e.param(top, Ty::I64);
    let top_args: Vec<ValueId> = args.iter().map(|&t| e.param(top, t)).collect();
    let mut arms = Vec::with_capacity(heads.len());
    for (i, &h) in heads.iter().enumerate() {
        arms.push((i as i64, e.target(h, &top_args)));
    }
    dispatch(e, top, kind, arms);
    Loop {
        top: Some(top),
        heads,
        head_params,
    }
}

/// Continues the loop at the member at position `pos`, with the values its head takes. A loop of
/// several members passes the position first, so every jump into it goes through the top.
fn go(e: &mut Emit, b: BlockId, lp: &Loop, pos: usize, args: &[ValueId]) {
    match lp.top {
        Some(top) => {
            let k = konst(e, b, Ty::I64, pos as u64);
            let mut all = Vec::with_capacity(args.len() + 1);
            all.push(k);
            all.extend_from_slice(args);
            e.jump(b, top, &all);
        }
        None => e.jump(b, lp.heads[0], args),
    }
}

/// `T.drop(p)` for a member of a larger group: passes its position to the group's loop.
pub fn drop_wrap(cx: &mut Ctx<'_>, data: sir::DataId, group_drop: FuncId, name: &str) -> Function {
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let p = e.param(entry, Ty::Ptr);
    let kind = konst(&mut e, entry, Ty::I64, cx.position[data.ix()] as u64);
    let args = e.list(&[kind, p]);
    let eff = heap_effect(cx, &mut e);
    e.op0(
        entry,
        Op::Call {
            callee: Callee::Direct(group_drop),
            args,
            effect: eff,
        },
    );
    e.ret(entry, &[]);
    e.finish(&mut |t| cx.fresh(t))
}

/// The drop of a buffer or frozen buffer's object, run by the count when its last copy goes. It
/// drops the full slots at the fill mark and does not free the object: the VM frees an object
/// whose drop function returns.
pub fn frozen_object_drop(cx: &mut Ctx<'_>, data: sir::DataId, name: &str) -> Function {
    buf_drop_body(cx, data, name)
}

fn buf_drop_body(cx: &mut Ctx<'_>, data: sir::DataId, name: &str) -> Function {
    let elem = cx
        .sir
        .data_element(data)
        .expect("a buffer's instance has an element type");
    let word = crate::build::repr(cx.sir, elem);
    let elem_drop = match cx.sir.ty(elem) {
        sir::Ty::Data(d) if is_heap(cx.sir, elem) => cx.glue[d.ix()].map(|g| g.drop),
        _ => None,
    };
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let p = e.param(entry, Ty::Ptr);
    let n = intrinsic_call(cx, &mut e, entry, Runtime::BufLen, &[p], word)[0];
    let zero = konst(&mut e, entry, Ty::I64, 0);
    let head = e.block();
    let i = e.param(head, Ty::I64);
    e.jump(entry, head, &[zero]);
    let body = e.block();
    let done = e.block();
    let more = e.op1(
        head,
        Ty::I64,
        Op::Bin {
            op: BinOp::Lt,
            a: i,
            b: n,
        },
    );
    let (then, otherwise) = (e.target(body, &[]), e.target(done, &[]));
    e.term(
        head,
        Term::Branch {
            cond: more,
            then,
            otherwise,
        },
    );
    let slot = intrinsic_call(cx, &mut e, body, Runtime::BufSlot, &[p, i], word)[0];
    if matches!(cx.sir.ty(elem), sir::Ty::Int) {
        intrinsic_call(cx, &mut e, body, Runtime::IntRelease, &[slot], Ty::I64);
    } else if let Some(drop) = elem_drop {
        // A drop is a direct call of the element's glue, which frees the element, as field drops do.
        let args = e.list(&[slot]);
        let effect = heap_effect(cx, &mut e);
        e.op0(
            body,
            Op::Call {
                callee: Callee::Direct(drop),
                args,
                effect,
            },
        );
    }
    let one = konst(&mut e, body, Ty::I64, 1);
    let next = e.op1(
        body,
        Ty::I64,
        Op::Bin {
            op: BinOp::Add,
            a: i,
            b: one,
        },
    );
    e.jump(body, head, &[next]);
    e.ret(done, &[]);
    e.finish(&mut |t| cx.fresh(t))
}

/// A call of a runtime intrinsic, from a block. Its signature is the runtime table's, with each
/// element word of the signature the representation `elem` of the buffer's element type. The
/// intrinsic is declared on first use, and the call's results are its values.
pub fn intrinsic_call(
    cx: &mut Ctx<'_>,
    e: &mut Emit,
    block: BlockId,
    runtime: Runtime,
    args: &[ValueId],
    elem: Ty,
) -> Vec<ValueId> {
    let word = |w: Word| match w {
        Word::Int => Ty::I64,
        Word::Ptr => Ty::Ptr,
        Word::Elem => elem,
    };
    let signature = runtime.signature();
    let params: Vec<Ty> = signature.params.iter().map(|&w| word(w)).collect();
    let results: Vec<Ty> = signature.results.iter().map(|&w| word(w)).collect();
    let id = cx.intrinsic(runtime.name(), &params, &results);
    let list = e.list(args);
    let outs: Vec<ValueId> = results.iter().map(|&ty| e.value(ty)).collect();
    e.inst(block, Op::Intrinsic { id, args: list }, &outs);
    outs
}

/// The drop of a frozen buffer's value: it releases the object, whose own drop runs at zero.
pub fn frozen_drop(cx: &mut Ctx<'_>, object_drop: FuncId, name: &str) -> Function {
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let p = e.param(entry, Ty::Ptr);
    e.op0(
        entry,
        Op::Release {
            value: p,
            drop: object_drop,
        },
    );
    e.ret(entry, &[]);
    e.finish(&mut |t| cx.fresh(t))
}

/// The copy of a frozen buffer: it retains the object, and stores the same object into the hole.
pub fn frozen_copy_into(cx: &mut Ctx<'_>, name: &str) -> Function {
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let p = e.param(entry, Ty::Ptr);
    let hole = e.param(entry, Ty::Ptr);
    e.op0(entry, Op::Retain(p));
    store(&mut e, entry, hole, 0, p);
    e.ret(entry, &[]);
    e.finish(&mut |t| cx.fresh(t))
}

/// The drop of a slice header's object, run by the count when its last copy goes. It releases the
/// backing buffer pointer (dropping its elements if it hits zero); the VM then frees the header.
pub fn slice_object_drop(cx: &mut Ctx<'_>, buf_object_drop: FuncId, name: &str) -> Function {
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let p = e.param(entry, Ty::Ptr);
    let buf = load(&mut e, entry, Ty::Ptr, p, crate::build::SLICE_BUFFER);
    e.op0(
        entry,
        Op::Release {
            value: buf,
            drop: buf_object_drop,
        },
    );
    e.ret(entry, &[]);
    e.finish(&mut |t| cx.fresh(t))
}

/// The copy of a buffer, which is never reached: an owned value is moved, not copied.
#[allow(dead_code)]
pub fn unreachable_copy(cx: &mut Ctx<'_>, name: &str) -> Function {
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    e.param(entry, Ty::Ptr);
    e.param(entry, Ty::Ptr);
    e.term(entry, Term::Unreachable);
    e.finish(&mut |t| cx.fresh(t))
}

/// `T.copy_into(p, hole)` for a member of a larger group: passes its position to the group's loop.
pub fn copy_into_wrap(
    cx: &mut Ctx<'_>,
    data: sir::DataId,
    group_copy_into: FuncId,
    name: &str,
) -> Function {
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let p = e.param(entry, Ty::Ptr);
    let hole = e.param(entry, Ty::Ptr);
    let kind = konst(&mut e, entry, Ty::I64, cx.position[data.ix()] as u64);
    let args = e.list(&[kind, p, hole]);
    let eff = heap_effect(cx, &mut e);
    e.op0(
        entry,
        Op::Call {
            callee: Callee::Direct(group_copy_into),
            args,
            effect: eff,
        },
    );
    e.ret(entry, &[]);
    e.finish(&mut |t| cx.fresh(t))
}

/// The loop that drops the objects of a group's members, named `name`. Its heads take the object
/// and the stack of pending cells. With one member it is that type's `drop`. With more, the loop
/// takes the member's position first.
pub fn drop_loop(cx: &mut Ctx<'_>, members: &[sir::DataId], name: &str) -> Function {
    let m = cx.sir;
    let shared = members.len() > 1;
    let group = m.datas[members[0].ix()].group;
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let kind = shared.then(|| e.param(entry, Ty::I64));
    let p0 = e.param(entry, Ty::Ptr);
    let lp = new_loop(&mut e, members.len(), &[Ty::Ptr, Ty::Ptr]);
    let pop = e.block();
    let pop_stack = e.param(pop, Ty::Ptr);
    let slot = e.slot(8);
    let null = konst(&mut e, entry, Ty::Ptr, 0);
    match kind {
        Some(k) => {
            let top = lp.top.expect("a shared loop has a top");
            e.jump(entry, top, &[k, p0, null]);
        }
        None => e.jump(entry, lp.heads[0], &[p0, null]),
    }

    for (i, &data) in members.iter().enumerate() {
        let head = lp.heads[i];
        let (p, stack) = (lp.head_params[i][0], lp.head_params[i][1]);
        let isnull = is_null(&mut e, head, slot, p);
        let body = e.block();
        let done = e.target(pop, &[stack]);
        let go_on = e.target(body, &[]);
        e.term(
            head,
            Term::Branch {
                cond: isnull,
                then: done,
                otherwise: go_on,
            },
        );
        let tag = load(&mut e, body, Ty::I64, p, TAG_OFFSET);
        let cs = ctors(cx, data);
        let blocks: Vec<BlockId> = cs.iter().map(|_| e.block()).collect();
        let mut arms = Vec::with_capacity(cs.len());
        for (t, &b) in blocks.iter().enumerate() {
            arms.push((t as i64, e.target(b, &[])));
        }
        dispatch(&mut e, body, tag, arms);
        for (t, &c) in cs.iter().enumerate() {
            let b = blocks[t];
            let fields: Vec<sir::Field> = m.fields_of(c).to_vec();
            // The heap fields: a walked field is loaded for the worklist, another is dropped now.
            let mut walk: Vec<(sir::DataId, ValueId)> = Vec::new();
            for (k, field) in fields.iter().enumerate() {
                if matches!(m.ty(field.ty), sir::Ty::Int) {
                    let v = load(&mut e, b, Ty::I64, p, field_offset(k));
                    intrinsic_call(cx, &mut e, b, Runtime::IntRelease, &[v], Ty::I64);
                    continue;
                }
                if !is_heap(m, field.ty) {
                    continue;
                }
                let v = load(&mut e, b, Ty::Ptr, p, field_offset(k));
                if let Some(d) = walked(cx, group, field.ty) {
                    walk.push((d, v));
                    continue;
                }
                let callee = field_glue(cx, field.ty);
                let eff = heap_effect(cx, &mut e);
                let args = e.list(&[v]);
                e.op0(
                    b,
                    Op::Call {
                        callee: Callee::Direct(callee.drop),
                        args,
                        effect: eff,
                    },
                );
            }
            // The last walked field is the next object of the loop. The others wait on the stack.
            let last = walk.pop();
            let mut cur = stack;
            for (d, v) in walk {
                let cell = e.op1(b, Ty::Ptr, Op::Alloc(cx.drop_cell));
                let kind = konst(&mut e, b, Ty::I64, cx.position[d.ix()] as u64);
                store(&mut e, b, cell, TAG_OFFSET, kind);
                store(&mut e, b, cell, field_offset(0), v);
                store(&mut e, b, cell, field_offset(1), cur);
                cur = cell;
            }
            e.op0(b, Op::Free(p));
            match last {
                None => e.jump(b, pop, &[cur]),
                Some((d, v)) => go(&mut e, b, &lp, cx.position[d.ix()], &[v, cur]),
            }
        }
    }

    // The pop: an empty stack returns, and a cell gives its object to its member's head.
    let isnull = is_null(&mut e, pop, slot, pop_stack);
    let empty = e.block();
    let some = e.block();
    let t_empty = e.target(empty, &[]);
    let t_some = e.target(some, &[]);
    e.term(
        pop,
        Term::Branch {
            cond: isnull,
            then: t_empty,
            otherwise: t_some,
        },
    );
    e.ret(empty, &[]);
    let src = load(&mut e, some, Ty::Ptr, pop_stack, field_offset(0));
    let next = load(&mut e, some, Ty::Ptr, pop_stack, field_offset(1));
    match shared.then(|| load(&mut e, some, Ty::I64, pop_stack, TAG_OFFSET)) {
        Some(k) => {
            let top = lp.top.expect("a shared loop has a top");
            e.op0(some, Op::Free(pop_stack));
            e.jump(some, top, &[k, src, next]);
        }
        None => {
            e.op0(some, Op::Free(pop_stack));
            e.jump(some, lp.heads[0], &[src, next]);
        }
    }
    e.finish(&mut |t| cx.fresh(t))
}

/// `T.copy(p)`: returns a copy of the object at `p`.
pub fn copy_fn(cx: &mut Ctx<'_>, copy_into: FuncId, name: &str) -> Function {
    let name = cx.sym(name);
    let mut e = Emit::new(name, vec![Ty::Ptr]);
    let entry = e.block();
    let src = e.param(entry, Ty::Ptr);
    let h = e.slot(8);
    let sa = e.op1(entry, Ty::Ptr, Op::SlotAddr(h));
    let args = e.list(&[src, sa]);
    let eff = heap_effect(cx, &mut e);
    e.op0(
        entry,
        Op::Call {
            callee: Callee::Direct(copy_into),
            args,
            effect: eff,
        },
    );
    let out = load(&mut e, entry, Ty::Ptr, sa, 0);
    e.ret(entry, &[out]);
    e.finish(&mut |t| cx.fresh(t))
}

/// The loop that copies the objects of a group's members, named `name`. Its heads take the source
/// object, the hole its copy is stored into, and the stack of pending cells. With one member it is
/// that type's `copy_into`. With more, the loop takes the member's position first.
pub fn copy_loop(cx: &mut Ctx<'_>, members: &[sir::DataId], name: &str) -> Function {
    let m = cx.sir;
    let shared = members.len() > 1;
    let group = m.datas[members[0].ix()].group;
    let name = cx.sym(name);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let kind = shared.then(|| e.param(entry, Ty::I64));
    let s0 = e.param(entry, Ty::Ptr);
    let h0 = e.param(entry, Ty::Ptr);
    let lp = new_loop(&mut e, members.len(), &[Ty::Ptr, Ty::Ptr, Ty::Ptr]);
    let pop = e.block();
    let pop_stack = e.param(pop, Ty::Ptr);
    let slot = e.slot(8);
    let null = konst(&mut e, entry, Ty::Ptr, 0);
    match kind {
        Some(k) => {
            let top = lp.top.expect("a shared loop has a top");
            e.jump(entry, top, &[k, s0, h0, null]);
        }
        None => e.jump(entry, lp.heads[0], &[s0, h0, null]),
    }

    for (i, &data) in members.iter().enumerate() {
        let head = lp.heads[i];
        let (s, h, stack) = (
            lp.head_params[i][0],
            lp.head_params[i][1],
            lp.head_params[i][2],
        );
        let tag = load(&mut e, head, Ty::I64, s, TAG_OFFSET);
        let cs = ctors(cx, data);
        let blocks: Vec<BlockId> = cs.iter().map(|_| e.block()).collect();
        let mut arms = Vec::with_capacity(cs.len());
        for (t, &b) in blocks.iter().enumerate() {
            arms.push((t as i64, e.target(b, &[])));
        }
        dispatch(&mut e, head, tag, arms);
        for (t, &c) in cs.iter().enumerate() {
            let b = blocks[t];
            let fields: Vec<sir::Field> = m.fields_of(c).to_vec();
            let layout = cx.ctor_layout[c.ix()].expect("a heap constructor has a layout");
            let n = e.op1(b, Ty::Ptr, Op::Alloc(layout));
            let tagc = konst(&mut e, b, Ty::I64, t as u64);
            store(&mut e, b, n, TAG_OFFSET, tagc);
            // The fields that are not walked are copied now. A walked field is copied by the loop.
            let mut walk: Vec<(sir::DataId, u32)> = Vec::new();
            for (k, field) in fields.iter().enumerate() {
                let off = field_offset(k);
                if !is_heap(m, field.ty) {
                    let v = load(&mut e, b, Ty::I64, s, off);
                    if matches!(m.ty(field.ty), sir::Ty::Int) {
                        intrinsic_call(cx, &mut e, b, Runtime::IntRetain, &[v], Ty::I64);
                    }
                    store(&mut e, b, n, off, v);
                } else if let Some(d) = walked(cx, group, field.ty) {
                    walk.push((d, off));
                } else {
                    let fv = load(&mut e, b, Ty::Ptr, s, off);
                    let callee = field_glue(cx, field.ty);
                    let args = e.list(&[fv]);
                    let eff = heap_effect(cx, &mut e);
                    let copied = e.op1(
                        b,
                        Ty::Ptr,
                        Op::Call {
                            callee: Callee::Direct(callee.copy),
                            args,
                            effect: eff,
                        },
                    );
                    store(&mut e, b, n, off, copied);
                }
            }
            // The new object goes into the hole. Each walked field gets a hole inside the object.
            store(&mut e, b, h, 0, n);
            let last = walk.pop();
            let mut cur = stack;
            for (d, off) in walk {
                let v = load(&mut e, b, Ty::Ptr, s, off);
                let hole = interior(&mut e, b, n, off);
                let cell = e.op1(b, Ty::Ptr, Op::Alloc(cx.copy_cell));
                let kind = konst(&mut e, b, Ty::I64, cx.position[d.ix()] as u64);
                store(&mut e, b, cell, TAG_OFFSET, kind);
                store(&mut e, b, cell, field_offset(0), v);
                store(&mut e, b, cell, field_offset(1), hole);
                store(&mut e, b, cell, field_offset(2), cur);
                cur = cell;
            }
            match last {
                None => e.jump(b, pop, &[cur]),
                Some((d, off)) => {
                    let v = load(&mut e, b, Ty::Ptr, s, off);
                    let hole = interior(&mut e, b, n, off);
                    go(&mut e, b, &lp, cx.position[d.ix()], &[v, hole, cur]);
                }
            }
        }
    }

    // The pop: an empty stack returns, and a cell gives its source and hole to its member's head.
    let isnull = is_null(&mut e, pop, slot, pop_stack);
    let empty = e.block();
    let some = e.block();
    let t_empty = e.target(empty, &[]);
    let t_some = e.target(some, &[]);
    e.term(
        pop,
        Term::Branch {
            cond: isnull,
            then: t_empty,
            otherwise: t_some,
        },
    );
    e.ret(empty, &[]);
    let src = load(&mut e, some, Ty::Ptr, pop_stack, field_offset(0));
    let hole = load(&mut e, some, Ty::Ptr, pop_stack, field_offset(1));
    let next = load(&mut e, some, Ty::Ptr, pop_stack, field_offset(2));
    match shared.then(|| load(&mut e, some, Ty::I64, pop_stack, TAG_OFFSET)) {
        Some(k) => {
            let top = lp.top.expect("a shared loop has a top");
            e.op0(some, Op::Free(pop_stack));
            e.jump(some, top, &[k, src, hole, next]);
        }
        None => {
            e.op0(some, Op::Free(pop_stack));
            e.jump(some, lp.heads[0], &[src, hole, next]);
        }
    }
    e.finish(&mut |t| cx.fresh(t))
}
