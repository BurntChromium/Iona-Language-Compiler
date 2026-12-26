//! The generated functions of a heap type: its drop, its copy, and the loop that copy runs.
//!
//! `T.drop(p)` drops the object `p` (a null pointer is an empty field, and drops nothing). It
//! loops over the spine, so each cell is freed as the loop reaches it. `T.copy(p)` allocates a
//! one-word hole in its frame and passes its address to `T.copy_into(p, hole)`, which builds the
//! copy and stores its pointer into the hole, looping along the spine. The hole of the loop is
//! always a heap address, or the frame's hole passed as an argument, so no slot pointer is carried
//! on a back edge.

use crate::build::emit::Emit;
use crate::build::{Ctx, field_offset, repr, spine};
use crate::layout::TAG_OFFSET;
use crate::model::{BinOp, Callee, Case, Effect, FuncId, Function, Op, Term, Ty, Width};
use iona_sir as sir;

/// The heap effect of a call: a drop frees and a copy allocates, so every call writes the heap.
/// The alias class is the heap, named once for the whole module.
fn heap_effect(cx: &mut Ctx<'_>, e: &mut Emit) -> Effect {
    let heap = cx.sym("heap");
    Effect::Writes(e.alias_run(&[heap]))
}

/// The name of a glue function, for printing.
fn name(cx: &mut Ctx<'_>, data: sir::DataId, what: &str) -> crate::model::Sym {
    let text = format!("{}.{what}", cx.sir.name(cx.sir.datas[data.ix()].name));
    cx.sym(&text)
}

/// The data type's constructors, as (tag, layout) pairs.
fn ctors(cx: &Ctx<'_>, data: sir::DataId) -> Vec<sir::CtorId> {
    let range = cx.sir.datas[data.ix()].ctors;
    (range.start..range.start + range.len)
        .map(sir::CtorId)
        .collect()
}

/// `T.drop(p)`: drops the object at `p`, and frees it.
pub fn drop_fn(cx: &mut Ctx<'_>, data: sir::DataId) -> Function {
    let name = name(cx, data, "drop");
    let cs = ctors(cx, data);
    let self_glue = cx.glue[data.ix()].expect("a heap type has glue");
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let p0 = e.param(entry, Ty::Ptr);
    let head = e.block();
    let p = e.param(head, Ty::Ptr);
    e.jump(entry, head, &[p0]);
    // The null check: a slot round-trips the pointer, so it is tested as a word.
    let w = e.slot(8);
    let sa = e.op1(head, Ty::Ptr, Op::SlotAddr(w));
    e.op0(
        head,
        Op::Store {
            width: Width::W64,
            base: sa,
            offset: 0,
            alias: None,
            value: p,
        },
    );
    let x = e.op1(
        head,
        Ty::I64,
        Op::Load {
            width: Width::W64,
            base: sa,
            offset: 0,
            alias: None,
        },
    );
    let zero = e.op1(
        head,
        Ty::I64,
        Op::Const {
            ty: Ty::I64,
            bits: 0,
        },
    );
    let isnull = e.op1(
        head,
        Ty::I64,
        Op::Bin {
            op: BinOp::Eq,
            a: x,
            b: zero,
        },
    );
    let dispatch = e.block();
    let done = e.block();
    let then = e.target(done, &[]);
    let otherwise = e.target(dispatch, &[]);
    e.term(
        head,
        Term::Branch {
            cond: isnull,
            then,
            otherwise,
        },
    );
    e.ret(done, &[]);
    let tag = e.op1(
        dispatch,
        Ty::I64,
        Op::Load {
            width: Width::W64,
            base: p,
            offset: TAG_OFFSET,
            alias: None,
        },
    );
    let blocks: Vec<_> = cs.iter().map(|_| e.block()).collect();
    emit_switch(&mut e, dispatch, tag, &blocks);
    for (i, &c) in cs.iter().enumerate() {
        let b = blocks[i];
        let fields: Vec<sir::Field> = cx.sir.fields_of(c).to_vec();
        let sp = spine(cx.sir, c);
        for (k, field) in fields.iter().enumerate() {
            if Some(k) == sp || !crate::build::is_heap(cx.sir, field.ty) {
                continue;
            }
            let fv = e.op1(
                b,
                Ty::Ptr,
                Op::Load {
                    width: Width::W64,
                    base: p,
                    offset: field_offset(k),
                    alias: None,
                },
            );
            let callee = field_glue(cx, field.ty);
            let eff = heap_effect(cx, &mut e);
            let args = e.list(&[fv]);
            e.op0(
                b,
                Op::Call {
                    callee: Callee::Direct(callee.drop),
                    args,
                    effect: eff,
                },
            );
        }
        match sp {
            Some(j) => {
                let next = e.op1(
                    b,
                    Ty::Ptr,
                    Op::Load {
                        width: Width::W64,
                        base: p,
                        offset: field_offset(j),
                        alias: None,
                    },
                );
                e.op0(b, Op::Free(p));
                e.jump(b, head, &[next]);
            }
            None => {
                e.op0(b, Op::Free(p));
                e.ret(b, &[]);
            }
        }
    }
    let _ = self_glue;
    e.finish(&mut |t| cx.fresh(t))
}

fn field_glue(cx: &Ctx<'_>, ty: sir::TyId) -> crate::build::GlueOf {
    match cx.sir.ty(ty) {
        sir::Ty::Data(d) => cx.glue[d.ix()].expect("a heap field's type has glue"),
        _ => unreachable!("only heap fields have glue"),
    }
}

/// Emits a switch on a tag over the constructors' blocks. The last constructor is the default,
/// since the cases are exhaustive. A type with one constructor jumps.
fn emit_switch(
    e: &mut Emit,
    from: crate::model::BlockId,
    tag: crate::model::ValueId,
    blocks: &[crate::model::BlockId],
) {
    if blocks.len() == 1 {
        e.jump(from, blocks[0], &[]);
        return;
    }
    let last = blocks[blocks.len() - 1];
    let cases: Vec<Case> = blocks[..blocks.len() - 1]
        .iter()
        .enumerate()
        .map(|(i, &b)| Case {
            key: i as i64,
            target: e.target(b, &[]),
        })
        .collect();
    let cases = e.cases(&cases);
    let default = e.target(last, &[]);
    e.term(
        from,
        Term::Switch {
            sel: tag,
            cases,
            default,
        },
    );
}

/// `T.copy(p)`: returns a copy of the object at `p`.
pub fn copy_fn(cx: &mut Ctx<'_>, data: sir::DataId, copy_into: FuncId) -> Function {
    let name = name(cx, data, "copy");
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
    let out = e.op1(
        entry,
        Ty::Ptr,
        Op::Load {
            width: Width::W64,
            base: sa,
            offset: 0,
            alias: None,
        },
    );
    e.ret(entry, &[out]);
    e.finish(&mut |t| cx.fresh(t))
}

/// `T.copy_into(p, hole)`: builds a copy of `p`, stores its pointer into `hole`, and loops along
/// the spine for the rest of the copy.
pub fn copy_into_fn(cx: &mut Ctx<'_>, data: sir::DataId) -> Function {
    let name = name(cx, data, "copy_into");
    let cs = ctors(cx, data);
    let mut e = Emit::new(name, Vec::new());
    let entry = e.block();
    let s0 = e.param(entry, Ty::Ptr);
    let h0 = e.param(entry, Ty::Ptr);
    let head = e.block();
    let s = e.param(head, Ty::Ptr);
    let h = e.param(head, Ty::Ptr);
    e.jump(entry, head, &[s0, h0]);
    let tag = e.op1(
        head,
        Ty::I64,
        Op::Load {
            width: Width::W64,
            base: s,
            offset: TAG_OFFSET,
            alias: None,
        },
    );
    let blocks: Vec<_> = cs.iter().map(|_| e.block()).collect();
    emit_switch(&mut e, head, tag, &blocks);
    for (i, &c) in cs.iter().enumerate() {
        let b = blocks[i];
        let fields: Vec<sir::Field> = cx.sir.fields_of(c).to_vec();
        let sp = spine(cx.sir, c);
        let layout = cx.ctor_layout[c.ix()].expect("a heap constructor has a layout");
        let n = e.op1(b, Ty::Ptr, Op::Alloc(layout));
        let tagc = e.op1(
            b,
            Ty::I64,
            Op::Const {
                ty: Ty::I64,
                bits: i as u64,
            },
        );
        e.op0(
            b,
            Op::Store {
                width: Width::W64,
                base: n,
                offset: 0,
                alias: None,
                value: tagc,
            },
        );
        for (k, field) in fields.iter().enumerate() {
            if Some(k) == sp {
                continue;
            }
            let off = field_offset(k);
            if crate::build::is_heap(cx.sir, field.ty) {
                let fv = e.op1(
                    b,
                    Ty::Ptr,
                    Op::Load {
                        width: Width::W64,
                        base: s,
                        offset: off,
                        alias: None,
                    },
                );
                let callee = field_glue(cx, field.ty);
                let copied = e.op1(
                    b,
                    Ty::Ptr,
                    Op::Const {
                        ty: Ty::Ptr,
                        bits: 0,
                    },
                );
                let args = e.list(&[fv]);
                let eff = heap_effect(cx, &mut e);
                e.inst(
                    b,
                    Op::Call {
                        callee: Callee::Direct(callee.copy),
                        args,
                        effect: eff,
                    },
                    &[copied],
                );
                e.op0(
                    b,
                    Op::Store {
                        width: Width::W64,
                        base: n,
                        offset: off,
                        alias: None,
                        value: copied,
                    },
                );
            } else {
                let v = e.op1(
                    b,
                    Ty::I64,
                    Op::Load {
                        width: Width::W64,
                        base: s,
                        offset: off,
                        alias: None,
                    },
                );
                e.op0(
                    b,
                    Op::Store {
                        width: Width::W64,
                        base: n,
                        offset: off,
                        alias: None,
                        value: v,
                    },
                );
            }
        }
        // The new object goes into the hole. A spine field is copied by the next turn of the loop.
        e.op0(
            b,
            Op::Store {
                width: Width::W64,
                base: h,
                offset: 0,
                alias: None,
                value: n,
            },
        );
        match sp {
            Some(j) => {
                let ns = e.op1(
                    b,
                    Ty::Ptr,
                    Op::Load {
                        width: Width::W64,
                        base: s,
                        offset: field_offset(j),
                        alias: None,
                    },
                );
                let off = e.op1(
                    b,
                    Ty::I64,
                    Op::Const {
                        ty: Ty::I64,
                        bits: u64::from(field_offset(j)),
                    },
                );
                let nh = e.op1(b, Ty::Ptr, Op::PtrAdd { p: n, n: off });
                e.jump(b, head, &[ns, nh]);
            }
            None => e.ret(b, &[]),
        }
    }
    let _ = repr;
    e.finish(&mut |t| cx.fresh(t))
}
