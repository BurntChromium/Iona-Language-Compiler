//! The printer: a [`Module`] to SIR text that [`crate::parse`] reads back to the same module.
//!
//! Printing walks the regions with an explicit stack of tasks, so nesting depth costs heap, not
//! Rust stack. Field steps are printed as names, which takes the type each place steps into, so
//! the printer walks the place's type as the parser did.

use crate::model::{
    Arm, ArmKey, Ctor, CtorId, DataId, Function, LocalKind, MatchMode, Module, Operand, Place,
    Range, RefMode, Region, RegionId, Roots, Rvalue, Stmt, Ty, TyId,
};

/// Prints a module as SIR text.
pub fn print(m: &Module) -> String {
    let mut out = String::new();
    for (d, data) in m.datas.iter().enumerate() {
        out.push_str("data ");
        out.push_str(m.name(data.name));
        if let Some(lang) = data.lang {
            out.push_str(" lang ");
            out.push_str(lang.word());
        }
        if data.owned {
            out.push_str(" owned");
        }
        if data.group != DataId(d as u32) {
            out.push_str(" group ");
            out.push_str(m.name(m.datas[data.group.ix()].name));
        }
        out.push_str(" =");
        for (i, ctor) in m.ctors[data.ctors.ix()].iter().enumerate() {
            out.push_str(if i == 0 { " " } else { " | " });
            print_ctor(m, ctor, &mut out);
        }
        out.push('\n');
    }
    for intrinsic in &m.intrinsics {
        out.push_str("intrinsic ");
        out.push_str(intrinsic.prim.name());
        out.push('(');
        for (i, &p) in intrinsic.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str(&format!("p{i}: "));
            print_ty(m, p, &mut out);
        }
        out.push_str(") -> ");
        print_ty(m, intrinsic.ret, &mut out);
        out.push('\n');
    }
    for func in &m.fns {
        print_fn(m, func, &mut out);
    }
    out
}

fn print_ctor(m: &Module, ctor: &Ctor, out: &mut String) {
    out.push_str(m.name(ctor.name));
    if ctor.fields.len > 0 {
        out.push('(');
        for (i, field) in m.fields[ctor.fields.ix()].iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            out.push_str(m.name(field.name));
            out.push_str(": ");
            print_ty(m, field.ty, out);
        }
        out.push(')');
    }
}

fn print_ty(m: &Module, ty: TyId, out: &mut String) {
    match m.ty(ty) {
        Ty::Int => out.push_str("Int"),
        Ty::Data(d) => out.push_str(m.name(m.datas[d.ix()].name)),
        Ty::Ref(mode, inner) => {
            out.push_str("ref[");
            out.push_str(mode.word());
            out.push_str("] ");
            print_ty(m, inner, out);
        }
    }
}

fn print_fn(m: &Module, func: &Function, out: &mut String) {
    out.push_str("fn ");
    out.push_str(m.name(func.name));
    out.push('(');
    for (i, &p) in func.params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let local = &func.locals[p.ix()];
        out.push_str(m.name(local.name));
        out.push_str(": ");
        print_ty(m, local.ty, out);
    }
    out.push_str(") -> ");
    print_ty(m, func.ret, out);
    out.push_str(" !{} ");
    let mut tasks = vec![Task::Region {
        id: RegionId(0),
        depth: 1,
    }];
    out.push_str("{\n");
    while let Some(task) = tasks.pop() {
        match task {
            Task::Text(text) => out.push_str(&text),
            Task::Region { id, depth } => {
                let region: Region = func.regions[id.ix()];
                for &l in &func.lists[region.locals.ix()] {
                    let local = &func.locals[l.ix()];
                    if local.kind != LocalKind::Decl {
                        continue;
                    }
                    indent(out, depth);
                    out.push_str("let ");
                    out.push_str(m.name(local.name));
                    out.push_str(": ");
                    print_ty(m, local.ty, out);
                    if local.roots == Roots::Unknown {
                        out.push_str(" of *");
                    }
                    if let Roots::List(range) = local.roots {
                        out.push_str(" of ");
                        for (i, &r) in func.lists[range.ix()].iter().enumerate() {
                            if i > 0 {
                                out.push_str(", ");
                            }
                            out.push_str(m.name(func.locals[r.ix()].name));
                        }
                    }
                    out.push_str(";\n");
                }
                tasks.push(Task::Text(close(depth - 1)));
                for i in (0..region.stmts.count()).rev() {
                    let at = region.stmts.ix().start + i;
                    tasks.push(Task::Stmt {
                        stmt: func.stmts[at],
                        depth,
                        tail: func.tail.get(at).copied().unwrap_or(false),
                    });
                }
            }
            Task::Stmt { stmt, depth, tail } => {
                print_stmt(m, func, stmt, depth, tail, &mut tasks, out)
            }
            Task::Arm { arm, depth } => {
                indent(out, depth);
                match arm.key {
                    ArmKey::Ctor(c) => out.push_str(m.name(m.ctors[c.ix()].name)),
                    ArmKey::Int(v) => out.push_str(&v.to_string()),
                    ArmKey::Default => out.push('_'),
                }
                let binders = func.binders_of(&arm);
                if !binders.is_empty() {
                    out.push('(');
                    for (i, &b) in binders.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(m.name(func.locals[b.ix()].name));
                    }
                    out.push(')');
                }
                out.push_str(" => {\n");
                tasks.push(Task::Region {
                    id: arm.body,
                    depth: depth + 1,
                });
            }
        }
    }
    out.push('\n');
}

/// A piece of printing still to do, popped from a stack so that nesting does not recurse.
enum Task {
    Text(String),
    Region {
        id: RegionId,
        depth: usize,
    },
    Stmt {
        stmt: Stmt,
        depth: usize,
        tail: bool,
    },
    Arm {
        arm: Arm,
        depth: usize,
    },
}

fn close(depth: usize) -> String {
    format!("{}}}\n", "  ".repeat(depth))
}

fn indent(out: &mut String, depth: usize) {
    out.push_str(&"  ".repeat(depth));
}

fn print_stmt(
    m: &Module,
    func: &Function,
    stmt: Stmt,
    depth: usize,
    tail: bool,
    tasks: &mut Vec<Task>,
    out: &mut String,
) {
    indent(out, depth);
    match stmt {
        Stmt::Assign { dst, rv } => {
            print_place(m, func, dst, out);
            out.push_str(" = ");
            if tail {
                out.push_str("tail ");
            }
            print_rvalue(m, func, rv, out);
            out.push_str(";\n");
        }
        Stmt::Replace { dst, src, old } => {
            out.push_str("replace ");
            print_place(m, func, dst, out);
            out.push_str(", ");
            print_operand(m, func, src, out);
            out.push_str(" -> ");
            out.push_str(m.name(func.locals[old.ix()].name));
            out.push_str(";\n");
        }
        Stmt::Drop(place) => {
            out.push_str("drop ");
            print_place(m, func, place, out);
            out.push_str(";\n");
        }
        Stmt::Release(local) => {
            out.push_str("release ");
            out.push_str(m.name(func.locals[local.ix()].name));
            out.push_str(";\n");
        }
        Stmt::Block(id) => {
            // Every block is labelled by its region, so an `exit` in its text names it.
            out.push_str(&format!("block r{} {{\n", id.0));
            tasks.push(Task::Region {
                id,
                depth: depth + 1,
            });
        }
        Stmt::Unreachable => {
            out.push_str("unreachable;\n");
        }
        Stmt::Exit(id) => {
            out.push_str(&format!("exit r{};\n", id.0));
        }
        Stmt::Match { scrut, mode, arms } => {
            out.push_str("match ");
            print_place(m, func, scrut, out);
            out.push_str(" by ");
            out.push_str(match mode {
                MatchMode::Move => "move",
                MatchMode::Ref(RefMode::View) => "view",
                MatchMode::Ref(RefMode::Edit) => "edit",
            });
            out.push_str(" {\n");
            tasks.push(Task::Text(close(depth)));
            let list: Vec<Arm> = func.arms_of(arms).to_vec();
            for arm in list.into_iter().rev() {
                tasks.push(Task::Arm {
                    arm,
                    depth: depth + 1,
                });
            }
        }
    }
}

fn print_place(m: &Module, func: &Function, place: Place, out: &mut String) {
    if place.deref {
        out.push('*');
    }
    let local = &func.locals[place.local.ix()];
    out.push_str(m.name(local.name));
    let mut ty = local.ty;
    if let (true, Ty::Ref(_, target)) = (place.deref, m.ty(ty)) {
        ty = target;
    }
    for &step in func.steps_of(&place) {
        let Ty::Data(d) = m.ty(ty) else { break };
        let field = m.fields_of(CtorId(m.datas[d.ix()].ctors.start))[step as usize];
        out.push('.');
        out.push_str(m.name(field.name));
        ty = field.ty;
    }
}

fn print_operand(m: &Module, func: &Function, op: Operand, out: &mut String) {
    match op {
        Operand::Move(p) => {
            out.push_str("move ");
            print_place(m, func, p, out);
        }
        Operand::Copy(p) => {
            out.push_str("copy ");
            print_place(m, func, p, out);
        }
        Operand::Const(v) => out.push_str(&v.to_string()),
    }
}

fn print_operands(m: &Module, func: &Function, range: Range, out: &mut String) {
    out.push('(');
    for (i, &op) in func.operands_of(range).iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        print_operand(m, func, op, out);
    }
    out.push(')');
}

fn print_rvalue(m: &Module, func: &Function, rv: Rvalue, out: &mut String) {
    match rv {
        Rvalue::Use(op) => print_operand(m, func, op, out),
        Rvalue::Borrow(mode, place) => {
            out.push_str("borrow ");
            out.push_str(mode.word());
            out.push(' ');
            print_place(m, func, place, out);
        }
        Rvalue::Construct(ctor, args) => {
            out.push_str("construct ");
            out.push_str(m.name(m.ctors[ctor.ix()].name));
            print_operands(m, func, args, out);
        }
        Rvalue::Call(global, args) => {
            out.push_str("call ");
            out.push_str(m.name(m.globals[global.ix()].name));
            print_operands(m, func, args, out);
        }
    }
}
