//! The printer: a [`Module`] to SIR text that [`crate::parse`] reads back to the same module.
//!
//! Printing walks the regions with an explicit stack of tasks, so nesting depth costs heap, not
//! Rust stack. Field steps are printed as names, which takes the type each place steps into, so
//! the printer walks the place's type as the parser did.

use std::collections::HashSet;

use crate::model::{
    Arm, ArmKey, Ctor, CtorId, DataId, Function, GlobalDef, LocalKind, MatchMode, Module, Operand,
    Place, Range, RefMode, Region, RegionId, Roots, Rvalue, Stmt, Ty, TyId, Witness,
};

/// Writes a list of type parameter names in brackets, when there are any.
fn print_names(m: &Module, names: &[crate::model::Sym], out: &mut String) {
    if names.is_empty() {
        return;
    }
    out.push('[');
    for (i, &name) in names.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(m.name(name));
    }
    out.push(']');
}

/// Prints a module as SIR text.
pub fn print(m: &Module) -> String {
    // The lowering names its temporaries and binders alike, so one name can repeat in a function.
    // The textual form gives each local its own name, so the printed copy is renamed first.
    let mut m = m.clone();
    unique_local_names(&mut m);
    unique_item_names(&mut m);
    let m = &m;
    let mut out = String::new();
    for (d, data) in m.datas.iter().enumerate() {
        out.push_str("data ");
        out.push_str(m.name(data.name));
        print_names(m, &data.param_names, &mut out);
        if let Some(lang) = data.lang {
            out.push_str(" lang ");
            out.push_str(lang.word());
        }
        if data.strict {
            out.push_str(" owned");
        } else if data.owned {
            out.push_str(" value");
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
    for &(ty, applied) in &sorted_applied(m) {
        out.push_str("applied ");
        print_ty(m, ty, &mut out);
        out.push_str(if applied.owned {
            " owned;\n"
        } else {
            " plain;\n"
        });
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
    for tr in &m.traits {
        out.push_str("trait ");
        out.push_str(m.name(tr.name));
        out.push_str(" =");
        for (i, &g) in tr.methods.iter().enumerate() {
            out.push_str(if i == 0 { " " } else { ", " });
            out.push_str(m.name(m.globals[g.ix()].name));
        }
        out.push('\n');
    }
    for imp in &m.impls {
        out.push_str("impl ");
        out.push_str(m.name(m.traits[imp.trait_index as usize].name));
        out.push_str(" for ");
        out.push_str(m.name(m.datas[imp.head.ix()].name));
        out.push_str(" =");
        for (slot, &g) in imp.methods.iter().enumerate() {
            out.push_str(if slot == 0 { " " } else { ", " });
            if imp.defaulted[slot] {
                out.push_str("default ");
            }
            out.push_str(m.name(m.globals[g.ix()].name));
        }
        if !imp.supers.is_empty() {
            out.push_str(" supers [");
            print_witness_list(m, &imp.supers, &mut out);
            out.push(']');
        }
        out.push('\n');
    }
    for func in &m.fns {
        print_fn(m, func, &mut out);
    }
    out
}

/// Gives each global and trait a name of its own in the printed copy. A name that repeats an earlier
/// one, or is one the text reads as a word of its own, is renamed `name_k` for the least `k` that is
/// free. An intrinsic keeps its name, which the text reads as a primitive, and a function takes the
/// name of its global. Linear in the number of names.
fn unique_item_names(m: &mut Module) {
    let mut taken: HashSet<String> = HashSet::new();
    for global in &m.globals {
        taken.insert(m.name(global.name).to_owned());
    }
    for tr in &m.traits {
        taken.insert(m.name(tr.name).to_owned());
    }
    let mut seen: HashSet<String> = HashSet::new();
    for global in &m.globals {
        if matches!(global.def, GlobalDef::Intrinsic(_)) {
            seen.insert(m.name(global.name).to_owned());
        }
    }
    let mut globals: Vec<(usize, String)> = Vec::new();
    for (g, global) in m.globals.iter().enumerate() {
        if matches!(global.def, GlobalDef::Intrinsic(_)) {
            continue;
        }
        let name = m.name(global.name).to_owned();
        if !crate::parse::reserved(&name) && seen.insert(name.clone()) {
            continue;
        }
        globals.push((g, fresh_name(&name, &mut taken)));
    }
    let mut traits: Vec<(usize, String)> = Vec::new();
    let mut seen_traits: HashSet<String> = HashSet::new();
    for (t, tr) in m.traits.iter().enumerate() {
        let name = m.name(tr.name).to_owned();
        if !crate::parse::reserved(&name) && seen_traits.insert(name.clone()) {
            continue;
        }
        traits.push((t, fresh_name(&name, &mut taken)));
    }
    for (g, name) in globals {
        let sym = m.sym(&name);
        let def = m.globals[g].def;
        m.globals[g].name = sym;
        if let GlobalDef::Fn(f) = def {
            m.fns[f.0 as usize].name = sym;
        }
    }
    for (t, name) in traits {
        let sym = m.sym(&name);
        m.traits[t].name = sym;
    }
}

/// The first `name_k` that is not taken, for the least `k`, which is then taken.
fn fresh_name(name: &str, taken: &mut HashSet<String>) -> String {
    let mut k = 1usize;
    loop {
        let candidate = format!("{name}_{k}");
        if taken.insert(candidate.clone()) {
            return candidate;
        }
        k += 1;
    }
}

/// The applied types, by id, so that the printed declarations are in a fixed order.
fn sorted_applied(m: &Module) -> Vec<(TyId, &crate::model::Applied)> {
    let mut out: Vec<(TyId, &crate::model::Applied)> =
        m.applied.iter().map(|(&t, a)| (t, a)).collect();
    out.sort_by_key(|&(t, _)| t);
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

/// Gives each local of each function a name no other local of that function has. A local keeps its
/// name when it is the first with it; a later one is renamed `name_k` for the least `k` that is free.
/// Linear in the number of locals, and only the printed copy changes.
fn unique_local_names(m: &mut Module) {
    let mut plans: Vec<(usize, usize, String)> = Vec::new();
    for (f, func) in m.fns.iter().enumerate() {
        let names: Vec<&str> = func.locals.iter().map(|l| m.name(l.name)).collect();
        let mut taken: HashSet<String> = names.iter().map(|n| n.to_string()).collect();
        let mut seen: HashSet<&str> = HashSet::new();
        for (l, &name) in names.iter().enumerate() {
            if seen.insert(name) {
                continue;
            }
            plans.push((f, l, fresh_name(name, &mut taken)));
        }
    }
    for (f, l, candidate) in plans {
        let sym = m.sym(&candidate);
        m.fns[f].locals[l].name = sym;
    }
}

fn print_ty(m: &Module, ty: TyId, out: &mut String) {
    match m.ty(ty) {
        Ty::Int => out.push_str("Int"),
        Ty::Data(d) => out.push_str(m.name(m.datas[d.ix()].name)),
        Ty::Param { index } => out.push_str(&format!("${index}")),
        Ty::Proj {
            trait_def,
            slot,
            of,
        } => {
            out.push_str(&format!("proj[{trait_def}#{slot}] "));
            print_ty(m, of, out);
        }
        Ty::Apply(..) => {
            let (head, args) = m.spine(ty);
            print_ty(m, head, out);
            out.push('[');
            for (i, &arg) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print_ty(m, arg, out);
            }
            out.push(']');
        }
        Ty::Ref(mode, inner) => {
            out.push_str("ref[");
            out.push_str(mode.word());
            out.push_str("] ");
            print_ty(m, inner, out);
        }
        Ty::Fn => out.push_str("Fn"),
    }
}

fn print_fn(m: &Module, func: &Function, out: &mut String) {
    out.push_str("fn ");
    out.push_str(m.name(func.name));
    print_names(m, &func.type_names, out);
    if func.witnesses > 0 {
        out.push_str(&format!(" witnesses {}", func.witnesses));
    }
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
        Stmt::For {
            var,
            start,
            end,
            body,
        } => {
            out.push_str("for ");
            out.push_str(m.name(func.locals[var.ix()].name));
            out.push_str(" = ");
            print_operand(m, func, start, out);
            out.push_str("..");
            print_operand(m, func, end, out);
            out.push_str(" {\n");
            tasks.push(Task::Region {
                id: body,
                depth: depth + 1,
            });
        }
        Stmt::WithProvider {
            spec,
            provider,
            body,
        } => {
            let res = func.providers[spec as usize].resource;
            out.push_str(&format!(
                "with res#{res} = {} {{\n",
                m.name(func.locals[provider.ix()].name)
            ));
            tasks.push(Task::Region {
                id: body,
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
                MatchMode::Ref(RefMode::Mut) => "mut",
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
        let Some(d) = m.data_head(ty) else { break };
        let ctor = CtorId(m.datas[d.ix()].ctors.start);
        let field = m.fields_of(ctor)[step as usize];
        out.push('.');
        out.push_str(m.name(field.name));
        ty = m.field_ty(ty, ctor, step as usize).unwrap_or(field.ty);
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

/// The type arguments of a call or construction, in brackets when there are any.
/// The witnesses of a call, after its operands, when it has any.
fn print_witnesses(m: &Module, func: &Function, range: Range, out: &mut String) {
    if range.count() == 0 {
        return;
    }
    out.push_str(" with [");
    print_witness_list(m, &func.witness_pool[range.ix()], out);
    out.push(']');
}

/// A list of witnesses, separated by commas.
fn print_witness_list(m: &Module, witnesses: &[Witness], out: &mut String) {
    for (i, witness) in witnesses.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        match witness {
            Witness::Param(k) => out.push_str(&format!("param {k}")),
            Witness::Impl { index, args, subs } => {
                out.push_str(&format!("impl {index}"));
                if !args.is_empty() {
                    out.push('[');
                    for (j, &arg) in args.iter().enumerate() {
                        if j > 0 {
                            out.push_str(", ");
                        }
                        print_ty(m, arg, out);
                    }
                    out.push(']');
                }
                if !subs.is_empty() {
                    out.push('(');
                    print_witness_list(m, subs, out);
                    out.push(')');
                }
            }
        }
    }
}

fn print_type_args(m: &Module, func: &Function, range: Range, out: &mut String) {
    let args = &func.type_args[range.ix()];
    if args.is_empty() {
        return;
    }
    out.push('[');
    for (i, &arg) in args.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        print_ty(m, arg, out);
    }
    out.push(']');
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
        Rvalue::Widen(w) => {
            out.push_str("widen ");
            print_operand(m, func, w.src, out);
            out.push_str(" from ");
            out.push_str(m.name(m.datas[w.from.ix()].name));
            out.push_str(" to ");
            out.push_str(m.name(m.datas[w.to.ix()].name));
            if w.remap.len == 0 {
                out.push_str(&format!(" at {}", w.base));
            } else {
                out.push_str(" remap (");
                let runs = &m.tag_remaps[w.remap.ix()];
                for (k, &(fb, cnt, tb)) in runs.iter().enumerate() {
                    if k > 0 {
                        out.push(' ');
                    }
                    out.push_str(&format!("{fb}:{cnt}->{tb}"));
                }
                out.push(')');
            }
        }
        Rvalue::Construct(ctor, targs, args) => {
            out.push_str("construct ");
            out.push_str(m.name(m.ctors[ctor.ix()].name));
            print_type_args(m, func, targs, out);
            print_operands(m, func, args, out);
        }
        Rvalue::Call(global, targs, args, witnesses) => {
            out.push_str("call ");
            out.push_str(m.name(m.globals[global.ix()].name));
            print_type_args(m, func, targs, out);
            print_operands(m, func, args, out);
            print_witnesses(m, func, witnesses, out);
        }
        Rvalue::HostCall(resource, op, args) => {
            out.push_str(&format!("hostcall {resource}.{op}"));
            print_operands(m, func, args, out);
        }
        Rvalue::MakeClosure(global, caps) => {
            out.push_str(&format!("mkclo g{}", global.ix()));
            print_operands(m, func, caps, out);
        }
        Rvalue::CallValue(callee, args) => {
            out.push_str("callclo ");
            print_operand(m, func, callee, out);
            print_operands(m, func, args, out);
        }
    }
}
