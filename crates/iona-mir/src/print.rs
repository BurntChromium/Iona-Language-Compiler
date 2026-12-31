//! The printer: a module in its textual form, which [`crate::parse`] reads back.
//!
//! Printing followed by parsing gives back the same module, up to spans, which are not printed.
//! A result's type is printed only when the source wrote it, so the round trip keeps the
//! distinction the verifier uses.

use std::borrow::Cow;
use std::fmt::Write;

use crate::model::{Callee, DescTy, Effect, Function, Module, Op, Sym, Target, Term, Ty, ValueId};

/// A name as the reader takes it: bare when it is an identifier, and in double quotes otherwise.
/// Generated names such as `Box[P].Full` or `Pair[Int, Bool].Cons` are not identifiers, so they
/// need the quotes. A name never holds a quote or a line break, since no source name does.
fn quoted(module: &Module, sym: Sym) -> Cow<'_, str> {
    let name = module.name(sym);
    debug_assert!(
        !name.contains(['"', '\n']),
        "a name holds a quote or a line break: {name:?}"
    );
    let bare = !name.is_empty()
        && name.char_indices().all(|(i, c)| {
            if i == 0 {
                c.is_ascii_alphabetic() || c == '_'
            } else {
                c.is_ascii_alphanumeric() || c == '_' || c == '.'
            }
        });
    if bare {
        Cow::Borrowed(name)
    } else {
        Cow::Owned(format!("\"{name}\""))
    }
}

/// Returns a clone with duplicate function names disambiguated when any two functions share a
/// symbol, so printed MIR always parses back.
fn with_unique_fn_names(module: &Module) -> Cow<'_, Module> {
    let mut seen: std::collections::HashSet<&str> = std::collections::HashSet::new();
    let has_dup = module
        .functions
        .iter()
        .any(|f| !seen.insert(module.name(f.name)));
    if !has_dup {
        return Cow::Borrowed(module);
    }
    let mut cloned = module.clone();
    let mut used: std::collections::HashSet<String> = cloned
        .functions
        .iter()
        .map(|f| cloned.name(f.name).to_owned())
        .collect();
    let mut counts: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    for i in 0..cloned.functions.len() {
        let base = cloned.name(cloned.functions[i].name).to_owned();
        let entry = counts.entry(base.clone()).or_insert(0);
        *entry += 1;
        if *entry == 1 {
            continue;
        }
        let mut n = *entry;
        let fresh = loop {
            let candidate = format!("{base}_{n}");
            if used.insert(candidate.clone()) {
                break candidate;
            }
            n += 1;
        };
        let sym = Sym(cloned.symbols.len() as u32);
        cloned.symbols.push(fresh);
        cloned.functions[i].name = sym;
    }
    Cow::Owned(cloned)
}

/// The textual form of a module.
pub fn print(module: &Module) -> String {
    let module = with_unique_fn_names(module);
    let module = module.as_ref();
    let mut out = String::new();
    writeln!(out, "module {}", module.name).unwrap();
    for layout in &module.layouts {
        write!(
            out,
            "layout {} {} {}",
            quoted(module, layout.name),
            layout.size,
            layout.align
        )
        .unwrap();
        if !layout.pointers.is_empty() {
            out.push_str(" ptrs");
            for offset in &layout.pointers {
                write!(out, " {offset}").unwrap();
            }
        }
        out.push('\n');
    }
    for decl in &module.intrinsics {
        writeln!(
            out,
            "intrinsic {}({}) -> ({})",
            quoted(module, decl.name),
            tys(&decl.params),
            tys(&decl.results)
        )
        .unwrap();
    }
    for ty in &module.types {
        writeln!(out, "type {} {{", quoted(module, ty.name)).unwrap();
        for ctor in &ty.constructors {
            let layout = match ctor.layout {
                Some(layout) => quoted(module, module.layouts[layout.ix()].name),
                None => Cow::Borrowed("none"),
            };
            write!(out, "  {} {layout}", quoted(module, ctor.name)).unwrap();
            if !ctor.fields.is_empty() {
                out.push_str(" (");
                for (k, field) in ctor.fields.iter().enumerate() {
                    if k > 0 {
                        out.push_str(", ");
                    }
                    write!(
                        out,
                        "{}: {}",
                        quoted(module, field.name),
                        desc_ty_name(module, field.ty)
                    )
                    .unwrap();
                }
                out.push(')');
            }
            out.push('\n');
        }
        out.push_str("}\n");
    }
    for entry in &module.entries {
        write!(
            out,
            "entry {} {}",
            quoted(module, entry.name),
            quoted(module, module.functions[entry.function.ix()].name)
        )
        .unwrap();
        if let Some(result) = entry.result {
            write!(out, " -> {}", desc_ty_name(module, result)).unwrap();
        }
        out.push('\n');
    }
    for function in &module.functions {
        out.push('\n');
        print_function(module, function, &mut out);
    }
    out
}

/// The name a type is written with: `int`, `ref`, or the name of a data type.
fn desc_ty_name(module: &Module, ty: DescTy) -> String {
    match ty {
        DescTy::Int => iona_bc::unit::DescTy::INT_WORD.to_owned(),
        DescTy::Ref => iona_bc::unit::DescTy::REF_WORD.to_owned(),
        DescTy::Str => iona_bc::unit::DescTy::STR_WORD.to_owned(),
        DescTy::Byte => iona_bc::unit::DescTy::BYTE_WORD.to_owned(),
        DescTy::U64 => iona_bc::unit::DescTy::U64_WORD.to_owned(),
        DescTy::Data(id) => quoted(module, module.types[id as usize].name).into_owned(),
    }
}

fn tys(list: &[Ty]) -> String {
    list.iter()
        .map(|ty| ty.name())
        .collect::<Vec<_>>()
        .join(", ")
}

fn print_function(module: &Module, function: &Function, out: &mut String) {
    let name = |v: ValueId| quoted(module, function.values[v.ix()].name);
    let params: Vec<String> = function
        .params()
        .iter()
        .map(|&v| format!("%{}: {}", name(v), function.values[v.ix()].ty.name()))
        .collect();
    let borrows = if function.borrows { " borrows" } else { "" };
    writeln!(
        out,
        "fn {}({}) -> ({}){borrows} {{",
        quoted(module, function.name),
        params.join(", "),
        tys(&function.results)
    )
    .unwrap();
    for slot in &function.slots {
        writeln!(
            out,
            "  ${}: {}, {};",
            quoted(module, slot.name),
            slot.size,
            slot.align
        )
        .unwrap();
    }
    for (index, block) in function.blocks.iter().enumerate() {
        let label = quoted(module, block.name);
        if index == 0 {
            writeln!(out, "  ^{label}():").unwrap();
        } else {
            let params: Vec<String> = function
                .list(block.params)
                .iter()
                .map(|&v| format!("%{}: {}", name(v), function.values[v.ix()].ty.name()))
                .collect();
            writeln!(out, "  ^{label}({}):", params.join(", ")).unwrap();
        }
        for inst in &function.insts[block.insts.ix()] {
            out.push_str("    ");
            let results = function.list(inst.results);
            if !results.is_empty() {
                let parts: Vec<String> = results
                    .iter()
                    .map(|&v| {
                        let def = &function.values[v.ix()];
                        if def.annotated {
                            format!("%{}: {}", name(v), def.ty.name())
                        } else {
                            format!("%{}", name(v))
                        }
                    })
                    .collect();
                write!(out, "{} = ", parts.join(", ")).unwrap();
            }
            print_op(module, function, &inst.op, out);
            out.push_str(";\n");
        }
        out.push_str("    ");
        print_term(module, function, &block.term, out);
        out.push('\n');
    }
    out.push_str("}\n");
}

fn args(module: &Module, function: &Function, values: &[ValueId]) -> String {
    let _ = module;
    values
        .iter()
        .map(|&v| format!("%{}", quoted(module, function.values[v.ix()].name)))
        .collect::<Vec<_>>()
        .join(", ")
}

fn value(module: &Module, function: &Function, v: ValueId) -> String {
    format!("%{}", quoted(module, function.values[v.ix()].name))
}

/// The signature of an indirect call, written after its arguments. A direct call has none.
fn signature(function: &Function, callee: Callee) -> String {
    match callee {
        Callee::Direct(_) => String::new(),
        Callee::Indirect { sig, .. } => {
            let sig = &function.sigs[sig.ix()];
            let tys = |tys: &[Ty]| tys.iter().map(|t| t.name()).collect::<Vec<_>>().join(", ");
            format!(" : ({}) -> ({})", tys(&sig.params), tys(&sig.results))
        }
    }
}

fn callee(module: &Module, function: &Function, callee: Callee) -> String {
    match callee {
        Callee::Direct(f) => quoted(module, module.functions[f.ix()].name).into_owned(),
        Callee::Indirect { value: v, .. } => value(module, function, v),
    }
}

fn print_op(module: &Module, function: &Function, op: &Op, out: &mut String) {
    let v = |x: ValueId| value(module, function, x);
    let alias = |a: &Option<crate::model::Sym>| match a {
        Some(sym) => format!(" @{}", quoted(module, *sym)),
        None => String::new(),
    };
    match *op {
        Op::Const { ty, bits } => match ty {
            Ty::I64 => write!(out, "const i64 {}", bits as i64).unwrap(),
            Ty::F64 => write!(out, "const f64 0x{bits:016x}").unwrap(),
            Ty::Ptr => out.push_str("const ptr 0"),
        },
        Op::FuncAddr(f) => write!(
            out,
            "func {}",
            quoted(module, module.functions[f.ix()].name)
        )
        .unwrap(),
        Op::Bin { op, a, b } => write!(out, "{} {}, {}", op.name(), v(a), v(b)).unwrap(),
        Op::Ovf { op, a, b } => write!(out, "ovf {} {}, {}", op.name(), v(a), v(b)).unwrap(),
        Op::Un { op, a } => write!(out, "{} {}", op.name(), v(a)).unwrap(),
        Op::PtrAdd { p, n } => write!(out, "ptr.add {}, {}", v(p), v(n)).unwrap(),
        Op::SlotAddr(s) => {
            write!(out, "slot ${}", quoted(module, function.slots[s.ix()].name)).unwrap()
        }
        Op::Load {
            width,
            base,
            offset,
            alias: a,
        } => write!(
            out,
            "load {} {}+{}{}",
            width.name(),
            v(base),
            offset,
            alias(&a)
        )
        .unwrap(),
        Op::Store {
            width,
            base,
            offset,
            alias: a,
            value,
        } => write!(
            out,
            "store {} {}+{}{}, {}",
            width.name(),
            v(base),
            offset,
            alias(&a),
            v(value)
        )
        .unwrap(),
        Op::Alloc(l) => {
            write!(out, "alloc {}", quoted(module, module.layouts[l.ix()].name)).unwrap()
        }
        Op::Free(x) => write!(out, "free {}", v(x)).unwrap(),
        Op::Retain(x) => write!(out, "retain {}", v(x)).unwrap(),
        Op::Cow(x) => write!(out, "cow {}", v(x)).unwrap(),
        Op::Reuse { value, layout } => write!(out, "reuse {}, {}", v(value), layout.0).unwrap(),
        Op::Release { value, drop } => write!(
            out,
            "release {}, {}",
            v(value),
            quoted(module, module.functions[drop.ix()].name)
        )
        .unwrap(),
        Op::Call {
            callee: c,
            args: a,
            effect,
        } => {
            write!(
                out,
                "call {}({}){}",
                callee(module, function, c),
                args(module, function, function.list(a)),
                signature(function, c)
            )
            .unwrap();
            match effect {
                Effect::Pure => out.push_str(" !pure"),
                Effect::Host => out.push_str(" !host"),
                Effect::Reads(r) => {
                    write!(out, " !reads({})", aliases(module, function, r)).unwrap()
                }
                Effect::Writes(r) => {
                    write!(out, " !writes({})", aliases(module, function, r)).unwrap()
                }
            }
        }
        Op::Intrinsic { id, args: a } => write!(
            out,
            "intrinsic {}({})",
            quoted(module, module.intrinsics[id.ix()].name),
            args(module, function, function.list(a))
        )
        .unwrap(),
        Op::PushProv { table, provider } => {
            write!(out, "pushprov {table} v{}", provider.0).unwrap()
        }
        Op::PopProv => write!(out, "popprov").unwrap(),
        Op::HostCall {
            resource,
            op,
            args: a,
        } => write!(
            out,
            "hostcall {resource}.{op}({})",
            args(module, function, function.list(a))
        )
        .unwrap(),
        Op::MakeClosure { func, captures } => write!(
            out,
            "mkclo f{}({})",
            func.0,
            args(module, function, function.list(captures))
        )
        .unwrap(),
        Op::CallClo { callee, args: a } => write!(
            out,
            "callclo v{}({})",
            callee.0,
            args(module, function, function.list(a))
        )
        .unwrap(),
    }
}

fn aliases(module: &Module, function: &Function, range: crate::model::Range) -> String {
    function.aliases[range.ix()]
        .iter()
        .map(|&s| quoted(module, s).into_owned())
        .collect::<Vec<_>>()
        .join(", ")
}

fn target(module: &Module, function: &Function, t: &Target) -> String {
    format!(
        "^{}({})",
        quoted(module, function.blocks[t.block.ix()].name),
        args(module, function, function.list(t.args))
    )
}

fn print_term(module: &Module, function: &Function, term: &Term, out: &mut String) {
    match term {
        Term::Jump(t) => write!(out, "jump {}", target(module, function, t)).unwrap(),
        Term::Branch {
            cond,
            then,
            otherwise,
        } => write!(
            out,
            "branch {}, {}, {}",
            value(module, function, *cond),
            target(module, function, then),
            target(module, function, otherwise)
        )
        .unwrap(),
        Term::Switch {
            sel,
            cases,
            default,
        } => {
            write!(out, "switch {} [", value(module, function, *sel)).unwrap();
            for (i, case) in function.cases[cases.ix()].iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                write!(
                    out,
                    "{}: {}",
                    case.key,
                    target(module, function, &case.target)
                )
                .unwrap();
            }
            write!(out, "] default {}", target(module, function, default)).unwrap();
        }
        Term::Return(values) => {
            write!(
                out,
                "return {}",
                args(module, function, function.list(*values))
            )
            .unwrap();
        }
        Term::Tail { callee: c, args: a } => write!(
            out,
            "tail {}({}){}",
            callee(module, function, *c),
            args(module, function, function.list(*a)),
            signature(function, *c)
        )
        .unwrap(),
        Term::Unreachable => out.push_str("unreachable"),
    }
}
