//! Patterns: binders, literals, constructors and record patterns.

use super::*;

/// A pattern. A binder takes its annotation, when it has one.
pub(super) fn pat(ds: &mut Ds<'_>, node: usize, ann: Option<TypeId>) {
    let span = ds.span(node);
    match ds.kind(node) {
        NodeKind::Wild => {
            let local = ds.new_local("_");
            push_pvar(ds, local, span, ann);
        }
        NodeKind::Bind => match ds.res_of(node) {
            Res::Local(local) => {
                let name = ds.text(node);
                let core = ds.bind_local(local, name);
                push_pvar(ds, core, span, ann);
            }
            _ => {
                ds.bug(
                    "a binder without a local",
                    "resolution declares every binder",
                );
                let local = ds.new_local("_");
                push_pvar(ds, local, span, None);
            }
        },
        NodeKind::Int => {
            let value = ds.int_value(node, false);
            push_plit(ds, value, span);
        }
        NodeKind::Neg => match ds.kids(node).first().copied() {
            Some(int) if ds.kind(int) == NodeKind::Int => {
                let value = ds.int_value(int, true);
                push_plit(ds, value, span);
            }
            _ => {
                ds.unsupported(span, "a negative float pattern", "14 and 15a");
                let local = ds.new_local("_");
                push_pvar(ds, local, span, None);
            }
        },
        NodeKind::Unit => {
            let ctor = ds.k().unit_ctor;
            ds.push_node(Kind::PCtor, ctor.raw(), span, 0);
        }
        NodeKind::PatCtor => pat_ctor(ds, node),
        NodeKind::PatRecord => pat_record(ds, node),
        NodeKind::Float | NodeKind::Str => {
            ds.unsupported(span, "a literal pattern of this type", "14 and 15a");
            let local = ds.new_local("_");
            push_pvar(ds, local, span, None);
        }
        NodeKind::PatTuple => {
            ds.unsupported(span, "a tuple pattern", "14");
            let local = ds.new_local("_");
            push_pvar(ds, local, span, None);
        }
        _ => {
            ds.bug(
                "a pattern of an unknown kind reached desugaring",
                "the parser builds no such pattern",
            );
            let local = ds.new_local("_");
            push_pvar(ds, local, span, None);
        }
    }
}

pub(super) fn push_pvar(ds: &mut Ds<'_>, local: u32, span: Span, ann: Option<TypeId>) {
    let start = ds.body.len();
    let ty = ann.unwrap_or(ds.k().unknown);
    ds.body.push(Kind::PVar, local, span, ty, None, start);
}

pub(super) fn push_plit(ds: &mut Ds<'_>, value: i64, span: Span) {
    let index = ds.body.literals.len() as u32;
    ds.body.literals.push(value);
    ds.push_node(Kind::PLit, index, span, 0);
}

/// A constructor pattern: its arguments in order.
pub(super) fn pat_ctor(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some((&path, args)) = kids.split_first() else {
        return;
    };
    if let Some(index) = shared_name(ds, path) {
        match ds.choice_list(index, span) {
            Some(offset) => {
                let mut seq: Vec<Task> = args.iter().map(|&a| Task::Pat(a, None)).collect();
                seq.push(Task::Node {
                    kind: Kind::PCtorChoice,
                    payload: offset,
                    span,
                    children: args.len(),
                });
                ds.push_seq(seq);
            }
            None => {
                let local = ds.new_local("_");
                push_pvar(ds, local, span, None);
            }
        }
        return;
    }
    let Some(ctor) = named_ctor(ds, path) else {
        let local = ds.new_local("_");
        push_pvar(ds, local, span, None);
        return;
    };
    let expected = ds.arity_of(ctor);
    if expected != args.len() {
        let name = ds.program.defs[ctor.index()].name.clone();
        ds.diags.push(
            Diagnostic::new(
                Code::WrongArgumentCount,
                format!("`{name}` has {expected} fields, not {}", args.len()),
            )
            .with_primary(span, format!("matched with {} patterns", args.len())),
        );
    }
    let mut seq: Vec<Task> = args.iter().map(|&a| Task::Pat(a, None)).collect();
    seq.push(Task::Node {
        kind: Kind::PCtor,
        payload: ctor.raw(),
        span,
        children: args.len(),
    });
    ds.push_seq(seq);
}

/// A record pattern: its fields by name, in the declared order. Each field must be named once.
pub(super) fn pat_record(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some((&path, fields)) = kids.split_first() else {
        return;
    };
    if shared_name(ds, path).is_some() {
        ds.unsupported(
            span,
            "a record pattern of a constructor name that several types share",
            "14",
        );
        let local = ds.new_local("_");
        push_pvar(ds, local, span, None);
        return;
    }
    let Some(ctor) = named_ctor(ds, path) else {
        let local = ds.new_local("_");
        push_pvar(ds, local, span, None);
        return;
    };
    let count = ds.arity_of(ctor);
    let mut names: Vec<Option<usize>> = Vec::with_capacity(fields.len());
    let mut patterns: Vec<Option<usize>> = Vec::with_capacity(fields.len());
    for &field in fields {
        let parts = ds.kids(field);
        let name = parts
            .iter()
            .copied()
            .find(|&k| ds.kind(k) == NodeKind::Name);
        let pattern = parts.last().copied();
        names.push(name.filter(|_| pattern.is_some()));
        patterns.push(pattern);
    }
    let FieldSlots { filled, .. } = field_slots(ds, ctor, &names, "record pattern", span);
    let mut seq = Vec::with_capacity(count + 1);
    for slot in &filled {
        match slot.and_then(|w| patterns[w]) {
            Some(pattern) => seq.push(Task::Pat(pattern, None)),
            None => {
                let local = ds.new_local("_");
                seq.push(Task::Leaf {
                    kind: Kind::PVar,
                    payload: local,
                    span,
                });
            }
        }
    }
    seq.push(Task::Node {
        kind: Kind::PCtor,
        payload: ctor.raw(),
        span,
        children: count,
    });
    ds.push_seq(seq);
}

/// The constructor a pattern names, reporting a name that is not one. A name that is not in
/// scope is an error union's member, which needs the expected type: not supported yet.
pub(super) fn named_ctor(ds: &mut Ds<'_>, path: usize) -> Option<DefId> {
    let last = ds
        .kids(path)
        .into_iter()
        .rev()
        .find(|&k| ds.kind(k) == NodeKind::Name)?;
    let span = ds.span(path);
    match ds.res_of(last) {
        Res::Def(def) => match ds.core_of(def) {
            Some(core) if matches!(ds.program.defs[core.index()].kind, DefKind::Ctor { .. }) => {
                Some(core)
            }
            Some(_) => {
                let text = ds.text(last);
                ds.diags.push(
                    Diagnostic::new(Code::UnknownName, format!("`{text}` is not a constructor"))
                        .with_primary(span, "a constructor is expected in a pattern"),
                );
                None
            }
            None => {
                ds.unsupported(span, "a pattern on a generic constructor", "14");
                None
            }
        },
        _ => {
            ds.unsupported(
                span,
                "a constructor of an error union, which needs its expected type,",
                "14",
            );
            None
        }
    }
}
