//! Records: a constructor applied to named fields, written in the constructor order.

use super::*;

/// The name node of a written field, `name = value`.
fn field_name(ds: &Ds<'_>, init: usize) -> Option<usize> {
    ds.kids(init)
        .iter()
        .copied()
        .find(|&k| ds.kind(k) == NodeKind::Name)
}

/// `Name { field = value, ... }`: a constructor over its fields in declared order. Values are
/// evaluated in the order written; when that differs from the declared order, each is bound to
/// a temporary first.
pub(super) fn record(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some((&path, inits)) = kids.split_first() else {
        return;
    };
    let info = path_info(ds, path);
    if shared_name(ds, path).is_some() {
        ds.unsupported(
            ds.span(path),
            "a record literal of a constructor name that several types share",
            "14",
        );
        ds.placeholder(span);
        return;
    }
    let ctor = match info.head {
        Head::Def(def) if info.members.is_empty() => match ds.callee(def, ds.span(path)) {
            Some(Callee::Ctor(c)) => Some(c),
            Some(Callee::Fun(_)) => {
                ds.diags.push(
                    Diagnostic::new(Code::UnknownName, "a function is not a constructor")
                        .with_primary(ds.span(path), "a record literal names a constructor"),
                );
                None
            }
            None => None,
        },
        _ => None,
    };
    let Some(ctor) = ctor else {
        ds.placeholder(span);
        return;
    };
    let count = ds.arity_of(ctor);
    // The written fields: the declared slot each names, and the slots filled.
    let names: Vec<Option<usize>> = inits.iter().map(|&init| field_name(ds, init)).collect();
    let FieldSlots {
        filled: slots,
        slot_of: written_slot,
    } = field_slots(ds, ctor, &names, "record literal", span);
    let values: Vec<usize> = inits
        .iter()
        .map(|&init| ds.kids(init).last().copied().unwrap_or(init))
        .collect();
    let in_order =
        inits.len() == count && written_slot.iter().enumerate().all(|(w, s)| *s == Some(w));
    if in_order {
        let mut seq: Vec<Task> = values.iter().map(|&v| Task::Expr(v)).collect();
        seq.push(Task::Node {
            kind: Kind::Construct,
            payload: ctor.raw(),
            span,
            children: count,
        });
        ds.push_seq(seq);
        return;
    }
    // Bind each value to a temporary, in the order written.
    let mut seq = Vec::new();
    let mut closes = Vec::new();
    let mut temporary: Vec<u32> = Vec::with_capacity(values.len());
    for (w, &value) in values.iter().enumerate() {
        let init_span = ds.span(inits[w]);
        let temp = ds.new_local("");
        temporary.push(temp);
        seq.push(Task::Leaf {
            kind: Kind::LetIntro,
            payload: 0,
            span: init_span,
        });
        seq.push(Task::Expr(value));
        seq.push(Task::Leaf {
            kind: Kind::PVar,
            payload: temp,
            span: init_span,
        });
        closes.push(Task::Scoped {
            kind: Kind::Let,
            span: init_span,
            children: 4,
            pattern: 2,
        });
    }
    let unit = ds.k().unit_ctor;
    for slot in &slots {
        match slot {
            Some(w) => seq.push(Task::Leaf {
                kind: Kind::Local,
                payload: temporary[*w],
                span,
            }),
            None => seq.push(Task::Leaf {
                kind: Kind::Construct,
                payload: unit.raw(),
                span,
            }),
        }
    }
    seq.push(Task::Node {
        kind: Kind::Construct,
        payload: ctor.raw(),
        span,
        children: count,
    });
    closes.reverse();
    seq.extend(closes);
    ds.push_seq(seq);
}
