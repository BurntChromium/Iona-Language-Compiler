//! Field and method reads: a chain of names after a value, and a method call on a receiver.

use super::*;

/// Emits a field or method read for each name, over the value before it.
pub(super) fn emit_members(ds: &mut Ds<'_>, names: &[usize]) {
    for &name in names {
        let span = ds.span(name);
        let symbol = ds.symbol(ds.text(name));
        ds.push_node(Kind::Member, symbol.raw(), span, 1);
    }
}

/// Queues a method call over the receiver already emitted: the arguments, then the call. The call
/// is reported at its name, where the method is looked up.
pub(super) fn method(ds: &mut Ds<'_>, name: usize, args: Vec<Task>) {
    let count = args.len();
    let symbol = ds.symbol(ds.text(name));
    let mut seq = args;
    seq.push(Task::Node {
        kind: Kind::Method,
        payload: symbol.raw(),
        span: ds.span(name),
        children: 1 + count,
    });
    ds.push_seq(seq);
}

/// `base.name`, a field or method read without arguments.
pub(super) fn access(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some(&base) = kids.first() else { return };
    let Some(&name) = kids.iter().find(|&&k| ds.kind(k) == NodeKind::Name) else {
        return;
    };
    if ds.has_child(node, NodeKind::TypeArgs) {
        ds.unsupported(span, "a generic method", "14");
        ds.placeholder(span);
        return;
    }
    let symbol = ds.symbol(ds.text(name));
    let name_span = ds.span(name);
    ds.push_seq(vec![
        Task::Expr(base),
        Task::Node {
            kind: Kind::Member,
            payload: symbol.raw(),
            span: name_span,
            children: 1,
        },
    ]);
}

/// `base[index]` is `base.get index`: the one place an index is read. The library's `get` decides
/// what an index means, and it gives an `Option`, so the check is the library's, not the compiler's.
pub(super) fn index(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let (Some(&base), Some(&at)) = (kids.first(), kids.get(1)) else {
        return;
    };
    let symbol = ds.symbol("get");
    ds.push_seq(vec![
        Task::Expr(base),
        Task::Expr(at),
        Task::Node {
            kind: Kind::Method,
            payload: symbol.raw(),
            span,
            children: 2,
        },
    ]);
}
