//! Calls: a path read as a value, and an application of a function, a constructor or a method.

use super::*;

/// A path read as a value: its head, then a field or method read for each name after it.
pub(super) fn path_value(ds: &mut Ds<'_>, path: usize) {
    let info = path_info(ds, path);
    let span = ds.span(path);
    if info.generic {
        ds.unsupported(span, "a generic value", "14");
        ds.placeholder(span);
        return;
    }
    match info.head {
        Head::Local(local) => match ds.local_of(local) {
            Some(core) => ds.push_node(Kind::Local, core, span, 0),
            None => ds.placeholder(span),
        },
        Head::Def(def) => match ds.callee(def, span) {
            Some(Callee::Fun(f)) => {
                if ds.arity_of(f) > 0 {
                    ds.push_node(Kind::FnRef, f.raw(), span, 0);
                } else {
                    ds.frame_check(0, span);
                    ds.push_node(Kind::Call, f.raw(), span, 0);
                }
            }
            Some(Callee::Ctor(c)) => {
                ds.arity_check(c, 0, span);
                ds.push_node(Kind::Construct, c.raw(), span, 0);
            }
            None => ds.placeholder(span),
        },
        Head::Cands(index) => match ds.choice_list(index, span) {
            Some(offset) => ds.push_node(Kind::CtorChoice, offset, span, 0),
            None => ds.placeholder(span),
        },
        Head::Nothing => {
            ds.bug(
                "a value path has no head",
                "resolution reports every unknown name",
            );
            ds.placeholder(span);
        }
    }
    for member in info.members {
        let name_span = ds.span(member);
        let symbol = ds.symbol(ds.text(member));
        ds.push_node(Kind::Member, symbol.raw(), name_span, 1);
    }
}

/// A call `f args`, a constructor application, or a method call `x.name args`.
pub(super) fn app(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let Some((&callee, args)) = kids.split_first() else {
        return;
    };
    let span = ds.span(node);
    let arg_tasks: Vec<Task> = args.iter().map(|&a| Task::Expr(a)).collect();
    match ds.kind(callee) {
        NodeKind::Path => {
            let info = path_info(ds, callee);
            let callee_span = ds.span(callee);
            if info.generic {
                ds.unsupported(callee_span, "a generic function", "14");
                ds.placeholder(span);
                return;
            }
            match info.head {
                Head::Local(local) => {
                    if info.members.is_empty() {
                        let Some(core) = ds.local_of(local) else {
                            ds.placeholder(span);
                            return;
                        };
                        let mut seq = Vec::with_capacity(1 + args.len());
                        seq.push(Task::Node {
                            kind: Kind::Local,
                            payload: core,
                            span: callee_span,
                            children: 0,
                        });
                        seq.extend(arg_tasks);
                        seq.push(Task::Node {
                            kind: Kind::CallValue,
                            payload: 0,
                            span,
                            children: 1 + args.len(),
                        });
                        ds.push_seq(seq);
                        return;
                    }
                    match ds.local_of(local) {
                        Some(core) => ds.push_node(Kind::Local, core, callee_span, 0),
                        None => {
                            ds.placeholder(span);
                            return;
                        }
                    }
                    let (last, middle) = info.members.split_last().expect("members are not empty");
                    emit_members(ds, middle);
                    method(ds, *last, arg_tasks);
                }
                Head::Def(def) => {
                    let Some(callee) = ds.callee(def, callee_span) else {
                        ds.placeholder(span);
                        return;
                    };
                    let (target, kind) = match callee {
                        Callee::Fun(f) => (f, Kind::Call),
                        Callee::Ctor(c) => (c, Kind::Construct),
                    };
                    if info.members.is_empty() {
                        let kept = if passes_no_argument(ds, Some(ds.arity_of(target)), args) {
                            &[]
                        } else {
                            args
                        };
                        if ds.arity_check(target, kept.len(), span) && kind == Kind::Call {
                            ds.frame_check(kept.len(), span);
                        }
                        let mut seq: Vec<Task> = kept.iter().map(|&a| Task::Expr(a)).collect();
                        seq.push(Task::Node {
                            kind,
                            payload: target.raw(),
                            span,
                            children: kept.len(),
                        });
                        ds.push_seq(seq);
                    } else {
                        ds.arity_check(target, 0, callee_span);
                        ds.push_node(kind, target.raw(), callee_span, 0);
                        let (last, middle) =
                            info.members.split_last().expect("members are not empty");
                        emit_members(ds, middle);
                        method(ds, *last, arg_tasks);
                    }
                }
                Head::Cands(index) => {
                    let Some(offset) = ds.choice_list(index, callee_span) else {
                        ds.placeholder(span);
                        return;
                    };
                    if info.members.is_empty() {
                        let kept = if passes_no_argument(ds, choice_arity(ds, index), args) {
                            &[]
                        } else {
                            args
                        };
                        let mut seq: Vec<Task> = kept.iter().map(|&a| Task::Expr(a)).collect();
                        seq.push(Task::Node {
                            kind: Kind::CtorChoice,
                            payload: offset,
                            span,
                            children: kept.len(),
                        });
                        ds.push_seq(seq);
                    } else {
                        ds.push_node(Kind::CtorChoice, offset, callee_span, 0);
                        let (last, middle) =
                            info.members.split_last().expect("members are not empty");
                        emit_members(ds, middle);
                        method(ds, *last, arg_tasks);
                    }
                }
                Head::Nothing => {
                    ds.bug(
                        "a call has no callee",
                        "resolution reports every unknown name",
                    );
                    ds.placeholder(span);
                }
            }
        }
        NodeKind::Access => {
            let access_kids = ds.kids(callee);
            let Some(&base) = access_kids.first() else {
                return;
            };
            let Some(&name) = access_kids.iter().find(|&&k| ds.kind(k) == NodeKind::Name) else {
                return;
            };
            if ds.has_child(callee, NodeKind::TypeArgs) {
                let at = ds.span(callee);
                ds.unsupported(at, "a generic method", "14");
                ds.placeholder(span);
                return;
            }
            let mut seq = vec![Task::Expr(base)];
            seq.extend(arg_tasks);
            let symbol = ds.symbol(ds.text(name));
            // A method call is reported at its name, where the method is looked up.
            seq.push(Task::Node {
                kind: Kind::Method,
                payload: symbol.raw(),
                span: ds.span(name),
                children: 1 + args.len(),
            });
            ds.push_seq(seq);
        }
        _ => {
            let mut seq = Vec::with_capacity(1 + args.len());
            seq.push(Task::Expr(callee));
            seq.extend(arg_tasks);
            seq.push(Task::Node {
                kind: Kind::CallValue,
                payload: 0,
                span,
                children: 1 + args.len(),
            });
            ds.push_seq(seq);
        }
    }
}
