//! Blocks, `let`, `match` and `if`: the forms that bind locals or branch.

use super::*;

/// A block: `let` items bind their pattern over the rest, and an expression item before more
/// items is a sequence.
pub(super) fn block(ds: &mut Ds<'_>, node: usize) {
    let items = ds.kids(node);
    let count = items.len();
    if count == 0 {
        ds.bug("an empty block", "the parser requires an item in a block");
        let span = ds.span(node);
        ds.placeholder(span);
        return;
    }
    let mut seq = Vec::new();
    let mut closes = Vec::new();
    for (j, &item) in items.iter().enumerate() {
        let last = j + 1 == count;
        let span = ds.span(item);
        if ds.kind(item) == NodeKind::Let {
            seq.extend(let_head(ds, item));
            if last {
                // A block whose last item is a `let` has the value `()`.
                seq.push(Task::Leaf {
                    kind: Kind::Construct,
                    payload: ds.k().unit_ctor.raw(),
                    span,
                });
            }
            closes.push(Task::Scoped {
                kind: Kind::Let,
                span,
                children: 4,
                pattern: 2,
            });
        } else if last {
            // A test's comparison ends its block, after the block's other items.
            if ds.test_tail == Some(item) {
                seq.push(Task::Compare { node: item });
            } else {
                seq.push(Task::Expr(item));
            }
        } else {
            seq.push(Task::Expr(item));
            closes.push(Task::Node {
                kind: Kind::Seq,
                payload: 0,
                span,
                children: 2,
            });
        }
    }
    closes.reverse();
    seq.extend(closes);
    ds.push_seq(seq);
}

/// The tasks that open a `let`: its marker, its value, and its pattern.
pub(super) fn let_head(ds: &mut Ds<'_>, item: usize) -> Vec<Task> {
    let kids = ds.kids(item);
    let span = ds.span(item);
    let (Some(&pattern), Some(&value)) = (kids.get(1), kids.last()) else {
        return Vec::new();
    };
    // Whether the pattern can fail is decided by inference's exhaustiveness check, which has the
    // types of the constructors it names.
    let mut ann = None;
    if kids.len() == 4 {
        let annotation = kids[2];
        let ty_node = ds.kids(annotation).first().copied();
        if ds.kind(pattern) == NodeKind::Bind {
            ann = ty_node.and_then(|t| translate(ds, t));
        } else {
            let at = ds.span(annotation);
            ds.unsupported(
                at,
                "a type annotation on a pattern that is not a name",
                "14",
            );
        }
    }
    vec![
        Task::Leaf {
            kind: Kind::LetIntro,
            payload: 0,
            span,
        },
        Task::Expr(value),
        Task::Pat(pattern, ann),
    ]
}

/// A `match` expression: the scrutinee, then each arm over its pattern and body.
pub(super) fn match_expr(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some((&scrutinee, arms)) = kids.get(1..).and_then(|rest| rest.split_first()) else {
        return;
    };
    let mut seq = vec![Task::Expr(scrutinee)];
    let mut count = 0usize;
    for &arm in arms {
        if ds.kind(arm) != NodeKind::Arm {
            continue;
        }
        count += 1;
        let parts = ds.kids(arm);
        let arm_span = ds.span(arm);
        let (Some(&pattern), Some(&body)) = (parts.get(1), parts.get(2)) else {
            continue;
        };
        seq.push(Task::Leaf {
            kind: Kind::ArmIntro,
            payload: 0,
            span: arm_span,
        });
        seq.push(Task::Pat(pattern, None));
        seq.push(Task::Expr(body));
        seq.push(Task::Scoped {
            kind: Kind::Arm,
            span: arm_span,
            children: 3,
            pattern: 1,
        });
    }
    seq.push(Task::Node {
        kind: Kind::Match,
        payload: count as u32,
        span,
        children: 1 + count,
    });
    ds.push_seq(seq);
}

/// `if c { a } else { b }`: a match on `c`. Without `else`, the second branch is `()`.
pub(super) fn if_expr(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let (Some(&cond), Some(&then)) = (kids.get(1), kids.get(2)) else {
        return;
    };
    let on_false = match kids.get(3) {
        Some(&otherwise) => vec![Task::Expr(otherwise)],
        None => vec![Task::Leaf {
            kind: Kind::Construct,
            payload: ds.k().unit_ctor.raw(),
            span,
        }],
    };
    let seq = ds.bool_match(
        span,
        vec![Task::Expr(cond)],
        vec![Task::Expr(then)],
        on_false,
    );
    ds.push_seq(seq);
}

/// `for p in start..end { body }`: a total counted loop over `[start, end)`.
pub(super) fn for_expr(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let (Some(&pattern), Some(&iter), Some(&body)) = (kids.get(1), kids.get(2), kids.get(3)) else {
        return;
    };
    if ds.kind(iter) != NodeKind::Range {
        ds.unsupported(
            ds.span(iter),
            "a `for` loop over a non-range iterable",
            "17",
        );
        ds.placeholder(span);
        return;
    }
    let iter_kids = ds.kids(iter);
    let (Some(&start), Some(&end)) = (iter_kids.first(), iter_kids.get(1)) else {
        ds.placeholder(span);
        return;
    };
    let local = match ds.kind(pattern) {
        NodeKind::Wild => ds.new_local("_"),
        NodeKind::Bind => match ds.res_of(pattern) {
            Res::Local(rlocal) => {
                let name = ds.text(pattern);
                ds.bind_local(rlocal, name)
            }
            _ => {
                ds.bug(
                    "a `for` binder without a local",
                    "resolution declares every binder",
                );
                ds.new_local("_")
            }
        },
        _ => {
            ds.unsupported(ds.span(pattern), "a non-name pattern in a `for` loop", "17");
            ds.placeholder(span);
            return;
        }
    };
    ds.push_seq(vec![
        Task::Expr(start),
        Task::Expr(end),
        Task::Expr(body),
        Task::Node {
            kind: Kind::For,
            payload: local,
            span,
            children: 3,
        },
    ]);
}

/// A `with resource = provider { body }` scoped provider override.
pub(super) fn with_expr(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let (Some(&name), Some(&provider), Some(&body)) = (kids.get(1), kids.get(2), kids.get(3))
    else {
        ds.placeholder(span);
        return;
    };
    let sym = ds.symbol(ds.text(name));
    let Some(&res_id) = ds.program.resource_of.get(&sym) else {
        ds.placeholder(span);
        return;
    };
    ds.push_seq(vec![
        Task::Expr(provider),
        Task::Expr(body),
        Task::Node {
            kind: Kind::With,
            payload: res_id,
            span,
            children: 2,
        },
    ]);
}

/// The postfix `?` over a scrutinee of type `Result`: `match scrutinee { | Ok v -> v | Err e -> exit
/// (Err e) }`. The first arm is the value; the second leaves the function with the error, so the
/// rest of the function is never copied into a branch. Both arms bind fresh locals.
pub(super) fn try_match(ds: &mut Ds<'_>, span: Span, scrutinee: Vec<Task>) -> Vec<Task> {
    let k = ds.k();
    let ok = k.ok_ctor.raw();
    let err = k.err_ctor.raw();
    let value = ds.new_local("ok");
    let error = ds.new_local("error");
    let mut seq = scrutinee;
    // `Ok value -> value`
    seq.push(Task::Leaf {
        kind: Kind::ArmIntro,
        payload: 0,
        span,
    });
    seq.push(Task::Leaf {
        kind: Kind::PVar,
        payload: value,
        span,
    });
    seq.push(Task::Node {
        kind: Kind::PCtor,
        payload: ok,
        span,
        children: 1,
    });
    seq.push(Task::Leaf {
        kind: Kind::Local,
        payload: value,
        span,
    });
    seq.push(Task::Scoped {
        kind: Kind::Arm,
        span,
        children: 3,
        pattern: 1,
    });
    // `Err error -> exit (Err error)`
    seq.push(Task::Leaf {
        kind: Kind::ArmIntro,
        payload: 0,
        span,
    });
    seq.push(Task::Leaf {
        kind: Kind::PVar,
        payload: error,
        span,
    });
    seq.push(Task::Node {
        kind: Kind::PCtor,
        payload: err,
        span,
        children: 1,
    });
    seq.push(Task::Leaf {
        kind: Kind::Local,
        payload: error,
        span,
    });
    seq.push(Task::Node {
        kind: Kind::Construct,
        payload: err,
        span,
        children: 1,
    });
    seq.push(Task::Node {
        kind: Kind::Exit,
        payload: 0,
        span,
        children: 1,
    });
    seq.push(Task::Scoped {
        kind: Kind::Arm,
        span,
        children: 3,
        pattern: 1,
    });
    seq.push(Task::Node {
        kind: Kind::Match,
        payload: 2,
        span,
        children: 3,
    });
    seq
}
