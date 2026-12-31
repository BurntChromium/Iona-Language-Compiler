//! Pipes: each stage of a pipe passes its value to a function or a method.

use super::*;

/// `lhs |> stage |> ...`: each stage calls its function, or its method, with the value so far.
pub(super) fn pipe(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let Some((&first, stages)) = kids.split_first() else {
        return;
    };
    if stages.is_empty() {
        ds.push_seq(vec![Task::Expr(first)]);
        return;
    }
    let mut seq = Vec::new();
    for (k, &stage) in stages.iter().enumerate() {
        // A `?` after a stage applies to the stage's call: the stage, with the value before it, is
        // the scrutinee of the `?` match, so the value before it is inside that match.
        let (call, question) = match ds.kind(stage) {
            NodeKind::Try => match ds.kids(stage).first() {
                Some(&inner) => (inner, true),
                None => continue,
            },
            _ => (stage, false),
        };
        // Only the first stage's value is written here; later stages take the value before them.
        let tasks = if let Some(tasks) = local_stage_tasks(
            ds,
            call,
            if k == 0 { None } else { Some(&mut seq) },
            (k == 0).then_some(first),
        ) {
            tasks
        } else {
            stage_tasks(ds, call, (k == 0).then_some(first))
        };
        if question {
            let span = ds.span(stage);
            let mut scrutinee = std::mem::take(&mut seq);
            scrutinee.extend(tasks);
            seq = try_match(ds, span, scrutinee);
        } else {
            seq.extend(tasks);
        }
    }
    ds.push_seq(seq);
}

/// Lowers `lhs |> f args...` when `f` is a bare local function value (`Res::Local`).
///
/// For the first stage (`value = Some(first)`), emits `[Local(f), Expr(first), args..., CallValue]`.
/// For chained stages (`prev = Some(seq)`), binds `prev` to a temporary once so left-to-right
/// evaluation order is preserved: `let _ = prev in f _ args...`.
fn local_stage_tasks(
    ds: &mut Ds<'_>,
    node: usize,
    prev: Option<&mut Vec<Task>>,
    value: Option<usize>,
) -> Option<Vec<Task>> {
    let kids = ds.kids(node);
    let (&path, args) = kids.split_first()?;
    let info = path_info(ds, path);
    if info.generic || !info.members.is_empty() {
        return None;
    }
    let Head::Local(local) = info.head else {
        return None;
    };
    let names: Vec<usize> = ds
        .kids(path)
        .into_iter()
        .filter(|&k| ds.kind(k) == NodeKind::Name)
        .collect();
    let &last = names.last()?;
    if names.len() != 1 {
        return None;
    }
    let span = ds.span(node);
    let name_span = ds.span(last);
    let Some(core) = ds.local_of(local) else {
        return Some(vec![Task::Leaf {
            kind: Kind::Local,
            payload: 0,
            span: name_span,
        }]);
    };
    let mut out = Vec::new();
    if let Some(prev_seq) = prev {
        let temp = ds.new_local("");
        let prev_tasks = std::mem::take(prev_seq);
        out.push(Task::Leaf {
            kind: Kind::LetIntro,
            payload: 0,
            span,
        });
        out.extend(prev_tasks);
        out.push(Task::Leaf {
            kind: Kind::PVar,
            payload: temp,
            span,
        });
        out.push(Task::Leaf {
            kind: Kind::Local,
            payload: core,
            span: name_span,
        });
        out.push(Task::Leaf {
            kind: Kind::Local,
            payload: temp,
            span,
        });
        out.extend(args.iter().map(|&a| Task::Expr(a)));
        out.push(Task::Node {
            kind: Kind::CallValue,
            payload: 0,
            span,
            children: 2 + args.len(),
        });
        out.push(Task::Scoped {
            kind: Kind::Let,
            span,
            children: 4,
            pattern: 2,
        });
    } else {
        out.push(Task::Leaf {
            kind: Kind::Local,
            payload: core,
            span: name_span,
        });
        if let Some(first) = value {
            out.push(Task::Expr(first));
        }
        out.extend(args.iter().map(|&a| Task::Expr(a)));
        out.push(Task::Node {
            kind: Kind::CallValue,
            payload: 0,
            span,
            children: 2 + args.len(),
        });
    }
    Some(out)
}

/// What a pipe stage calls, decided once its name is resolved.
pub(super) enum Stage {
    /// A function or constructor of known definition. `arity` is its number of parameters.
    Known {
        kind: Kind,
        callee: DefId,
        arity: usize,
    },
    /// A shared constructor name, whose candidates Infer chooses between. `arity` is the one all
    /// candidates share, when they share one.
    Choice { offset: u32, arity: Option<usize> },
    /// A name that may be a method of the value, which Infer decides: the candidate function, or
    /// [`NO_CANDIDATE`] when the name is only a method.
    Pipe { candidate: u32 },
}

/// The tasks of one pipe stage, over the value before it. `value` is the piped value when this is
/// the first stage: its expression is written here, so that the stage can pass it or drop it. A
/// later stage's value is on the stack already.
pub(super) fn stage_tasks(ds: &mut Ds<'_>, node: usize, value: Option<usize>) -> Vec<Task> {
    let kids = ds.kids(node);
    let Some((&path, args)) = kids.split_first() else {
        return Vec::new();
    };
    let span = ds.span(node);
    let info = path_info(ds, path);
    let names: Vec<usize> = ds
        .kids(path)
        .into_iter()
        .filter(|&k| ds.kind(k) == NodeKind::Name)
        .collect();
    let Some(&last) = names.last() else {
        return Vec::new();
    };
    let text = ds.text(last);
    let name_span = ds.span(last);
    let symbol = ds.symbol(text);
    let stage_target = if info.generic {
        ds.unsupported(span, "a generic function", "14");
        Stage::Pipe {
            candidate: NO_CANDIDATE,
        }
    } else if let Head::Cands(index) = info.head
        && info.members.is_empty()
    {
        match ds.choice_list(index, span) {
            Some(offset) => Stage::Choice {
                offset,
                arity: choice_arity(ds, index),
            },
            None => Stage::Pipe {
                candidate: NO_CANDIDATE,
            },
        }
    } else {
        let bare = names.len() == 1;
        let resolved = match info.head {
            Head::Def(def) if info.members.is_empty() => Some(def),
            _ if bare => match ds.res_of(last) {
                Res::Def(def) => Some(def),
                _ => None,
            },
            _ => None,
        };
        match resolved {
            Some(def)
                if bare && ds.rdef_kind(def) == RKind::Function && ds.is_method_name(symbol) =>
            {
                let candidate = match ds.core_of(def) {
                    Some(core) => core.raw(),
                    None => NO_CANDIDATE,
                };
                Stage::Pipe { candidate }
            }
            Some(def) => match ds.callee(def, name_span) {
                Some(Callee::Fun(f)) => Stage::Known {
                    kind: Kind::Call,
                    callee: f,
                    arity: ds.arity_of(f),
                },
                Some(Callee::Ctor(c)) => Stage::Known {
                    kind: Kind::Construct,
                    callee: c,
                    arity: ds.arity_of(c),
                },
                None => Stage::Pipe {
                    candidate: NO_CANDIDATE,
                },
            },
            None => {
                if bare {
                    if !ds.is_method_name(symbol) {
                        ds.diags.push(
                            Diagnostic::new(
                                Code::UnknownName,
                                format!("cannot find a function or method named `{text}`"),
                            )
                            .with_primary(name_span, "not found in this scope"),
                        );
                    }
                } else {
                    ds.diags.push(
                        Diagnostic::new(
                            Code::UnknownName,
                            format!("`{text}` is not a function in a pipe"),
                        )
                        .with_primary(name_span, "a qualified name in a pipe must name a function"),
                    );
                }
                Stage::Pipe {
                    candidate: NO_CANDIDATE,
                }
            }
        }
    };
    let rule_arity = match stage_target {
        Stage::Known { arity, .. } => Some(arity),
        Stage::Choice { arity, .. } => arity,
        Stage::Pipe { .. } => None,
    };
    // A callee with no parameters takes no argument. A piped value that is its only input is
    // evaluated before the call, as a `seq` does, and is passed on only if it is `()`: infer
    // checks the type of that first expression.
    let sequenced = rule_arity == Some(0) && args.is_empty();
    let mut seq = Vec::new();
    if let Some(value) = value {
        seq.push(Task::Expr(value));
    }
    seq.extend(args.iter().map(|&a| Task::Expr(a)));
    // The value is on the stack unless the node took none: a later node always has one.
    let children = if sequenced { 0 } else { args.len() + 1 };
    // A node that may be a method, and whose candidate takes no parameter, passes its value on as
    // the call of the candidate does, unless the value is a method's receiver. Which one it is
    // is decided by Infer, which has the value's type: the candidate's call follows the value, and
    // is removed when a method takes the value.
    let trailing = match stage_target {
        Stage::Pipe { candidate } if candidate != NO_CANDIDATE && args.is_empty() => {
            ds.arity_of(DefId::new(candidate as usize)) == 0
        }
        _ => false,
    };
    if trailing && let Stage::Pipe { candidate } = stage_target {
        seq.push(Task::Node {
            kind: Kind::Call,
            payload: candidate,
            span: name_span,
            children: 0,
        });
    }
    let children = children + usize::from(trailing);
    // A node that may be a method is reported at its name, where the method is looked up.
    match stage_target {
        Stage::Known { kind, callee, .. } => {
            if kind == Kind::Call {
                if ds.arity_check(callee, children, span) {
                    ds.frame_check(children, span);
                }
            } else {
                ds.arity_check(callee, children, span);
            }
            seq.push(Task::Node {
                kind,
                payload: callee.raw(),
                span,
                children,
            });
        }
        Stage::Choice { offset, .. } => seq.push(Task::Node {
            kind: Kind::CtorChoice,
            payload: offset,
            span,
            children,
        }),
        Stage::Pipe { candidate } => seq.push(Task::Pipe {
            symbol,
            candidate,
            span: name_span,
            children,
            trailing,
        }),
    }
    if sequenced {
        seq.push(Task::Node {
            kind: Kind::Seq,
            payload: if value.is_some() { PIPED_SEQ } else { 0 },
            span,
            children: 2,
        });
    }
    seq
}

/// The one rule for `()`, decided here and nowhere else: a function or constructor with no
/// parameters, given the single argument `()`, is called with no argument. `arity` is the
/// callee's number of parameters, or `None` when it is not known. `args` are the argument nodes in
/// order, the piped value first.
pub(super) fn passes_no_argument(ds: &Ds<'_>, arity: Option<usize>, args: &[usize]) -> bool {
    arity == Some(0) && matches!(args, [only] if ds.kind(*only) == NodeKind::Unit)
}

/// The arity all candidates of a shared constructor name have, or `None` when they differ.
pub(super) fn choice_arity(ds: &Ds<'_>, index: u32) -> Option<usize> {
    let mut arities = ds
        .res
        .candidates_of(index)
        .iter()
        .map(|&def| ds.core_of(def).map(|core| ds.arity_of(core)));
    let first = arities.next()??;
    arities.all(|a| a == Some(first)).then_some(first)
}
