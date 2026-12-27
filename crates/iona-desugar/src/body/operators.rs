//! Operators: each operator is a call of one method of its trait family, which is a lang item. The
//! call is resolved by Infer at the operands' type, so an operator on `Int` calls the `Int`
//! implementation, and an operator on a data type calls the data type's.

use super::*;

/// Binary operators: a call of the family's method, and the boolean ones as matches.
pub(super) fn binary(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let (&[left, right], op) = (kids.as_slice(), ds.token_kind(node)) else {
        ds.bug(
            "a binary operator without two operands",
            "the parser builds two",
        );
        ds.placeholder(span);
        return;
    };
    match op {
        TokenKind::And => {
            let seq = ds.bool_match(
                span,
                vec![Task::Expr(left)],
                vec![Task::Expr(right)],
                vec![ds.bool_value(false, span)],
            );
            ds.push_seq(seq);
        }
        TokenKind::Or => {
            let seq = ds.bool_match(
                span,
                vec![Task::Expr(left)],
                vec![ds.bool_value(true, span)],
                vec![Task::Expr(right)],
            );
            ds.push_seq(seq);
        }
        TokenKind::EqEq
        | TokenKind::NotEq
        | TokenKind::Lt
        | TokenKind::Le
        | TokenKind::Gt
        | TokenKind::Ge => {
            let seq = comparison(
                ds,
                op,
                span,
                vec![Task::Expr(left)],
                vec![Task::Expr(right)],
            );
            ds.push_seq(seq);
        }
        TokenKind::Plus
        | TokenKind::Minus
        | TokenKind::Star
        | TokenKind::Slash
        | TokenKind::Percent => {
            let (family, method) = match op {
                TokenKind::Plus => (Lang::Add, "add"),
                TokenKind::Minus => (Lang::Sub, "sub"),
                TokenKind::Star => (Lang::Mul, "mul"),
                TokenKind::Slash => (Lang::Div, "div"),
                _ => (Lang::Rem, "rem"),
            };
            let Some(target) = ds.family_method(family, method) else {
                ds.placeholder(span);
                return;
            };
            ds.push_seq(vec![
                Task::Expr(left),
                Task::Expr(right),
                Task::Node {
                    kind: Kind::Call,
                    payload: target.raw(),
                    span,
                    children: 2,
                },
            ]);
        }
        _ => {
            ds.bug(
                "a binary operator of an unknown kind",
                "the parser builds no such operator",
            );
            ds.placeholder(span);
        }
    }
}

/// Whether an operator is a comparison, which the operands of a test's block may end with.
pub(super) fn is_comparison(op: TokenKind) -> bool {
    matches!(
        op,
        TokenKind::EqEq
            | TokenKind::NotEq
            | TokenKind::Lt
            | TokenKind::Le
            | TokenKind::Gt
            | TokenKind::Ge
    )
}

/// A comparison over two operands, each given as the tasks that produce it, in the order written.
/// `a != b` is `not (a == b)`, `a > b` is `not (a <= b)` and `a >= b` is `not (a < b)`: the operands
/// keep their order, and each is evaluated once. The operands are compared by view, so comparing a
/// linear value does not consume it.
pub(super) fn comparison(
    ds: &mut Ds<'_>,
    op: TokenKind,
    span: Span,
    left: Vec<Task>,
    right: Vec<Task>,
) -> Vec<Task> {
    let (family, method, negate) = match op {
        TokenKind::EqEq => (Lang::Eq, "eq", false),
        TokenKind::NotEq => (Lang::Eq, "eq", true),
        TokenKind::Lt => (Lang::Ord, "lt", false),
        TokenKind::Le => (Lang::Ord, "le", false),
        TokenKind::Gt => (Lang::Ord, "le", true),
        _ => (Lang::Ord, "lt", true),
    };
    let Some(target) = ds.family_method(family, method) else {
        return vec![ds.placeholder_task(span)];
    };
    let mut call = left;
    call.extend(right);
    call.push(Task::Node {
        kind: Kind::Call,
        payload: target.raw(),
        span,
        children: 2,
    });
    if negate {
        ds.bool_match(
            span,
            call,
            vec![ds.bool_value(false, span)],
            vec![ds.bool_value(true, span)],
        )
    } else {
        call
    }
}

/// Prefix minus: a negative literal, or the negation intrinsic.
pub(super) fn neg(ds: &mut Ds<'_>, node: usize) {
    let span = ds.span(node);
    let Some(&operand) = ds.kids(node).first() else {
        return;
    };
    if ds.kind(operand) == NodeKind::Int {
        let value = ds.int_value(operand, true);
        ds.literal(value, span);
        return;
    }
    let Some(target) = ds.family_method(Lang::Neg, "neg") else {
        ds.placeholder(span);
        return;
    };
    ds.push_seq(vec![
        Task::Expr(operand),
        Task::Node {
            kind: Kind::Call,
            payload: target.raw(),
            span,
            children: 1,
        },
    ]);
}
