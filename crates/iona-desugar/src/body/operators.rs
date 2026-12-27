//! Operators: binary operators as calls of their trait family, and unary negation.

use super::*;

/// Binary operators: integer intrinsics, and the boolean ones as matches.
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
            // `a > b` is `not (a <= b)`, and so on: the operands keep their order.
            let (prim, negate) = match op {
                TokenKind::EqEq => (Primitive::Eq, false),
                TokenKind::NotEq => (Primitive::Eq, true),
                TokenKind::Lt => (Primitive::Lt, false),
                TokenKind::Le => (Primitive::Le, false),
                TokenKind::Gt => (Primitive::Le, true),
                _ => (Primitive::Lt, true),
            };
            let target = ds.prim(prim, span);
            let call = vec![
                Task::Expr(left),
                Task::Expr(right),
                Task::Node {
                    kind: Kind::Call,
                    payload: target.raw(),
                    span,
                    children: 2,
                },
            ];
            if negate {
                let seq = ds.bool_match(
                    span,
                    call,
                    vec![ds.bool_value(false, span)],
                    vec![ds.bool_value(true, span)],
                );
                ds.push_seq(seq);
            } else {
                ds.push_seq(call);
            }
        }
        TokenKind::Plus
        | TokenKind::Minus
        | TokenKind::Star
        | TokenKind::Slash
        | TokenKind::Percent => {
            let prim = match op {
                TokenKind::Plus => Primitive::Add,
                TokenKind::Minus => Primitive::Sub,
                TokenKind::Star => Primitive::Mul,
                TokenKind::Slash => Primitive::Div,
                _ => Primitive::Rem,
            };
            let target = ds.prim(prim, span);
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
    let target = ds.prim(Primitive::Neg, span);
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
