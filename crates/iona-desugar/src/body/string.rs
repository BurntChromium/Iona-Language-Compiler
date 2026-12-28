//! String literals. A literal is built when the program runs, by the standard library's three lang
//! functions: `string_new` starts a buffer of bytes with room for all of them, `string_push` adds
//! each byte, and `string_finish` freezes the buffer into the string. The tasks are one flat
//! postfix sequence, so a literal of n bytes is 2n + 3 tasks: linear in its length.

use super::*;

/// A string literal. Its bytes are its text between the quotes, with the escapes decoded and each
/// character encoded in UTF-8.
pub(super) fn string_literal(ds: &mut Ds<'_>, node: usize) {
    let span = ds.span(node);
    let bytes = decode(ds.text(node));
    let (Some(new), Some(push), Some(finish)) = (
        lang_fun(ds, Lang::StringNew, span),
        lang_fun(ds, Lang::StringPush, span),
        lang_fun(ds, Lang::StringFinish, span),
    ) else {
        ds.placeholder(span);
        return;
    };
    let mut seq = vec![ds.literal_task(bytes.len() as i64, span)];
    seq.push(call(ds, new, 1, span));
    for byte in bytes {
        seq.push(ds.literal_task(i64::from(byte), span));
        seq.push(call(ds, push, 2, span));
    }
    seq.push(call(ds, finish, 1, span));
    ds.push_seq(seq);
}

/// The function a string role names, which must be a function. Reports and returns nothing when
/// the standard library does not provide it.
fn lang_fun(ds: &mut Ds<'_>, role: Lang, span: Span) -> Option<DefId> {
    let Some(rdef) = ds.res.lang(role) else {
        ds.bug(
            "a string literal",
            "the standard library lacks a string role, which the literal is built from",
        );
        return None;
    };
    match ds.callee(rdef, span)? {
        Callee::Fun(f) => Some(f),
        Callee::Ctor(_) => {
            ds.bug(
                "a string literal",
                "a string role names a constructor where a function is needed",
            );
            None
        }
    }
}

/// The task that calls `f` with the `given` arguments before it.
fn call(ds: &mut Ds<'_>, f: DefId, given: usize, span: Span) -> Task {
    ds.arity_check(f, given, span);
    ds.frame_check(given, span);
    Task::Node {
        kind: Kind::Call,
        payload: f.raw(),
        span,
        children: given,
    }
}

/// The bytes a string literal's text stands for. The lexer has checked the escapes, so each one
/// decodes; a character is its UTF-8 encoding.
fn decode(text: &str) -> Vec<u8> {
    let inner = text
        .strip_prefix('"')
        .and_then(|t| t.strip_suffix('"'))
        .unwrap_or(text);
    let mut out = Vec::with_capacity(inner.len());
    let mut chars = inner.chars();
    let mut encoded = [0u8; 4];
    while let Some(c) = chars.next() {
        let decoded = if c == '\\' {
            match chars.next() {
                Some('n') => '\n',
                Some('r') => '\r',
                Some('t') => '\t',
                Some('u') => unicode_escape(&mut chars),
                Some(other) => other,
                None => break,
            }
        } else {
            c
        };
        out.extend_from_slice(decoded.encode_utf8(&mut encoded).as_bytes());
    }
    out
}

/// The character of a unicode escape, after its `u`: `{`, hex digits, then `}`.
fn unicode_escape(chars: &mut std::str::Chars<'_>) -> char {
    let mut code = 0u32;
    for c in chars.by_ref() {
        match c {
            '{' => {}
            '}' => break,
            _ => code = code * 16 + c.to_digit(16).unwrap_or(0),
        }
    }
    char::from_u32(code).unwrap_or('\u{FFFD}')
}
