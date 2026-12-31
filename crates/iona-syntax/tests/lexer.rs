//! The lexer: tokens, literals, escapes, separators and doc comments.

use iona_base::{SourceMap, Span};
use iona_syntax::{Lexed, TokenKind as K, lex};

/// Lexes a text, keeping the map that gives its positions.
fn lexed(text: &str) -> (SourceMap, Lexed) {
    let mut map = SourceMap::new();
    let file = map.add("test.iona", text).unwrap();
    let out = lex(file, text);
    (map, out)
}

fn text_of(text: &str, span: Span) -> &str {
    &text[span.start as usize..span.end as usize]
}

fn kinds(text: &str) -> Vec<K> {
    lexed(text).1.tokens.iter().map(|t| t.kind).collect()
}

/// The lexer's diagnostics, as `code line:column`.
fn lexed_codes(text: &str) -> Vec<String> {
    let (map, out) = lexed(text);
    out.diagnostics
        .iter()
        .map(|d| {
            let at = d
                .primary
                .as_ref()
                .map(|l| map.line_col(l.span.file, l.span.start))
                .unwrap();
            format!("{} {}:{}", d.code.name(), at.line, at.column)
        })
        .collect()
}

#[test]
fn names_keywords_and_wildcards() {
    assert_eq!(
        kinds("fn Foo _ _x x1 then"),
        [
            K::Fn,
            K::Upper,
            K::Underscore,
            K::Lower,
            K::Lower,
            K::Lower,
            K::Sep,
            K::Eof
        ]
    );
    assert_eq!(
        kinds("view mut once dual"),
        [K::View, K::Mut, K::Once, K::Lower, K::Sep, K::Eof]
    );
}

#[test]
fn integers_and_floats() {
    assert_eq!(
        kinds("0 42 1_000 0xff 0xFF_00"),
        [K::Int, K::Int, K::Int, K::Int, K::Int, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("1.5 1.5e10 2.0e-3"),
        [K::Float, K::Float, K::Float, K::Sep, K::Eof]
    );
    // A point without a digit after it is not part of the number.
    assert_eq!(kinds("1.x"), [K::Int, K::Dot, K::Lower, K::Sep, K::Eof]);
    assert_eq!(lexed_codes("9223372036854775807"), Vec::<String>::new());
    // Exactly 2^63 is the parser's to judge, so the lexer accepts it.
    assert_eq!(lexed_codes("9223372036854775808"), Vec::<String>::new());
    assert_eq!(lexed_codes("0x8000000000000000"), Vec::<String>::new());
}

#[test]
fn numbers_out_of_range_and_malformed() {
    assert_eq!(lexed_codes("9223372036854775809"), ["number-too-large 1:1"]);
    assert_eq!(lexed_codes("0xffffffffffffffff"), ["number-too-large 1:1"]);
    assert_eq!(lexed_codes("1_"), ["bad-number 1:1"]);
    assert_eq!(lexed_codes("1__0"), ["bad-number 1:1"]);
    assert_eq!(lexed_codes("0x"), ["bad-number 1:1"]);
    assert_eq!(lexed_codes("1_.5"), ["bad-number 1:1"]);
}

#[test]
fn strings_and_their_escapes() {
    assert_eq!(kinds(r#""a\n\r\t\\\"\u{41}b""#), [K::Str, K::Sep, K::Eof]);
    assert_eq!(lexed_codes(r#""a\n\t\\\"\u{41}b""#), Vec::<String>::new());
    assert_eq!(lexed_codes(r#""\q""#), ["bad-escape 1:2"]);
    assert_eq!(lexed_codes(r#""\u{}""#), ["bad-escape 1:2"]);
    assert_eq!(lexed_codes(r#""\u{1234567}""#), ["bad-escape 1:2"]);
    assert_eq!(lexed_codes(r#""\u41""#), ["bad-escape 1:2"]);
    assert_eq!(lexed_codes(r#""\u{D800}""#), ["invalid-unicode-scalar 1:2"]);
    assert_eq!(
        lexed_codes(r#""\u{110000}""#),
        ["invalid-unicode-scalar 1:2"]
    );
    assert_eq!(lexed_codes(r#""abc"#), ["unterminated-string 1:1"]);
    assert_eq!(lexed_codes("\"abc\nx"), ["unterminated-string 1:1"]);
}

#[test]
fn a_bad_escape_does_not_stop_the_string() {
    // One diagnostic, and the rest of the line still lexes as one string.
    assert_eq!(lexed_codes(r#"x = "a\qb" + 1"#), ["bad-escape 1:7"]);
}

#[test]
fn unexpected_characters_are_reported_once_and_skipped() {
    assert_eq!(lexed_codes("a @ b"), ["unexpected-character 1:3"]);
    assert_eq!(lexed_codes("é"), ["unexpected-character 1:1"]);
}

#[test]
fn operators_and_punctuation() {
    assert_eq!(
        kinds("-> => := |> != == <= >= !! ! ? ; | || ="),
        [
            K::Arrow,
            K::FatArrow,
            K::ColonEq,
            K::PipeGt,
            K::NotEq,
            K::EqEq,
            K::Le,
            K::Ge,
            K::BangBang,
            K::Bang,
            K::Question,
            K::Sep,
            K::Pipe,
            K::Pipe,
            K::Pipe,
            K::Assign,
            K::Sep,
            K::Eof
        ]
    );
}

#[test]
fn comments_end_at_the_line() {
    assert_eq!(
        kinds("a // note\nb"),
        [K::Lower, K::Sep, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(kinds("// only a comment"), [K::Sep, K::Eof]);
}

#[test]
fn a_newline_ends_an_item() {
    assert_eq!(kinds("a\nb"), [K::Lower, K::Sep, K::Lower, K::Sep, K::Eof]);
    assert_eq!(
        kinds("a\r\nb"),
        [K::Lower, K::Sep, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("a;;\n\n\nb"),
        [K::Lower, K::Sep, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(kinds(""), [K::Sep, K::Eof]);
}

#[test]
fn a_newline_after_a_continuing_token_is_not_a_separator() {
    assert_eq!(
        kinds("a +\n  b"),
        [K::Lower, K::Plus, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("f =\n  b"),
        [K::Lower, K::Assign, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("x :=\n  b"),
        [K::Lower, K::ColonEq, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("f(a,\n  b)"),
        [
            K::Lower,
            K::LParen,
            K::Lower,
            K::Comma,
            K::Lower,
            K::RParen,
            K::Sep,
            K::Eof
        ]
    );
}

#[test]
fn a_line_starting_with_a_continuing_token_joins_the_previous_line() {
    assert_eq!(
        kinds("fn f (x : Int)\n  -> Int"),
        [
            K::Fn,
            K::Lower,
            K::LParen,
            K::Lower,
            K::Colon,
            K::Upper,
            K::RParen,
            K::Arrow,
            K::Upper,
            K::Sep,
            K::Eof
        ]
    );
    assert_eq!(
        kinds("a\n  -> b"),
        [K::Lower, K::Arrow, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("a\n  = b"),
        [K::Lower, K::Assign, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("a\n  .b"),
        [K::Lower, K::Dot, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("a\n  ! b"),
        [K::Lower, K::Bang, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("a\n  !! b"),
        [K::Lower, K::BangBang, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("xs\n  .map f\n  .len"),
        [
            K::Lower,
            K::Dot,
            K::Lower,
            K::Lower,
            K::Dot,
            K::Lower,
            K::Sep,
            K::Eof
        ]
    );
    assert_eq!(
        kinds("a\n-b"),
        [K::Lower, K::Sep, K::Minus, K::Lower, K::Sep, K::Eof]
    );
}

#[test]
fn a_newline_before_a_continuing_token_is_not_a_separator() {
    assert_eq!(
        kinds("a\n  |> f"),
        [K::Lower, K::PipeGt, K::Lower, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("a\n  * b"),
        [K::Lower, K::Star, K::Lower, K::Sep, K::Eof]
    );
    // After `{` and before `}` a newline is not a separator, and `} else` may break before `else`.
    assert_eq!(
        kinds("if c {\n a\n} \n else {\n b\n}"),
        [
            K::If,
            K::Lower,
            K::LBrace,
            K::Lower,
            K::RBrace,
            K::Else,
            K::LBrace,
            K::Lower,
            K::RBrace,
            K::Sep,
            K::Eof
        ]
    );
    // A line that starts with `-` is a new item: `-` can start one.
    assert_eq!(
        kinds("a\n- b"),
        [K::Lower, K::Sep, K::Minus, K::Lower, K::Sep, K::Eof]
    );
}

#[test]
fn inside_parentheses_a_newline_is_not_a_separator_but_inside_braces_it_is() {
    assert_eq!(
        kinds("(a\n b)"),
        [K::LParen, K::Lower, K::Lower, K::RParen, K::Sep, K::Eof]
    );
    assert_eq!(
        kinds("(f {\n a\n b\n})"),
        [
            K::LParen,
            K::Lower,
            K::LBrace,
            K::Lower,
            K::Sep,
            K::Lower,
            K::RBrace,
            K::RParen,
            K::Sep,
            K::Eof
        ]
    );
    // A separator inside brackets is a `;`, which always separates.
    assert_eq!(
        kinds("(a; b)"),
        [
            K::LParen,
            K::Lower,
            K::Sep,
            K::Lower,
            K::RParen,
            K::Sep,
            K::Eof
        ]
    );
}

#[test]
fn an_unmatched_closer_does_not_change_the_brackets() {
    // The `)` has no opener, so the newline after `a` still ends the item at the top level.
    assert_eq!(
        kinds(")\na\nb"),
        [
            K::RParen,
            K::Sep,
            K::Lower,
            K::Sep,
            K::Lower,
            K::Sep,
            K::Eof
        ]
    );
}

#[test]
fn doc_comments_attach_to_the_token_below_them() {
    let text = "/// The number.\n/// Two lines.\nfn f() -> Int = 1\n";
    let (_, out) = lexed(text);
    assert_eq!(out.docs.len(), 1);
    let doc = out.docs[0];
    assert_eq!(out.tokens[doc.token as usize].kind, K::Fn);
    assert_eq!(text_of(text, doc.span), "/// The number.\n/// Two lines.");
    assert!(out.module_doc.is_none());
}

#[test]
fn plain_line_comments_are_not_doc_comments() {
    let (_, out) = lexed("// Not a doc.\n\n// Also not a doc.\nfn f() -> Int = 1\n");
    assert!(out.docs.is_empty());
    assert!(out.module_doc.is_none());
}

#[test]
fn a_comment_block_followed_by_a_blank_line_is_not_a_doc() {
    let (_, out) = lexed("fn g() -> Int = 0\n/// Not a doc.\n\nfn f() -> Int = 1\n");
    assert!(out.docs.is_empty());
    assert!(out.module_doc.is_none());
}

#[test]
fn the_opening_comment_block_is_the_module_doc_when_a_blank_line_follows() {
    let text = "/// A module.\n/// About lists.\n\nfn f() -> Int = 1\n";
    let (_, out) = lexed(text);
    let module = out.module_doc.expect("the module doc");
    assert_eq!(text_of(text, module), "/// A module.\n/// About lists.");
    assert!(out.docs.is_empty());
}

#[test]
fn a_trailing_comment_is_not_a_doc() {
    let (_, out) = lexed("fn f() -> Int = 1 /// note\nfn g() -> Int = 2\n");
    assert!(out.docs.is_empty());
}
