//! The lexer. It runs in two linear passes. The first reads the file line by line, producing
//! the raw tokens (each knowing its line) and the doc comment blocks, which are whole-line
//! comments. The second walks the raw tokens with a bracket stack and inserts the `Sep` tokens,
//! following the separator rule of the implementation document, and attaches each doc block to
//! the token that follows it.

use iona_base::{Code, Diagnostic, FileId, Span};

use crate::token::{INT_MIN_MAGNITUDE, Token, TokenId, TokenKind, int_value, keyword};

/// A doc comment block, attached to the token it documents.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Doc {
    pub token: TokenId,
    /// The bytes of the comment lines, from the first `//` to the end of the last line.
    pub span: Span,
}

/// The output of the lexer.
#[derive(Debug)]
pub struct Lexed {
    /// The tokens, ending with `Sep` and `Eof`.
    pub tokens: Vec<Token>,
    /// Doc comments, in source order.
    pub docs: Vec<Doc>,
    /// The file's opening comment block, when a blank line follows it.
    pub module_doc: Option<Span>,
    pub diagnostics: Vec<Diagnostic>,
}

/// Lexes one file.
pub fn lex(file: FileId, text: &str) -> Lexed {
    let mut lexer = Lexer {
        file,
        text,
        raw: Vec::new(),
        diagnostics: Vec::new(),
        doc_blocks: Vec::new(),
        module_doc: None,
    };
    lexer.lex_lines();
    lexer.finish()
}

/// A token before separators are inserted.
#[derive(Clone, Copy)]
struct Raw {
    kind: TokenKind,
    span: Span,
    line: u32,
}

struct Lexer<'a> {
    file: FileId,
    text: &'a str,
    raw: Vec<Raw>,
    diagnostics: Vec<Diagnostic>,
    /// Doc blocks: the start of the first token they precede, and the block's span.
    doc_blocks: Vec<(u32, Span)>,
    module_doc: Option<Span>,
}

fn is_hex(b: u8) -> bool {
    b.is_ascii_hexdigit()
}

/// Whether `digits` (not including any `0x`) has `_` only between two digits that satisfy `ok`.
fn underscores_ok(digits: &str, ok: fn(u8) -> bool) -> bool {
    let bytes = digits.as_bytes();
    if bytes.is_empty() || bytes[0] == b'_' || bytes[bytes.len() - 1] == b'_' {
        return false;
    }
    let mut previous_underscore = false;
    for &b in bytes {
        if b == b'_' {
            if previous_underscore {
                return false;
            }
            previous_underscore = true;
        } else if ok(b) {
            previous_underscore = false;
        } else {
            return false;
        }
    }
    true
}

impl<'a> Lexer<'a> {
    fn span(&self, start: usize, end: usize) -> Span {
        Span {
            file: self.file,
            start: start as u32,
            end: end as u32,
        }
    }

    fn push(&mut self, kind: TokenKind, start: usize, end: usize, line: u32) {
        let span = self.span(start, end);
        self.raw.push(Raw { kind, span, line });
    }

    fn report(&mut self, code: Code, start: usize, end: usize, message: &str, help: &str) {
        let diagnostic = Diagnostic::new(code, message)
            .with_primary(self.span(start, end), "here")
            .with_help(help);
        self.diagnostics.push(diagnostic);
    }

    /// The first pass: lines, comments and raw tokens.
    fn lex_lines(&mut self) {
        let text = self.text;
        let len = text.len();
        let mut line_no: u32 = 0;
        let mut pos = 0usize;
        // The comment block not yet attached: its start, its end and its last line.
        let mut pending: Option<(usize, usize, u32)> = None;
        let mut seen_token = false;
        loop {
            let end = text[pos..].find('\n').map_or(len, |k| pos + k);
            let content_end = if end > pos && text.as_bytes()[end - 1] == b'\r' {
                end - 1
            } else {
                end
            };
            let line = &text[pos..content_end];
            let indent = line.len() - line.trim_start_matches([' ', '\t']).len();
            let body = &line[indent..];
            if body.is_empty() {
                if let Some((start, stop, _)) = pending.take()
                    && !seen_token
                    && self.module_doc.is_none()
                {
                    self.module_doc = Some(self.span(start, stop));
                }
            } else if body.starts_with("///") {
                pending = Some(match pending {
                    Some((start, _, last)) if last + 1 == line_no => (start, content_end, line_no),
                    _ => (pos + indent, content_end, line_no),
                });
            } else if body.starts_with("//") {
                // Plain whole-line comments are not doc comments.
            } else {
                let first = self.raw.len();
                self.lex_code(pos + indent, content_end, line_no);
                if let Some((start, stop, last)) = pending.take()
                    && last + 1 == line_no
                    && self.raw.len() > first
                {
                    self.doc_blocks
                        .push((self.raw[first].span.start, self.span(start, stop)));
                }
                if self.raw.len() > first {
                    seen_token = true;
                }
            }
            if end >= len {
                break;
            }
            pos = end + 1;
            line_no += 1;
        }
    }

    /// Lexes the tokens of one line, from `i` to `end`, which is the end of the line's content.
    fn lex_code(&mut self, mut i: usize, end: usize, line: u32) {
        let bytes = self.text.as_bytes();
        while i < end {
            let b = bytes[i];
            match b {
                b' ' | b'\t' => i += 1,
                b'/' if i + 1 < end && bytes[i + 1] == b'/' => break,
                b'a'..=b'z' | b'A'..=b'Z' | b'_' => {
                    let mut j = i + 1;
                    while j < end && (bytes[j].is_ascii_alphanumeric() || bytes[j] == b'_') {
                        j += 1;
                    }
                    let word = &self.text[i..j];
                    let kind = if word == "_" {
                        TokenKind::Underscore
                    } else if b.is_ascii_uppercase() {
                        TokenKind::Upper
                    } else {
                        keyword(word).unwrap_or(TokenKind::Lower)
                    };
                    self.push(kind, i, j, line);
                    i = j;
                }
                b'0'..=b'9' => i = self.number(i, end, line),
                b'"' => i = self.string(i, end, line),
                _ => i = self.punct(i, end, line),
            }
        }
    }

    fn number(&mut self, i: usize, end: usize, line: u32) -> usize {
        let bytes = self.text.as_bytes();
        if bytes[i] == b'0' && i + 1 < end && bytes[i + 1] == b'x' {
            let mut j = i + 2;
            while j < end && (is_hex(bytes[j]) || bytes[j] == b'_') {
                j += 1;
            }
            let digits = &self.text[i + 2..j];
            if underscores_ok(digits, is_hex) {
                self.check_range(i, j);
            } else {
                self.report(
                    Code::BadNumber,
                    i,
                    j,
                    "malformed hexadecimal number",
                    "a hexadecimal literal is `0x` followed by digits, with `_` only between digits",
                );
            }
            self.push(TokenKind::Int, i, j, line);
            return j;
        }
        let mut j = i;
        while j < end && (bytes[j].is_ascii_digit() || bytes[j] == b'_') {
            j += 1;
        }
        let digits = &self.text[i..j];
        let well_formed = underscores_ok(digits, |b| b.is_ascii_digit());
        if j + 1 < end && bytes[j] == b'.' && bytes[j + 1].is_ascii_digit() {
            let mut k = j + 1;
            while k < end && bytes[k].is_ascii_digit() {
                k += 1;
            }
            if k < end && (bytes[k] == b'e' || bytes[k] == b'E') {
                let mut m = k + 1;
                if m < end && (bytes[m] == b'+' || bytes[m] == b'-') {
                    m += 1;
                }
                if m < end && bytes[m].is_ascii_digit() {
                    while m < end && bytes[m].is_ascii_digit() {
                        m += 1;
                    }
                    k = m;
                }
            }
            if !well_formed || digits.contains('_') {
                self.report(
                    Code::BadNumber,
                    i,
                    k,
                    "underscores are not allowed in a float",
                    "a float is digits, a point and digits, with an optional exponent",
                );
            }
            self.push(TokenKind::Float, i, k, line);
            return k;
        }
        if well_formed {
            self.check_range(i, j);
        } else {
            self.report(
                Code::BadNumber,
                i,
                j,
                "malformed number",
                "`_` goes only between two digits, as in `1_000`",
            );
        }
        self.push(TokenKind::Int, i, j, line);
        j
    }

    /// Reports an integer literal above `2^63`. The value `2^63` itself is left to the parser,
    /// which accepts it only after a prefix `-`.
    fn check_range(&mut self, start: usize, end: usize) {
        if int_value(&self.text[start..end]) > INT_MIN_MAGNITUDE {
            self.report(
                Code::NumberTooLarge,
                start,
                end,
                "integer literal is too large",
                "the largest integer is 9223372036854775807",
            );
        }
    }

    fn string(&mut self, start: usize, end: usize, line: u32) -> usize {
        let bytes = self.text.as_bytes();
        let mut j = start + 1;
        loop {
            if j >= end {
                self.report(
                    Code::UnterminatedString,
                    start,
                    end,
                    "unterminated string",
                    "a string is closed by a `\"` on the same line",
                );
                self.push(TokenKind::Str, start, end, line);
                return end;
            }
            match bytes[j] {
                b'"' => {
                    j += 1;
                    self.push(TokenKind::Str, start, j, line);
                    return j;
                }
                b'\\' => j = self.escape(j, end),
                _ => j += self.char_len(j),
            }
        }
    }

    /// The byte length of the character that starts at `i`.
    fn char_len(&self, i: usize) -> usize {
        self.text[i..].chars().next().map_or(1, char::len_utf8)
    }

    /// Checks the escape that starts with the backslash at `j`, and returns the offset after it.
    fn escape(&mut self, j: usize, end: usize) -> usize {
        let bytes = self.text.as_bytes();
        if j + 1 >= end {
            return end;
        }
        match bytes[j + 1] {
            b'\\' | b'"' | b'n' | b'r' | b't' => j + 2,
            b'u' => self.unicode_escape(j, end),
            _ => {
                let after = j + 1 + self.char_len(j + 1);
                self.report(
                    Code::BadEscape,
                    j,
                    after,
                    "unknown escape in string",
                    "the escapes are `\\\\`, `\\\"`, `\\n`, `\\r`, `\\t` and `\\u{…}`",
                );
                after
            }
        }
    }

    fn unicode_escape(&mut self, j: usize, end: usize) -> usize {
        let bytes = self.text.as_bytes();
        let mut k = j + 2;
        if k >= end || bytes[k] != b'{' {
            self.report(
                Code::BadEscape,
                j,
                k,
                "`\\u` must be followed by `{`",
                "a unicode escape is `\\u{` then one to six hex digits and `}`",
            );
            return k;
        }
        k += 1;
        let digits_start = k;
        while k < end && is_hex(bytes[k]) && k - digits_start < 7 {
            k += 1;
        }
        let digits = k - digits_start;
        let closed = k < end && bytes[k] == b'}';
        if closed {
            k += 1;
        }
        if !closed || digits == 0 || digits > 6 {
            self.report(
                Code::BadEscape,
                j,
                k,
                "malformed unicode escape",
                "a unicode escape is `\\u{` then one to six hex digits and `}`",
            );
            return k;
        }
        let value = u32::from_str_radix(&self.text[digits_start..digits_start + digits], 16)
            .unwrap_or(u32::MAX);
        if char::from_u32(value).is_none() {
            self.report(
                Code::InvalidUnicodeScalar,
                j,
                k,
                "not a unicode scalar value",
                "a scalar value is a code point up to 10FFFF, except the surrogates D800 to DFFF",
            );
        }
        k
    }

    fn punct(&mut self, i: usize, end: usize, line: u32) -> usize {
        let bytes = self.text.as_bytes();
        let next = |offset: usize| -> Option<u8> { (i + offset < end).then(|| bytes[i + offset]) };
        let (kind, len) = match bytes[i] {
            b'(' => (TokenKind::LParen, 1),
            b')' => (TokenKind::RParen, 1),
            b'[' => (TokenKind::LBracket, 1),
            b']' => (TokenKind::RBracket, 1),
            b'{' => (TokenKind::LBrace, 1),
            b'}' => (TokenKind::RBrace, 1),
            b',' => (TokenKind::Comma, 1),
            b'.' if next(1) == Some(b'.') => (TokenKind::DotDot, 2),
            b'.' => (TokenKind::Dot, 1),
            b'?' => (TokenKind::Question, 1),
            b';' => (TokenKind::Sep, 1),
            b'+' => (TokenKind::Plus, 1),
            b'*' => (TokenKind::Star, 1),
            b'/' => (TokenKind::Slash, 1),
            b'%' => (TokenKind::Percent, 1),
            b'-' if next(1) == Some(b'>') => (TokenKind::Arrow, 2),
            b'-' => (TokenKind::Minus, 1),
            b'=' if next(1) == Some(b'=') => (TokenKind::EqEq, 2),
            b'=' if next(1) == Some(b'>') => (TokenKind::FatArrow, 2),
            b'=' => (TokenKind::Assign, 1),
            b'!' if next(1) == Some(b'=') => (TokenKind::NotEq, 2),
            b'!' if next(1) == Some(b'!') => (TokenKind::BangBang, 2),
            b'!' => (TokenKind::Bang, 1),
            b':' if next(1) == Some(b'=') => (TokenKind::ColonEq, 2),
            b':' => (TokenKind::Colon, 1),
            b'<' if next(1) == Some(b'=') => (TokenKind::Le, 2),
            b'<' => (TokenKind::Lt, 1),
            b'>' if next(1) == Some(b'=') => (TokenKind::Ge, 2),
            b'>' => (TokenKind::Gt, 1),
            b'|' if next(1) == Some(b'>') => (TokenKind::PipeGt, 2),
            b'|' => (TokenKind::Pipe, 1),
            _ => {
                let width = self.char_len(i);
                let c = self.text[i..].chars().next().unwrap_or('?');
                self.report(
                    Code::UnexpectedCharacter,
                    i,
                    i + width,
                    &format!("the character `{c}` is not part of the syntax"),
                    "names are ASCII letters, digits and `_`; remove the character",
                );
                return i + width;
            }
        };
        self.push(kind, i, i + len, line);
        i + len
    }

    /// The second pass: separators, doc attachment, the end token.
    fn finish(mut self) -> Lexed {
        let text_len = self.text.len();
        let mut tokens: Vec<Token> = Vec::with_capacity(self.raw.len() + 2);
        let mut docs: Vec<Doc> = Vec::new();
        let mut brackets = Brackets::default();
        let mut previous: Option<Raw> = None;
        let mut next_doc = 0usize;
        let raw = std::mem::take(&mut self.raw);
        for token in raw {
            if token.kind == TokenKind::Sep {
                // An explicit `;` is a separator. It collapses with a newline before or after it.
                if !tokens.is_empty() && tokens.last().map(|t| t.kind) != Some(TokenKind::Sep) {
                    tokens.push(Token {
                        kind: TokenKind::Sep,
                        span: token.span,
                    });
                }
                continue;
            }
            if let Some(prev) = previous
                && prev.line < token.line
                && !tokens.is_empty()
                && tokens.last().map(|t| t.kind) != Some(TokenKind::Sep)
                && !matches!(
                    brackets.innermost(),
                    Some(TokenKind::LParen | TokenKind::LBracket)
                )
                && !ends_open(prev.kind)
                && !starts_continuation(token.kind)
            {
                let at = prev.span.end;
                tokens.push(Token {
                    kind: TokenKind::Sep,
                    span: self.span(at as usize, at as usize),
                });
            }
            if let Some(&(start, span)) = self.doc_blocks.get(next_doc)
                && start == token.span.start
            {
                docs.push(Doc {
                    token: tokens.len() as TokenId,
                    span,
                });
                next_doc += 1;
            }
            tokens.push(Token {
                kind: token.kind,
                span: token.span,
            });
            brackets.track(token.kind);
            previous = Some(token);
        }
        if tokens.last().map(|t| t.kind) != Some(TokenKind::Sep) && !tokens.is_empty() {
            let at = previous.map_or(0, |p| p.span.end) as usize;
            tokens.push(Token {
                kind: TokenKind::Sep,
                span: self.span(at, at),
            });
        }
        if tokens.is_empty() {
            // An empty file still ends with a separator, so the grammar's end is the same.
            tokens.push(Token {
                kind: TokenKind::Sep,
                span: self.span(0, 0),
            });
        }
        tokens.push(Token {
            kind: TokenKind::Eof,
            span: self.span(text_len, text_len),
        });
        Lexed {
            tokens,
            docs,
            module_doc: self.module_doc,
            diagnostics: self.diagnostics,
        }
    }
}

/// Whether a line that ends with this token continues on the next line: it cannot end an item.
fn ends_open(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Plus
            | TokenKind::Minus
            | TokenKind::Star
            | TokenKind::Slash
            | TokenKind::Percent
            | TokenKind::EqEq
            | TokenKind::NotEq
            | TokenKind::Lt
            | TokenKind::Le
            | TokenKind::Gt
            | TokenKind::Ge
            | TokenKind::ColonEq
            | TokenKind::And
            | TokenKind::Or
            | TokenKind::PipeGt
            | TokenKind::Assign
            | TokenKind::Arrow
            | TokenKind::Colon
            | TokenKind::Comma
            | TokenKind::LParen
            | TokenKind::LBracket
            | TokenKind::LBrace
    )
}

/// Whether a line that starts with this token continues the previous line: it cannot start an
/// item. A binary operator other than `-` qualifies, and so do `->`, `=`, `.`, `!` and `!!`.
fn starts_continuation(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::PipeGt
            | TokenKind::Arrow
            | TokenKind::Assign
            | TokenKind::Dot
            | TokenKind::Bang
            | TokenKind::BangBang
            | TokenKind::Plus
            | TokenKind::Star
            | TokenKind::Slash
            | TokenKind::Percent
            | TokenKind::EqEq
            | TokenKind::NotEq
            | TokenKind::Lt
            | TokenKind::Le
            | TokenKind::Gt
            | TokenKind::Ge
            | TokenKind::ColonEq
            | TokenKind::And
            | TokenKind::Or
            | TokenKind::Else
            | TokenKind::Where
            | TokenKind::RParen
            | TokenKind::RBracket
            | TokenKind::RBrace
    )
}

/// The open brackets, innermost last, with a count of each kind so that a closer with no opener
/// open costs constant time.
#[derive(Default)]
struct Brackets {
    stack: Vec<TokenKind>,
    counts: [usize; 3],
}

fn bracket_index(kind: TokenKind) -> usize {
    match kind {
        TokenKind::LParen => 0,
        TokenKind::LBracket => 1,
        _ => 2,
    }
}

impl Brackets {
    fn innermost(&self) -> Option<TokenKind> {
        self.stack.last().copied()
    }

    /// Updates the stack for a token. A closer pops back to its opener when one is open; an
    /// unmatched closer changes nothing.
    fn track(&mut self, kind: TokenKind) {
        let opener = match kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => {
                self.stack.push(kind);
                self.counts[bracket_index(kind)] += 1;
                return;
            }
            TokenKind::RParen => TokenKind::LParen,
            TokenKind::RBracket => TokenKind::LBracket,
            TokenKind::RBrace => TokenKind::LBrace,
            _ => return,
        };
        if self.counts[bracket_index(opener)] == 0 {
            return;
        }
        if let Some(depth) = self.stack.iter().rposition(|&k| k == opener) {
            for popped in self.stack.drain(depth..) {
                self.counts[bracket_index(popped)] -= 1;
            }
        }
    }
}
