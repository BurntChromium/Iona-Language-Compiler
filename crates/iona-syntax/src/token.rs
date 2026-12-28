//! Tokens of the surface syntax: their kinds, and the integer values the lexer checks.

use iona_base::Span;

/// The index of a token in a file's token array.
pub type TokenId = u32;

/// One token: its kind and the bytes it covers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
}

/// The kinds of token. Contextual words (`tests`, `then`, `from`, ...) are `Lower` tokens; the
/// parser decides what they mean from their text.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum TokenKind {
    // Names and literals.
    Lower,
    Upper,
    Underscore,
    Int,
    Float,
    Str,
    // Reserved words.
    Fn,
    Type,
    Alias,
    Session,
    Trait,
    Impl,
    Resource,
    Import,
    Pub,
    Opaque,
    As,
    Let,
    Match,
    If,
    Else,
    Speculate,
    View,
    Edit,
    Once,
    Where,
    For,
    Derives,
    With,
    And,
    Or,
    Not,
    // Punctuation and operators.
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Dot,
    Colon,
    Question,
    Bang,
    BangBang,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    Assign,
    Arrow,
    ColonEq,
    Pipe,
    PipeGt,
    /// `=>`, which the language does not use. It is a token so that the parser can say so.
    FatArrow,
    /// A newline that ends an item, or a `;`. A run of them is one `Sep`.
    Sep,
    /// The end of the file. It is always the last token.
    Eof,
}

/// The reserved word spelled `text`, if it is one.
pub fn keyword(text: &str) -> Option<TokenKind> {
    Some(match text {
        "fn" => TokenKind::Fn,
        "type" => TokenKind::Type,
        "alias" => TokenKind::Alias,
        "session" => TokenKind::Session,
        "trait" => TokenKind::Trait,
        "impl" => TokenKind::Impl,
        "resource" => TokenKind::Resource,
        "import" => TokenKind::Import,
        "pub" => TokenKind::Pub,
        "opaque" => TokenKind::Opaque,
        "as" => TokenKind::As,
        "let" => TokenKind::Let,
        "match" => TokenKind::Match,
        "if" => TokenKind::If,
        "else" => TokenKind::Else,
        "speculate" => TokenKind::Speculate,
        "view" => TokenKind::View,
        "mut" | "edit" => TokenKind::Edit,
        "once" => TokenKind::Once,
        "where" => TokenKind::Where,
        "for" => TokenKind::For,
        "derives" => TokenKind::Derives,
        "with" => TokenKind::With,
        "and" => TokenKind::And,
        "or" => TokenKind::Or,
        "not" => TokenKind::Not,
        _ => return None,
    })
}

/// The largest magnitude a decimal or hexadecimal literal can have and still be a 64-bit
/// integer after its sign: `2^63`. Only `-9223372036854775808` may use it, which the parser
/// checks.
pub const INT_MIN_MAGNITUDE: u128 = 1 << 63;

/// The value of an integer literal's text (decimal, or `0x` and hexadecimal), ignoring
/// underscores. A value too large for `u128` saturates; the lexer reports such a literal anyway.
pub fn int_value(text: &str) -> u128 {
    let (radix, digits) = match text.strip_prefix("0x") {
        Some(hex) => (16, hex),
        None => (10, text),
    };
    let mut value: u128 = 0;
    for c in digits.chars().filter(|&c| c != '_') {
        let digit = c.to_digit(radix).unwrap_or(0) as u128;
        value = value
            .checked_mul(radix as u128)
            .and_then(|v| v.checked_add(digit))
            .unwrap_or(u128::MAX);
    }
    value
}
