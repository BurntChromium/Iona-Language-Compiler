//! The surface syntax of Iona: the lexer, and the parser that builds the parse tree.
//!
//! The lexer ([`lex`]) makes one pass over the file's lines and one over its tokens. The parser
//! ([`parse`]) makes one forward pass and builds the postorder tree of the implementation
//! document, with no backtracking. It does not desugar and it does not check meaning: names,
//! types and ownership are later passes.
//!
//! The crate has no dependencies beyond `iona-base` and no `unsafe` code.

#![deny(unsafe_code)]

mod lex;
mod parse;
mod token;
mod tree;

pub use lex::{Doc, Lexed, lex};
pub use parse::{Parsed, parse};
pub use token::{Token, TokenId, TokenKind, int_value};
pub use tree::{NodeKind, Tree};
