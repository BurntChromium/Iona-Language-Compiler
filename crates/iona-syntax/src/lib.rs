//! The surface syntax of Iona: the lexer, and the parser that builds the parse tree.
//!
//! The crate has no dependencies beyond `iona-base` and no `unsafe` code.

#![deny(unsafe_code)]

mod lex;
mod token;

pub use lex::{Doc, Lexed, lex};
pub use token::{Token, TokenId, TokenKind, int_value};
