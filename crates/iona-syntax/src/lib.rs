//! The surface syntax of Iona: the lexer, and the parser that builds the parse tree.
//!
//! The lexer ([`lex`]) makes one pass over the file's lines and one over its tokens. The parser
//! ([`parse`]) makes one forward pass and builds the postorder tree of the implementation
//! document, with no backtracking. It does not desugar and it does not check meaning: names,
//! types and ownership are later passes.
//!
//! The crate has no dependencies beyond `iona-base` and no `unsafe` code.
//!
//! ```
//! use iona_base::SourceMap;
//! use iona_syntax::{lex, parse};
//!
//! let mut map = SourceMap::default();
//! let source = "fn main() -> Int = 42\n";
//! let file = map.add("main.iona", source).unwrap();
//! let lexed = lex(file, source);
//! assert!(lexed.diagnostics.is_empty());
//! let parsed = parse(file, source);
//! assert!(parsed.diagnostics.is_empty());
//! ```

#![deny(unsafe_code)]

mod lex;
mod parse;
mod token;
mod tree;

pub use lex::{Doc, Lexed, lex};
pub use parse::{Parsed, parse};
pub use token::{Token, TokenId, TokenKind, int_value};
pub use tree::{NodeKind, Tree};
