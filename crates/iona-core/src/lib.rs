//! The typed core of Iona: the flat core representation, the interned types, and the reader
//! that turns the core's textual form into it.
//!
//! The crate has no dependencies beyond `iona-base`, and no `unsafe` code. Every structure is a
//! set of arrays addressed by typed 32-bit ids. No phase recurses on the input: the S-expression
//! parser, the reader and the type renderer all use explicit stacks or loops.

#![forbid(unsafe_code)]

pub mod capability;
mod ids;
mod intrinsic;
mod lang;
mod program;
mod reader;
mod sexp;
mod types;

pub use ids::{DefId, LocalId, NodeId, SymbolId, TypeId};
pub use intrinsic::{Primitive, Row, Scalar, TABLE as INTRINSICS};
pub use lang::{Lang, LangItems};
pub use program::{
    Body, Def, DefKind, Disjoint, FUNCTION_SCOPE, Kind, MatchDrop, NO_CANDIDATE, Named, NodeRoots,
    Program,
    RefRoots, ScopeDrop, UseMode,
};
pub use reader::{Read, read};
pub use types::{RefMode, Ty, Types};
