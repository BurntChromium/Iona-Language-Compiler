//! The typed core of Iona: the flat core representation, the interned types, and the reader
//! that turns the core's textual form into it.
//!
//! The crate has no dependencies beyond `iona-base`, and no `unsafe` code. Every structure is a
//! set of arrays addressed by typed 32-bit ids. The S-expression parser and the body checker use
//! explicit stacks, so the depth of the input does not reach the Rust stack. Constructor patterns
//! are the one structure still walked recursively, and the reader bounds their depth by
//! `iona_base::limits::MAX_PATTERN_DEPTH` before any walk.
//!
//! ```
//! use iona_base::{SourceMap, has_errors};
//! use iona_core::read;
//!
//! let mut map = SourceMap::default();
//! let file = map.add("main.core", "(fn main () Int 42)\n").unwrap();
//! let out = read(&mut map, &[file]);
//! assert!(!has_errors(&out.diagnostics));
//! assert!(out.bugs.is_empty());
//! ```

#![forbid(unsafe_code)]

pub mod call;
pub mod capability;
mod effects;
pub mod exhaust;
mod ids;
pub use iona_base::index;
mod intrinsic;
mod lang;
mod program;
mod reader;
mod sexp;
mod types;

pub use capability::{BoundaryQual, Cap, CapBound, Uniq};
pub use effects::{
    Atom, AtomId, CoveredSet, Declared, EffRow, EffectRow, Effects, RowId, RowTail, covers_atom,
};
pub use ids::{DefId, LocalId, NodeId, SymbolId, TypeId};
pub use intrinsic::{
    Matcher, Primitive, Row, Scalar, Shape, ShapeTypes, TABLE as INTRINSICS, TyView,
    check_declaration,
};
pub use iona_base::{IndexKind, parse_atom_str};
pub use lang::{Lang, LangItems};
pub use program::{
    AssocValue, Body, Bound, Def, DefKind, Evidence, FUNCTION_SCOPE, Form, Hidden, Kind,
    MAX_PROJECTION_DEPTH, MatchDrop, MoveWhy, NO_CANDIDATE, NO_EVIDENCE, NO_INST, Named, NodeRoots,
    Owner, PIPED_SEQ, Program, RefRoots, ResourceDef, ResourceOpInfo, ScopeDrop, TestCase,
    Unnormalized, UseMode, assoc_subst_env, cap_in, copyable_in, occurrence_result, push_list,
    read_list,
};
pub use reader::{Read, read};
pub use types::{FnSig, FnSigId, RefMode, SessionId, SessionTy, Ty, Types};
