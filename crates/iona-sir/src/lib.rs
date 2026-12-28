//! The Structured IR (SIR): first-order, monomorphic and explicit about ownership.
//!
//! Every move, copy, borrow, write, drop and release is a statement, and each reference local
//! names the locals it borrows from. The crate has three parts: [`model`] holds the flat data,
//! [`parse`] and [`print`] convert to and from the textual form, and [`verify`] runs the checks
//! of the implementation reference in one forward pass per function. The crate has no
//! dependencies and no `unsafe` code. No phase recurses on the input except over constructor
//! patterns, whose depth the core reader bounds by `iona_base::limits::MAX_PATTERN_DEPTH`.
//!
//! The scope is the first-order core: integers, data types (records and sums, possibly
//! recursive), references, calls, matches, assignment, drops and releases. Generics, evidence,
//! closures, speculation, effect rows beyond the empty row, buffers and host operations are not
//! in the textual form, and a program that uses them is a parse error.
//!
//! ```
//! use iona_sir::{parse, print, verify};
//!
//! let source = "fn main() -> Int !{} {\n  _0 = 42;\n}\n";
//! let module = parse(source).unwrap();
//! verify(&module).unwrap();
//! let printed = print(&module);
//! assert_eq!(parse(&printed).map(|m| print(&m)).unwrap(), printed);
//! ```

#![forbid(unsafe_code)]

pub mod lower;
pub mod model;
pub mod mono;
pub mod parse;
pub mod print;
pub mod verify;

pub use iona_core::{Primitive, Scalar, Shape};
pub use lower::{DataOrigin, LowerError, Origins, lower, lower_tests_with_defs, lower_with_defs};
pub use mono::{INSTANCE_LIMIT, MonoError, monomorphize, monomorphize_with_limit};

pub use model::{
    Arm, ArmKey, Ctor, CtorId, Data, DataId, Field, FnId, Function, GlobalDef, GlobalId, Local,
    LocalId, LocalKind, MatchMode, Module, Operand, Place, Range, RefMode, Region, RegionId, Roots,
    Rvalue, Span, SpanOf, Stmt, Ty, TyId, Widening,
};
pub use parse::{ParseError, parse};
pub use print::print;
pub use verify::{Code, VerifyError, verify};
