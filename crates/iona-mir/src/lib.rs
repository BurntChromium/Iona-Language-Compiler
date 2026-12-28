//! Linear Iona's mid-level IR: a monomorphic SSA form between the checked core and bytecode.
//!
//! The pipeline is [`parse`] (text to a [`model::Module`]), [`verify`] (the checks that make a
//! module a MIR module), and [`emit`] (a verified module to an `iona_bc` unit). [`print`] writes
//! a module back as text. [`cfg`] holds the control-flow facts the verifier and the emitter share.
//!
//! This crate depends on `iona_bc` only. The virtual machine is a test-only dependency, used by
//! the corpus tests.
//!
//! ```
//! use iona_mir::{emit, parse, verify};
//!
//! let source = "\
//! module arith
//! entry main main
//! fn main() -> (i64) {
//!   ^entry():
//!     %a = const i64 40;
//!     %b = const i64 2;
//!     %c = add %a, %b;
//!     return %c
//! }
//! ";
//! let module = parse("arith.mir", source).unwrap();
//! let verified = verify(module).unwrap();
//! let unit = emit(verified).unwrap();
//! assert!(iona_bc::verify(unit).is_ok());
//! ```

#![forbid(unsafe_code)]

pub mod build;
pub mod cfg;
pub mod emit;
pub mod layout;
pub mod loops;
pub mod model;
pub mod opt;
pub mod parse;
pub mod print;
pub mod verify;

pub use emit::{EmitError, emit};
pub use model::Module;
pub use parse::{ParseError, parse};
pub use print::print;
pub use verify::{Code, Verified, VerifyError, verify};
