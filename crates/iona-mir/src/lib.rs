//! Linear Iona's mid-level IR: a monomorphic SSA form between the checked core and bytecode.
//!
//! The pipeline is [`parse`] (text to a [`model::Module`]), [`verify`] (the checks that make a
//! module a MIR module), and [`emit`] (a verified module to an `iona_bc` unit). [`print`] writes
//! a module back as text. [`cfg`] holds the control-flow facts the verifier and the emitter share.
//!
//! This crate depends on `iona_bc` only. The virtual machine is a test-only dependency, used by
//! the corpus tests.

#![forbid(unsafe_code)]

pub mod build;
pub mod cfg;
pub mod emit;
pub mod layout;
pub mod loops;
pub mod model;
pub mod parse;
pub mod print;
pub mod verify;

pub use emit::{EmitError, emit};
pub use model::Module;
pub use parse::{ParseError, parse};
pub use print::print;
pub use verify::{Code, Verified, VerifyError, verify};
