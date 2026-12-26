//! A reference interpreter for the typed core.
//!
//! TEMPORARY. This is a bridge: the virtual machine will run the test programs, and this crate
//! is deleted when it does, so that there is one way to run programs. It is kept small. It
//! follows the store model of the Lean formalization (`formalization/Iona/Store/Basic.lean`):
//! frames of slots, value trees with holes, and references as places with paths. Its
//! behaviour is defined by that model, not by its code.
//!
//! Ownership is not checked here. A program that the ownership checker would reject runs
//! until it faults: a read of a hole, a reference that no longer resolves, or a reference to a
//! returned frame.
//!
//! The crate has no `unsafe` code, and no step of evaluation recurses on the input.

#![forbid(unsafe_code)]

mod load;
mod machine;
mod path;
mod print;
mod value;

pub use load::check_intrinsics;
pub use machine::{Options, Outcome, Stop, run};
pub use path::Step;
pub use value::{Place, Value};
