//! The Linear Iona bytecode: the unit format, its verifier, and its textual assembly.
//!
//! A [`unit::Unit`] is one compiled module. [`codec`] turns it into bytes and back. [`verify`]
//! checks a unit's structure and produces the decoded form the VM runs. [`asm`] and [`disasm`]
//! convert between units and the line-based assembly that tests are written in.
//!
//! This crate has no dependencies, and it contains no `unsafe` code.

#![forbid(unsafe_code)]

pub mod asm;
pub mod codec;
pub mod disasm;
pub mod eval;
pub mod insn;
pub mod op;
pub mod runtime;
pub mod unit;
pub mod verify;

pub use codec::{DecodeError, decode, encode};
pub use insn::{Insn, decode_at, encode_insn};
pub use op::{Format, Kind, Op, OpInfo};
pub use unit::{StopCode, Unit};
pub use verify::{Verified, VerifyError, verify};
