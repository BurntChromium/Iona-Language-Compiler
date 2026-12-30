//! The Linear Iona bytecode: the unit format, its verifier, and its textual assembly.
//!
//! A [`unit::Unit`] is one compiled module. [`codec`] turns it into bytes and back. [`verify`]
//! checks a unit's structure and produces the decoded form the VM runs. [`asm`] and [`disasm`]
//! convert between units and the line-based assembly that tests are written in.
//!
//! This crate has no dependencies, and it contains no `unsafe` code.
//!
//! ```
//! use iona_bc::{asm, decode, encode, verify};
//!
//! let unit = asm::assemble(
//!     "entry main main\nfn main(a, b) -> 1 regs 3\n  add r2, a, b\n  ret r2, 1\nend\n",
//! ).unwrap();
//! let bytes = encode(&unit);
//! let decoded = decode(&bytes).unwrap();
//! verify(decoded).unwrap();
//! ```

#![forbid(unsafe_code)]

pub mod asm;
pub mod bigint;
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
pub use iona_base::index;
pub use op::{Format, Kind, Op, OpInfo};
pub use unit::{StopCode, Unit};
pub use verify::{Verified, VerifyError, verify};
