//! The Linear Iona bytecode VM: loads a verified unit and runs it.
//!
//! The VM depends only on `iona-bc`. A run has one task, with its registers, slots and frames as
//! plain data; the loop never recurses on the Rust stack. Memory is a heap of objects named by
//! generation-tagged pointers, and every access through a pointer is checked. A run ends with an outcome (a result, a stop or a fault),
//! a trace of its frames, and the objects still live.
//!
//! Out of scope for now: tasks and their scheduler, host providers, manifests and effects, and
//! linking. The design's `INTR` decodes and verifies, and it faults when run.

#![forbid(unsafe_code)]

mod heap;
mod machine;
mod pointer;
pub mod print;
pub mod program;
pub mod report;

pub use heap::{Heap, HeapStats, Object};
pub use machine::{RunError, run, run_consuming, run_function_consuming};
pub use print::{DataValue, read_data, render};
pub use program::{LoadError, Program, load};
pub use report::{Access, Fault, Leak, Limits, Outcome, Run, Stop, TraceFrame};
