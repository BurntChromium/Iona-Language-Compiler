//! The Linear Iona bytecode VM: loads a verified unit and runs it.
//!
//! The VM depends only on `iona-bc`. A run has one task, with its registers, slots and frames as
//! plain data; the loop never recurses on the Rust stack. Memory is a heap of objects named by
//! generation-tagged pointers, and every access through a pointer is checked. A run ends with an outcome (a result, a stop or a fault),
//! a trace of its frames, and the objects still live.
//!
//! Out of scope for now: tasks and their scheduler, host providers, manifests and effects, and
//! linking. The design's `INTR` decodes and verifies, and it faults when run.
//!
//! ```
//! use iona_bc::asm;
//! use iona_vm::{Limits, Outcome, load, run};
//!
//! let unit = asm::assemble(
//!     "entry main main\nfn main(a, b) -> 1 regs 3\n  add r2, a, b\n  ret r2, 1\nend\n",
//! ).unwrap();
//! let program = load(unit).unwrap();
//! let result = run(&program, "main", &[40, 2], &Limits::default()).unwrap();
//! assert!(matches!(result.outcome, Outcome::Returned(values) if values == [42]));
//! ```

#![forbid(unsafe_code)]

pub mod channel;
pub mod grants;
mod heap;
pub mod host;
pub mod hotpath;
mod machine;
pub mod pointer;
pub mod print;
pub mod program;
pub mod remote_free;
pub mod report;
pub mod scheduler;
pub mod shared;
pub mod task;
pub mod timer;

pub use channel::{ChanMsg, ChannelRegistry, RecvOutcome, SelectWait, SendOutcome, TransferItem};
pub use grants::{GrantRule, GrantSet, SandboxedHostBackend};
pub use heap::{BIGINT_LAYOUT, BufElemKind, CLOSURE_LAYOUT, Heap, HeapStats, Object};
pub use hotpath::{HOT_PATHS, HotPathConfig, HotPathId, HotPathInfo};
pub use machine::{
    RunError, run, run_consuming, run_function_consuming, run_function_consuming_with_host,
    run_function_consuming_with_hot_paths, run_with_hot_paths,
};
pub use print::{read_outcome, render};
pub use program::{LoadError, Program, load};
pub use remote_free::{BATCH_FLUSH_THRESHOLD, RemoteFreeBatcher, RemoteFreeQueue};
pub use report::{Access, Fault, Leak, Limits, Outcome, Run, Stop, TraceFrame};
pub use scheduler::{Scheduler, SchedulerReport, StepOutcome, WorkerContext, resolve_worker_count};
pub use shared::{SharedCache, SharedObject, SharedStore};
pub use task::{ParkReason, Task, TaskFrame, TaskHalt, TaskId, TaskProvider, TaskState};
pub use timer::{TimerEntry, TimerQueue};
