//! What a run reports: its outcome, the trace of frames, the leaks, and the limits it ran under.

use iona_bc::unit::{Span, StopCode};

use crate::heap::HeapStats;

/// The limits of a run. Each is a run parameter, not a property of the language, and a stop
/// names the limit that was reached.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The most bytes the live heap objects may total.
    pub heap_bytes: u64,
    /// The most frames on the frame stack, including the entry frame.
    pub frames: usize,
    /// The most words on the register stack.
    pub registers: usize,
    /// The most bytes of stack slots live at once.
    pub slot_bytes: usize,
    /// The number of calls and backward jumps the run may make before it is interrupted.
    pub budget: u64,
    /// The most objects live at once. Each needs one index of the handle table.
    pub objects: usize,
    /// OS worker threads for the M:N scheduler (`1` = deterministic single-threaded; `0` = core count).
    pub workers: usize,
    /// Default bounded buffer capacity for local channels (`Chan[S]`).
    pub chan_capacity: usize,
    /// Cooperative yield quantum (ticks per slice before re-enqueueing a runnable task).
    pub yield_quantum: u64,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            heap_bytes: 64 << 20,
            frames: 1_000_000,
            registers: 1 << 24,
            slot_bytes: 1 << 24,
            budget: 1 << 40,
            objects: (1 << 24) - 2,
            workers: 0,
            chan_capacity: 64,
            yield_quantum: 4096,
        }
    }
}

/// An access through a pointer that is not allowed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Access {
    /// The null pointer was used.
    Null,
    /// A stack-slot pointer was used where a heap object is required.
    NotHeap,
    /// The index was never given to an object.
    UnknownHandle,
    /// The pointer's object has been freed, or its index has been reused since. For a stack-slot
    /// pointer: its frame has been replaced, by a return and a later call or a tail call that
    /// reused the slot area, so the frame's serial is not the pointer's.
    UseAfterFree,
    /// The access lies outside the object or the slot area.
    OutOfBounds { offset: u64, width: u64, size: u64 },
    /// A stack-slot access lies at or above the current top of the slot stack, so the slot's
    /// frame has returned.
    AboveTop,
    /// Pointer arithmetic left the 32-bit offset range.
    OffsetRange,
    /// A counted operation was given a pointer into the middle of an object.
    Interior,
    /// A release reached a count of zero, and the object is being dropped: it has no
    /// references left to release.
    Dropped,
}

/// A fault: a compiler or VM bug, or code the compiler proved unreachable. It is reported
/// separately from a stop, and a program cannot catch it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fault {
    /// `UNREACHABLE` was executed.
    Unreachable,
    /// An access through a pointer was not allowed.
    InvalidAccess(Access),
    /// An object was freed twice.
    DoubleFree,
    /// An object with more than one reference was freed. The count is its reference count.
    SharedFree { count: u32 },
    /// A reference count would exceed the 32-bit range.
    CountOverflow,
    /// A drop function stored a new reference to the object it was dropping.
    DropResurrected,
    /// An `INTR` ran, and this VM has no providers.
    NoIntrinsic(String),
    /// A `HOSTCALL` ran with no active provider installed for the resource.
    NoProvider { resource: u32, op: u32 },
    /// A dynamic call's target is not a function, or has the wrong result count.
    BadCall { value: u64 },
    /// Every task is parked on a channel with no pending timers (session types rule this out).
    Deadlock,
    /// The verifier's guarantees were broken. This is a bug in the VM.
    Internal(&'static str),
}

/// A stop: a configured limit was reached. The program cannot catch it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stop {
    pub code: StopCode,
    /// The resource that ran out: `heap bytes`, `object bytes`, `objects`, `frames`, `registers`,
    /// `slot bytes` or `budget`.
    pub resource: &'static str,
    /// The configured limit of that resource.
    pub limit: u64,
}

/// How a run ended.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// The entry point returned these results.
    Returned(Vec<u64>),
    Stopped(Stop),
    Faulted(Fault),
}

/// A frame of the trace of a run that did not return.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceFrame {
    pub function: String,
    /// The source span of the instruction that was executing, when the unit has one.
    pub span: Option<Span>,
}

/// An object still live at the end of a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Leak {
    /// The table index of the object.
    pub index: u32,
    pub layout: String,
    pub size: u32,
    pub count: u32,
}

/// The full report of one run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Run {
    pub outcome: Outcome,
    /// The innermost frames of the run, newest first. Empty when the run returned. At most
    /// `TRACE_LIMIT` frames are kept, and `elided` counts the rest.
    pub trace: Vec<TraceFrame>,
    pub elided: usize,
    /// Objects live when the run ended, whatever the outcome.
    pub leaks: Vec<Leak>,
    /// The heap's counters over the run: allocations, and the peaks of live objects and bytes.
    pub heap: HeapStats,
}

/// The most frames a trace keeps.
pub const TRACE_LIMIT: usize = 64;
