//! The interpreter: one task's registers, slots and frames, and the loop that runs them.
//!
//! **The loop never recurses on the Rust stack.** A call pushes a [`Frame`] onto the task's frame
//! stack and the loop continues in the callee. A return pops one. A tail call replaces the
//! current frame's code and reuses its registers and slot area, so a tail-recursive loop runs in
//! constant stack. A `RELEASE` that reaches zero pushes a frame for the drop function, which
//! returns to the instruction after the `RELEASE`, and then the object's storage is freed.
//!
//! **Choice (not in the design).** A task's state is held in one [`Frame`] per active call, and
//! [`Machine::execute`] caches the running frame's fields in locals, flushing `pc` back on frame
//! transitions and halts so traces stay exact.

use std::sync::Arc;
use std::time::{Duration, Instant};

use iona_bc::eval;
use iona_bc::insn::Insn;
use iona_bc::op::Op;
use iona_bc::runtime::Runtime;
use iona_bc::unit::{Function, StopCode};

use crate::channel::{
    ChanMsg, ChannelRegistry, RecvOutcome, SendOutcome, TransferItem, decode_chan, encode_chan,
};
use crate::heap::{Heap, Lookup, Refused};
use crate::host::{FileMeta, HostBackend, HostError, HostOp};
use crate::hotpath::{HotPathConfig, HotPathId, IntrDispatch};
use crate::pointer::{self, NULL_INDEX, SLOT_INDEX};
use crate::print::string_at;
use crate::program::Program;
use crate::report::{Access, Fault, Limits, Outcome, Run, Stop, TRACE_LIMIT, TraceFrame};
use crate::shared::SharedStore;
use crate::task::TaskId;
use crate::timer::TimerQueue;

/// One active call. The top frame is the one running; the others are suspended at their `pc`,
/// which is the instruction after their call.
#[derive(Clone, Copy, Debug)]
struct Frame {
    function: u32,
    /// The index of the instruction to run next, in the verified code.
    pc: u32,
    /// The first register of the frame.
    base: usize,
    /// The first byte of the frame's slot area.
    slot_base: usize,
    /// The frame's serial. A slot pointer made in this frame carries it, and it changes when the
    /// slot area is reused by a tail call, so a pointer into an area that was reused is stale.
    serial: u8,
    /// The object a drop function is dropping: freed when the frame returns.
    release: Option<u64>,
}

/// Why a run ends early (or yields cooperatively to the scheduler).
enum Halt {
    Stop(Stop),
    Fault(Fault),
    /// Task parked inside a channel/select/timer intrinsic; `pc` is rewound to retry on wake.
    Park,
}

impl From<Fault> for Halt {
    fn from(fault: Fault) -> Halt {
        Halt::Fault(fault)
    }
}

impl From<Access> for Halt {
    fn from(access: Access) -> Halt {
        Halt::Fault(Fault::InvalidAccess(access))
    }
}

/// Why a run cannot start, before any instruction runs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunError {
    /// The unit has no entry point of this name.
    NoEntry(String),
    /// The entry point takes a different number of arguments.
    Arity { expected: usize, found: usize },
}

impl std::fmt::Display for RunError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RunError::NoEntry(name) => write!(f, "no entry point `{name}`"),
            RunError::Arity { expected, found } => {
                write!(f, "the entry point takes {expected} arguments, not {found}")
            }
        }
    }
}

impl std::error::Error for RunError {}

/// Where a load or store lands.
enum Place {
    Object { slot: usize, at: usize },
    Slots { at: usize },
}

/// One active dynamic host resource provider installed by `pushprov`.
#[derive(Clone, Copy, Debug)]
struct ProviderFrame {
    frame_depth: usize,
    table: usize,
    value: u64,
}

/// The state of one run.
struct Machine<'p> {
    program: &'p Program,
    limits: &'p Limits,
    heap: Heap,
    regs: Vec<u64>,
    slots: Vec<u8>,
    frames: Vec<Frame>,
    /// Dynamic stack of active host resource providers installed by `with`.
    providers: Vec<ProviderFrame>,
    /// Runtime closure values `(func_id, captured_words)`. Handle is the index as `u64`.
    // TODO: move closures onto `self.heap` with RC drop glue once closure escape analysis lands.
    closures: Vec<(u32, Vec<u64>)>,
    /// The serial the next frame or tail call takes. It wraps, so a stale slot pointer is
    /// detected until 256 further serials have been handed out.
    serial: u8,
    budget: u64,
    /// Lazy channel registry (allocated only when a program executes a channel/timer intrinsic).
    channels: Option<Arc<ChannelRegistry>>,
    /// Lazy timer queue (allocated only when a program executes `timer_new` or `chan_select`).
    timers: Option<Arc<TimerQueue>>,
    /// Lazy shared store (allocated only when a value crosses a task boundary).
    shared: Option<Arc<SharedStore>>,
    task_id: TaskId,
    /// Spawned child closures `(func_id, caps, endpoint_word)` waiting for the scheduler.
    pending_spawns: Vec<(u32, Vec<u64>, u64)>,
    /// Tasks woken during the current step.
    pending_wakes: Vec<TaskId>,
    /// Optional default host backend used when no dynamic `with` provider is active.
    host: Option<Box<dyn HostBackend>>,
}

/// Runs the entry point `entry` of a loaded program with `args`, under `limits`.
///
/// A program that stops or faults still returns a [`Run`]: the outcome, the trace of frames, and
/// the objects live at the end. The only errors here are ones that stop the run before it starts.
pub fn run(program: &Program, entry: &str, args: &[u64], limits: &Limits) -> Result<Run, RunError> {
    run_consuming(program, entry, args, limits, |_, _| ()).map(|(run, _)| run)
}

/// Runs like [`run`], and when the run returns, passes the heap and the returned words to
/// `consume` before the leak check. The caller takes the returned values: whatever objects
/// `consume` frees are not leaks, and the returned value of `consume` comes back with the run.
/// `consume` is not called unless the run returned.
pub fn run_consuming<T>(
    program: &Program,
    entry: &str,
    args: &[u64],
    limits: &Limits,
    consume: impl FnOnce(&mut Heap, &[u64]) -> T,
) -> Result<(Run, Option<T>), RunError> {
    let function = program
        .entry(entry)
        .ok_or_else(|| RunError::NoEntry(entry.to_owned()))?;
    run_function_consuming(program, function, args, limits, consume)
}

/// Runs like [`run`], with an explicit [`HotPathConfig`] controlling which intrinsic hot paths
/// are active.
pub fn run_with_hot_paths(
    program: &Program,
    entry: &str,
    args: &[u64],
    limits: &Limits,
    hot_paths: HotPathConfig,
) -> Result<Run, RunError> {
    let function = program
        .entry(entry)
        .ok_or_else(|| RunError::NoEntry(entry.to_owned()))?;
    run_function_consuming_with_hot_paths(program, function, args, limits, hot_paths, |_, _| ())
        .map(|(run, _)| run)
}

/// As [`run_consuming`], for a function named by its index in the unit, which a caller that runs
/// many entries looks up once rather than by name each time.
pub fn run_function_consuming<T>(
    program: &Program,
    function: u32,
    args: &[u64],
    limits: &Limits,
    consume: impl FnOnce(&mut Heap, &[u64]) -> T,
) -> Result<(Run, Option<T>), RunError> {
    run_function_inner::<true, T>(
        program,
        function,
        args,
        limits,
        HotPathConfig::all_enabled(),
        None,
        consume,
    )
}

/// As [`run_function_consuming`], with a default [`HostBackend`] for host effects that have no
/// active dynamic `with` override.
pub fn run_function_consuming_with_host<T>(
    program: &Program,
    function: u32,
    args: &[u64],
    limits: &Limits,
    host: Box<dyn HostBackend>,
    consume: impl FnOnce(&mut Heap, &[u64]) -> T,
) -> Result<(Run, Option<T>), RunError> {
    run_function_inner::<true, T>(
        program,
        function,
        args,
        limits,
        HotPathConfig::all_enabled(),
        Some(host),
        consume,
    )
}

/// As [`run_function_consuming`], with an explicit [`HotPathConfig`].
pub fn run_function_consuming_with_hot_paths<T>(
    program: &Program,
    function: u32,
    args: &[u64],
    limits: &Limits,
    hot_paths: HotPathConfig,
    consume: impl FnOnce(&mut Heap, &[u64]) -> T,
) -> Result<(Run, Option<T>), RunError> {
    run_function_inner::<false, T>(program, function, args, limits, hot_paths, None, consume)
}

fn run_function_inner<const ALL_HOT_PATHS: bool, T>(
    program: &Program,
    function: u32,
    args: &[u64],
    limits: &Limits,
    hot_paths: HotPathConfig,
    host: Option<Box<dyn HostBackend>>,
    consume: impl FnOnce(&mut Heap, &[u64]) -> T,
) -> Result<(Run, Option<T>), RunError> {
    let params = usize::from(program.verified.unit.functions[function as usize].params);
    if args.len() != params {
        return Err(RunError::Arity {
            expected: params,
            found: args.len(),
        });
    }
    let mut machine = Machine {
        program,
        limits,
        heap: Heap::new(limits.heap_bytes, limits.objects),
        regs: Vec::new(),
        slots: Vec::new(),
        frames: Vec::new(),
        providers: Vec::new(),
        closures: Vec::new(),
        serial: 0,
        budget: limits.budget,
        channels: None,
        timers: None,
        shared: None,
        task_id: TaskId(0),
        pending_spawns: Vec::new(),
        pending_wakes: Vec::new(),
        host,
    };
    let result = machine.enter(function, 0, None).and_then(|()| {
        machine.regs[..args.len()].copy_from_slice(args);
        machine.execute::<ALL_HOT_PATHS>(hot_paths)
    });
    let outcome = match result {
        Ok(values) => Outcome::Returned(values),
        Err(Halt::Stop(stop)) => Outcome::Stopped(stop),
        Err(Halt::Fault(fault)) => Outcome::Faulted(fault),
        Err(Halt::Park) => Outcome::Faulted(Fault::Deadlock),
    };
    let consumed = match &outcome {
        Outcome::Returned(values) => Some(consume(&mut machine.heap, values)),
        _ => None,
    };
    let (trace, elided) = match outcome {
        Outcome::Returned(_) => (Vec::new(), 0),
        _ => machine.trace(),
    };
    let leaks = machine.heap.live(&program.verified.unit.layouts);
    let run = Run {
        outcome,
        trace,
        elided,
        leaks,
        heap: machine.heap.stats(),
    };
    Ok((run, consumed))
}

fn stop(code: StopCode, resource: &'static str, limit: u64) -> Halt {
    Halt::Stop(Stop {
        code,
        resource,
        limit,
    })
}

fn internal(message: &'static str) -> Halt {
    Halt::Fault(Fault::Internal(message))
}

/// Reads a little-endian word of `bytes`, which is at most eight bytes long.
fn read_le(bytes: &[u8]) -> u64 {
    bytes
        .iter()
        .rev()
        .fold(0u64, |acc, &byte| (acc << 8) | u64::from(byte))
}

/// The bytes of a word's low `width` bytes, little endian.
fn le_bytes(value: u64, width: usize) -> [u8; 8] {
    let mut out = value.to_le_bytes();
    for byte in out.iter_mut().skip(width) {
        *byte = 0;
    }
    out
}

impl<'p> Machine<'p> {
    fn function(&self, index: u32) -> Result<&'p Function, Halt> {
        self.program
            .verified
            .unit
            .functions
            .get(index as usize)
            .ok_or_else(|| internal("a function index is out of range"))
    }

    fn top(&mut self) -> Result<&mut Frame, Halt> {
        self.frames
            .last_mut()
            .ok_or_else(|| internal("no frame is running"))
    }

    #[inline(always)]
    fn get(&self, base: usize, register: u8) -> u64 {
        self.regs[base + usize::from(register)]
    }

    #[inline(always)]
    fn set(&mut self, base: usize, register: u8, value: u64) {
        self.regs[base + usize::from(register)] = value;
    }

    /// Grows the register stack to hold `count` registers from `base`, zero filled, plus a 256-word
    /// slack tail so hot instruction handlers can borrow a `&mut [u64; 256]` window without
    /// per-operand bounds checks while keeping `#![forbid(unsafe_code)]`.
    fn reserve_registers(&mut self, base: usize, count: usize) -> Result<(), Halt> {
        let end = base + count;
        if end > self.limits.registers {
            return Err(stop(
                StopCode::StackExhausted,
                "registers",
                self.limits.registers as u64,
            ));
        }
        let alloc = base.max(end).saturating_add(256);
        if self.regs.len() < alloc {
            self.regs.resize(alloc, 0);
        }
        Ok(())
    }

    /// Grows the slot area by `bytes`, zero filled. The area's length is the current top.
    fn reserve_slots(&mut self, bytes: usize) -> Result<(), Halt> {
        let end = self.slots.len() + bytes;
        if end > self.limits.slot_bytes {
            return Err(stop(
                StopCode::StackExhausted,
                "slot bytes",
                self.limits.slot_bytes as u64,
            ));
        }
        self.slots.resize(end, 0);
        Ok(())
    }

    /// Takes the next frame serial.
    fn next_serial(&mut self) -> u8 {
        self.serial = self.serial.wrapping_add(1);
        self.serial
    }

    /// Spends one unit of the budget. Calls and backward jumps spend it, so a runaway loop ends.
    fn tick(&mut self) -> Result<(), Halt> {
        if self.budget == 0 {
            return Err(stop(StopCode::Interrupted, "budget", self.limits.budget));
        }
        self.budget -= 1;
        Ok(())
    }

    /// Pushes a frame for `callee`, whose registers start at `base`. The caller's `pc` is already
    /// the instruction after its call.
    fn enter(&mut self, callee: u32, base: usize, release: Option<u64>) -> Result<(), Halt> {
        if self.frames.len() >= self.limits.frames {
            return Err(stop(
                StopCode::StackExhausted,
                "frames",
                self.limits.frames as u64,
            ));
        }
        let program = self.program;
        let function = self.function(callee)?;
        let code = program
            .verified
            .functions
            .get(callee as usize)
            .ok_or_else(|| internal("a function has no code"))?;
        let params = usize::from(function.params);
        let regs = usize::from(function.regs);
        self.reserve_registers(base, regs)?;
        self.regs[base + params..base + regs].fill(0);
        let slot_base = self.slots.len();
        if code.slot_bytes != 0 {
            self.reserve_slots(code.slot_bytes as usize)?;
        }
        let serial = self.next_serial();
        self.frames.push(Frame {
            function: callee,
            pc: code.first,
            base,
            slot_base,
            serial,
            release,
        });
        Ok(())
    }

    /// Replaces the running frame's code with `callee`'s, reusing its registers and slot area.
    /// The arguments are moved from `args` (a register of the frame) to the first registers.
    fn tail(&mut self, callee: u32, args: u8) -> Result<(), Halt> {
        let program = self.program;
        let function = self.function(callee)?;
        let code = program
            .verified
            .functions
            .get(callee as usize)
            .ok_or_else(|| internal("a function has no code"))?;
        let frame = *self
            .frames
            .last()
            .ok_or_else(|| internal("no frame is running"))?;
        let base = frame.base;
        let params = usize::from(function.params);
        let regs = usize::from(function.regs);
        let from = base + usize::from(args);
        self.reserve_registers(from, params)?;
        for i in 0..params {
            self.regs[base + i] = self.regs[from + i];
        }
        self.reserve_registers(base, regs)?;
        self.regs[base + params..base + regs].fill(0);
        if self.slots.len() != frame.slot_base {
            self.slots.truncate(frame.slot_base);
        }
        if code.slot_bytes != 0 {
            self.reserve_slots(code.slot_bytes as usize)?;
        }
        let serial = self.next_serial();
        let top = self.top()?;
        top.function = callee;
        top.pc = code.first;
        top.serial = serial;
        Ok(())
    }

    /// The function a dynamic call names, checked to take and return what the caller expects.
    fn dynamic_target(&self, value: u64, results: Option<u16>) -> Result<u32, Halt> {
        let index = u32::try_from(value).map_err(|_| Fault::BadCall { value })?;
        let function = self
            .program
            .verified
            .unit
            .functions
            .get(index as usize)
            .ok_or(Fault::BadCall { value })?;
        if results.is_some_and(|wanted| wanted != function.results) {
            return Err(Fault::BadCall { value }.into());
        }
        Ok(index)
    }

    /// The object a counted operation or a store works on, from a pointer to its start.
    fn object_slot(&self, pointer: u64) -> Result<usize, Halt> {
        match pointer::index(pointer) {
            NULL_INDEX => Err(Access::Null.into()),
            SLOT_INDEX => Err(Access::NotHeap.into()),
            index => match self.heap.lookup(index, pointer::generation(pointer)) {
                Lookup::Live(slot) => Ok(slot),
                Lookup::Dead => Err(Access::UseAfterFree.into()),
                Lookup::Unknown => Err(Access::UnknownHandle.into()),
            },
        }
    }

    /// The index in `frames` of the frame whose slot area holds byte `at` of the slot stack. That
    /// is the last frame whose area starts at or before `at`, which is right even when earlier
    /// frames have empty areas. The top frame is checked first, so a pointer into the running
    /// frame costs one compare. `None` when `at` is at or above the top of the slot stack.
    fn slot_frame(&self, at: usize) -> Option<usize> {
        if at >= self.slots.len() {
            return None;
        }
        let top = self.frames.len().checked_sub(1)?;
        if self.frames[top].slot_base <= at {
            return Some(top);
        }
        self.frames
            .partition_point(|frame| frame.slot_base <= at)
            .checked_sub(1)
    }

    /// Checks a pointer of `width` bytes at element `index` (scaled by `width`) and says where
    /// the bytes are. Every load and store goes through here.
    fn locate(&self, pointer: u64, index: u64, width: usize) -> Result<Place, Halt> {
        let delta = index.checked_mul(width as u64).ok_or(Access::OffsetRange)?;
        let at = u64::from(pointer::offset(pointer))
            .checked_add(delta)
            .ok_or(Access::OffsetRange)?;
        let width = width as u64;
        match pointer::index(pointer) {
            NULL_INDEX => Err(Access::Null.into()),
            SLOT_INDEX => {
                if at + width > self.slots.len() as u64 {
                    return Err(Access::AboveTop.into());
                }
                let owner = self.slot_frame(at as usize).ok_or(Access::AboveTop)?;
                let frame = self.frames[owner];
                if pointer::generation(pointer) != frame.serial {
                    return Err(Access::UseAfterFree.into());
                }
                let end = self
                    .frames
                    .get(owner + 1)
                    .map_or(self.slots.len(), |next| next.slot_base);
                if at + width > end as u64 {
                    return Err(Access::OutOfBounds {
                        offset: at,
                        width,
                        size: (end - frame.slot_base) as u64,
                    }
                    .into());
                }
                Ok(Place::Slots { at: at as usize })
            }
            _ => {
                let slot = self.object_slot(pointer)?;
                let size = self.heap.object(slot).bytes.len() as u64;
                if at + width > size {
                    return Err(Access::OutOfBounds {
                        offset: at,
                        width,
                        size,
                    }
                    .into());
                }
                Ok(Place::Object {
                    slot,
                    at: at as usize,
                })
            }
        }
    }

    /// Runs instructions until the entry frame returns, or the run halts.
    fn execute<const ALL_HOT_PATHS: bool>(
        &mut self,
        hot_paths: HotPathConfig,
    ) -> Result<Vec<u64>, Halt> {
        let mut frame = *self
            .frames
            .last()
            .ok_or_else(|| internal("no frame is running"))?;
        let result = self.run_loop::<ALL_HOT_PATHS>(&mut frame, hot_paths);
        if result.is_err()
            && let Some(top) = self.frames.last_mut()
        {
            top.pc = frame.pc;
        }
        result
    }

    /// Tight fetch-decode-execute loop over verified bytecode. Hoists `code` and avoids returning
    /// `Result<Option<Vec<u64>>, Halt>` on every instruction.
    fn run_loop<const ALL_HOT_PATHS: bool>(
        &mut self,
        frame: &mut Frame,
        hot_paths: HotPathConfig,
    ) -> Result<Vec<u64>, Halt> {
        let program = self.program;
        let code = program.verified.code.as_slice();
        loop {
            let here = frame.pc as usize;
            let insn: Insn = *code
                .get(here)
                .ok_or_else(|| internal("the program counter is outside the code"))?;
            let base = frame.base;
            frame.pc += 1;
            let c = insn.x as u8;
            match insn.op {
                Op::Mov => {
                    let value = self.get(base, insn.b);
                    self.set(base, insn.a, value);
                }
                Op::LoadK | Op::LoadI | Op::Func => {
                    let value = match insn.op {
                        Op::LoadK => *program
                            .verified
                            .unit
                            .constants
                            .get(insn.x as usize)
                            .ok_or_else(|| internal("a constant index is out of range"))?,
                        _ => insn.x as u64,
                    };
                    self.set(base, insn.a, value);
                }
                Op::Add => self.int2(base, insn, |x, y| x.wrapping_add(y)),
                Op::Sub => self.int2(base, insn, |x, y| x.wrapping_sub(y)),
                Op::Mul => self.int2(base, insn, |x, y| x.wrapping_mul(y)),
                Op::Div => self.int2(base, insn, |x, y| eval::binary(Op::Div, x, y)),
                Op::Rem => self.int2(base, insn, |x, y| eval::binary(Op::Rem, x, y)),
                Op::And => self.int2(base, insn, |x, y| x & y),
                Op::Or => self.int2(base, insn, |x, y| x | y),
                Op::Xor => self.int2(base, insn, |x, y| x ^ y),
                Op::Shl => self.int2(base, insn, |x, y| x.wrapping_shl(y as u32)),
                Op::Shr => self.int2(base, insn, |x, y| x.wrapping_shr(y as u32)),
                Op::Sar => self.int2(base, insn, |x, y| {
                    ((x as i64).wrapping_shr(y as u32)) as u64
                }),
                Op::Eq => self.int2(base, insn, |x, y| u64::from(x == y)),
                Op::Ne => self.int2(base, insn, |x, y| u64::from(x != y)),
                Op::Lt => self.int2(base, insn, |x, y| u64::from((x as i64) < (y as i64))),
                Op::Le => self.int2(base, insn, |x, y| u64::from((x as i64) <= (y as i64))),
                Op::Ltu => self.int2(base, insn, |x, y| u64::from(x < y)),
                Op::Leu => self.int2(base, insn, |x, y| u64::from(x <= y)),
                Op::FAdd => self.int2(base, insn, |x, y| eval::binary(Op::FAdd, x, y)),
                Op::FSub => self.int2(base, insn, |x, y| eval::binary(Op::FSub, x, y)),
                Op::FMul => self.int2(base, insn, |x, y| eval::binary(Op::FMul, x, y)),
                Op::FDiv => self.int2(base, insn, |x, y| eval::binary(Op::FDiv, x, y)),
                Op::FEq => self.int2(base, insn, |x, y| eval::binary(Op::FEq, x, y)),
                Op::FLt => self.int2(base, insn, |x, y| eval::binary(Op::FLt, x, y)),
                Op::FLe => self.int2(base, insn, |x, y| eval::binary(Op::FLe, x, y)),
                Op::AddO => self.overflow(base, insn, |x, y| eval::overflow(Op::AddO, x, y)),
                Op::SubO => self.overflow(base, insn, |x, y| eval::overflow(Op::SubO, x, y)),
                Op::MulO => self.overflow(base, insn, |x, y| eval::overflow(Op::MulO, x, y)),
                Op::AddI => self.int1(base, insn, |x| eval::add_immediate(x, insn.x)),
                Op::Neg => self.int1(base, insn, |x| eval::unary(Op::Neg, x)),
                Op::Not => self.int1(base, insn, |x| eval::unary(Op::Not, x)),
                Op::FNeg => self.int1(base, insn, |x| eval::unary(Op::FNeg, x)),
                Op::I2F => self.int1(base, insn, |x| eval::unary(Op::I2F, x)),
                Op::F2I => self.int1(base, insn, |x| eval::unary(Op::F2I, x)),
                Op::Ld8U => self.load(base, insn, 1, false)?,
                Op::Ld8S => self.load(base, insn, 1, true)?,
                Op::Ld16U => self.load(base, insn, 2, false)?,
                Op::Ld16S => self.load(base, insn, 2, true)?,
                Op::Ld32U => self.load(base, insn, 4, false)?,
                Op::Ld32S => self.load(base, insn, 4, true)?,
                Op::Ld64 => self.load(base, insn, 8, false)?,
                Op::St8 => self.store(base, insn, 1)?,
                Op::St16 => self.store(base, insn, 2)?,
                Op::St32 => self.store(base, insn, 4)?,
                Op::St64 => self.store(base, insn, 8)?,
                // **Choice (not in the design).** The design makes `ptr.add` total, but a pointer's
                // offset is 28 bits, so a result outside that range has no representation. It
                // faults here rather than wrapping into a different valid pointer.
                Op::PAdd => {
                    let pointer = self.get(base, insn.b);
                    let delta = self.get(base, c) as i64;
                    let moved = i64::from(pointer::offset(pointer)) + delta;
                    let moved = u64::try_from(moved).map_err(|_| Access::OffsetRange)?;
                    let moved = pointer::with_offset(pointer, moved).ok_or(Access::OffsetRange)?;
                    self.set(base, insn.a, moved);
                }
                Op::Slot => {
                    let offsets = &program
                        .verified
                        .functions
                        .get(frame.function as usize)
                        .ok_or_else(|| internal("a function has no code"))?
                        .slot_offsets;
                    let offset = *offsets
                        .get(insn.x as usize)
                        .ok_or_else(|| internal("a slot index is out of range"))?;
                    let at = frame.slot_base as u64 + u64::from(offset);
                    let at = pointer::with_offset(pointer::make(SLOT_INDEX, frame.serial, 0), at)
                        .ok_or(Access::OffsetRange)?;
                    self.set(base, insn.a, at);
                }
                Op::Alloc => {
                    let layout = program
                        .verified
                        .unit
                        .layouts
                        .get(insn.x as usize)
                        .ok_or_else(|| internal("a layout index is out of range"))?;
                    let pointer = match self.heap.alloc(insn.x as u32, layout.size) {
                        Ok(pointer) => pointer,
                        Err(Refused::Bytes { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "heap bytes", limit));
                        }
                        Err(Refused::Size { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "object bytes", limit));
                        }
                        Err(Refused::Objects { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "objects", limit as u64));
                        }
                    };
                    self.set(base, insn.a, pointer);
                }
                Op::Free => {
                    let pointer = self.get(base, insn.a);
                    let slot = match pointer::index(pointer) {
                        NULL_INDEX => return Err(Access::Null.into()),
                        SLOT_INDEX => return Err(Access::NotHeap.into()),
                        index => match self.heap.lookup(index, pointer::generation(pointer)) {
                            Lookup::Live(slot) => slot,
                            Lookup::Dead => return Err(Fault::DoubleFree.into()),
                            Lookup::Unknown => return Err(Access::UnknownHandle.into()),
                        },
                    };
                    if pointer::offset(pointer) != 0 {
                        return Err(Access::Interior.into());
                    }
                    let count = self.heap.object(slot).count;
                    if count != 1 {
                        return Err(Fault::SharedFree { count }.into());
                    }
                    self.heap.free(slot);
                }
                Op::Retain => {
                    let pointer = self.get(base, insn.a);
                    let slot = self.counted(pointer)?;
                    if !self.heap.retain(slot) {
                        return Err(Fault::CountOverflow.into());
                    }
                }
                Op::Cow => {
                    let pointer = self.get(base, insn.b);
                    let slot = self.counted(pointer)?;
                    let unique = match self.heap.cow_clone(slot) {
                        Ok(ptr) => ptr,
                        Err(Refused::Bytes { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "heap bytes", limit));
                        }
                        Err(Refused::Size { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "object bytes", limit));
                        }
                        Err(Refused::Objects { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "objects", limit as u64));
                        }
                    };
                    self.set(base, insn.a, unique);
                }
                Op::Reuse => {
                    let pointer = self.get(base, insn.b);
                    let slot = self.counted(pointer)?;
                    let layout = program
                        .verified
                        .unit
                        .layouts
                        .get(insn.x as usize)
                        .ok_or_else(|| internal("a layout index is out of range"))?;
                    let obj = self.heap.object(slot);
                    let reused = if obj.count == 1 && obj.layout == insn.x as u32 {
                        pointer
                    } else {
                        if self.heap.release(slot).ok_or(Access::Dropped)? {
                            self.heap.free(slot);
                        }
                        match self.heap.alloc(insn.x as u32, layout.size) {
                            Ok(ptr) => ptr,
                            Err(Refused::Bytes { limit }) => {
                                return Err(stop(StopCode::HeapExhausted, "heap bytes", limit));
                            }
                            Err(Refused::Size { limit }) => {
                                return Err(stop(StopCode::HeapExhausted, "object bytes", limit));
                            }
                            Err(Refused::Objects { limit }) => {
                                return Err(stop(StopCode::HeapExhausted, "objects", limit as u64));
                            }
                        }
                    };
                    self.set(base, insn.a, reused);
                }
                Op::Release => {
                    let pointer = self.get(base, insn.a);
                    let slot = self.counted(pointer)?;
                    let zero = self.heap.release(slot).ok_or(Access::Dropped)?;
                    if zero {
                        // The drop function runs in a frame above this one, and returns to the
                        // instruction after this `RELEASE`.
                        self.top()?.pc = frame.pc;
                        let regs = usize::from(self.function(frame.function)?.regs);
                        let new_base = base + regs;
                        self.enter(insn.x as u32, new_base, Some(pointer))?;
                        self.regs[new_base] = pointer;
                        *frame = *self
                            .frames
                            .last()
                            .ok_or_else(|| internal("no frame is running"))?;
                    }
                }
                Op::Jmp => {
                    let target = insn.x as usize;
                    if target <= here {
                        self.tick()?;
                    }
                    frame.pc = target as u32;
                }
                Op::Jt => {
                    if self.get(base, insn.a) != 0 {
                        let target = insn.x as usize;
                        if target <= here {
                            self.tick()?;
                        }
                        frame.pc = target as u32;
                    }
                }
                Op::Jf => {
                    if self.get(base, insn.a) == 0 {
                        let target = insn.x as usize;
                        if target <= here {
                            self.tick()?;
                        }
                        frame.pc = target as u32;
                    }
                }
                Op::Switch => {
                    let table = program
                        .verified
                        .tables
                        .get(insn.x as usize)
                        .ok_or_else(|| internal("a table index is out of range"))?;
                    let selector = self.get(base, insn.a);
                    let target = match usize::try_from(selector)
                        .ok()
                        .and_then(|i| table.targets.get(i))
                    {
                        Some(&target) => target,
                        None => table.default,
                    } as usize;
                    if target <= here {
                        self.tick()?;
                    }
                    frame.pc = target as u32;
                }
                Op::Call => {
                    self.tick()?;
                    self.top()?.pc = frame.pc;
                    self.enter(insn.x as u32, base + usize::from(insn.a), None)?;
                    *frame = *self
                        .frames
                        .last()
                        .ok_or_else(|| internal("no frame is running"))?;
                }
                Op::CallR => {
                    let value = self.get(base, insn.b);
                    let callee = self.dynamic_target(value, None)?;
                    self.tick()?;
                    self.top()?.pc = frame.pc;
                    self.enter(callee, base + usize::from(insn.a), None)?;
                    *frame = *self
                        .frames
                        .last()
                        .ok_or_else(|| internal("no frame is running"))?;
                }
                Op::Tail => {
                    self.tick()?;
                    self.top()?.pc = frame.pc;
                    self.tail(insn.x as u32, insn.a)?;
                    *frame = *self
                        .frames
                        .last()
                        .ok_or_else(|| internal("no frame is running"))?;
                }
                Op::TailR => {
                    let value = self.get(base, insn.b);
                    let results = self.function(frame.function)?.results;
                    let callee = self.dynamic_target(value, Some(results))?;
                    self.tick()?;
                    self.top()?.pc = frame.pc;
                    self.tail(callee, insn.a)?;
                    *frame = *self
                        .frames
                        .last()
                        .ok_or_else(|| internal("no frame is running"))?;
                }
                Op::Ret => {
                    if let Some(values) = self.ret(base, insn.a, insn.b)? {
                        return Ok(values);
                    }
                    *frame = *self
                        .frames
                        .last()
                        .ok_or_else(|| internal("no frame is running"))?;
                }
                Op::Unreachable => return Err(Fault::Unreachable.into()),
                Op::Intr => {
                    let dispatch = program
                        .intrinsics
                        .get(insn.x as usize)
                        .copied()
                        .unwrap_or(IntrDispatch::Missing);
                    match dispatch {
                        IntrDispatch::Hot(id) if ALL_HOT_PATHS || hot_paths.is_enabled(id) => {
                            match id {
                                HotPathId::IntRetain => {
                                    let x = self.get(base, insn.a);
                                    if !eval::is_tagged_int(x) {
                                        self.int_retain_slow(x)?;
                                    }
                                }
                                HotPathId::IntRelease => {
                                    let x = self.get(base, insn.a);
                                    if !eval::is_tagged_int(x) {
                                        self.int_release_slow(x)?;
                                    }
                                }
                                HotPathId::IntAdd => {
                                    let x = self.get(base, insn.a);
                                    let y = self.get(base, insn.a + 1);
                                    if let Some(out) = eval::add_i63(x, y) {
                                        self.set(base, insn.a, out);
                                    } else {
                                        self.int_bin_slow(base, insn.a, Runtime::IntAdd, x, y)?;
                                    }
                                }
                                HotPathId::IntSub => {
                                    let x = self.get(base, insn.a);
                                    let y = self.get(base, insn.a + 1);
                                    if let Some(out) = eval::sub_i63(x, y) {
                                        self.set(base, insn.a, out);
                                    } else {
                                        self.int_bin_slow(base, insn.a, Runtime::IntSub, x, y)?;
                                    }
                                }
                                HotPathId::IntMul => {
                                    let x = self.get(base, insn.a);
                                    let y = self.get(base, insn.a + 1);
                                    if let Some(out) = eval::mul_i63(x, y) {
                                        self.set(base, insn.a, out);
                                    } else {
                                        self.int_bin_slow(base, insn.a, Runtime::IntMul, x, y)?;
                                    }
                                }
                                HotPathId::IntNeg => {
                                    let x = self.get(base, insn.a);
                                    if let Some(out) = eval::neg_i63(x) {
                                        self.set(base, insn.a, out);
                                    } else {
                                        self.int_neg_slow(base, insn.a, x)?;
                                    }
                                }
                                HotPathId::IntEq => {
                                    let x = self.get(base, insn.a);
                                    let y = self.get(base, insn.a + 1);
                                    if let Some(out) = eval::eq_i63(x, y) {
                                        self.set(base, insn.a, out);
                                    } else {
                                        self.int_cmp_slow(base, insn.a, Runtime::IntEq, x, y)?;
                                    }
                                }
                                HotPathId::IntLt => {
                                    let x = self.get(base, insn.a);
                                    let y = self.get(base, insn.a + 1);
                                    if let Some(out) = eval::lt_i63(x, y) {
                                        self.set(base, insn.a, out);
                                    } else {
                                        self.int_cmp_slow(base, insn.a, Runtime::IntLt, x, y)?;
                                    }
                                }
                                HotPathId::IntLe => {
                                    let x = self.get(base, insn.a);
                                    let y = self.get(base, insn.a + 1);
                                    if let Some(out) = eval::le_i63(x, y) {
                                        self.set(base, insn.a, out);
                                    } else {
                                        self.int_cmp_slow(base, insn.a, Runtime::IntLe, x, y)?;
                                    }
                                }
                                HotPathId::U64FoldMul => {
                                    let x = self.get(base, insn.a);
                                    let y = self.get(base, insn.a + 1);
                                    let p = u128::from(x) * u128::from(y);
                                    self.set(base, insn.a, (p as u64) ^ ((p >> 64) as u64));
                                }
                                HotPathId::BufPush => {
                                    if !self.buf_push_fast(base, insn.a)? {
                                        self.intrinsic(base, insn, Runtime::BufPush)?;
                                    }
                                }
                                HotPathId::BufAt => {
                                    self.buf_at_fast(base, insn.a)?;
                                }
                            }
                        }
                        IntrDispatch::Hot(id) => {
                            self.intrinsic(base, insn, id.info().runtime)?;
                        }
                        IntrDispatch::Slow(runtime) => self.intrinsic(base, insn, runtime)?,
                        IntrDispatch::Missing => {
                            let name = program
                                .verified
                                .unit
                                .intrinsics
                                .get(insn.x as usize)
                                .map_or_else(String::new, |i| i.name.clone());
                            return Err(Fault::NoIntrinsic(name).into());
                        }
                    }
                }
                Op::PushProv => {
                    let value = self.get(base, insn.a);
                    let table = insn.x as usize;
                    let frame_depth = self.frames.len();
                    self.providers.push(ProviderFrame {
                        frame_depth,
                        table,
                        value,
                    });
                }
                Op::PopProv => {
                    self.providers.pop();
                }
                Op::HostCall => {
                    let key = insn.x as u32;
                    let resource = key >> 16;
                    let op = key & 0xffff;
                    let Some(prov) = self.providers.iter().rev().find(|p| {
                        program
                            .verified
                            .unit
                            .providers
                            .get(p.table)
                            .is_some_and(|t| t.resource == resource)
                    }) else {
                        if self.host_call_default(base, insn.a, resource, op)? {
                            continue;
                        }
                        return Err(Fault::NoProvider { resource, op }.into());
                    };
                    let table = &program.verified.unit.providers[prov.table];
                    let Some(&callee) = table.methods.get(op as usize) else {
                        return Err(Fault::NoProvider { resource, op }.into());
                    };
                    let provider_val = prov.value;
                    let params = usize::from(self.function(callee)?.params);
                    let arg_base = base + usize::from(insn.a);
                    let needed = arg_base.checked_add(params).ok_or_else(|| {
                        stop(
                            StopCode::StackExhausted,
                            "registers",
                            self.limits.registers as u64,
                        )
                    })?;
                    if needed > self.limits.registers {
                        return Err(stop(
                            StopCode::StackExhausted,
                            "registers",
                            self.limits.registers as u64,
                        ));
                    }
                    if self.regs.len() < needed {
                        self.regs.resize(needed, 0);
                    }
                    for i in (1..params).rev() {
                        self.regs[arg_base + i] = self.regs[arg_base + i - 1];
                    }
                    self.regs[arg_base] = provider_val;
                    self.tick()?;
                    self.top()?.pc = frame.pc;
                    self.enter(callee, arg_base, None)?;
                    *frame = *self
                        .frames
                        .last()
                        .ok_or_else(|| internal("no frame is running"))?;
                }
                Op::MkClo => {
                    let packed = insn.x as u32;
                    let func_id = packed & 0xffff;
                    let cap_count = (packed >> 16) as usize;
                    let win = base + usize::from(insn.a);
                    let end = win.checked_add(1 + cap_count).ok_or_else(|| {
                        stop(
                            StopCode::StackExhausted,
                            "registers",
                            self.limits.registers as u64,
                        )
                    })?;
                    if end > self.regs.len() {
                        return Err(Fault::BadCall {
                            value: u64::from(func_id),
                        }
                        .into());
                    }
                    let mut caps = Vec::with_capacity(cap_count);
                    for i in 0..cap_count {
                        caps.push(self.regs[win + 1 + i]);
                    }
                    let handle = self.closures.len() as u64;
                    self.closures.push((func_id, caps));
                    self.regs[win] = handle;
                }
                Op::CallClo => {
                    let explicit_argc = insn.x as usize;
                    let arg_base = base + usize::from(insn.a);
                    let raw = self.regs[arg_base];
                    let handle = usize::try_from(raw).map_err(|_| Fault::BadCall { value: raw })?;
                    let (callee, cap_len) = match self.closures.get(handle) {
                        Some((callee, caps)) => (*callee, caps.len()),
                        None => return Err(Fault::BadCall { value: raw }.into()),
                    };
                    let total_params = explicit_argc.checked_add(cap_len).ok_or_else(|| {
                        stop(
                            StopCode::StackExhausted,
                            "registers",
                            self.limits.registers as u64,
                        )
                    })?;
                    let src_len = explicit_argc.checked_add(1).ok_or_else(|| {
                        stop(
                            StopCode::StackExhausted,
                            "registers",
                            self.limits.registers as u64,
                        )
                    })?;
                    let needed =
                        arg_base
                            .checked_add(total_params.max(src_len))
                            .ok_or_else(|| {
                                stop(
                                    StopCode::StackExhausted,
                                    "registers",
                                    self.limits.registers as u64,
                                )
                            })?;
                    if needed > self.limits.registers {
                        return Err(stop(
                            StopCode::StackExhausted,
                            "registers",
                            self.limits.registers as u64,
                        ));
                    }
                    if self.regs.len() < needed {
                        self.regs.resize(needed, 0);
                    }
                    // Shift explicit args left over the closure handle slot.
                    for i in 0..explicit_argc {
                        self.regs[arg_base + i] = self.regs[arg_base + 1 + i];
                    }
                    // Append captured values into trailing parameter slots without allocating.
                    if cap_len > 0 {
                        let caps = &self.closures[handle].1;
                        self.regs[arg_base + explicit_argc..arg_base + explicit_argc + cap_len]
                            .copy_from_slice(caps);
                    }
                    if (callee as usize) >= self.program.verified.unit.functions.len() {
                        return Err(Fault::BadCall {
                            value: u64::from(callee),
                        }
                        .into());
                    }
                    self.tick()?;
                    self.top()?.pc = frame.pc;
                    self.enter(callee, arg_base, None)?;
                    *frame = *self
                        .frames
                        .last()
                        .ok_or_else(|| internal("no frame is running"))?;
                }
                Op::Ext => return Err(internal("an extension word reached the interpreter")),
            }
        }
    }

    /// Returns `count` values from `from` in the frame to the caller, or ends the run.
    fn ret(&mut self, base: usize, from: u8, count: u8) -> Result<Option<Vec<u64>>, Halt> {
        let count = usize::from(count);
        for i in 0..count {
            self.regs[base + i] = self.regs[base + usize::from(from) + i];
        }
        let depth = self.frames.len();
        while self
            .providers
            .last()
            .is_some_and(|p| p.frame_depth >= depth)
        {
            self.providers.pop();
        }
        let frame = self
            .frames
            .pop()
            .ok_or_else(|| internal("no frame to return from"))?;
        self.slots.truncate(frame.slot_base);
        if let Some(pointer) = frame.release {
            self.finish_drop(pointer)?;
        }
        if self.frames.is_empty() {
            return Ok(Some(self.regs[base..base + count].to_vec()));
        }
        Ok(None)
    }

    /// Frees an object whose drop function has returned. A drop that stored a reference to the
    /// object has resurrected it, which is a fault.
    fn finish_drop(&mut self, pointer: u64) -> Result<(), Halt> {
        let slot = self
            .object_slot(pointer)
            .map_err(|_| internal("a dropped object is no longer live"))?;
        if self.heap.object(slot).count != 0 {
            return Err(Fault::DropResurrected.into());
        }
        self.heap.free(slot);
        Ok(())
    }

    /// The live object a counted operation applies to, which must be named by its start.
    fn counted(&self, pointer: u64) -> Result<usize, Halt> {
        if pointer::offset(pointer) != 0 {
            return Err(Access::Interior.into());
        }
        self.object_slot(pointer)
    }

    /// A one-operand word operator: `a` gets the operator applied to `b`.
    #[inline(always)]
    fn int1(&mut self, base: usize, insn: Insn, op: impl Fn(u64) -> u64) {
        if let Some(slice) = self.regs.get_mut(base..base + 256)
            && let Ok(win) = <&mut [u64; 256]>::try_from(slice)
        {
            win[usize::from(insn.a)] = op(win[usize::from(insn.b)]);
            return;
        }
        let x = self.get(base, insn.b);
        self.set(base, insn.a, op(x));
    }

    /// A two-operand word operator: `a` gets the operator applied to `b` and `x`.
    #[inline(always)]
    fn int2(&mut self, base: usize, insn: Insn, op: impl Fn(u64, u64) -> u64) {
        if let Some(slice) = self.regs.get_mut(base..base + 256)
            && let Ok(win) = <&mut [u64; 256]>::try_from(slice)
        {
            let x = win[usize::from(insn.b)];
            let y = win[usize::from(insn.x as u8)];
            win[usize::from(insn.a)] = op(x, y);
            return;
        }
        let x = self.get(base, insn.b);
        let y = self.get(base, insn.x as u8);
        self.set(base, insn.a, op(x, y));
    }

    /// An overflow-reporting operator: the wrapped result in `a`, and the flag in `a + 1`.
    #[inline(always)]
    fn overflow(&mut self, base: usize, insn: Insn, op: impl Fn(u64, u64) -> (u64, bool)) {
        if let Some(slice) = self.regs.get_mut(base..base + 256)
            && let Ok(win) = <&mut [u64; 256]>::try_from(slice)
            && insn.a < u8::MAX
        {
            let x = win[usize::from(insn.b)];
            let y = win[usize::from(insn.x as u8)];
            let (value, flag) = op(x, y);
            win[usize::from(insn.a)] = value;
            win[usize::from(insn.a + 1)] = u64::from(flag);
            return;
        }
        let x = self.get(base, insn.b);
        let y = self.get(base, insn.x as u8);
        let (value, flag) = op(x, y);
        self.set(base, insn.a, value);
        self.set(base, insn.a + 1, u64::from(flag));
    }

    fn load(&mut self, base: usize, insn: Insn, width: usize, signed: bool) -> Result<(), Halt> {
        let pointer = self.get(base, insn.b);
        let place = self.locate(pointer, insn.x as u64, width)?;
        let raw = match place {
            Place::Object { slot, at } => read_le(&self.heap.object(slot).bytes[at..at + width]),
            Place::Slots { at } => read_le(&self.slots[at..at + width]),
        };
        let value = if signed {
            let shift = 64 - 8 * width as u32;
            ((raw << shift) as i64 >> shift) as u64
        } else {
            raw
        };
        self.set(base, insn.a, value);
        Ok(())
    }

    fn store(&mut self, base: usize, insn: Insn, width: usize) -> Result<(), Halt> {
        let pointer = self.get(base, insn.a);
        let value = self.get(base, insn.b);
        let place = self.locate(pointer, insn.x as u64, width)?;
        let bytes = le_bytes(value, width);
        match place {
            Place::Object { slot, at } => {
                self.heap.object_mut(slot).bytes[at..at + width].copy_from_slice(&bytes[..width]);
            }
            Place::Slots { at } => {
                self.slots[at..at + width].copy_from_slice(&bytes[..width]);
            }
        }
        Ok(())
    }

    /// The trace of the running frames, newest first, and how many frames were left out.
    fn trace(&self) -> (Vec<TraceFrame>, usize) {
        let unit = &self.program.verified.unit;
        let mut frames = Vec::new();
        for frame in self.frames.iter().rev().take(TRACE_LIMIT) {
            let insn = frame.pc.saturating_sub(1);
            let name = unit
                .functions
                .get(frame.function as usize)
                .map_or_else(String::new, |f| f.name.clone());
            frames.push(TraceFrame {
                function: name,
                span: self.span_at(frame.function, insn),
            });
        }
        (frames, self.frames.len().saturating_sub(TRACE_LIMIT))
    }

    /// The span of the last instruction at or before `insn` in `function`, if the function has
    /// one. The verifier sorts the spans by instruction, and a function's instructions are
    /// contiguous, so the last span at or before `insn` is the function's when it has one there.
    fn span_at(&self, function: u32, insn: u32) -> Option<iona_bc::unit::Span> {
        let spans = &self.program.verified.spans;
        let after = spans.partition_point(|&(at, _)| at <= insn);
        let (_, debug) = *spans.get(after.checked_sub(1)?)?;
        let entry = self.program.verified.unit.debug.get(debug as usize)?;
        (entry.function == function).then(|| entry.span.clone())
    }
}

/// The layout a buffer's object is recorded under. A buffer's size is chosen at run time, so it has no
/// layout of the unit's: the heap names it by an index no layout has.
const BUFFER_LAYOUT: u32 = u32::MAX;

/// The words before a buffer's elements: the fill mark, the capacity, then the width of an element in
/// bytes. An element is one or eight bytes wide, so a buffer of bytes takes one byte per element.
const BUFFER_HEADER: u64 = 3;

/// The bytes of a buffer's header: its elements start here.
pub(crate) const BUFFER_HEADER_BYTES: u64 = BUFFER_HEADER * 8;

impl<'p> Machine<'p> {
    /// Runs a runtime intrinsic of the buffers, reading its arguments from `R[A]` on and writing its
    /// results there, in the words its signature in the runtime table gives. `buf_delete` frees an
    /// empty buffer, and a push or pop that fails gives the word back.
    fn intrinsic(&mut self, base: usize, insn: Insn, runtime: Runtime) -> Result<(), Halt> {
        let a = insn.a;
        match runtime {
            Runtime::BufNew => {
                let cap = (self.get(base, a) as i64).max(0) as u64;
                let width = self.get(base, a + 1);
                if !(1..=8).contains(&width) {
                    return Err(internal("a buffer's element is one to eight bytes wide"));
                }
                let size = buf_bytes(cap, width).ok_or_else(|| {
                    stop(StopCode::HeapExhausted, "object bytes", u64::from(u32::MAX))
                })?;
                let pointer = match self.heap.alloc(BUFFER_LAYOUT, size as u32) {
                    Ok(pointer) => pointer,
                    Err(Refused::Bytes { limit }) => {
                        return Err(stop(StopCode::HeapExhausted, "heap bytes", limit));
                    }
                    Err(Refused::Size { limit }) => {
                        return Err(stop(StopCode::HeapExhausted, "object bytes", limit));
                    }
                    Err(Refused::Objects { limit }) => {
                        return Err(stop(StopCode::HeapExhausted, "objects", limit as u64));
                    }
                };
                self.buf_set(pointer, 1, cap)?;
                self.buf_set(pointer, 2, width)?;
                self.set(base, a, pointer);
            }
            Runtime::BufLen => {
                let pointer = self.get(base, a);
                let n = self.buf_word(pointer, 0)?;
                self.set(base, a, n);
            }
            Runtime::BufCapacity => {
                let pointer = self.get(base, a);
                let n = self.buf_word(pointer, 1)?;
                self.set(base, a, n);
            }
            Runtime::BufSlot => {
                let pointer = self.get(base, a);
                let i = self.get(base, a + 1);
                let word = self.buf_elem(pointer, i)?;
                self.set(base, a, word);
            }
            Runtime::BufPush => {
                let pointer = self.get(base, a);
                let word = self.get(base, a + 1);
                let (fill, cap) = (self.buf_word(pointer, 0)?, self.buf_word(pointer, 1)?);
                let ok = fill < cap;
                if ok {
                    self.buf_elem_set(pointer, fill, word)?;
                    self.buf_set(pointer, 0, fill + 1)?;
                }
                self.set(base, a, u64::from(ok));
                self.set(base, a + 1, word);
            }
            Runtime::BufPop => {
                let pointer = self.get(base, a);
                let fill = self.buf_word(pointer, 0)?;
                if fill == 0 {
                    self.set(base, a, 0);
                    self.set(base, a + 1, 0);
                } else {
                    let word = self.buf_elem(pointer, fill - 1)?;
                    self.buf_set(pointer, 0, fill - 1)?;
                    self.set(base, a, 1);
                    self.set(base, a + 1, word);
                }
            }
            Runtime::BufGrow => {
                let pointer = self.get(base, a);
                let want = self.get(base, a + 1);
                let fill = self.buf_word(pointer, 0)?;
                let cap = self.buf_word(pointer, 1)?;
                // A capacity below the fill mark is raised to it, so no element moves.
                let new = want.max(fill);
                if new > cap {
                    let width = self.buf_word(pointer, 2)?;
                    let size = buf_bytes(new, width).ok_or_else(|| {
                        stop(StopCode::HeapExhausted, "object bytes", u64::from(u32::MAX))
                    })?;
                    let slot = self.buf_object(pointer)?;
                    match self.heap.resize(slot, size as u32) {
                        Ok(()) => {}
                        Err(Refused::Bytes { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "heap bytes", limit));
                        }
                        Err(Refused::Size { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "object bytes", limit));
                        }
                        Err(Refused::Objects { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "objects", limit as u64));
                        }
                    }
                    self.buf_set(pointer, 1, new)?;
                }
            }
            Runtime::BufDelete => {
                let pointer = self.get(base, a);
                let fill = self.buf_word(pointer, 0)?;
                if fill == 0 {
                    let slot = self.buf_object(pointer)?;
                    if self.heap.release(slot) == Some(true) {
                        self.heap.free(slot);
                    }
                    self.set(base, a, 1);
                } else {
                    self.set(base, a, 0);
                }
            }
            Runtime::SliceSwap => {
                // A slice is its buffer, first slot and length. Both indices must be in range.
                let (buffer, start, len) = (
                    self.get(base, a),
                    self.get(base, a + 1),
                    self.get(base, a + 2),
                );
                let (i, j) = (self.get(base, a + 3), self.get(base, a + 4));
                let ok = i < len && j < len;
                if ok {
                    let (x, y) = (start + i, start + j);
                    let (wx, wy) = (self.buf_elem(buffer, x)?, self.buf_elem(buffer, y)?);
                    self.buf_elem_set(buffer, x, wy)?;
                    self.buf_elem_set(buffer, y, wx)?;
                }
                self.set(base, a, u64::from(ok));
            }
            Runtime::SliceCopy => {
                // Copies the words of the source slice into the target, when the lengths agree.
                let (from, from_start, from_len) = (
                    self.get(base, a),
                    self.get(base, a + 1),
                    self.get(base, a + 2),
                );
                let (to, to_start, to_len) = (
                    self.get(base, a + 3),
                    self.get(base, a + 4),
                    self.get(base, a + 5),
                );
                let ok = from_len == to_len;
                if ok {
                    // The words are read before any is written, since the slices may overlap.
                    let mut words = Vec::with_capacity(from_len as usize);
                    for k in 0..from_len {
                        words.push(self.buf_elem(from, from_start + k)?);
                    }
                    for (k, word) in words.into_iter().enumerate() {
                        self.buf_elem_set(to, to_start + k as u64, word)?;
                    }
                }
                self.set(base, a, u64::from(ok));
            }
            Runtime::BytesCompare => {
                // Compares the elements of two slices in order, as unsigned values, and then their lengths.
                let (x, xs, xl) = (
                    self.get(base, a),
                    self.get(base, a + 1),
                    self.get(base, a + 2),
                );
                let (y, ys, yl) = (
                    self.get(base, a + 3),
                    self.get(base, a + 4),
                    self.get(base, a + 5),
                );
                let mut order = std::cmp::Ordering::Equal;
                for k in 0..xl.min(yl) {
                    let (p, q) = (self.buf_elem(x, xs + k)?, self.buf_elem(y, ys + k)?);
                    if p != q {
                        order = p.cmp(&q);
                        break;
                    }
                }
                if order == std::cmp::Ordering::Equal {
                    order = xl.cmp(&yl);
                }
                self.set(base, a, order as i64 as u64);
            }
            Runtime::IntAdd
            | Runtime::IntSub
            | Runtime::IntMul
            | Runtime::IntDiv
            | Runtime::IntRem => {
                let x = self.get(base, a);
                let y = self.get(base, a + 1);
                let fast = match runtime {
                    Runtime::IntAdd => eval::add_i63(x, y),
                    Runtime::IntSub => eval::sub_i63(x, y),
                    Runtime::IntMul => eval::mul_i63(x, y),
                    Runtime::IntDiv => eval::div_i63(x, y),
                    Runtime::IntRem => eval::rem_i63(x, y),
                    _ => unreachable!(),
                };
                if let Some(word) = fast {
                    self.set(base, a, word);
                } else {
                    self.int_bin_slow(base, a, runtime, x, y)?;
                }
            }
            Runtime::IntNeg => {
                let x = self.get(base, a);
                if let Some(word) = eval::neg_i63(x) {
                    self.set(base, a, word);
                } else {
                    self.int_neg_slow(base, a, x)?;
                }
            }
            Runtime::IntEq | Runtime::IntLt | Runtime::IntLe => {
                let x = self.get(base, a);
                let y = self.get(base, a + 1);
                let fast = match runtime {
                    Runtime::IntEq => eval::eq_i63(x, y),
                    Runtime::IntLt => eval::lt_i63(x, y),
                    Runtime::IntLe => eval::le_i63(x, y),
                    _ => unreachable!(),
                };
                if let Some(word) = fast {
                    self.set(base, a, word);
                } else {
                    self.int_cmp_slow(base, a, runtime, x, y)?;
                }
            }
            Runtime::IntFromI64 => {
                let raw = self.get(base, a) as i64;
                let out = match eval::tag_i63(raw) {
                    Some(word) => word,
                    None => {
                        let big = iona_bc::bigint::BigInt::from_i64(raw);
                        match self.heap.encode_int(&big) {
                            Ok(word) => word,
                            Err(Refused::Bytes { limit }) => {
                                return Err(stop(StopCode::HeapExhausted, "heap bytes", limit));
                            }
                            Err(Refused::Size { limit }) => {
                                return Err(stop(StopCode::HeapExhausted, "object bytes", limit));
                            }
                            Err(Refused::Objects { limit }) => {
                                return Err(stop(StopCode::HeapExhausted, "objects", limit as u64));
                            }
                        }
                    }
                };
                self.set(base, a, out);
            }
            Runtime::IntToByte => {
                let x = self.get(base, a);
                let byte = match eval::untag_i63(x) {
                    Some(n) => (n & 0xff) as u64,
                    None => {
                        let bx = self
                            .heap
                            .decode_int(x)
                            .ok_or_else(|| internal("invalid tagged Int operand"))?;
                        u64::from(bx.low_byte())
                    }
                };
                self.set(base, a, byte);
            }
            Runtime::IntToI64 => {
                let x = self.get(base, a);
                match eval::untag_i63(x) {
                    Some(n) => {
                        self.set(base, a, 1);
                        self.set(base, a + 1, n as u64);
                    }
                    None => {
                        let bx = self
                            .heap
                            .decode_int(x)
                            .ok_or_else(|| internal("invalid tagged Int operand"))?;
                        match bx.to_i64() {
                            Some(n) => {
                                self.set(base, a, 1);
                                self.set(base, a + 1, n as u64);
                            }
                            None => {
                                self.set(base, a, 0);
                                self.set(base, a + 1, 0);
                            }
                        }
                    }
                }
            }
            Runtime::IntClampLen => {
                let x = self.get(base, a);
                let len = self.get(base, a + 1) as i64;
                let clamped = match eval::untag_i63(x) {
                    Some(n) => n.max(0).min(len),
                    None => {
                        let bx = self
                            .heap
                            .decode_int(x)
                            .ok_or_else(|| internal("invalid tagged Int operand"))?;
                        if bx.is_negative() { 0 } else { len }
                    }
                };
                self.set(base, a, clamped as u64);
            }
            Runtime::IntRetain => {
                let x = self.get(base, a);
                if !self.heap.retain_int(x) {
                    return Err(Fault::CountOverflow.into());
                }
            }
            Runtime::IntRelease => {
                let x = self.get(base, a);
                self.heap.release_int(x).ok_or(Access::Dropped)?;
            }
            Runtime::IntToBytes => {
                let x = self.get(base, a);
                let text = match eval::untag_i63(x) {
                    Some(n) => n.to_string(),
                    None => self
                        .heap
                        .decode_int(x)
                        .ok_or_else(|| internal("invalid tagged Int operand"))?
                        .to_string(),
                };
                let raw = text.as_bytes();
                let buf_len = raw.len() as u64;
                let buf_size = buf_bytes(buf_len, 1).ok_or_else(|| {
                    stop(StopCode::HeapExhausted, "object bytes", u64::from(u32::MAX))
                })?;
                let buf_ptr = self.alloc_host_obj(BUFFER_LAYOUT, buf_size as u32)?;
                {
                    let slot = self.heap.resolve(buf_ptr).ok_or(Access::Dropped)?;
                    let bytes = &mut self.heap.object_mut(slot).bytes;
                    bytes[0..8].copy_from_slice(&buf_len.to_le_bytes());
                    bytes[8..16].copy_from_slice(&buf_len.to_le_bytes());
                    bytes[16..24].copy_from_slice(&1u64.to_le_bytes());
                    let start = BUFFER_HEADER_BYTES as usize;
                    bytes[start..start + raw.len()].copy_from_slice(raw);
                }
                self.set(base, a, buf_ptr);
            }
            Runtime::IntToU64 => {
                let x = self.get(base, a);
                let out = match eval::untag_i63(x) {
                    Some(n) => n as u64,
                    None => {
                        let bx = self
                            .heap
                            .decode_int(x)
                            .ok_or_else(|| internal("invalid tagged Int operand"))?;
                        bx.low_u64()
                    }
                };
                self.set(base, a, out);
            }
            Runtime::IntFromU64 => {
                let raw = self.get(base, a);
                let out = if raw <= (iona_bc::bigint::I63_MAX as u64) {
                    eval::tag_i63(raw as i64).expect("raw <= I63_MAX fits in tagged i63")
                } else {
                    let big = iona_bc::bigint::BigInt::from_u64(raw);
                    match self.heap.encode_int(&big) {
                        Ok(word) => word,
                        Err(Refused::Bytes { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "heap bytes", limit));
                        }
                        Err(Refused::Size { limit }) => {
                            return Err(stop(StopCode::HeapExhausted, "object bytes", limit));
                        }
                        Err(Refused::Objects { limit }) => {
                            return Err(stop(
                                StopCode::HeapExhausted,
                                "heap objects",
                                limit as u64,
                            ));
                        }
                    }
                };
                self.set(base, a, out);
            }
            Runtime::U64FoldMul => {
                let x = self.get(base, a);
                let y = self.get(base, a + 1);
                let p = u128::from(x) * u128::from(y);
                self.set(base, a, (p as u64) ^ ((p >> 64) as u64));
            }
            Runtime::BufAt => {
                // A reference to the element at an index below the fill mark: the element's word
                // inside the buffer's object, so a load or store through it is checked like any
                // field's. An index outside the full slots is no element.
                let pointer = self.get(base, a);
                let index = self.get(base, a + 1);
                let fill = self.buf_word(pointer, 0)?;
                let width = self.buf_word(pointer, 2)?;
                let element = (index < fill)
                    .then(|| {
                        let at = BUFFER_HEADER_BYTES
                            + index * width
                            + u64::from(pointer::offset(pointer));
                        pointer::with_offset(pointer, at)
                    })
                    .flatten();
                self.set(base, a, u64::from(element.is_some()));
                self.set(base, a + 1, element.unwrap_or(0));
            }
            Runtime::ChanSpawn => {
                let raw = self.get(base, a);
                let handle = usize::try_from(raw).map_err(|_| Fault::BadCall { value: raw })?;
                let (callee, caps) = match self.closures.get(handle) {
                    Some((callee, caps)) => (*callee, caps.clone()),
                    None => return Err(Fault::BadCall { value: raw }.into()),
                };
                let channels = self.ensure_channels();
                let chan_id = channels.create();
                let parent_end = encode_chan(chan_id, 0);
                let child_end = encode_chan(chan_id, 1);
                let _ = self.shared.get_or_insert_with(|| {
                    Arc::new(SharedStore::new(
                        self.limits.heap_bytes,
                        self.limits.objects,
                    ))
                });
                self.pending_spawns.push((callee, caps, child_end));
                self.set(base, a, parent_end);
            }
            Runtime::ChanSend => {
                let ch_word = self.get(base, a);
                let val_word = self.get(base, a + 1);
                let (chan_id, _end) = decode_chan(ch_word);
                let channels = self.ensure_channels();
                let msg = ChanMsg::Value(TransferItem::Word(val_word));
                match channels.try_send(chan_id, msg, Some(self.task_id)) {
                    SendOutcome::Sent { wake } => {
                        if let Some(w) = wake {
                            self.pending_wakes.push(w);
                        }
                        self.set(base, a, ch_word);
                    }
                    SendOutcome::Full => return Err(Halt::Park),
                    SendOutcome::Closed => return Err(Fault::Deadlock.into()),
                }
            }
            Runtime::ChanRecv => {
                let ch_word = self.get(base, a);
                let (chan_id, _end) = decode_chan(ch_word);
                let channels = self.ensure_channels();
                match channels.try_recv(chan_id, Some(self.task_id)) {
                    RecvOutcome::Received { msg, wake } => {
                        if let Some(w) = wake {
                            self.pending_wakes.push(w);
                        }
                        let val_word = match msg {
                            ChanMsg::Value(TransferItem::Word(w)) => w,
                            ChanMsg::Value(TransferItem::Owned { layout, bytes }) => {
                                self.heap.adopt_bytes(layout, bytes).map_err(|_| {
                                    stop(
                                        StopCode::HeapExhausted,
                                        "heap bytes",
                                        self.limits.heap_bytes,
                                    )
                                })?
                            }
                            ChanMsg::Choice(tag) => u64::from(tag),
                        };
                        self.set(base, a, val_word);
                        self.set(base, a + 1, ch_word);
                    }
                    RecvOutcome::Empty => return Err(Halt::Park),
                    RecvOutcome::Closed => return Err(Fault::Deadlock.into()),
                }
            }
            Runtime::ChanChoose => {
                let ch_word = self.get(base, a);
                let tag = self.get(base, a + 1) as u32;
                let (chan_id, _end) = decode_chan(ch_word);
                let channels = self.ensure_channels();
                match channels.try_send(chan_id, ChanMsg::Choice(tag), Some(self.task_id)) {
                    SendOutcome::Sent { wake } => {
                        if let Some(w) = wake {
                            self.pending_wakes.push(w);
                        }
                        self.set(base, a, ch_word);
                    }
                    SendOutcome::Full => return Err(Halt::Park),
                    SendOutcome::Closed => return Err(Fault::Deadlock.into()),
                }
            }
            Runtime::ChanOffer => {
                let ch_word = self.get(base, a);
                let (chan_id, _end) = decode_chan(ch_word);
                let channels = self.ensure_channels();
                match channels.try_recv(chan_id, Some(self.task_id)) {
                    RecvOutcome::Received { msg, wake } => {
                        if let Some(w) = wake {
                            self.pending_wakes.push(w);
                        }
                        let tag = match msg {
                            ChanMsg::Choice(tag) => u64::from(tag),
                            ChanMsg::Value(TransferItem::Word(w)) => w,
                            ChanMsg::Value(TransferItem::Owned { .. }) => {
                                return Err(internal("expected choice tag on offer channel"));
                            }
                        };
                        self.set(base, a, tag);
                        self.set(base, a + 1, ch_word);
                    }
                    RecvOutcome::Empty => return Err(Halt::Park),
                    RecvOutcome::Closed => return Err(Fault::Deadlock.into()),
                }
            }
            Runtime::ChanClose => {
                let ch_word = self.get(base, a);
                let (chan_id, end) = decode_chan(ch_word);
                if let Some(channels) = &self.channels {
                    let (wakes, _leftover) = channels.close_end(chan_id, end);
                    self.pending_wakes.extend(wakes);
                }
            }
            Runtime::TimerNew => {
                let ms_word = self.get(base, a);
                let ms = eval::untag_i63(ms_word).unwrap_or(0).max(0) as u64;
                let channels = self.ensure_channels();
                let timers = self
                    .timers
                    .get_or_insert_with(|| Arc::new(TimerQueue::new()))
                    .clone();
                let chan_id = channels.create_with_capacity(1);
                timers.schedule(
                    Instant::now() + Duration::from_millis(ms),
                    self.task_id,
                    Some(chan_id),
                    None,
                );
                self.set(base, a, encode_chan(chan_id, 0));
            }
            Runtime::ChanSelect => {
                let list_ptr = self.get(base, a);
                let count = self.get(base, a + 1) as usize;
                let mut chan_ids = Vec::with_capacity(count);
                let mut chan_words = Vec::with_capacity(count);
                for i in 0..count {
                    let place = self.locate(list_ptr, i as u64, 8)?;
                    let word = match place {
                        Place::Object { slot, at } => {
                            let bytes = &self.heap.object(slot).bytes;
                            read_le(&bytes[at..at + 8])
                        }
                        Place::Slots { at } => read_le(&self.slots[at..at + 8]),
                    };
                    let (cid, _end) = decode_chan(word);
                    chan_ids.push(cid);
                    chan_words.push(word);
                }
                let channels = self.ensure_channels();
                match channels.prepare_select(&chan_ids, self.task_id) {
                    Ok(idx) => {
                        let cid = chan_ids[idx];
                        let ch_word = chan_words[idx];
                        match channels.try_recv(cid, Some(self.task_id)) {
                            RecvOutcome::Received { msg, wake } => {
                                if let Some(w) = wake {
                                    self.pending_wakes.push(w);
                                }
                                let val_word = match msg {
                                    ChanMsg::Value(TransferItem::Word(w)) => w,
                                    ChanMsg::Value(TransferItem::Owned { layout, bytes }) => {
                                        self.heap.adopt_bytes(layout, bytes).map_err(|_| {
                                            stop(
                                                StopCode::HeapExhausted,
                                                "heap bytes",
                                                self.limits.heap_bytes,
                                            )
                                        })?
                                    }
                                    ChanMsg::Choice(tag) => u64::from(tag),
                                };
                                self.set(base, a, idx as u64);
                                self.set(base, a + 1, val_word);
                                self.set(base, a + 2, ch_word);
                            }
                            RecvOutcome::Empty => return Err(Halt::Park),
                            RecvOutcome::Closed => return Err(Fault::Deadlock.into()),
                        }
                    }
                    Err(_wait) => return Err(Halt::Park),
                }
            }
        }
        Ok(())
    }

    /// Single-lookup fast path for `Runtime::BufPush`. Returns `Ok(false)` to fall back to the
    /// slow path when an element offset would overflow or go out of bounds so error reporting
    /// matches `locate` verbatim.
    #[inline]
    fn buf_push_fast(&mut self, base: usize, a: u8) -> Result<bool, Halt> {
        let pointer = self.get(base, a);
        let word = self.get(base, a + 1);
        let (slot, at) = match self.locate(pointer, 0, BUFFER_HEADER_BYTES as usize)? {
            Place::Object { slot, at } => (slot, at),
            Place::Slots { .. } => return Err(internal("a buffer is not a heap object")),
        };
        let bytes = &mut self.heap.object_mut(slot).bytes;
        let fill = read_le(&bytes[at..at + 8]);
        let cap = read_le(&bytes[at + 8..at + 16]);
        let width = read_le(&bytes[at + 16..at + 24]);
        if fill < cap {
            if !(1..=8).contains(&width) {
                return Ok(false);
            }
            let Some(byte_off) = fill
                .checked_mul(width)
                .and_then(|d| d.checked_add(BUFFER_HEADER_BYTES))
                .and_then(|d| (at as u64).checked_add(d))
            else {
                return Ok(false);
            };
            let w = width as usize;
            let start = byte_off as usize;
            let Some(end) = start.checked_add(w) else {
                return Ok(false);
            };
            if end > bytes.len() {
                return Ok(false);
            }
            let encoded = le_bytes(word, w);
            bytes[start..end].copy_from_slice(&encoded[..w]);
            bytes[at..at + 8].copy_from_slice(&(fill + 1).to_le_bytes());
            self.set(base, a, 1);
        } else {
            self.set(base, a, 0);
        }
        self.set(base, a + 1, word);
        Ok(true)
    }

    /// Single-lookup fast path for `Runtime::BufAt`.
    #[inline]
    fn buf_at_fast(&mut self, base: usize, a: u8) -> Result<(), Halt> {
        let pointer = self.get(base, a);
        let index = self.get(base, a + 1);
        let (slot, at) = match self.locate(pointer, 0, BUFFER_HEADER_BYTES as usize)? {
            Place::Object { slot, at } => (slot, at),
            Place::Slots { .. } => return Err(internal("a buffer is not a heap object")),
        };
        let bytes = &self.heap.object(slot).bytes;
        let fill = read_le(&bytes[at..at + 8]);
        let width = read_le(&bytes[at + 16..at + 24]);
        let element = (index < fill)
            .then(|| {
                let elem_at = BUFFER_HEADER_BYTES
                    + index.checked_mul(width)?
                    + u64::from(pointer::offset(pointer));
                pointer::with_offset(pointer, elem_at)
            })
            .flatten();
        self.set(base, a, u64::from(element.is_some()));
        self.set(base, a + 1, element.unwrap_or(0));
        Ok(())
    }

    /// The heap slot of a buffer's object, which a buffer always is.
    fn buf_object(&self, pointer: u64) -> Result<usize, Halt> {
        match self.locate(pointer, 0, 8)? {
            Place::Object { slot, .. } => Ok(slot),
            Place::Slots { .. } => Err(internal("a buffer is not a heap object")),
        }
    }

    /// The word at index `index` of a buffer's object: the header words, then the elements.
    fn buf_word(&self, pointer: u64, index: u64) -> Result<u64, Halt> {
        match self.locate(pointer, index, 8)? {
            Place::Object { slot, at } => Ok(read_le(&self.heap.object(slot).bytes[at..at + 8])),
            Place::Slots { .. } => Err(internal("a buffer is not a heap object")),
        }
    }

    /// Reads element `index` of a buffer's object: its width in bytes, from the header, at the element's
    /// place. The value is zero-extended, so a byte reads as the byte.
    fn buf_elem(&self, pointer: u64, index: u64) -> Result<u64, Halt> {
        let width = self.buf_word(pointer, 2)?;
        match self.locate(pointer, elem_index(width, index)?, width as usize)? {
            Place::Object { slot, at } => Ok(read_le(
                &self.heap.object(slot).bytes[at..at + width as usize],
            )),
            Place::Slots { .. } => Err(internal("a buffer is not a heap object")),
        }
    }

    /// Stores `value` at element `index` of a buffer's object, in the element's width.
    fn buf_elem_set(&mut self, pointer: u64, index: u64, value: u64) -> Result<(), Halt> {
        let width = self.buf_word(pointer, 2)?;
        match self.locate(pointer, elem_index(width, index)?, width as usize)? {
            Place::Object { slot, at } => {
                let bytes = le_bytes(value, width as usize);
                self.heap.object_mut(slot).bytes[at..at + width as usize]
                    .copy_from_slice(&bytes[..width as usize]);
                Ok(())
            }
            Place::Slots { .. } => Err(internal("a buffer is not a heap object")),
        }
    }

    /// Stores a word at index `index` of a buffer's object.
    fn buf_set(&mut self, pointer: u64, index: u64, value: u64) -> Result<(), Halt> {
        match self.locate(pointer, index, 8)? {
            Place::Object { slot, at } => {
                self.heap.object_mut(slot).bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
                Ok(())
            }
            Place::Slots { .. } => Err(internal("a buffer is not a heap object")),
        }
    }

    #[cold]
    #[inline(never)]
    fn int_bin_slow(
        &mut self,
        base: usize,
        a: u8,
        runtime: Runtime,
        x: u64,
        y: u64,
    ) -> Result<(), Halt> {
        let bx = self
            .heap
            .decode_int(x)
            .ok_or_else(|| internal("invalid tagged Int operand"))?;
        let by = self
            .heap
            .decode_int(y)
            .ok_or_else(|| internal("invalid tagged Int operand"))?;
        let res = match runtime {
            Runtime::IntAdd => bx.add(&by),
            Runtime::IntSub => bx.sub(&by),
            Runtime::IntMul => bx.mul(&by),
            Runtime::IntDiv => match bx.div_rem(&by) {
                Some((q, _)) => q,
                None => iona_bc::bigint::BigInt::zero(),
            },
            Runtime::IntRem => match bx.div_rem(&by) {
                Some((_, r)) => r,
                None => bx,
            },
            _ => unreachable!(),
        };
        self.heap
            .release_int(x)
            .ok_or_else(|| internal("invalid tagged Int release"))?;
        self.heap
            .release_int(y)
            .ok_or_else(|| internal("invalid tagged Int release"))?;
        let word = self.encode_bigint(&res)?;
        self.set(base, a, word);
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn int_neg_slow(&mut self, base: usize, a: u8, x: u64) -> Result<(), Halt> {
        let bx = self
            .heap
            .decode_int(x)
            .ok_or_else(|| internal("invalid tagged Int operand"))?;
        let res = bx.negate();
        self.heap
            .release_int(x)
            .ok_or_else(|| internal("invalid tagged Int release"))?;
        let word = self.encode_bigint(&res)?;
        self.set(base, a, word);
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn int_cmp_slow(
        &mut self,
        base: usize,
        a: u8,
        runtime: Runtime,
        x: u64,
        y: u64,
    ) -> Result<(), Halt> {
        let bx = self
            .heap
            .decode_int(x)
            .ok_or_else(|| internal("invalid tagged Int operand"))?;
        let by = self
            .heap
            .decode_int(y)
            .ok_or_else(|| internal("invalid tagged Int operand"))?;
        let out = match runtime {
            Runtime::IntEq => u64::from(bx == by),
            Runtime::IntLt => u64::from(bx < by),
            Runtime::IntLe => u64::from(bx <= by),
            _ => unreachable!(),
        };
        self.set(base, a, out);
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn int_retain_slow(&mut self, x: u64) -> Result<(), Halt> {
        if !self.heap.retain_int(x) {
            return Err(Fault::CountOverflow.into());
        }
        Ok(())
    }

    #[cold]
    #[inline(never)]
    fn int_release_slow(&mut self, x: u64) -> Result<(), Halt> {
        self.heap.release_int(x).ok_or(Access::Dropped)?;
        Ok(())
    }

    fn encode_bigint(&mut self, value: &iona_bc::bigint::BigInt) -> Result<u64, Halt> {
        match self.heap.encode_int(value) {
            Ok(word) => Ok(word),
            Err(Refused::Bytes { limit }) => {
                Err(stop(StopCode::HeapExhausted, "heap bytes", limit))
            }
            Err(Refused::Size { limit }) => {
                Err(stop(StopCode::HeapExhausted, "object bytes", limit))
            }
            Err(Refused::Objects { limit }) => {
                Err(stop(StopCode::HeapExhausted, "objects", limit as u64))
            }
        }
    }

    fn ensure_channels(&mut self) -> Arc<ChannelRegistry> {
        self.channels
            .get_or_insert_with(|| Arc::new(ChannelRegistry::new(self.limits.chan_capacity)))
            .clone()
    }

    fn alloc_host_obj(&mut self, layout: u32, size: u32) -> Result<u64, Halt> {
        match self.heap.alloc(layout, size) {
            Ok(pointer) => Ok(pointer),
            Err(Refused::Bytes { limit }) => {
                Err(stop(StopCode::HeapExhausted, "heap bytes", limit))
            }
            Err(Refused::Size { limit }) => {
                Err(stop(StopCode::HeapExhausted, "object bytes", limit))
            }
            Err(Refused::Objects { limit }) => {
                Err(stop(StopCode::HeapExhausted, "objects", limit as u64))
            }
        }
    }

    fn write_host_word(&mut self, pointer: u64, offset: u32, value: u64) -> Result<(), Halt> {
        let slot = self.heap.resolve(pointer).ok_or(Access::Dropped)?;
        let at = offset as usize;
        let bytes = &mut self.heap.object_mut(slot).bytes;
        let end = at + 8;
        if end > bytes.len() {
            return Err(internal("host object write out of bounds"));
        }
        bytes[at..end].copy_from_slice(&value.to_le_bytes());
        Ok(())
    }

    fn alloc_host_ctor(
        &mut self,
        ctor: crate::program::HostCtor,
        fields: &[u64],
    ) -> Result<u64, Halt> {
        let ptr = self.alloc_host_obj(ctor.layout, ctor.size)?;
        self.write_host_word(ptr, 0, ctor.tag)?;
        for (i, &word) in fields.iter().enumerate() {
            self.write_host_word(ptr, ((i + 1) * 8) as u32, word)?;
        }
        Ok(ptr)
    }

    fn read_host_string(&mut self, arg: u64) -> Result<String, Halt> {
        let word = if pointer::index(arg) == SLOT_INDEX {
            match self.locate(arg, 0, 8)? {
                Place::Slots { at } => {
                    let mut buf = [0u8; 8];
                    buf.copy_from_slice(&self.slots[at..at + 8]);
                    u64::from_le_bytes(buf)
                }
                Place::Object { slot, at } => {
                    let mut buf = [0u8; 8];
                    buf.copy_from_slice(&self.heap.object(slot).bytes[at..at + 8]);
                    u64::from_le_bytes(buf)
                }
            }
        } else {
            arg
        };
        string_at(&mut self.heap, word, false)
            .map_err(|_| internal("host String argument is invalid"))
    }

    fn read_host_int(&self, arg: u64) -> Result<i64, Halt> {
        match eval::untag_i63(arg) {
            Some(n) => Ok(n),
            None => self
                .heap
                .decode_int(arg)
                .and_then(|b| b.to_i63())
                .ok_or_else(|| internal("host Int argument is invalid or out of range")),
        }
    }

    fn alloc_host_bytes(&mut self, raw: &[u8]) -> Result<u64, Halt> {
        let bytes_ctor = self
            .program
            .host_layouts
            .bytes
            .ok_or_else(|| internal("missing Bytes layout for host call"))?;
        let buf_len = raw.len() as u64;
        let buf_size = buf_bytes(buf_len, 1)
            .ok_or_else(|| stop(StopCode::HeapExhausted, "object bytes", u64::from(u32::MAX)))?;
        let buf_ptr = self.alloc_host_obj(BUFFER_LAYOUT, buf_size as u32)?;
        {
            let slot = self.heap.resolve(buf_ptr).ok_or(Access::Dropped)?;
            let bytes = &mut self.heap.object_mut(slot).bytes;
            bytes[0..8].copy_from_slice(&buf_len.to_le_bytes());
            bytes[8..16].copy_from_slice(&buf_len.to_le_bytes());
            bytes[16..24].copy_from_slice(&1u64.to_le_bytes());
            let start = BUFFER_HEADER_BYTES as usize;
            bytes[start..start + raw.len()].copy_from_slice(raw);
        }
        let start_word = eval::tag_i63(0).expect("0 fits in i63");
        let len_word = self.encode_bigint(&iona_bc::bigint::BigInt::from_u64(buf_len))?;
        self.alloc_host_ctor(bytes_ctor, &[buf_ptr, start_word, len_word])
    }

    fn alloc_host_string(&mut self, text: &str) -> Result<u64, Halt> {
        let string_ctor = self
            .program
            .host_layouts
            .string
            .ok_or_else(|| internal("missing String layout for host call"))?;
        let bytes_ptr = self.alloc_host_bytes(text.as_bytes())?;
        self.alloc_host_ctor(string_ctor, &[bytes_ptr])
    }

    fn alloc_host_vec(&mut self, elems: &[u64]) -> Result<u64, Halt> {
        let vec_ctor = self
            .program
            .host_layouts
            .vec
            .ok_or_else(|| internal("missing Vec layout for host call"))?;
        let len = elems.len() as u64;
        let buf_size = buf_bytes(len, 8)
            .ok_or_else(|| stop(StopCode::HeapExhausted, "object bytes", u64::from(u32::MAX)))?;
        let buf_ptr = self.alloc_host_obj(BUFFER_LAYOUT, buf_size as u32)?;
        {
            let slot = self.heap.resolve(buf_ptr).ok_or(Access::Dropped)?;
            let bytes = &mut self.heap.object_mut(slot).bytes;
            bytes[0..8].copy_from_slice(&len.to_le_bytes());
            bytes[8..16].copy_from_slice(&len.to_le_bytes());
            bytes[16..24].copy_from_slice(&8u64.to_le_bytes());
            let mut at = BUFFER_HEADER_BYTES as usize;
            for &elem in elems {
                bytes[at..at + 8].copy_from_slice(&elem.to_le_bytes());
                at += 8;
            }
        }
        self.alloc_host_ctor(vec_ctor, &[buf_ptr])
    }

    fn alloc_host_string_vec(&mut self, items: Vec<String>) -> Result<u64, Halt> {
        let mut words = Vec::with_capacity(items.len());
        for item in items {
            words.push(self.alloc_host_string(&item)?);
        }
        self.alloc_host_vec(&words)
    }

    fn alloc_host_file_meta(&mut self, meta: FileMeta) -> Result<u64, Halt> {
        let ctor = self
            .program
            .host_layouts
            .file_meta
            .ok_or_else(|| internal("missing FileMeta layout for host call"))?;
        let size_word = self.encode_bigint(&iona_bc::bigint::BigInt::from_u64(meta.size))?;
        let is_dir = u64::from(meta.is_dir);
        let is_file = u64::from(meta.is_file);
        self.alloc_host_ctor(ctor, &[size_word, is_dir, is_file])
    }

    fn alloc_host_io_error(&mut self, err: HostError) -> Result<u64, Halt> {
        let layouts = self.program.host_layouts;
        let (slot, msg): (usize, Option<String>) = match err {
            HostError::NotFound => (0, None),
            HostError::PermissionDenied => (1, None),
            HostError::AlreadyExists => (2, None),
            HostError::InvalidUtf8 => (3, None),
            HostError::UnexpectedEof => (4, None),
            HostError::UnsupportedPlatform(os) => (5, Some(format!("unsupported platform: {os}"))),
            HostError::Other(msg) => (5, Some(msg)),
        };
        let ctor = layouts.io_error[slot]
            .ok_or_else(|| internal("missing IoError layout for host error"))?;
        if !layouts.io_error_is_heap {
            return Ok(ctor.tag);
        }
        match msg {
            Some(msg) => {
                let msg_ptr = self.alloc_host_string(&msg)?;
                self.alloc_host_ctor(ctor, &[msg_ptr])
            }
            None => self.alloc_host_ctor(ctor, &[]),
        }
    }

    fn alloc_host_option(&mut self, value: Option<u64>) -> Result<u64, Halt> {
        let layouts = self.program.host_layouts;
        match value {
            Some(word) => {
                let ctor = layouts
                    .option_some
                    .ok_or_else(|| internal("missing Option::Some layout for host call"))?;
                self.alloc_host_ctor(ctor, &[word])
            }
            None => {
                let ctor = layouts
                    .option_none
                    .ok_or_else(|| internal("missing Option::None layout for host call"))?;
                self.alloc_host_ctor(ctor, &[])
            }
        }
    }

    fn alloc_host_result(&mut self, value: Result<u64, HostError>) -> Result<u64, Halt> {
        let layouts = self.program.host_layouts;
        match value {
            Ok(word) => {
                let ctor = layouts
                    .result_ok
                    .ok_or_else(|| internal("missing Result::Ok layout for host call"))?;
                self.alloc_host_ctor(ctor, &[word])
            }
            Err(err) => {
                let err_val = self.alloc_host_io_error(err)?;
                let ctor = layouts
                    .result_err
                    .ok_or_else(|| internal("missing Result::Err layout for host call"))?;
                self.alloc_host_ctor(ctor, &[err_val])
            }
        }
    }

    /// Dispatches a host call to the attached default [`HostBackend`], if present.
    /// Returns `Ok(true)` if handled, `Ok(false)` to fall through to `Fault::NoProvider`.
    fn host_call_default(
        &mut self,
        base: usize,
        a: u8,
        resource: u32,
        op: u32,
    ) -> Result<bool, Halt> {
        let Some(host_op) = self.program.host_op(resource, op) else {
            return Ok(false);
        };
        if self.host.is_none() {
            return Ok(false);
        }
        let arg0 = self.get(base, a);
        let out = match host_op {
            HostOp::ConsoleReadLine => {
                let res = self.host.as_mut().expect("checked").console_read_line();
                let mapped = match res {
                    Ok(line) => Ok(self.alloc_host_string(&line)?),
                    Err(err) => Err(err),
                };
                self.alloc_host_result(mapped)?
            }
            HostOp::ConsoleWrite => {
                let text = self.read_host_string(arg0)?;
                let res = self.host.as_mut().expect("checked").console_write(&text);
                self.alloc_host_result(res.map(|()| 0))?
            }
            HostOp::ConsoleWriteLine => {
                let text = self.read_host_string(arg0)?;
                let res = self
                    .host
                    .as_mut()
                    .expect("checked")
                    .console_write_line(&text);
                self.alloc_host_result(res.map(|()| 0))?
            }
            HostOp::FileRead => {
                let path = self.read_host_string(arg0)?;
                let res = self.host.as_mut().expect("checked").file_read(&path);
                let mapped = match res {
                    Ok(content) => Ok(self.alloc_host_string(&content)?),
                    Err(err) => Err(err),
                };
                self.alloc_host_result(mapped)?
            }
            HostOp::FileWrite => {
                let path = self.read_host_string(arg0)?;
                let content = self.read_host_string(self.get(base, a + 1))?;
                let res = self
                    .host
                    .as_mut()
                    .expect("checked")
                    .file_write(&path, &content);
                self.alloc_host_result(res.map(|()| 0))?
            }
            HostOp::FileList => {
                let path = self.read_host_string(arg0)?;
                let res = self.host.as_mut().expect("checked").file_list(&path);
                let mapped = match res {
                    Ok(entries) => Ok(self.alloc_host_string_vec(entries)?),
                    Err(err) => Err(err),
                };
                self.alloc_host_result(mapped)?
            }
            HostOp::FileMetadata => {
                let path = self.read_host_string(arg0)?;
                let res = self.host.as_mut().expect("checked").file_metadata(&path);
                let mapped = match res {
                    Ok(meta) => Ok(self.alloc_host_file_meta(meta)?),
                    Err(err) => Err(err),
                };
                self.alloc_host_result(mapped)?
            }
            HostOp::EnvGet => {
                let key = self.read_host_string(arg0)?;
                let val = self.host.as_mut().expect("checked").env_get(&key);
                let mapped = match val {
                    Some(v) => Some(self.alloc_host_string(&v)?),
                    None => None,
                };
                self.alloc_host_option(mapped)?
            }
            HostOp::EnvArgs => {
                let args = self.host.as_mut().expect("checked").env_args();
                self.alloc_host_string_vec(args)?
            }
            HostOp::RandU64 => self
                .host
                .as_mut()
                .expect("checked")
                .rand_u64()
                .map_err(|_| internal("rand.u64 failed on host backend"))?,
            HostOp::RandBytes => {
                let len = self.read_host_int(arg0)?.max(0) as usize;
                let res = self.host.as_mut().expect("checked").rand_bytes(len);
                let mapped = match res {
                    Ok(bytes) => Ok(self.alloc_host_bytes(&bytes)?),
                    Err(err) => Err(err),
                };
                self.alloc_host_result(mapped)?
            }
        };
        self.set(base, a, out);
        Ok(true)
    }
}

/// The bytes of a buffer's object for `cap` elements of `width` bytes, if they fit in an object.
fn buf_bytes(cap: u64, width: u64) -> Option<u64> {
    cap.checked_mul(width)?
        .checked_add(BUFFER_HEADER_BYTES)
        .filter(|&bytes| bytes <= u64::from(u32::MAX))
}

/// The index, in units of `width` bytes, of element `index` of a buffer whose elements are `width`
/// bytes wide: the header's bytes come first, so the index counts from the header's end.
fn elem_index(width: u64, index: u64) -> Result<u64, Halt> {
    (BUFFER_HEADER_BYTES / width)
        .checked_add(index)
        .ok_or_else(|| Access::OffsetRange.into())
}
