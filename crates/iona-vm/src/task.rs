//! First-class task state: plain, movable execution state for green threads.
//!
//! A [`Task`] owns its register stack, slot stack, frame stack, dynamic host provider stack,
//! frame serial counter, step budget, and cooperative yield quantum. It holds **no** references
//! to any worker or arena, so a runnable or parked task can be stolen and resumed by any OS worker
//! thread in the scheduler.

use crate::report::{Fault, Stop};

/// Dense identifier of a task inside a scheduler invocation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TaskId(pub u32);

/// Why a task is parked and cannot run until woken.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParkReason {
    /// Waiting to send onto a full bounded channel.
    ChanSend(u32),
    /// Waiting to receive or offer from an empty channel.
    ChanRecv(u32),
    /// Waiting on any of several channels or timer deadlines (`select`).
    Select { wait_id: u32 },
    /// Sleeping until a one-shot timer fires.
    Timer(u64),
}

/// Lifecycle state of a task.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TaskState {
    Runnable,
    Running,
    Parked(ParkReason),
    Finished,
}

/// One active call frame belonging to a [`Task`].
#[derive(Clone, Copy, Debug)]
pub struct TaskFrame {
    pub function: u32,
    /// Index of the instruction to run next in the verified code.
    pub pc: u32,
    /// First register of the frame in `Task::regs`.
    pub base: usize,
    /// First byte of the frame's slot area in `Task::slots`.
    pub slot_base: usize,
    /// Frame serial stamped into stack-slot pointers; changes on entry and tail call.
    pub serial: u8,
    /// Object being dropped by this frame, freed when the frame returns.
    pub release: Option<u64>,
}

/// One active dynamic host resource provider installed by `pushprov`.
#[derive(Clone, Copy, Debug)]
pub struct TaskProvider {
    pub frame_depth: usize,
    pub table: usize,
    pub value: u64,
}

/// Why a task halted early.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TaskHalt {
    Stop(Stop),
    Fault(Fault),
}

/// Movable execution state of one green task.
pub struct Task {
    pub id: TaskId,
    /// Hook for Phase B `18 (rest)` supervision boundaries (`0` = root/top-level invocation).
    pub isolate_id: u32,
    pub state: TaskState,
    pub regs: Vec<u64>,
    pub slots: Vec<u8>,
    pub frames: Vec<TaskFrame>,
    pub providers: Vec<TaskProvider>,
    pub serial: u8,
    /// Step budget remaining for this task (charged at calls, tail calls, backward jumps).
    pub budget: u64,
    /// Cooperative yield ticks remaining in the current slice.
    pub quantum: u64,
    /// Final outcome when the task finishes (`Ok(return_words)` or `Err(halt)`).
    pub outcome: Option<Result<Vec<u64>, TaskHalt>>,
}

impl Task {
    /// Creates a new runnable task initialized with `budget` and `quantum`.
    pub fn new(id: TaskId, isolate_id: u32, budget: u64, quantum: u64) -> Task {
        Task {
            id,
            isolate_id,
            state: TaskState::Runnable,
            regs: Vec::new(),
            slots: Vec::new(),
            frames: Vec::new(),
            providers: Vec::new(),
            serial: 0,
            budget,
            quantum,
            outcome: None,
        }
    }

    /// Consumes one cooperative tick, returning `true` when the task's slice expired.
    #[inline]
    pub fn charge_quantum(&mut self, reset_to: u64) -> bool {
        if reset_to == 0 {
            return false;
        }
        if self.quantum <= 1 {
            self.quantum = reset_to;
            true
        } else {
            self.quantum -= 1;
            false
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn task_is_send_and_quantum_expires_deterministically() {
        fn assert_send<T: Send>() {}
        assert_send::<Task>();

        let mut task = Task::new(TaskId(0), 0, 100, 3);
        assert!(!task.charge_quantum(3));
        assert!(!task.charge_quantum(3));
        assert!(task.charge_quantum(3));
        assert_eq!(task.quantum, 3);
    }
}
