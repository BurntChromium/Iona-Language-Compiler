//! Unified M:N cooperative work-stealing scheduler (`N = 1` deterministic, `N > 1` parallel).
//!
//! Each OS worker owns:
//! - its own local [`Heap`] arena (`arena_id = worker_idx + 1`),
//! - its own [`RemoteFreeBatcher`] and inbound [`RemoteFreeQueue`],
//! - its own [`SharedCache`] for lock-free repeated reads of promoted objects,
//! - a local runnable deque (`Mutex<VecDeque<TaskId>>`) that other workers may steal from.
//!
//! Tasks are parked cooperatively with no OS signals and no function colouring. When every worker
//! is idle, tasks remain parked, and no timers are pending, the scheduler reports
//! [`Fault::Deadlock`].

use std::collections::VecDeque;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex};
use std::time::{Duration, Instant};

use crate::channel::ChannelRegistry;
use crate::heap::{Heap, HeapStats};
use crate::remote_free::{RemoteFreeBatcher, RemoteFreeQueue};
use crate::report::{Fault, Leak};
use crate::shared::{SharedCache, SharedStore};
use crate::task::{Task, TaskId, TaskState};
use crate::timer::TimerQueue;

/// Result of running one cooperative slice of a task on a worker.
pub enum StepOutcome {
    /// Task used its cooperative quantum and should be re-enqueued.
    Yield,
    /// Task parked itself on a channel, `select`, or timer (already registered in the registry/queue).
    Parked,
    /// Task finished (returned, stopped, or faulted).
    Finished,
}

/// Per-worker context passed to the task step callback.
pub struct WorkerContext<'a> {
    pub worker_idx: usize,
    pub arena: &'a mut Heap,
    pub shared: &'a SharedStore,
    pub shared_cache: &'a mut SharedCache,
    pub remote_frees: &'a mut RemoteFreeBatcher,
    pub remote_queues: &'a [RemoteFreeQueue],
    pub channels: &'a ChannelRegistry,
    pub timers: &'a TimerQueue,
    /// Newly spawned tasks queued during this step.
    pub spawned: Vec<Task>,
    /// Existing parked tasks woken during this step.
    pub woken: Vec<TaskId>,
}

impl WorkerContext<'_> {
    /// Drains any pending remotely freed slot indices into this worker's local arena.
    pub fn drain_remote_frees(&mut self) {
        let mut drained = Vec::new();
        self.remote_queues[self.worker_idx].drain_into(&mut drained);
        if !drained.is_empty() {
            self.arena.drain_remote_indices(&drained);
        }
    }

    /// Flushes all batched remote frees destined for other workers.
    pub fn flush_remote_frees(&mut self) {
        self.remote_frees.flush_all(self.remote_queues);
    }
}

/// Aggregated statistics and leaks collected after all workers terminate.
pub struct SchedulerReport {
    pub deadlock: bool,
    pub heap_stats: HeapStats,
    pub leaks: Vec<Leak>,
    pub leaked_channels: usize,
}

/// Resolves `requested` worker count (`0` means auto-detect via `available_parallelism`).
pub fn resolve_worker_count(requested: usize) -> usize {
    let raw = if requested == 0 {
        std::thread::available_parallelism()
            .map(|n| n.get())
            .unwrap_or(1)
    } else {
        requested
    };
    raw.clamp(1, crate::pointer::MAX_WORKER_ARENA as usize)
}

struct TaskTable {
    slots: Vec<Option<Task>>,
    /// Set when a wakeup arrives while the task is temporarily taken out of `slots` for stepping.
    /// Prevents lost wakeups between `ChannelRegistry::try_send` and `StepOutcome::Parked`.
    pending_wakes: Vec<bool>,
}

/// Unified M:N cooperative work-stealing scheduler.
pub struct Scheduler {
    worker_count: usize,
    pub channels: ChannelRegistry,
    pub timers: TimerQueue,
    pub shared: SharedStore,
    remote_queues: Vec<RemoteFreeQueue>,
    local_deques: Vec<Mutex<VecDeque<TaskId>>>,
    global_queue: Mutex<VecDeque<TaskId>>,
    tasks: Mutex<TaskTable>,
    parked_count: AtomicUsize,
    idle_workers: AtomicUsize,
    done: AtomicBool,
    deadlock: AtomicBool,
    wake_lock: Mutex<()>,
    wake_cv: Condvar,
    heap_byte_limit: u64,
    heap_object_limit: usize,
}

impl Scheduler {
    /// Creates a new scheduler with `worker_count` workers (`0` = auto-detect).
    pub fn new(
        worker_count: usize,
        chan_capacity: usize,
        heap_byte_limit: u64,
        heap_object_limit: usize,
    ) -> Scheduler {
        let workers = resolve_worker_count(worker_count);
        Scheduler {
            worker_count: workers,
            channels: ChannelRegistry::new(chan_capacity),
            timers: TimerQueue::new(),
            shared: SharedStore::new(heap_byte_limit, heap_object_limit),
            remote_queues: (0..workers).map(|_| RemoteFreeQueue::new()).collect(),
            local_deques: (0..workers).map(|_| Mutex::new(VecDeque::new())).collect(),
            global_queue: Mutex::new(VecDeque::new()),
            tasks: Mutex::new(TaskTable {
                slots: Vec::new(),
                pending_wakes: Vec::new(),
            }),
            parked_count: AtomicUsize::new(0),
            idle_workers: AtomicUsize::new(0),
            done: AtomicBool::new(false),
            deadlock: AtomicBool::new(false),
            wake_lock: Mutex::new(()),
            wake_cv: Condvar::new(),
            heap_byte_limit,
            heap_object_limit,
        }
    }

    /// Number of OS workers this scheduler runs.
    pub fn worker_count(&self) -> usize {
        self.worker_count
    }

    /// Registers a task and enqueues it onto the global injector queue.
    pub fn spawn(&self, task: Task) -> TaskId {
        let mut tasks = self.tasks.lock().unwrap_or_else(|e| e.into_inner());
        let id = TaskId(tasks.slots.len() as u32);
        let mut t = task;
        t.id = id;
        t.state = TaskState::Runnable;
        tasks.slots.push(Some(t));
        tasks.pending_wakes.push(false);
        drop(tasks);
        self.global_queue
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push_back(id);
        self.wake_cv.notify_one();
        id
    }

    fn take_task(&self, id: TaskId) -> Option<Task> {
        let mut tasks = self.tasks.lock().unwrap_or_else(|e| e.into_inner());
        tasks.slots.get_mut(id.0 as usize).and_then(Option::take)
    }

    fn put_task(&self, task: Task) {
        let mut tasks = self.tasks.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(slot) = tasks.slots.get_mut(task.id.0 as usize) {
            *slot = Some(task);
        }
    }

    /// Stores a task transitioning to `Parked`, returning `true` if a wakeup arrived while it was
    /// running (in which case it is stored as `Runnable` and NOT counted as parked).
    fn park_or_consume_wake(&self, mut task: Task) -> bool {
        let mut tasks = self.tasks.lock().unwrap_or_else(|e| e.into_inner());
        let idx = task.id.0 as usize;
        let woken = tasks.pending_wakes.get_mut(idx).is_some_and(std::mem::take);
        if woken {
            task.state = TaskState::Runnable;
        } else {
            if !matches!(task.state, TaskState::Parked(_)) {
                task.state = TaskState::Parked(crate::task::ParkReason::ChanRecv(0));
            }
            self.parked_count.fetch_add(1, Ordering::AcqRel);
        }
        if let Some(slot) = tasks.slots.get_mut(idx) {
            *slot = Some(task);
        }
        woken
    }

    fn push_local(&self, worker: usize, id: TaskId) {
        self.local_deques[worker]
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .push_back(id);
        self.wake_cv.notify_one();
    }

    fn push_local_yield(&self, worker: usize, id: TaskId) {
        let mut local = self.local_deques[worker]
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        if local.is_empty() {
            drop(local);
            self.global_queue
                .lock()
                .unwrap_or_else(|e| e.into_inner())
                .push_back(id);
        } else {
            local.push_front(id);
        }
        self.wake_cv.notify_one();
    }

    fn pop_local(&self, worker: usize) -> Option<TaskId> {
        // LIFO for cache locality.
        self.local_deques[worker]
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .pop_back()
    }

    fn pop_global(&self) -> Option<TaskId> {
        self.global_queue
            .lock()
            .unwrap_or_else(|e| e.into_inner())
            .pop_front()
    }

    fn steal_from_others(&self, worker: usize) -> Option<TaskId> {
        if self.worker_count <= 1 {
            return None;
        }
        for offset in 1..self.worker_count {
            let victim = (worker + offset) % self.worker_count;
            let mut deque = self.local_deques[victim]
                .lock()
                .unwrap_or_else(|e| e.into_inner());
            if let Some(stolen) = deque.pop_front() {
                return Some(stolen);
            }
        }
        None
    }

    fn drain_expired_timers(&self, worker: usize) -> bool {
        let mut expired = Vec::new();
        self.timers.drain_expired(Instant::now(), &mut expired);
        let woke_any = !expired.is_empty();
        for entry in expired {
            if let Some(chan_id) = entry.chan {
                let _ = self.channels.try_send(
                    chan_id,
                    crate::channel::ChanMsg::Value(crate::channel::TransferItem::Word(0)),
                    None,
                );
            }
            self.wake_task(worker, entry.task);
        }
        woke_any
    }

    fn wake_task(&self, worker: usize, id: TaskId) {
        let mut tasks = self.tasks.lock().unwrap_or_else(|e| e.into_inner());
        let idx = id.0 as usize;
        let Some(slot) = tasks.slots.get_mut(idx) else {
            return;
        };
        match slot.as_mut() {
            Some(task) if matches!(task.state, TaskState::Parked(_)) => {
                task.state = TaskState::Runnable;
                self.parked_count.fetch_sub(1, Ordering::AcqRel);
                drop(tasks);
                self.push_local(worker, id);
            }
            Some(_) => {}
            None => {
                if let Some(flag) = tasks.pending_wakes.get_mut(idx) {
                    *flag = true;
                }
            }
        }
    }

    /// Runs all spawned tasks until completion or [`Fault::Deadlock`].
    ///
    /// When `worker_count == 1`, executes directly on the calling thread with zero OS threads
    /// spawned (deterministic mode).
    pub fn run_all<F>(&self, step: F) -> SchedulerReport
    where
        F: Fn(&mut Task, &mut WorkerContext<'_>) -> StepOutcome + Sync,
    {
        if self.worker_count == 1 {
            let (stats, leaks) = self.worker_loop(0, &step);
            return SchedulerReport {
                deadlock: self.deadlock.load(Ordering::Acquire),
                heap_stats: stats,
                leaks: self.merge_shared_leaks(leaks),
                leaked_channels: self.channels.live_count(),
            };
        }

        let mut agg_stats = HeapStats::default();
        let mut agg_leaks = Vec::new();
        let step_ref = &step;
        std::thread::scope(|scope| {
            let handles: Vec<_> = (1..self.worker_count)
                .map(|idx| scope.spawn(move || self.worker_loop(idx, step_ref)))
                .collect();
            let (s0, l0) = self.worker_loop(0, step_ref);
            merge_stats(&mut agg_stats, s0);
            agg_leaks.extend(l0);
            for h in handles {
                let (si, li) = h.join().expect("worker thread panicked");
                merge_stats(&mut agg_stats, si);
                agg_leaks.extend(li);
            }
        });
        SchedulerReport {
            deadlock: self.deadlock.load(Ordering::Acquire),
            heap_stats: agg_stats,
            leaks: self.merge_shared_leaks(agg_leaks),
            leaked_channels: self.channels.live_count(),
        }
    }

    fn merge_shared_leaks(&self, mut leaks: Vec<Leak>) -> Vec<Leak> {
        leaks.extend(self.shared.live(&[]));
        leaks
    }

    fn worker_loop<F>(&self, worker_idx: usize, step: &F) -> (HeapStats, Vec<Leak>)
    where
        F: Fn(&mut Task, &mut WorkerContext<'_>) -> StepOutcome + Sync,
    {
        let arena_id = (worker_idx + 1) as u8;
        let mut arena = Heap::new_in(arena_id, self.heap_byte_limit, self.heap_object_limit);
        let mut shared_cache = SharedCache::new();
        let mut remote_frees = RemoteFreeBatcher::new(self.worker_count);
        let mut drained_buf = Vec::new();

        loop {
            if self.done.load(Ordering::Acquire) {
                break;
            }

            // 1. Drain inbound remote frees opportunistically.
            self.remote_queues[worker_idx].drain_into(&mut drained_buf);
            if !drained_buf.is_empty() {
                arena.drain_remote_indices(&drained_buf);
                drained_buf.clear();
            }

            // 2. Find next runnable task: local LIFO -> expired timers -> global -> steal.
            let next_id = self
                .pop_local(worker_idx)
                .or_else(|| {
                    self.drain_expired_timers(worker_idx);
                    self.pop_local(worker_idx)
                })
                .or_else(|| self.pop_global())
                .or_else(|| self.steal_from_others(worker_idx));

            let Some(task_id) = next_id else {
                remote_frees.flush_all(&self.remote_queues);
                let idle = self.idle_workers.fetch_add(1, Ordering::AcqRel) + 1;
                if idle == self.worker_count {
                    // Check one more time for expired timers before declaring deadlock or done.
                    if self.drain_expired_timers(worker_idx) {
                        self.idle_workers.fetch_sub(1, Ordering::AcqRel);
                        continue;
                    }
                    let has_work = !self
                        .global_queue
                        .lock()
                        .unwrap_or_else(|e| e.into_inner())
                        .is_empty()
                        || self
                            .local_deques
                            .iter()
                            .any(|d| !d.lock().unwrap_or_else(|e| e.into_inner()).is_empty());
                    if has_work {
                        self.idle_workers.fetch_sub(1, Ordering::AcqRel);
                        continue;
                    }
                    if let Some(deadline) = self.timers.next_deadline() {
                        let wait_for = deadline
                            .saturating_duration_since(Instant::now())
                            .min(Duration::from_millis(20));
                        let guard = self.wake_lock.lock().unwrap_or_else(|e| e.into_inner());
                        let _ = self.wake_cv.wait_timeout(guard, wait_for);
                        self.idle_workers.fetch_sub(1, Ordering::AcqRel);
                        continue;
                    }
                    if self.parked_count.load(Ordering::Acquire) > 0 {
                        self.deadlock.store(true, Ordering::Release);
                    }
                    self.done.store(true, Ordering::Release);
                    self.wake_cv.notify_all();
                    self.idle_workers.fetch_sub(1, Ordering::AcqRel);
                    break;
                }
                let guard = self.wake_lock.lock().unwrap_or_else(|e| e.into_inner());
                let _ = self.wake_cv.wait_timeout(guard, Duration::from_millis(5));
                self.idle_workers.fetch_sub(1, Ordering::AcqRel);
                continue;
            };

            let Some(mut task) = self.take_task(task_id) else {
                continue;
            };
            task.state = TaskState::Running;

            let mut ctx = WorkerContext {
                worker_idx,
                arena: &mut arena,
                shared: &self.shared,
                shared_cache: &mut shared_cache,
                remote_frees: &mut remote_frees,
                remote_queues: &self.remote_queues,
                channels: &self.channels,
                timers: &self.timers,
                spawned: Vec::new(),
                woken: Vec::new(),
            };
            let outcome = step(&mut task, &mut ctx);
            ctx.flush_remote_frees();
            let spawned = std::mem::take(&mut ctx.spawned);
            let woken = std::mem::take(&mut ctx.woken);
            drop(ctx);

            for child in spawned {
                let child_id = self.spawn(child);
                let _ = child_id;
            }
            for w in woken {
                self.wake_task(worker_idx, w);
            }

            match outcome {
                StepOutcome::Yield => {
                    task.state = TaskState::Runnable;
                    self.put_task(task);
                    self.push_local_yield(worker_idx, task_id);
                }
                StepOutcome::Parked => {
                    if self.park_or_consume_wake(task) {
                        self.push_local_yield(worker_idx, task_id);
                    }
                }
                StepOutcome::Finished => {
                    task.state = TaskState::Finished;
                    self.put_task(task);
                }
            }
        }

        // Final cleanup before leak reporting.
        remote_frees.flush_all(&self.remote_queues);
        self.remote_queues[worker_idx].drain_into(&mut drained_buf);
        if !drained_buf.is_empty() {
            arena.drain_remote_indices(&drained_buf);
        }
        shared_cache.clear();
        (arena.stats(), arena.live(&[]))
    }
}

fn merge_stats(total: &mut HeapStats, part: HeapStats) {
    total.allocations += part.allocations;
    total.allocated_bytes += part.allocated_bytes;
    total.peak_objects = total.peak_objects.max(part.peak_objects);
    total.peak_bytes = total.peak_bytes.max(part.peak_bytes);
}

/// Convenience helper for callers turning a [`SchedulerReport`] deadlock into a [`Fault`].
pub fn deadlock_fault() -> Fault {
    Fault::Deadlock
}

#[cfg(test)]
mod tests {
    use std::sync::atomic::AtomicU64;

    use crate::channel::{ChanMsg, RecvOutcome, SendOutcome, TransferItem};
    use crate::task::ParkReason;

    use super::*;

    #[test]
    fn ping_pong_matches_on_one_and_four_workers() {
        for workers in [1usize, 4] {
            let sched = Scheduler::new(workers, 4, 1 << 20, 1024);
            let a_to_b = sched.channels.create();
            let b_to_a = sched.channels.create();
            let rounds = 100u64;
            let result_sum = AtomicU64::new(0);

            // Task A: sends 0..rounds, receives echo back, closes ends.
            let mut ta = Task::new(TaskId(0), 0, 1000, 16);
            ta.regs = vec![0, 0]; // [next_send, awaiting_recv]
            let id_a = sched.spawn(ta);

            // Task B: echoes every message from a_to_b to b_to_a.
            let mut tb = Task::new(TaskId(0), 0, 1000, 16);
            tb.regs = vec![0]; // [echoed_count]
            let id_b = sched.spawn(tb);

            let report = sched.run_all(|task, ctx| {
                if task.id == id_a {
                    if task.regs[1] == 0 {
                        let i = task.regs[0];
                        if i == rounds {
                            let (w1, _) = ctx.channels.close_end(a_to_b, 0);
                            let (w2, _) = ctx.channels.close_end(b_to_a, 1);
                            ctx.woken.extend(w1);
                            ctx.woken.extend(w2);
                            return StepOutcome::Finished;
                        }
                        match ctx.channels.try_send(
                            a_to_b,
                            ChanMsg::Value(TransferItem::Word(i)),
                            Some(task.id),
                        ) {
                            SendOutcome::Sent { wake } => {
                                if let Some(w) = wake {
                                    ctx.woken.push(w);
                                }
                                task.regs[1] = 1;
                                StepOutcome::Yield
                            }
                            SendOutcome::Full => {
                                task.state = TaskState::Parked(ParkReason::ChanSend(a_to_b));
                                StepOutcome::Parked
                            }
                            SendOutcome::Closed => StepOutcome::Finished,
                        }
                    } else {
                        match ctx.channels.try_recv(b_to_a, Some(task.id)) {
                            RecvOutcome::Received {
                                msg: ChanMsg::Value(TransferItem::Word(v)),
                                wake,
                            } => {
                                if let Some(w) = wake {
                                    ctx.woken.push(w);
                                }
                                result_sum.fetch_add(v, Ordering::Relaxed);
                                task.regs[0] += 1;
                                task.regs[1] = 0;
                                StepOutcome::Yield
                            }
                            RecvOutcome::Empty => {
                                task.state = TaskState::Parked(ParkReason::ChanRecv(b_to_a));
                                StepOutcome::Parked
                            }
                            _ => StepOutcome::Finished,
                        }
                    }
                } else {
                    debug_assert_eq!(task.id, id_b);
                    if task.regs[0] == rounds {
                        let (w1, _) = ctx.channels.close_end(a_to_b, 1);
                        let (w2, _) = ctx.channels.close_end(b_to_a, 0);
                        ctx.woken.extend(w1);
                        ctx.woken.extend(w2);
                        return StepOutcome::Finished;
                    }
                    match ctx.channels.try_recv(a_to_b, Some(task.id)) {
                        RecvOutcome::Received { msg, wake } => {
                            if let Some(w) = wake {
                                ctx.woken.push(w);
                            }
                            match ctx.channels.try_send(b_to_a, msg, None) {
                                SendOutcome::Sent { wake } => {
                                    if let Some(w) = wake {
                                        ctx.woken.push(w);
                                    }
                                    task.regs[0] += 1;
                                    StepOutcome::Yield
                                }
                                _ => StepOutcome::Finished,
                            }
                        }
                        RecvOutcome::Empty => {
                            task.state = TaskState::Parked(ParkReason::ChanRecv(a_to_b));
                            StepOutcome::Parked
                        }
                        RecvOutcome::Closed => StepOutcome::Finished,
                    }
                }
            });

            assert!(!report.deadlock, "workers={workers} deadlocked");
            assert_eq!(report.leaked_channels, 0);
            assert!(report.leaks.is_empty());
            assert_eq!(result_sum.load(Ordering::Relaxed), (0..rounds).sum::<u64>());
        }
    }

    #[test]
    fn detects_deadlock_when_all_tasks_park_without_timers() {
        let sched = Scheduler::new(2, 4, 1 << 20, 1024);
        let c1 = sched.channels.create();
        let c2 = sched.channels.create();
        let id1 = sched.spawn(Task::new(TaskId(0), 0, 100, 8));
        let _id2 = sched.spawn(Task::new(TaskId(0), 0, 100, 8));

        let report = sched.run_all(|task, ctx| {
            let target = if task.id == id1 { c1 } else { c2 };
            match ctx.channels.try_recv(target, Some(task.id)) {
                RecvOutcome::Empty => {
                    task.state = TaskState::Parked(ParkReason::ChanRecv(target));
                    StepOutcome::Parked
                }
                _ => StepOutcome::Finished,
            }
        });
        assert!(report.deadlock);
        assert_eq!(deadlock_fault(), Fault::Deadlock);
    }

    #[test]
    fn timer_wakes_parked_task_without_deadlock() {
        let sched = Scheduler::new(1, 4, 1 << 20, 1024);
        let mut t = Task::new(TaskId(0), 0, 100, 8);
        t.regs = vec![0]; // 0 = before sleep, 1 = after wake
        let _id = sched.spawn(t);
        let woke = AtomicBool::new(false);

        let report = sched.run_all(|task, ctx| {
            if task.regs[0] == 0 {
                task.regs[0] = 1;
                let tok = ctx.timers.schedule(
                    Instant::now() + Duration::from_millis(5),
                    task.id,
                    None,
                    None,
                );
                task.state = TaskState::Parked(ParkReason::Timer(tok));
                StepOutcome::Parked
            } else {
                woke.store(true, Ordering::Release);
                StepOutcome::Finished
            }
        });
        assert!(!report.deadlock);
        assert!(woke.load(Ordering::Acquire));
    }

    #[test]
    fn cooperative_quantum_interleaves_cpu_bound_tasks() {
        let sched = Scheduler::new(1, 4, 1 << 20, 1024);
        let log = Mutex::new(Vec::new());
        let id_a = sched.spawn(Task::new(TaskId(0), 0, 100, 2));
        let _id_b = sched.spawn(Task::new(TaskId(0), 0, 100, 2));

        let report = sched.run_all(|task, _ctx| {
            let tag = if task.id == id_a { 'A' } else { 'B' };
            let mut l = log.lock().unwrap();
            l.push(tag);
            let mine = l.iter().filter(|&&c| c == tag).count();
            drop(l);
            if mine >= 4 {
                StepOutcome::Finished
            } else {
                StepOutcome::Yield
            }
        });
        assert!(!report.deadlock);
        let trace: String = log.into_inner().unwrap().into_iter().collect();
        // Both tasks must make progress before either finishes (interleaved execution).
        assert_ne!(trace, "AAAABBBB");
        assert_ne!(trace, "BBBBAAAA");
        assert_eq!(trace.len(), 8);
    }
}
