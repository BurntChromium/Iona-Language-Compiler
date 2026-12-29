//! Workloads exercising the Phase A §18 runtime groundwork (scheduler, channels, arenas,
//! shared atomic-RC store, batched remote-free queues, and timers).
//!
//! Shared by both the scaling tests (`tests/runtime_scaling.rs`) and the Criterion
//! micro-benchmarks (`benches/runtime.rs`) so they measure identical work.

use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use iona_bc::unit::Layout;
use iona_vm::{
    ChanMsg, Heap, ParkReason, RecvOutcome, RemoteFreeBatcher, RemoteFreeQueue, Scheduler,
    SendOutcome, SharedStore, StepOutcome, Task, TaskId, TaskState, TimerQueue, TransferItem,
    pointer,
};

/// Spawns `count` minimal tasks across `workers` OS threads and runs them to completion.
///
/// Asserts no deadlock, no leaks, and exact completion count.
pub fn task_spawn_run(count: usize, workers: usize) -> usize {
    let sched = Scheduler::new(workers, 64, 16 << 20, 4096);
    let completed = AtomicU64::new(0);
    for _ in 0..count {
        let _ = sched.spawn(Task::new(TaskId(0), 0, 16, 16));
    }
    let report = sched.run_all(|_task, _ctx| {
        completed.fetch_add(1, Ordering::Relaxed);
        StepOutcome::Finished
    });
    assert!(!report.deadlock);
    assert_eq!(report.leaked_channels, 0);
    assert!(report.leaks.is_empty());
    completed.load(Ordering::Relaxed) as usize
}

/// Runs a bounded two-task channel ping-pong for `rounds` round-trips across `workers`.
pub fn chan_ping_pong(rounds: u64, workers: usize) -> u64 {
    let sched = Scheduler::new(workers, 4, 16 << 20, 4096);
    let a_to_b = sched.channels.create();
    let b_to_a = sched.channels.create();
    let sum = AtomicU64::new(0);

    let mut ta = Task::new(TaskId(0), 0, rounds.saturating_mul(4) + 16, 16);
    ta.regs = vec![0, 0];
    let id_a = sched.spawn(ta);

    let mut tb = Task::new(TaskId(0), 0, rounds.saturating_mul(4) + 16, 16);
    tb.regs = vec![0];
    let _id_b = sched.spawn(tb);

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
                        sum.fetch_add(v, Ordering::Relaxed);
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
    assert!(!report.deadlock);
    assert_eq!(report.leaked_channels, 0);
    assert!(report.leaks.is_empty());
    sum.load(Ordering::Relaxed)
}

/// Transfers `count` uniquely owned payloads of `payload_bytes` from arena 1 to arena 2 via
/// `take_unique_bytes` -> `ChannelRegistry` -> `adopt_bytes` (zero byte copy).
///
/// The pre-allocated buffer is ping-ponged so allocation cost does not drown out transfer cost.
pub fn zero_copy_transfer(count: usize, payload_bytes: usize) -> usize {
    let mut a1 = Heap::new_in(1, (payload_bytes as u64).max(64) * 4, 16);
    let mut a2 = Heap::new_in(2, (payload_bytes as u64).max(64) * 4, 16);
    let reg = iona_vm::ChannelRegistry::new(4);
    let ch = reg.create();

    let p_init = a1.alloc(0, payload_bytes as u32).unwrap();
    let s_init = a1.resolve(p_init).unwrap();
    let raw_ptr = a1.object(s_init).bytes.as_ptr();
    let mut cur_ptr = p_init;
    let mut from_a1 = true;

    for _ in 0..count {
        let (layout, bytes) = if from_a1 {
            let s = a1.resolve(cur_ptr).unwrap();
            a1.take_unique_bytes(s).unwrap()
        } else {
            let s = a2.resolve(cur_ptr).unwrap();
            a2.take_unique_bytes(s).unwrap()
        };
        assert_eq!(
            reg.try_send(
                ch,
                ChanMsg::Value(TransferItem::Owned { layout, bytes }),
                None
            ),
            SendOutcome::Sent { wake: None }
        );
        let RecvOutcome::Received {
            msg: ChanMsg::Value(TransferItem::Owned { layout, bytes }),
            ..
        } = reg.try_recv(ch, None)
        else {
            panic!("expected transferred owned object");
        };
        assert_eq!(bytes.as_ptr(), raw_ptr, "transfer must not copy payload");
        cur_ptr = if from_a1 {
            a2.adopt_bytes(layout, bytes).unwrap()
        } else {
            a1.adopt_bytes(layout, bytes).unwrap()
        };
        from_a1 = !from_a1;
    }

    if from_a1 {
        let s = a1.resolve(cur_ptr).unwrap();
        a1.free(s);
    } else {
        let s = a2.resolve(cur_ptr).unwrap();
        a2.free(s);
    }
    reg.close_end(ch, 0);
    reg.close_end(ch, 1);
    assert!(a1.live(&[]).is_empty());
    assert!(a2.live(&[]).is_empty());
    count
}

/// Builds a linked list of `depth` nodes in a local arena, promotes it iteratively to
/// `SharedStore`, and releases every node.
pub fn promote_chain(depth: usize) -> usize {
    let layouts = [Layout {
        name: "Node".to_owned(),
        size: 16,
        align: 8,
        pointers: vec![8],
    }];
    let limit_bytes = (depth as u64 + 16) * 32;
    let limit_objs = depth + 16;
    let mut arena = Heap::new_in(1, limit_bytes, limit_objs);
    let store = SharedStore::new(limit_bytes, limit_objs);

    let mut tail = 0u64;
    for i in 0..depth as u64 {
        let p = arena.alloc(0, 16).unwrap();
        let s = arena.resolve(p).unwrap();
        let bytes = &mut arena.object_mut(s).bytes;
        bytes[0..8].copy_from_slice(&i.to_le_bytes());
        bytes[8..16].copy_from_slice(&tail.to_le_bytes());
        tail = p;
    }

    let shared_head = arena.promote_to_shared(tail, &layouts, &store).unwrap();
    assert!(pointer::is_shared(shared_head));
    let mut cur = shared_head;
    let mut visited = 0usize;
    while cur != 0 {
        let (_, bytes) = store
            .release(pointer::index(cur), pointer::generation(cur))
            .unwrap()
            .expect("unique node");
        cur = u64::from_le_bytes(bytes[8..16].try_into().unwrap());
        visited += 1;
    }
    assert_eq!(visited, depth);
    assert_eq!(store.live_objects(), 0);
    visited
}

/// Measures concurrent `retain`/`release` throughput on a promoted `SharedObject`.
pub fn shared_rc_churn(iters: usize, threads: usize) -> usize {
    let store = Arc::new(SharedStore::new(4096, 16));
    let ptr = store.insert(0, vec![0xAB; 32], 1).unwrap();
    let idx = pointer::index(ptr);
    let generation = pointer::generation(ptr);

    for _ in 0..threads {
        assert_eq!(store.retain(idx, generation), Ok(true));
    }

    if threads <= 1 {
        for _ in 0..iters {
            assert_eq!(store.retain(idx, generation), Ok(true));
            let _ = store.release(idx, generation).unwrap();
        }
        let _ = store.release(idx, generation).unwrap();
    } else {
        let per_thread = (iters / threads).max(1);
        std::thread::scope(|s| {
            for _ in 0..threads {
                let store = Arc::clone(&store);
                s.spawn(move || {
                    for _ in 0..per_thread {
                        assert_eq!(store.retain(idx, generation), Ok(true));
                        let _ = store.release(idx, generation).unwrap();
                    }
                    let _ = store.release(idx, generation).unwrap();
                });
            }
        });
    }
    assert!(store.try_take_unique(idx, generation).is_some());
    assert_eq!(store.live_objects(), 0);
    iters
}

/// Allocates `count` objects, batches their indices through `RemoteFreeBatcher` ->
/// `RemoteFreeQueue`, and drains them back into the owning arena.
pub fn remote_free_drain(count: usize) -> usize {
    let limit_bytes = (count as u64 + 16) * 16;
    let limit_objs = count + 16;
    let mut arena = Heap::new_in(1, limit_bytes, limit_objs);
    let queues = [RemoteFreeQueue::new()];
    let mut batcher = RemoteFreeBatcher::new(1);

    let mut indices = Vec::with_capacity(count);
    for _ in 0..count {
        let p = arena.alloc(0, 8).unwrap();
        let slot = arena.resolve(p).unwrap() as u32;
        indices.push(slot);
    }

    for &slot in &indices {
        batcher.push(0, slot, &queues);
    }
    batcher.flush_all(&queues);

    let mut drained = Vec::with_capacity(count);
    queues[0].drain_into(&mut drained);
    arena.drain_remote_indices(&drained);
    assert!(arena.live(&[]).is_empty());
    drained.len()
}

/// Schedules `count` timers with varying deadlines and drains them in order.
pub fn timer_schedule_drain(count: usize) -> usize {
    let q = TimerQueue::new();
    let base = Instant::now();
    for i in 0..count {
        // Pseudo-shuffled deadlines to exercise heap sift-up/sift-down.
        let offset = (i.wrapping_mul(2654435761)) % count.max(1);
        q.schedule(
            base + Duration::from_nanos(offset as u64),
            TaskId(i as u32),
            None,
            None,
        );
    }
    let mut expired = Vec::with_capacity(count);
    q.drain_expired(base + Duration::from_secs(1), &mut expired);
    assert_eq!(expired.len(), count);
    assert!(q.is_empty());
    expired.len()
}
