//! Multi-worker stress tests and worker-count speedup benchmarks for the Phase A §18 runtime.
//!
//! Run with:
//! `cargo test -p iona-bench --release --test runtime_stress -- --nocapture`

use std::hint::black_box;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant};

use iona_vm::{
    ChanMsg, ParkReason, RecvOutcome, Scheduler, SendOutcome, StepOutcome, Task, TaskId, TaskState,
    TransferItem, pointer,
};

fn mix64(mut x: u64) -> u64 {
    x ^= x >> 30;
    x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    x ^= x >> 27;
    x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
    x ^ (x >> 31)
}

fn cpu_work(seed: u64, iters: u64) -> u64 {
    let mut acc = seed;
    for i in 0..iters {
        acc = mix64(acc.wrapping_add(i));
    }
    acc
}

fn best_of(runs: usize, mut f: impl FnMut()) -> Duration {
    let mut best = Duration::MAX;
    for _ in 0..runs {
        let start = Instant::now();
        f();
        best = best.min(start.elapsed());
    }
    best
}

/// Stress 1: capacity-1 ping-pong maximizes park/wake races on `pending_wakes`.
#[test]
fn stress_cap1_ping_pong_across_worker_counts() {
    for workers in [1usize, 2, 4, 8] {
        for trial in 0..5 {
            let sched = Scheduler::new(workers, 1, 16 << 20, 4096);
            let a_to_b = sched.channels.create_with_capacity(1);
            let b_to_a = sched.channels.create_with_capacity(1);
            let rounds = 400u64;
            let sum = AtomicU64::new(0);

            let mut ta = Task::new(TaskId(0), 0, 100_000, 16);
            ta.regs = vec![0, 0];
            let id_a = sched.spawn(ta);

            let mut tb = Task::new(TaskId(0), 0, 100_000, 16);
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
                                ctx.woken.extend(wake);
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
                                ctx.woken.extend(wake);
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
                            ctx.woken.extend(wake);
                            match ctx.channels.try_send(b_to_a, msg, Some(task.id)) {
                                SendOutcome::Sent { wake } => {
                                    ctx.woken.extend(wake);
                                    task.regs[0] += 1;
                                    StepOutcome::Yield
                                }
                                SendOutcome::Full => {
                                    task.state = TaskState::Parked(ParkReason::ChanSend(b_to_a));
                                    StepOutcome::Parked
                                }
                                SendOutcome::Closed => StepOutcome::Finished,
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
            assert!(
                !report.deadlock,
                "workers={workers} trial={trial} deadlocked"
            );
            assert_eq!(report.leaked_channels, 0);
            assert!(report.leaks.is_empty());
            assert_eq!(sum.load(Ordering::Relaxed), (0..rounds).sum::<u64>());
        }
    }
}

/// Stress 2: 16 producers bursting zero-copy `Owned` payloads over bounded channels (`cap = 4`)
/// into per-channel consumers, verifying checksum, zero deadlocks, and zero leaks.
#[test]
fn stress_bounded_fan_in_zero_copy_payloads() {
    for workers in [1usize, 2, 4, 8] {
        let producers = 16usize;
        let per_producer = 250u64;
        let sched = Scheduler::new(workers, 4, 16 << 20, 65_536);
        let chans: Vec<u32> = (0..producers)
            .map(|_| sched.channels.create_with_capacity(4))
            .collect();
        let total_sum = AtomicU64::new(0);
        let mut prod_ids = Vec::with_capacity(producers);
        let mut cons_ids = Vec::with_capacity(producers);

        for i in 0..producers {
            let mut p = Task::new(TaskId(0), 0, 100_000, 8);
            p.regs = vec![i as u64, 0]; // [chan_idx, next_val]
            prod_ids.push(sched.spawn(p));

            let mut c = Task::new(TaskId(0), 0, 100_000, 8);
            c.regs = vec![i as u64, 0]; // [chan_idx, recv_count]
            cons_ids.push(sched.spawn(c));
        }

        let is_prod: Vec<bool> = (0..(producers * 2)).map(|idx| idx % 2 == 0).collect();

        let report = sched.run_all(|task, ctx| {
            let idx = task.regs[0] as usize;
            let ch = chans[idx];
            if is_prod[task.id.0 as usize] {
                let v = task.regs[1];
                if v == per_producer {
                    let (w, _) = ctx.channels.close_end(ch, 0);
                    ctx.woken.extend(w);
                    return StepOutcome::Finished;
                }
                let ptr = ctx.arena.alloc(0, 64).unwrap();
                let slot = ctx.arena.resolve(ptr).unwrap();
                ctx.arena.object_mut(slot).bytes[0..8].copy_from_slice(&v.to_le_bytes());
                let (layout, bytes) = ctx.arena.take_unique_bytes(slot).unwrap();
                match ctx.channels.try_send(
                    ch,
                    ChanMsg::Value(TransferItem::Owned { layout, bytes }),
                    Some(task.id),
                ) {
                    SendOutcome::Sent { wake } => {
                        ctx.woken.extend(wake);
                        task.regs[1] += 1;
                        StepOutcome::Yield
                    }
                    SendOutcome::Full => {
                        task.state = TaskState::Parked(ParkReason::ChanSend(ch));
                        StepOutcome::Parked
                    }
                    SendOutcome::Closed => StepOutcome::Finished,
                }
            } else {
                let count = task.regs[1];
                if count == per_producer {
                    let (w, _) = ctx.channels.close_end(ch, 1);
                    ctx.woken.extend(w);
                    return StepOutcome::Finished;
                }
                match ctx.channels.try_recv(ch, Some(task.id)) {
                    RecvOutcome::Received {
                        msg: ChanMsg::Value(TransferItem::Owned { layout, bytes }),
                        wake,
                    } => {
                        ctx.woken.extend(wake);
                        let p = ctx.arena.adopt_bytes(layout, bytes).unwrap();
                        let s = ctx.arena.resolve(p).unwrap();
                        let v =
                            u64::from_le_bytes(ctx.arena.object(s).bytes[0..8].try_into().unwrap());
                        ctx.arena.free(s);
                        total_sum.fetch_add(v, Ordering::Relaxed);
                        task.regs[1] += 1;
                        StepOutcome::Yield
                    }
                    RecvOutcome::Empty => {
                        task.state = TaskState::Parked(ParkReason::ChanRecv(ch));
                        StepOutcome::Parked
                    }
                    _ => StepOutcome::Finished,
                }
            }
        });

        assert!(!report.deadlock, "workers={workers} deadlocked");
        assert_eq!(report.leaked_channels, 0);
        assert!(report.leaks.is_empty(), "leaks: {:?}", report.leaks);
        let expected = (producers as u64) * (0..per_producer).sum::<u64>();
        assert_eq!(total_sum.load(Ordering::Relaxed), expected);
    }
}

/// Stress 3: concurrent `SharedStore` + `SharedCache` reads across 32 tasks stolen across workers.
#[test]
fn stress_shared_store_reads_and_work_stealing() {
    let sched = Scheduler::new(4, 16, 16 << 20, 4096);
    let shared_ptr = sched.shared.insert(0, vec![0x5Au8; 256], 1).unwrap();
    let tasks = 32usize;
    for _ in 0..tasks {
        assert_eq!(
            sched
                .shared
                .retain(pointer::index(shared_ptr), pointer::generation(shared_ptr)),
            Ok(true)
        );
    }
    let checksum = AtomicU64::new(0);

    let mut root = Task::new(TaskId(0), 0, 1000, 8);
    root.regs = vec![1]; // root spawns all children
    let _root_id = sched.spawn(root);

    let report = sched.run_all(|task, ctx| {
        if task.regs.first().copied() == Some(1) {
            for i in 0..tasks {
                let mut child = Task::new(TaskId(0), 0, 10_000, 8);
                child.regs = vec![0, i as u64];
                ctx.spawned.push(child);
            }
            return StepOutcome::Finished;
        }
        let obj = ctx
            .shared_cache
            .get(ctx.shared, shared_ptr)
            .expect("shared object live");
        let sum: u64 = obj.bytes.iter().map(|&b| u64::from(b)).sum();
        checksum.fetch_add(sum, Ordering::Relaxed);
        drop(obj);
        ctx.shared_cache.invalidate(shared_ptr);
        let _ = ctx
            .shared
            .release(pointer::index(shared_ptr), pointer::generation(shared_ptr))
            .unwrap();
        StepOutcome::Finished
    });

    assert!(!report.deadlock);
    assert_eq!(
        checksum.load(Ordering::Relaxed),
        (tasks as u64) * 256 * 0x5A
    );
    assert!(
        sched
            .shared
            .try_take_unique(pointer::index(shared_ptr), pointer::generation(shared_ptr))
            .is_some()
    );
    assert_eq!(sched.shared.live_objects(), 0);
}

/// Stress 4: `select` racing against a short timer produces exactly one wakeup and no deadlock.
#[test]
fn stress_select_timer_race() {
    for _trial in 0..200 {
        let sched = Scheduler::new(4, 4, 16 << 20, 4096);
        let c1 = sched.channels.create();
        let c2 = sched.channels.create();
        let woke_count = AtomicU64::new(0);
        let done = AtomicBool::new(false);

        let mut selector = Task::new(TaskId(0), 0, 1000, 8);
        selector.regs = vec![0];
        let sel_id = sched.spawn(selector);

        let mut sender = Task::new(TaskId(0), 0, 1000, 8);
        sender.regs = vec![1];
        let _snd_id = sched.spawn(sender);

        let report = sched.run_all(|task, ctx| {
            if task.id == sel_id {
                if task.regs[0] == 0 {
                    match ctx.channels.prepare_select(&[c1, c2], task.id) {
                        Ok(_ready_idx) => {
                            done.store(true, Ordering::Release);
                            woke_count.fetch_add(1, Ordering::Relaxed);
                            let (w1, _) = ctx.channels.close_end(c1, 1);
                            let (w2, _) = ctx.channels.close_end(c2, 1);
                            ctx.woken.extend(w1);
                            ctx.woken.extend(w2);
                            StepOutcome::Finished
                        }
                        Err(_wait) => {
                            task.regs[0] = 1;
                            task.state = TaskState::Parked(ParkReason::Select { wait_id: 0 });
                            StepOutcome::Parked
                        }
                    }
                } else {
                    done.store(true, Ordering::Release);
                    woke_count.fetch_add(1, Ordering::Relaxed);
                    let (w1, _) = ctx.channels.close_end(c1, 1);
                    let (w2, _) = ctx.channels.close_end(c2, 1);
                    ctx.woken.extend(w1);
                    ctx.woken.extend(w2);
                    StepOutcome::Finished
                }
            } else {
                if let SendOutcome::Sent { wake: Some(w) } =
                    ctx.channels.try_send(c1, ChanMsg::Choice(1), None)
                {
                    ctx.woken.push(w);
                }
                if let SendOutcome::Sent { wake: Some(w) } =
                    ctx.channels.try_send(c2, ChanMsg::Choice(2), None)
                {
                    ctx.woken.push(w);
                }
                let (w1, _) = ctx.channels.close_end(c1, 0);
                let (w2, _) = ctx.channels.close_end(c2, 0);
                ctx.woken.extend(w1);
                ctx.woken.extend(w2);
                StepOutcome::Finished
            }
        });
        assert!(!report.deadlock);
        assert!(done.load(Ordering::Acquire));
        assert_eq!(woke_count.load(Ordering::Relaxed), 1);
        assert_eq!(report.leaked_channels, 0);
    }
}

/// Worker-count scaling benchmark: measures pure parallel compute speedup and compute + channel
/// reduction speedup as worker count increases from 1 -> 2 -> 4.
#[test]
fn worker_count_scaling_speedup() {
    let tasks = 32usize;
    let iters = 250_000u64;
    let mut base_compute = Duration::ZERO;
    let mut base_reduce = Duration::ZERO;

    eprintln!("\n=== Worker-Count Scaling ({tasks} tasks x {iters} mix64 iters) ===");
    for workers in [1usize, 2, 4] {
        let dur_compute = best_of(3, || {
            let sched = Scheduler::new(workers, 16, 16 << 20, 4096);
            let acc = AtomicU64::new(0);
            for i in 0..tasks {
                let mut t = Task::new(TaskId(0), 0, 1000, 0);
                t.regs = vec![i as u64 + 1];
                let _ = sched.spawn(t);
            }
            let report = sched.run_all(|task, _ctx| {
                let r = cpu_work(black_box(task.regs[0]), black_box(iters));
                acc.fetch_add(r, Ordering::Relaxed);
                StepOutcome::Finished
            });
            assert!(!report.deadlock);
            black_box(acc.load(Ordering::Relaxed));
        });

        let dur_reduce = best_of(3, || {
            let sched = Scheduler::new(workers, 64, 16 << 20, 4096);
            let results_ch = sched.channels.create_with_capacity(tasks);
            let acc = AtomicU64::new(0);
            for i in 0..tasks {
                let mut t = Task::new(TaskId(0), 0, 1000, 0);
                t.regs = vec![0, i as u64 + 1]; // kind=0 worker
                let _ = sched.spawn(t);
            }
            let mut reducer = Task::new(TaskId(0), 0, 100_000, 0);
            reducer.regs = vec![1, 0]; // kind=1 reducer, received count
            let _ = sched.spawn(reducer);

            let report = sched.run_all(|task, ctx| {
                if task.regs[0] == 0 {
                    let r = cpu_work(black_box(task.regs[1]), black_box(iters));
                    let p = ctx.arena.alloc(0, 64).unwrap();
                    let s = ctx.arena.resolve(p).unwrap();
                    ctx.arena.object_mut(s).bytes[0..8].copy_from_slice(&r.to_le_bytes());
                    let (layout, bytes) = ctx.arena.take_unique_bytes(s).unwrap();
                    match ctx.channels.try_send(
                        results_ch,
                        ChanMsg::Value(TransferItem::Owned { layout, bytes }),
                        Some(task.id),
                    ) {
                        SendOutcome::Sent { wake } => {
                            ctx.woken.extend(wake);
                            StepOutcome::Finished
                        }
                        SendOutcome::Full => {
                            task.state = TaskState::Parked(ParkReason::ChanSend(results_ch));
                            StepOutcome::Parked
                        }
                        SendOutcome::Closed => StepOutcome::Finished,
                    }
                } else {
                    loop {
                        if task.regs[1] as usize == tasks {
                            let (w1, _) = ctx.channels.close_end(results_ch, 0);
                            let (w2, _) = ctx.channels.close_end(results_ch, 1);
                            ctx.woken.extend(w1);
                            ctx.woken.extend(w2);
                            return StepOutcome::Finished;
                        }
                        match ctx.channels.try_recv(results_ch, Some(task.id)) {
                            RecvOutcome::Received {
                                msg: ChanMsg::Value(TransferItem::Owned { layout, bytes }),
                                wake,
                            } => {
                                ctx.woken.extend(wake);
                                let p = ctx.arena.adopt_bytes(layout, bytes).unwrap();
                                let s = ctx.arena.resolve(p).unwrap();
                                let v = u64::from_le_bytes(
                                    ctx.arena.object(s).bytes[0..8].try_into().unwrap(),
                                );
                                ctx.arena.free(s);
                                acc.fetch_add(v, Ordering::Relaxed);
                                task.regs[1] += 1;
                            }
                            RecvOutcome::Empty => {
                                task.state = TaskState::Parked(ParkReason::ChanRecv(results_ch));
                                return StepOutcome::Parked;
                            }
                            _ => return StepOutcome::Finished,
                        }
                    }
                }
            });
            assert!(!report.deadlock);
            assert_eq!(report.leaked_channels, 0);
            assert!(report.leaks.is_empty());
            black_box(acc.load(Ordering::Relaxed));
        });

        if workers == 1 {
            base_compute = dur_compute;
            base_reduce = dur_reduce;
        }
        let sp_compute = base_compute.as_secs_f64() / dur_compute.as_secs_f64().max(1e-9);
        let sp_reduce = base_reduce.as_secs_f64() / dur_reduce.as_secs_f64().max(1e-9);
        eprintln!(
            "workers={workers}   compute: {:>7.2} ms ({sp_compute:.2}x)   compute+chan_reduce: {:>7.2} ms ({sp_reduce:.2}x)",
            dur_compute.as_secs_f64() * 1e3,
            dur_reduce.as_secs_f64() * 1e3,
        );
        if !cfg!(debug_assertions) && workers == 4 {
            assert!(
                sp_compute >= 2.0,
                "expected >=2.0x speedup on 4 cores for parallel compute, got {sp_compute:.2}x"
            );
            assert!(
                sp_reduce >= 2.0,
                "expected >=2.0x speedup on 4 cores for compute+reduce, got {sp_reduce:.2}x"
            );
        }
    }
}
