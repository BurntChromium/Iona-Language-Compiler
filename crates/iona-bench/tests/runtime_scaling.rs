//! Scaling checks for the Phase A §18 runtime groundwork (scheduler, channels, zero-copy arena
//! transfer, iterative `promote_to_shared`, batched remote-free queues, and timers).
//!
//! Run with `cargo test -p iona-bench --release --test runtime_scaling`.

use std::hint::black_box;
use std::time::{Duration, Instant};

use iona_bench::runtime::{
    chan_ping_pong, promote_chain, remote_free_drain, task_spawn_run, timer_schedule_drain,
    zero_copy_transfer,
};

const FACTOR: usize = 8;
const RATIO_LIMIT: f64 = 20.0;
const RUNS_SMALL: usize = 3;
const RUNS_LARGE: usize = 2;

fn best_of(runs: usize, mut f: impl FnMut()) -> Duration {
    let mut best = Duration::MAX;
    for _ in 0..runs {
        let start = Instant::now();
        f();
        best = best.min(start.elapsed());
    }
    best
}

fn check_linear(name: &str, base: usize, mut work: impl FnMut(usize)) {
    let small = best_of(RUNS_SMALL, || work(base));
    let large = best_of(RUNS_LARGE, || work(base * FACTOR));
    let ratio = large.as_secs_f64() / small.as_secs_f64().max(1e-9);
    eprintln!(
        "{name:32} n={base:>6}: {:>8.3} ms   n={:>6}: {:>8.3} ms   ratio={ratio:.2}x",
        small.as_secs_f64() * 1e3,
        base * FACTOR,
        large.as_secs_f64() * 1e3,
    );
    if !cfg!(debug_assertions) {
        assert!(
            ratio <= RATIO_LIMIT,
            "{name} scaled super-linearly: ratio={ratio:.2}x (limit {RATIO_LIMIT:.1}x)"
        );
    }
}

#[test]
fn runtime_primitives_scale_linearly() {
    if cfg!(debug_assertions) {
        eprintln!("note: runtime_scaling checks ratios only in --release builds");
    }

    check_linear("task_spawn (1w)", 2_000, |n| {
        black_box(task_spawn_run(n, 1));
    });
    check_linear("task_spawn (4w)", 2_000, |n| {
        black_box(task_spawn_run(n, 4));
    });
    check_linear("chan_ping_pong (1w)", 2_000, |n| {
        black_box(chan_ping_pong(n as u64, 1));
    });
    check_linear("chan_ping_pong (4w)", 1_000, |n| {
        black_box(chan_ping_pong(n as u64, 4));
    });
    check_linear("promote_chain", 2_000, |n| {
        black_box(promote_chain(n));
    });
    check_linear("remote_free_drain", 4_000, |n| {
        black_box(remote_free_drain(n));
    });
    check_linear("timer_schedule_drain", 4_000, |n| {
        black_box(timer_schedule_drain(n));
    });

    // Zero-copy transfer must be O(1) in payload size (64 B vs 64 KiB = 1024x larger payload).
    let small_payload = best_of(RUNS_SMALL, || {
        black_box(zero_copy_transfer(50_000, 64));
    });
    let large_payload = best_of(RUNS_SMALL, || {
        black_box(zero_copy_transfer(50_000, 64 * 1024));
    });
    let payload_ratio = large_payload.as_secs_f64() / small_payload.as_secs_f64().max(1e-9);
    eprintln!(
        "{:32} 64B: {:>8.3} ms   64KiB: {:>8.3} ms   ratio={payload_ratio:.2}x",
        "zero_copy_payload_invariance",
        small_payload.as_secs_f64() * 1e3,
        large_payload.as_secs_f64() * 1e3,
    );
    if !cfg!(debug_assertions) {
        assert!(
            payload_ratio <= 4.0,
            "zero_copy_transfer appears to scale with payload size: ratio={payload_ratio:.2}x"
        );
    }
}
