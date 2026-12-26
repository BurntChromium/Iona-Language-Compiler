//! Scaling checks of the bytecode: decoding and verifying, and running, must each grow about
//! linearly with program size. The check is the same as `scaling.rs`: the time at `8N` over the
//! time at `N` must stay below `RATIO_LIMIT`, where linear is about 8 and quadratic about 64.
//!
//! Run with `cargo test -p iona-bench --release`. A debug build prints a note and passes.

use std::hint::black_box;
use std::time::{Duration, Instant};

use iona_bench::vm::{
    decode_and_verify, encoded, load_and_run, many_functions, tail_loop, tail_loop_result,
};

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 5;
const FACTOR: usize = 8;
/// The size of the run-loop case at `N`, and of the decode case's unit at `N` functions.
const RUN_BASE: usize = 40_000;
const DECODE_BASE: usize = 2_000;

/// The fastest of `RUNS` timings of `work`.
fn best(mut work: impl FnMut()) -> Duration {
    let mut best = Duration::MAX;
    for _ in 0..RUNS {
        let start = Instant::now();
        work();
        best = best.min(start.elapsed());
    }
    best
}

#[test]
fn bytecode_phases_grow_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the bytecode scaling checks are skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let mut failures = Vec::new();
    let mut check = |name: &str, small: Duration, large: Duration| {
        let ratio = large.as_secs_f64() / small.as_secs_f64();
        println!("{name:<16} {small:>10.3?}  {large:>10.3?}  ratio {ratio:>6.2}");
        if ratio > RATIO_LIMIT {
            failures.push(format!("{name}: ratio {ratio:.2}"));
        }
    };

    // Decode and verify: the size is the number of functions, so the bytes grow with it.
    let small_bytes = encoded(&many_functions(DECODE_BASE));
    let large_bytes = encoded(&many_functions(DECODE_BASE * FACTOR));
    let small = best(|| {
        black_box(decode_and_verify(black_box(&small_bytes)));
    });
    let large = best(|| {
        black_box(decode_and_verify(black_box(&large_bytes)));
    });
    check("decode+verify", small, large);

    // The run loop: the size is the number of iterations.
    let small_bytes = encoded(&tail_loop(RUN_BASE));
    let large_bytes = encoded(&tail_loop(RUN_BASE * FACTOR));
    assert_eq!(load_and_run(&small_bytes), tail_loop_result(RUN_BASE));
    assert_eq!(
        load_and_run(&large_bytes),
        tail_loop_result(RUN_BASE * FACTOR)
    );
    let small = best(|| {
        black_box(load_and_run(black_box(&small_bytes)));
    });
    let large = best(|| {
        black_box(load_and_run(black_box(&large_bytes)));
    });
    check("run loop", small, large);

    assert!(
        failures.is_empty(),
        "phases grow faster than {RATIO_LIMIT}x:\n{}",
        failures.join("\n")
    );
}
