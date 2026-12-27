//! Scaling checks of the MIR compiler: verifying and emitting must each grow about linearly
//! with module size. The check is the one `scaling.rs` uses: the time at `8N` over the time at
//! `N` must stay below `RATIO_LIMIT`, where linear is about 8 and quadratic about 64.
//!
//! Run with `cargo test -p iona-bench --release`. A debug build prints a note and passes.

use std::hint::black_box;
use std::time::{Duration, Instant};

use iona_bench::mir::{
    long_lived, many_blocks, many_live, many_slots, nested_loops, threaded, wide_move,
};
use iona_mir::{emit, parse, verify};

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 5;
const FACTOR: usize = 8;

/// The sizes at `N`, by shape. Each is chosen so the smallest run takes milliseconds.
const BLOCKS_BASE: usize = 2_000;
const LIVE_BASE: usize = 4_000;
const THREADED_BASE: usize = 2_000;
const LONG_LIVED_BASE: usize = 1_000;
const NESTED_BASE: usize = 300;
const WIDE_MOVE_BASE: usize = 1_000;
const SLOTS_BASE: usize = 1_000;

/// A program generator: the text of a module of size `n`.
type Generator = fn(usize) -> String;

/// A phase timed on a parsed module.
type Timer = fn(&iona_mir::Module) -> Duration;

/// The fastest of `RUNS` timings of `work`, where `work` returns the time it measured.
fn best(mut work: impl FnMut() -> Duration) -> Duration {
    (0..RUNS).map(|_| work()).min().expect("RUNS is nonzero")
}

/// Times one phase on a fresh copy of a parsed module. Parsing and verifying are not timed
/// unless the phase is verify.
fn time_verify(module: &iona_mir::Module) -> Duration {
    let start = Instant::now();
    black_box(verify(black_box(module.clone())).expect("the generated module verifies"));
    start.elapsed()
}

fn time_emit(module: &iona_mir::Module) -> Duration {
    let verified = verify(module.clone()).expect("the generated module verifies");
    let start = Instant::now();
    black_box(emit(black_box(verified)).expect("the generated module emits"));
    start.elapsed()
}

#[test]
fn mir_phases_grow_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the MIR scaling checks are skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let shapes: [(&str, Generator, usize); 7] = [
        ("many-blocks", many_blocks, BLOCKS_BASE),
        ("many-live", many_live, LIVE_BASE),
        ("threaded", threaded, THREADED_BASE),
        ("long-lived", long_lived, LONG_LIVED_BASE),
        ("nested-loops", nested_loops, NESTED_BASE),
        ("wide-move", wide_move, WIDE_MOVE_BASE),
        ("many-slots", many_slots, SLOTS_BASE),
    ];
    let mut failures = Vec::new();
    for (name, generate, base) in shapes {
        let small = parse(name, &generate(base)).expect("the generated module parses");
        let large = parse(name, &generate(base * FACTOR)).expect("the generated module parses");
        let phases: [(&str, Timer); 2] = [("verify", time_verify), ("emit", time_emit)];
        for (phase, time) in phases {
            let s = best(|| time(&small));
            let l = best(|| time(&large));
            let ratio = l.as_secs_f64() / s.as_secs_f64();
            println!("{name:<14} {phase:<8} {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
            if ratio > RATIO_LIMIT {
                failures.push(format!("{name} {phase}: ratio {ratio:.2}"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "MIR phases grow faster than {RATIO_LIMIT}x:\n{}",
        failures.join("\n")
    );
}
