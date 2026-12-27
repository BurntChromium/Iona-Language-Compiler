//! Scaling check for `iona test`: running the tests of a module of `N` tests, and of `8N`, must
//! grow about linearly. The module is lowered and loaded once, so each test adds one entry and one
//! run; a runner that compiled the module once per test would grow quadratically.
//!
//! The time at each size is the fastest of a few runs, and a ratio over the limit is measured once
//! more before it counts as a failure. The checks only mean something with optimization: in a debug
//! build they print a note and pass. Run them with `cargo test -p iona-bench --release`.

use std::hint::black_box;
use std::path::Path;
use std::time::{Duration, Instant};

use iona::pipeline::{Verdict, run_tests};
use iona_base::{SourceMap, has_errors};
use iona_bench::surface::{many_tests, stage};
use iona_core::Program;
use iona_vm::Limits;

/// The largest ratio of time at `8N` to time at `N` that passes.
const RATIO_LIMIT: f64 = 20.0;
/// The number of tests at `N`.
const BASE: usize = 150;
/// The size multiplier of the large measurement.
const FACTOR: usize = 8;
/// Runs of the measurement at `N`; the fastest is kept.
const RUNS_SMALL: usize = 3;
/// Runs of the measurement at `8N`; the fastest is kept.
const RUNS_LARGE: usize = 2;

/// Reads, desugars, infers and checks a module of `n` tests, which must have no errors.
fn checked(n: usize) -> (SourceMap, Program) {
    let text = many_tests(n);
    let mut map = SourceMap::new();
    let path = Path::new("many_tests.iona");
    let resolution = stage::resolve(&mut map, path, &text);
    assert!(!resolution.has_errors(), "the module of {n} tests resolves");
    let mut desugared = stage::desugar(&map, &resolution);
    assert!(desugared.diagnostics.is_empty() && desugared.bugs.is_empty());
    desugared
        .diagnostics
        .extend(stage::infer(&mut desugared.program));
    if !has_errors(&desugared.diagnostics) {
        desugared
            .diagnostics
            .extend(stage::check(&mut desugared.program));
    }
    assert!(
        !has_errors(&desugared.diagnostics),
        "the module of {n} tests checks"
    );
    (map, desugared.program)
}

/// Times running every test of a checked module: the fastest of `runs` runs. Each run must pass
/// every test.
fn measure(n: usize, map: &SourceMap, program: &Program, runs: usize) -> Duration {
    let mut best = Duration::MAX;
    for _ in 0..runs {
        let start = Instant::now();
        let outcome = black_box(run_tests(
            black_box(program),
            black_box(map),
            &Limits::default(),
            true,
        ));
        best = best.min(start.elapsed());
        let runs = outcome.expect("the tests run");
        assert_eq!(runs.len(), n, "every test runs");
        assert!(
            runs.iter().all(|run| run.verdict == Verdict::Passed),
            "every test passes"
        );
    }
    best
}

#[test]
fn running_the_tests_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the scaling check is skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let (small_map, small_program) = checked(BASE);
    let (large_map, large_program) = checked(BASE * FACTOR);
    let mut small = measure(BASE, &small_map, &small_program, RUNS_SMALL);
    let mut large = measure(BASE * FACTOR, &large_map, &large_program, RUNS_LARGE);
    if large.as_secs_f64() / small.as_secs_f64() > RATIO_LIMIT {
        small = measure(BASE, &small_map, &small_program, RUNS_SMALL);
        large = measure(BASE * FACTOR, &large_map, &large_program, RUNS_LARGE);
    }
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    println!(
        "tests  N={BASE:<6} {small:>10.3?}  8N={:<6} {large:>10.3?}  ratio {ratio:>6.2}",
        BASE * FACTOR
    );
    assert!(
        ratio <= RATIO_LIMIT,
        "running the tests grows {ratio:.2}x when their number grows {FACTOR}x (limit {RATIO_LIMIT})"
    );
}
