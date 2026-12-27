//! Scaling checks: each phase of each case must grow about linearly with program size.
//!
//! For every case and phase, the time at size `N` and at `8N` is measured, and the check fails
//! when the ratio exceeds `RATIO_LIMIT`. Linear growth gives a ratio near 8 and quadratic growth
//! near 64, so the limit sits between them. The time at `N` is the fastest of `RUNS_SMALL` runs,
//! and at `8N` the fastest of `RUNS_LARGE`, since a large run is long and its noise is small.
//!
//! The pipeline phase is not measured: it is the read followed by the run, and both are measured.
//!
//! The checks only mean something with optimization. In a debug build they print a note and
//! pass. Run them with `cargo test -p iona-bench --release`.
//!
//! All cases run in this one test, so that no two of them time each other in parallel.

use std::hint::black_box;
use std::time::{Duration, Instant};

use iona::pipeline::Ran;
use iona_base::{SourceMap, has_errors};
use iona_bench::{
    CASES, Case, Phase, check_ownership, lower_program, read_text, render_all, run_program,
    sort_for_render,
};
use iona_core::Read;

/// The largest ratio of time at `8N` to time at `N` that passes.
const RATIO_LIMIT: f64 = 20.0;
/// Runs of the measurement at `N`; the fastest is kept.
const RUNS_SMALL: usize = 3;
/// Runs of the measurement at `8N`; the fastest is kept.
const RUNS_LARGE: usize = 2;
/// The size multiplier of the large measurement.
const FACTOR: usize = 8;

/// A generated program at one size, with what the phases start from. It is built once per size,
/// outside the timed regions, and shared by the phases of the case that need it.
struct Prepared {
    text: String,
    /// The read, with its diagnostics sorted: the render phase starts from it.
    read: Option<(SourceMap, Read)>,
    /// The read after the ownership check: the own, lowering and run phases start from it.
    owned: Option<(SourceMap, Read)>,
}

impl Prepared {
    fn new(case: &Case, n: usize, phases: &[Phase]) -> Prepared {
        let text = (case.generate)(n);
        let mut read = None;
        if phases.contains(&Phase::Render) {
            let mut result = read_text(&text);
            sort_for_render(&result.0, &mut result.1);
            read = Some(result);
        }
        let mut owned = None;
        if phases
            .iter()
            .any(|phase| matches!(phase, Phase::Own | Phase::Lower | Phase::Run))
        {
            // The ownership check writes its residue into the program, so it gets a read of its own.
            let mut result = read_text(&text);
            assert!(
                !has_errors(&check_ownership(&mut result.1.program)),
                "{}: the program must pass the ownership check at size {n}",
                case.name
            );
            owned = Some(result);
        }
        Prepared { text, read, owned }
    }
}

/// Times one phase of a prepared program at size `n`: the fastest of `runs` runs.
///
/// Each timed call drops its result inside the region, so the cost of freeing it counts.
fn measure(case: &Case, n: usize, phase: Phase, prepared: &mut Prepared, runs: usize) -> Duration {
    let mut best = Duration::MAX;
    for _ in 0..runs {
        let start = Instant::now();
        match phase {
            Phase::Read => {
                black_box(read_text(black_box(&prepared.text)));
            }
            Phase::Render => {
                let (map, read) = prepared.read.as_ref().expect("prepared for render");
                black_box(render_all(black_box(map), black_box(&read.diagnostics)));
            }
            Phase::Run => {
                let (map, read) = prepared.owned.as_ref().expect("prepared for run");
                let outcome = black_box(run_program(black_box(map), black_box(&read.program)));
                assert!(
                    matches!(outcome, Ok(Ran::Value { .. })),
                    "{}: the program must run to a value at size {n}, got {:?}",
                    case.name,
                    outcome.as_ref().map(|r| match r {
                        Ran::Value { text, .. } => text.clone(),
                        Ran::Stop { name, .. } => format!("stop {name}"),
                    })
                );
            }
            Phase::Lower => {
                let (map, read) = prepared.owned.as_ref().expect("prepared for lower");
                let module = black_box(lower_program(black_box(map), black_box(&read.program)));
                assert!(
                    module.is_ok(),
                    "{}: the program must lower at size {n}",
                    case.name
                );
            }
            Phase::Pipeline => unreachable!("the pipeline phase is not measured"),
            Phase::Own => {
                // The check is run again on the program it has already checked, as the check of
                // an already checked program costs the same as its first run.
                let (_, read) = prepared.owned.as_mut().expect("prepared for own");
                let diagnostics = black_box(check_ownership(black_box(&mut read.program)));
                assert!(
                    !has_errors(&diagnostics),
                    "{}: the program must pass the ownership check at size {n}",
                    case.name
                );
            }
        }
        best = best.min(start.elapsed());
    }
    best
}

struct Failure {
    case: &'static str,
    phase: Phase,
    small: Duration,
    large: Duration,
    ratio: f64,
}

#[test]
fn every_phase_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the scaling checks are skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let mut failures = Vec::new();
    for case in CASES {
        let phases: Vec<Phase> = case
            .phases
            .iter()
            .copied()
            .filter(|&phase| phase != Phase::Pipeline)
            .collect();
        let mut small_set = Prepared::new(case, case.base, &phases);
        let mut large_set = Prepared::new(case, case.base * FACTOR, &phases);
        for &phase in &phases {
            let mut small = measure(case, case.base, phase, &mut small_set, RUNS_SMALL);
            let mut large = measure(case, case.base * FACTOR, phase, &mut large_set, RUNS_LARGE);
            // A ratio over the limit is measured once more before it counts as a failure, since a
            // loaded machine can slow one of the two runs alone.
            if large.as_secs_f64() / small.as_secs_f64() > RATIO_LIMIT {
                small = measure(case, case.base, phase, &mut small_set, RUNS_SMALL);
                large = measure(case, case.base * FACTOR, phase, &mut large_set, RUNS_LARGE);
            }
            let ratio = large.as_secs_f64() / small.as_secs_f64();
            println!(
                "{:<22} {:<7} N={:<7} {:>10.3?}  8N={:<8} {:>10.3?}  ratio {:>6.2}",
                case.name,
                phase.name(),
                case.base,
                small,
                case.base * FACTOR,
                large,
                ratio
            );
            if ratio > RATIO_LIMIT {
                failures.push(Failure {
                    case: case.name,
                    phase,
                    small,
                    large,
                    ratio,
                });
            }
        }
    }
    if !failures.is_empty() {
        let mut message = format!(
            "{} phase(s) grow faster than {RATIO_LIMIT}x when size grows {FACTOR}x:\n",
            failures.len()
        );
        for failure in &failures {
            message.push_str(&format!(
                "  {} / {}: {:?} at N, {:?} at {FACTOR}N (ratio {:.2})\n",
                failure.case,
                failure.phase.name(),
                failure.small,
                failure.large,
                failure.ratio
            ));
        }
        panic!("{message}");
    }
}
