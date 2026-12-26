//! Scaling checks: each phase of each case must grow about linearly with program size.
//!
//! For every case and phase, the time at size `N` and at `8N` is measured (best of several
//! runs each), and the check fails when the ratio exceeds `RATIO_LIMIT`. Linear growth gives a
//! ratio near 8 and quadratic growth near 64, so the limit sits between them.
//!
//! The checks only mean something with optimization. In a debug build they print a note and
//! pass. Run them with `cargo test -p iona-bench --release`.
//!
//! All cases run in this one test, so that no two of them time each other in parallel.

use std::hint::black_box;
use std::time::{Duration, Instant};

use iona::pipeline::Ran;
use iona_bench::{
    CASES, Case, Phase, check_ownership, has_error, lower_program, pipeline_text, read_text,
    render_all, run_program, sort_for_render,
};

/// The largest ratio of time at `8N` to time at `N` that passes.
const RATIO_LIMIT: f64 = 20.0;
/// Runs of each measurement; the fastest is kept.
const RUNS: usize = 5;
/// The size multiplier of the large measurement.
const FACTOR: usize = 8;

/// Times one phase of a case at size `n`: the fastest of `RUNS` runs.
///
/// The program is generated, and the phases before this one are run, outside the timed
/// region. Each timed call drops its result inside the region, so the cost of freeing it counts.
fn measure(case: &Case, n: usize, phase: Phase) -> Duration {
    let text = (case.generate)(n);
    let mut read_result = read_text(&text);
    sort_for_render(&read_result.0, &mut read_result.1);
    let (map, read) = &read_result;
    // The ownership check writes its residue into the program, so it gets a read of its own.
    let mut owned = read_text(&text);
    if matches!(phase, Phase::Lower | Phase::Run) {
        // The lowering and the run read the residue, so the check runs once beforehand.
        assert!(
            !has_error(&check_ownership(&mut owned.1.program)),
            "{}: the program must pass the ownership check at size {n}",
            case.name
        );
    }
    let mut best = Duration::MAX;
    for _ in 0..RUNS {
        let start = Instant::now();
        match phase {
            Phase::Read => {
                black_box(read_text(black_box(&text)));
            }
            Phase::Render => {
                black_box(render_all(black_box(map), black_box(&read.diagnostics)));
            }
            Phase::Run => {
                let outcome = black_box(run_program(
                    black_box(&owned.0),
                    black_box(&owned.1.program),
                ));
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
                let module = black_box(lower_program(
                    black_box(&owned.0),
                    black_box(&owned.1.program),
                ));
                assert!(
                    module.is_ok(),
                    "{}: the program must lower at size {n}",
                    case.name
                );
            }
            Phase::Pipeline => {
                let outcome = black_box(pipeline_text(black_box(&text)));
                assert!(
                    matches!(outcome, Ok(Ran::Value { .. })),
                    "{}: the whole pipeline must run to a value at size {n}",
                    case.name
                );
            }
            Phase::Own => {
                let diagnostics = black_box(check_ownership(black_box(&mut owned.1.program)));
                assert!(
                    !has_error(&diagnostics),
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
        for &phase in case.phases {
            let small = measure(case, case.base, phase);
            let large = measure(case, case.base * FACTOR, phase);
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
