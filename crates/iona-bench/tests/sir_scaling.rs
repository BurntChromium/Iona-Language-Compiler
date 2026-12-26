//! Scaling checks of the SIR compiler: verifying the SIR and building MIR from it must each grow
//! about linearly with module size. The check is the one `mir_scaling.rs` uses: the time at `8N`
//! over the time at `N` must stay below `RATIO_LIMIT`.
//!
//! Run with `cargo test -p iona-bench --release`. A debug build prints a note and passes.

use std::hint::black_box;
use std::time::{Duration, Instant};

use iona_bench::sir::{arms_fill_different_locals, wide_match_releases};
use iona_mir::build::build;
use iona_sir::{parse, verify};

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 5;
const FACTOR: usize = 8;

const WIDE_BASE: usize = 1_000;
const ARMS_BASE: usize = 500;

type Generator = fn(usize) -> String;

fn best(mut work: impl FnMut() -> Duration) -> Duration {
    (0..RUNS).map(|_| work()).min().expect("RUNS is nonzero")
}

type Timer = fn(&iona_sir::Module) -> Duration;

fn time_verify(module: &iona_sir::Module) -> Duration {
    let start = Instant::now();
    verify(black_box(module)).expect("the generated module verifies");
    start.elapsed()
}

fn time_build(module: &iona_sir::Module) -> Duration {
    let start = Instant::now();
    black_box(build(black_box(module)).expect("the generated module builds"));
    start.elapsed()
}

#[test]
fn sir_phases_grow_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the SIR scaling checks are skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let shapes: [(&str, Generator, usize); 2] = [
        ("wide-match", wide_match_releases, WIDE_BASE),
        ("arms-different", arms_fill_different_locals, ARMS_BASE),
    ];
    let mut failures = Vec::new();
    for (name, generate, base) in shapes {
        let small_text = generate(base);
        let large_text = generate(base * FACTOR);
        let small = parse(&small_text).expect("the generated module parses");
        let large = parse(&large_text).expect("the generated module parses");
        let phases: [(&str, Timer); 2] = [("verify", time_verify), ("build", time_build)];
        for (phase, time) in phases {
            let s = best(|| time(&small));
            let l = best(|| time(&large));
            let ratio = l.as_secs_f64() / s.as_secs_f64();
            println!("{name:<15} {phase:<8} {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
            if ratio > RATIO_LIMIT {
                failures.push(format!("{name} {phase}: ratio {ratio:.2}"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "SIR phases grow faster than {RATIO_LIMIT}x:\n{}",
        failures.join("\n")
    );
}

#[test]
fn the_generated_programs_verify_and_build_at_small_sizes() {
    for generate in [wide_match_releases as Generator, arms_fill_different_locals] {
        for n in [1, 2, 5] {
            let module = parse(&generate(n)).expect("parses");
            verify(&module).expect("verifies");
            build(&module).expect("builds");
        }
    }
}
