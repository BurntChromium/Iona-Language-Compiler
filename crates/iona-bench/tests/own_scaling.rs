//! Scaling check of the ownership check's use-mode pass: it must grow about linearly with the
//! program's size. The check is the one `scaling.rs` uses: the time at `8N` over the time at `N`
//! must stay below `RATIO_LIMIT`, where linear is about 8 and quadratic about 64.
//!
//! The two shapes are the ones that made the pass quadratic: a block of lets whose values are
//! references, which each walked the rest of the block, and a path read many fields deep, whose
//! root each node walked to. Resolution, desugaring and inference are done before the clock starts, and each
//! timed run gets its own copy, since the check writes into the program it is given.
//!
//! Run with `cargo test -p iona-bench --release`. A debug build prints a note and passes.

use std::hint::black_box;
use std::path::Path;
use std::time::{Duration, Instant};

use iona_base::SourceMap;
use iona_bench::surface::{field_path, many_impls, reference_lets, stage};

const RATIO_LIMIT: f64 = 20.0;
const RUNS_SMALL: usize = 3;
const RUNS_LARGE: usize = 2;
const FACTOR: usize = 8;
const BASE: usize = 1_000;

/// Times the checker alone on a surface program: the fastest is kept by the caller. The program is
/// read, desugared and inferred first, outside the clock, and must check cleanly.
fn time_check(text: &str, n: usize) -> Duration {
    let mut map = SourceMap::new();
    let resolution = stage::resolve(&mut map, Path::new("own_scaling.iona"), text);
    assert!(!resolution.has_errors(), "the program resolves at size {n}");
    let mut desugared = stage::desugar(&map, &resolution);
    assert!(
        desugared.diagnostics.is_empty(),
        "the program desugars at size {n}"
    );
    let inferred = stage::infer(&mut desugared.program);
    assert!(inferred.is_empty(), "the program infers at size {n}");
    let start = Instant::now();
    let checked = black_box(stage::check(&mut desugared.program));
    let elapsed = start.elapsed();
    assert!(checked.is_empty(), "the program checks at size {n}");
    elapsed
}

/// A generator of a shape's program at a size.
type Generator = fn(usize) -> String;

/// Checks one shape: the fastest run at `BASE` over the fastest at `FACTOR` times it. Returns the
/// ratio, and reports it.
fn ratio_of(name: &str, generate: Generator) -> f64 {
    let small_text = generate(BASE);
    let large_text = generate(BASE * FACTOR);
    let best = |text: &str, n: usize, runs: usize| {
        (0..runs)
            .map(|_| time_check(text, n))
            .min()
            .expect("runs is nonzero")
    };
    let small = best(&small_text, BASE, RUNS_SMALL);
    let large = best(&large_text, BASE * FACTOR, RUNS_LARGE);
    let ratio = large.as_secs_f64() / small.as_secs_f64();
    println!(
        "own {name:<16} N={BASE} {small:>10.3?}  {FACTOR}N {large:>10.3?}  ratio {ratio:>6.2}"
    );
    ratio
}

#[test]
fn the_use_mode_pass_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the use-mode scaling check is skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    // All shapes run in this one test, so that no two of them time each other in parallel.
    let shapes: [(&str, Generator); 3] = [
        ("reference_lets", reference_lets),
        ("field_path", field_path),
        ("many_impls", many_impls),
    ];
    let mut failures = Vec::new();
    for (name, generate) in shapes {
        let ratio = ratio_of(name, generate);
        if ratio > RATIO_LIMIT {
            failures.push(format!("{name} (ratio {ratio:.2})"));
        }
    }
    assert!(
        failures.is_empty(),
        "the use-mode pass grows faster than {RATIO_LIMIT}x at {FACTOR}x the size: {}",
        failures.join(", ")
    );
}
