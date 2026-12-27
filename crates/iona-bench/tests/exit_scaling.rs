//! Scaling check of early exits: a program with `n` postfix `?`s, each leaving the function while
//! `n` owned records are still live, must check, lower and run in time that grows about linearly
//! with `n`. Each exit releases the records the path still holds through one shared exit chain, so
//! neither the checker's residue nor the back end's drops grow with `n` per exit.
//!
//! The check is the one the other scaling tests use: the time at `8N` over the time at `N` must
//! stay below `RATIO_LIMIT`. Run with `cargo test -p iona-bench --release`; a debug build prints a
//! note and passes.

use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 5;
const FACTOR: usize = 8;
const BASE: usize = 500;

/// A program with `n` records and `n` exits. Each `let x` may leave the function, while every
/// record bound before it is still held. The result is the last `x`, so `main` prints `n`.
fn program(n: usize) -> String {
    let mut text = String::from(
        "type P {\n  n : Int\n}\n\
         fn ok (k : Int) -> Result[Int, Int] = if k == 0 { Err 1 } else { Ok k }\n\
         fn run () -> Result[Int, Int] = {\n",
    );
    for i in 1..=n {
        text.push_str(&format!("  let p{i} = P {{ n = {i} }}\n"));
        text.push_str(&format!("  let x{i} = (ok p{i}.n)?\n"));
    }
    text.push_str(&format!("  Ok x{n}\n}}\n"));
    text.push_str("fn main () -> Int = match run () {\n  | Ok v -> v\n  | Err e -> 0 - e\n}\n");
    text
}

fn write(name: &str, text: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "iona-exit-scaling-{}-{name}.iona",
        std::process::id()
    ));
    std::fs::write(&path, text).expect("writable temporary directory");
    path
}

/// Times the front end and the checker on the file at `path`, and checks it is clean.
fn time_check(path: &Path) -> Duration {
    let start = Instant::now();
    let mut map = SourceMap::new();
    let read = black_box(load_program(&mut map, path).expect("the file reads"));
    let elapsed = start.elapsed();
    assert!(
        read.diagnostics.is_empty() && read.bugs.is_empty(),
        "the generated program checks cleanly"
    );
    elapsed
}

/// Times the back end: lowering, verification, building, emitting and running `main`.
fn time_back_end(path: &Path) -> Duration {
    let mut map = SourceMap::new();
    let read = load_program(&mut map, path).expect("the file reads");
    let start = Instant::now();
    let ran = black_box(run_main(&read.program, &map, &Limits::default()));
    let elapsed = start.elapsed();
    assert!(
        matches!(ran, Ok(Ran::Value { .. })),
        "the generated program runs to a value"
    );
    elapsed
}

#[test]
fn exits_with_live_records_grow_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the exit scaling checks are skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let small = write("small", &program(BASE));
    let large = write("large", &program(BASE * FACTOR));
    let best = |time: fn(&Path) -> Duration, path: &Path| {
        (0..RUNS)
            .map(|_| time(path))
            .min()
            .expect("RUNS is nonzero")
    };
    let mut failures = Vec::new();
    for (phase, time) in [
        ("check", time_check as fn(&Path) -> Duration),
        ("back end", time_back_end as fn(&Path) -> Duration),
    ] {
        let measure = || {
            let s = best(time, &small);
            let l = best(time, &large);
            let ratio = l.as_secs_f64() / s.as_secs_f64();
            println!("exits {phase:<9} {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
            ratio
        };
        // A ratio over the limit is measured once more, as in the other scaling tests.
        let mut ratio = measure();
        if ratio > RATIO_LIMIT {
            ratio = measure();
        }
        if ratio > RATIO_LIMIT {
            failures.push(format!("{phase}: ratio {ratio:.2}"));
        }
    }
    let _ = std::fs::remove_file(&small);
    let _ = std::fs::remove_file(&large);
    assert!(
        failures.is_empty(),
        "exits grow faster than {RATIO_LIMIT}x at {FACTOR}x the size:\n{}",
        failures.join("\n")
    );
}
