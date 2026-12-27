//! Scaling check of error unions: a union of `n` member types, with `n` postfix `?`s that each
//! widen one member to it, must check, lower and run in time that grows about linearly with `n`.
//! A union's constructors are the members' constructors, numbered once, and each widening is one
//! tag rewrite, so neither the checker's residue nor the code per `?` grows with the members.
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
const BASE: usize = 60;

/// A program with `n` error types, a union of all of them, and a function `run` with `n` `?`s:
/// the `k`-th widens the error type `Ek` to the union. The result is the last value, so `main`
/// prints `n`.
fn program(n: usize) -> String {
    let mut text = String::new();
    for k in 1..=n {
        text.push_str(&format!("type E{k} {{\n  | C{k}\n  | D{k} Int\n}}\n"));
        text.push_str(&format!(
            "fn f{k} (x : Int) -> Result[Int, E{k}] = if x == 0 {{ Err (D{k} x) }} else {{ Ok x }}\n"
        ));
    }
    let union = (1..=n)
        .map(|k| format!("E{k}"))
        .collect::<Vec<_>>()
        .join(" | ");
    text.push_str(&format!("fn run () -> Result[Int, {union}] = {{\n"));
    for k in 1..=n {
        text.push_str(&format!("  let x{k} = (f{k} {k})?\n"));
    }
    text.push_str(&format!("  Ok x{n}\n}}\n"));
    text.push_str("fn main () -> Int = match run () {\n  | Ok v -> v\n  | Err e -> 0\n}\n");
    text
}

fn write(name: &str, text: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "iona-union-scaling-{}-{name}.iona",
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
fn unions_with_many_members_grow_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the union scaling checks are skipped in a debug build; \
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
            println!("unions {phase:<9} {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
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
        "unions grow faster than {RATIO_LIMIT}x at {FACTOR}x the size:\n{}",
        failures.join("\n")
    );
}
