//! Scaling check of the whole front end and checker, end to end: a surface program is read from
//! its file, resolved, desugared, inferred and checked for ownership, and the time must grow about
//! linearly with its size. Each generated function nests matches three deep and passes fresh
//! records as view arguments, so both the nesting and the temporaries are exercised.
//!
//! The check is the one the other scaling tests use: the time at `8N` over the time at `N` must
//! stay below `RATIO_LIMIT`. Run with `cargo test -p iona-bench --release`; a debug build prints a
//! note and passes.
//!
//! The same check runs on each stage of a surface program from `iona_bench::surface::mixed`, timed
//! alone on the output of the stage before it, so that a stage which grows faster than the whole
//! cannot hide inside the whole. The stages run in this one test, so that no two time each other.

use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_bench::surface::{mixed, stage};
use iona_vm::Limits;

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 3;
const FACTOR: usize = 8;
const BASE: usize = 250;

/// A program of `n` functions. Each nests matches three deep, and makes four temporaries.
fn program(n: usize) -> String {
    let mut text = String::from(
        "type List { | Nil | Cons Int List }\n\
         type P { x : Int, y : Int }\n\
         fn mk (n : Int) = P { x = n, y = n * 2 }\n\
         fn addp (a : Int) (p : view P) -> Int = a + p.x\n",
    );
    for k in 0..n {
        text.push_str(&format!(
            "fn f{k} (a : Int) (l : view List) -> Int = match l {{\n  \
             | Nil -> addp (a + {k}) (P {{ x = {k}, y = 1 }})\n  \
             | Cons h t -> match t {{\n    \
             | Nil -> addp (h + a) (mk {k})\n    \
             | Cons h2 t2 -> match t2 {{\n      \
             | Nil -> addp h2 (P {{ x = a, y = h }})\n      \
             | Cons h3 t3 -> addp (h3 + {k}) (mk (h2 + a))\n    }}\n  }}\n}}\n"
        ));
    }
    text.push_str(&format!(
        "fn main () -> Int = f{} 1 (Cons 1 (Cons 2 (Cons 3 (Cons 4 Nil))))\n",
        n - 1
    ));
    text
}

/// Writes a program to a fresh file, and returns its path.
fn write(name: &str, text: &str) -> PathBuf {
    let path =
        std::env::temp_dir().join(format!("iona-scaling-{}-{name}.iona", std::process::id()));
    std::fs::write(&path, text).expect("writable temporary directory");
    path
}

/// Times the front end and the checker on the file at `path`, and checks it is clean.
fn time_front_end(path: &Path) -> Duration {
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

#[test]
fn the_front_end_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the end-to-end scaling check is skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let small = write("small", &program(BASE));
    let large = write("large", &program(BASE * FACTOR));
    let best = |path: &Path| {
        (0..RUNS)
            .map(|_| time_front_end(path))
            .min()
            .expect("RUNS is nonzero")
    };
    let s = best(&small);
    let l = best(&large);
    let ratio = l.as_secs_f64() / s.as_secs_f64();
    println!("pipeline {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
    assert!(
        ratio <= RATIO_LIMIT,
        "end-to-end ratio {ratio:.2} at {FACTOR}x the size exceeds {RATIO_LIMIT}"
    );
    // The large program also runs. `main` calls the last function with `k = 8N - 1`, on the list
    // 1, 2, 3, 4: the third cell's arm gives `(3 + k) + 3`, which is 2005 at `k = 1999`.
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &large).expect("the file reads");
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, .. }) => assert_eq!(text, "2005"),
        _ => panic!("the large program runs to a value"),
    }
    let _ = std::fs::remove_file(&small);
    let _ = std::fs::remove_file(&large);
    every_stage_grows_about_linearly();
}

/// The size of the small surface program, in functions. The large one is `FACTOR` times it.
const STAGE_BASE: usize = 125;

/// The surface stages, in order. Each is timed on the output of the stage before it.
const STAGES: [&str; 8] = [
    "lex",
    "parse",
    "resolve",
    "desugar",
    "infer",
    "own",
    "lower",
    "mir_bytecode",
];

/// Records a stage's time, keeping the fastest.
fn keep(best: &mut [Duration; 8], index: usize, elapsed: Duration) {
    best[index] = best[index].min(elapsed);
}

/// Times every stage of the mixed surface program of `n` functions: the fastest of `runs` runs
/// per stage. Each run builds the input of every stage from the stages before it, outside the
/// timed calls.
fn time_stages(n: usize, runs: usize) -> [Duration; 8] {
    let text = mixed(n);
    let path = std::path::Path::new("scaling.iona");
    let mut best = [Duration::MAX; 8];
    for _ in 0..runs {
        let mut map = SourceMap::new();
        let file = map
            .add("scaling.iona", text.clone())
            .expect("the program fits");
        let start = Instant::now();
        black_box(stage::lex(black_box(file), black_box(&text)));
        keep(&mut best, 0, start.elapsed());

        let start = Instant::now();
        black_box(stage::parse(black_box(file), black_box(&text)));
        keep(&mut best, 1, start.elapsed());

        let mut map = SourceMap::new();
        let start = Instant::now();
        let resolution = black_box(stage::resolve(&mut map, path, &text));
        keep(&mut best, 2, start.elapsed());
        assert!(
            !resolution.has_errors(),
            "the mixed program resolves at size {n}"
        );

        let start = Instant::now();
        let mut desugared = black_box(stage::desugar(&map, &resolution));
        keep(&mut best, 3, start.elapsed());
        assert!(
            desugared.diagnostics.is_empty(),
            "the mixed program desugars at size {n}"
        );

        let start = Instant::now();
        let inferred = black_box(stage::infer(&mut desugared.program));
        keep(&mut best, 4, start.elapsed());
        assert!(inferred.is_empty(), "the mixed program infers at size {n}");

        let start = Instant::now();
        let checked = black_box(stage::check(&mut desugared.program));
        keep(&mut best, 5, start.elapsed());
        assert!(checked.is_empty(), "the mixed program checks at size {n}");

        let start = Instant::now();
        let module = black_box(stage::lower(&map, &desugared.program));
        keep(&mut best, 6, start.elapsed());

        let start = Instant::now();
        black_box(stage::backend(black_box(&module)));
        keep(&mut best, 7, start.elapsed());
    }
    best
}

fn every_stage_grows_about_linearly() {
    if cfg!(debug_assertions) {
        return;
    }
    // The stages' inputs are built from the stages before them on every run, so one run at the
    // large size keeps this check short. The small size is the fastest of three runs.
    let small = time_stages(STAGE_BASE, 3);
    let large = time_stages(STAGE_BASE * FACTOR, 1);
    let mut failures = Vec::new();
    for (index, name) in STAGES.iter().enumerate() {
        let ratio = large[index].as_secs_f64() / small[index].as_secs_f64();
        println!(
            "surface {name:<13} N={STAGE_BASE} {:>10.3?}  {}N {:>10.3?}  ratio {ratio:>6.2}",
            small[index], FACTOR, large[index]
        );
        if ratio > RATIO_LIMIT {
            failures.push(format!("{name} (ratio {ratio:.2})"));
        }
    }
    assert!(
        failures.is_empty(),
        "surface stages grow faster than {RATIO_LIMIT}x at {FACTOR}x the size: {}",
        failures.join(", ")
    );
}
