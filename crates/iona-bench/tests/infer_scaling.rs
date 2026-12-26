//! Scaling check of type inference: it must grow about linearly with the program's size. The check
//! is the one `scaling.rs` uses: the time at `8N` over the time at `N` must stay below
//! `RATIO_LIMIT`, where linear is about 8 and quadratic about 64. Resolution and desugaring are
//! done before the clock starts, and each timed run gets its own desugared copy, since inference
//! writes into the program it is given.
//!
//! The program has two shapes that stress the algorithms: a chain of private functions whose
//! results are omitted and whose bodies read fields of earlier results, and a ring of functions
//! that call one another, so that one strongly connected component holds every function.
//!
//! Run with `cargo test -p iona-bench --release`. A debug build prints a note and passes.

use std::collections::HashMap;
use std::hint::black_box;
use std::io;
use std::path::Path;
use std::time::{Duration, Instant};

use iona_base::SourceMap;
use iona_core::Program;
use iona_desugar::desugar;
use iona_resolve::{Resolution, resolve_entry};

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 5;
const FACTOR: usize = 8;
const BASE: usize = 1_000;

/// A program of `n` functions in each shape. The chain's `g{k}` reads a field of the result of
/// `g{k-1}`, which is checked first, so each result is settled before the next is read. The ring's
/// `r{k}` calls `r{k+1}`, and the last calls `r0`, so the whole ring is one component.
fn program(n: usize) -> HashMap<String, String> {
    let mut main = String::from(
        "type P { | P { a : Int, b : Int } }\n\n\
         fn g0 (p : P) = p.a\n",
    );
    for k in 1..n {
        main.push_str(&format!(
            "fn g{k} (p : P) = {{\n  let q = g{}(p)\n  q + p.b\n}}\n",
            k - 1
        ));
    }
    main.push('\n');
    for k in 0..n {
        let next = if k + 1 == n { 0 } else { k + 1 };
        main.push_str(&format!(
            "fn r{k} (n : Int) = if n == 0 {{ 1 }} else {{ r{next}(n - 1) }}\n"
        ));
    }
    main.push_str(&format!(
        "\nfn main () -> Int = g{}(P 1 2) + r0(3)\n",
        n - 1
    ));
    let mut files = HashMap::new();
    files.insert("main.iona".to_string(), main);
    files
}

/// Resolves a program, which must resolve cleanly.
fn resolve(files: &HashMap<String, String>) -> (SourceMap, Resolution) {
    let mut map = SourceMap::new();
    let mut read = |path: &Path| -> io::Result<String> {
        let rel = path
            .strip_prefix("/src")
            .unwrap_or(path)
            .to_string_lossy()
            .trim_start_matches('/')
            .to_string();
        files
            .get(&rel)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "no such file"))
    };
    let resolution = resolve_entry(&mut map, Path::new("/src/main.iona"), &mut read);
    assert!(
        resolution.diagnostics.is_empty(),
        "the generated program resolves cleanly"
    );
    (map, resolution)
}

/// `RUNS` desugared copies of the program, each ready for inference, which must be clean.
fn prepared(files: &HashMap<String, String>) -> Vec<Program> {
    let (map, resolution) = resolve(files);
    (0..RUNS)
        .map(|_| {
            let out = desugar(&map, &resolution);
            assert!(
                out.diagnostics.is_empty() && out.bugs.is_empty(),
                "the generated program desugars cleanly"
            );
            out.program
        })
        .collect()
}

/// The fastest of the timings, each run of inference on its own copy.
fn best(copies: Vec<Program>) -> Duration {
    copies
        .into_iter()
        .map(|mut program| {
            let start = Instant::now();
            let diagnostics = black_box(iona_infer::infer(&mut program));
            let elapsed = start.elapsed();
            assert!(
                diagnostics.is_empty(),
                "the generated program type checks: {:?}",
                diagnostics
                    .iter()
                    .map(|d| d.code.name())
                    .collect::<Vec<_>>()
            );
            elapsed
        })
        .min()
        .expect("RUNS is nonzero")
}

#[test]
fn inference_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the inference scaling check is skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let s = best(prepared(&program(BASE)));
    let l = best(prepared(&program(BASE * FACTOR)));
    let ratio = l.as_secs_f64() / s.as_secs_f64();
    println!("infer {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
    assert!(
        ratio <= RATIO_LIMIT,
        "inference ratio {ratio:.2} at {FACTOR}x the size exceeds {RATIO_LIMIT}"
    );
}

#[test]
fn the_generated_program_type_checks_at_a_small_size() {
    let copies = prepared(&program(16));
    for mut program in copies {
        let diagnostics = iona_infer::infer(&mut program);
        assert!(
            diagnostics.is_empty(),
            "{:?}",
            diagnostics
                .iter()
                .map(|d| d.code.name())
                .collect::<Vec<_>>()
        );
    }
}
