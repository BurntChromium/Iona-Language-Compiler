//! Scaling check of traits: resolution, desugaring, inference and ownership, and then lowering and
//! monomorphization, of a program with many traits, implementations, bounded generic functions and
//! call sites must grow about linearly with the program's size. The check is the one `scaling.rs`
//! uses: the time at `8N` over the time at `N` must stay below `RATIO_LIMIT`, where linear is about 8
//! and quadratic about 64. Resolution and desugaring are done before the clock starts; each timed
//! run gets its own desugared copy, since inference and ownership write into the program they are
//! given.
//!
//! Each unit of the program is a trait with a required method and a default method that calls it, a
//! data type that implements the trait, a generic data type whose generic implementation is bounded by
//! the trait, a generic function bounded by the trait that calls both methods, and calls of each in
//! `main`. Each unit's names are its own, so the program grows with its units, and every call of a
//! bounded function or of a default method is an evidence term of the core.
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
const BASE: usize = 400;

/// A program of `n` units, each with a trait, an implementation for its own data type, a bounded
/// generic function, and calls of each in `main` through a chain of lets.
fn program(n: usize) -> HashMap<String, String> {
    let mut main = String::new();
    for k in 0..n {
        // The generic implementation's receiver is `Self` in even units and the spelled-out head in odd ones.
        let recv = if k % 2 == 0 {
            "Self".to_string()
        } else {
            format!("W{k}[A]")
        };
        main.push_str(&format!(
            "type D{k} {{\n  x : Int\n}}\n\
             trait T{k} {{\n  fn m{k} (self : view Self) -> Int\n  \
             fn d{k} (self : view Self) -> Int = self.m{k} + 1\n}}\n\
             impl T{k} for D{k} {{\n  fn m{k} (self : view D{k}) -> Int = self.x\n}}\n\
             type W{k}[A] {{\n  | Wrap{k} A\n}}\n\
             impl[A] T{k} for W{k}[A] where A : T{k} {{\n  fn m{k} (self : view {recv}) -> Int = match self {{\n    \
             | Wrap{k} x -> x.m{k}\n  }}\n}}\n\
             fn use{k}[A] (v : view A) -> Int where A : T{k} = v.m{k} + v.m{k} + v.d{k}\n\n"
        ));
    }
    main.push_str("fn main () -> Int = {\n  let s0 = 0\n");
    for k in 0..n {
        main.push_str(&format!(
            "  let s{next} = s{k} + use{k} (D{k} {{ x = {k} }}) + (D{k} {{ x = 1 }}).m{k} \
             + (D{k} {{ x = 2 }}).d{k} + (Wrap{k} (D{k} {{ x = 3 }})).m{k}\n",
            next = k + 1
        ));
    }
    main.push_str(&format!("  s{n}\n}}\n"));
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

/// `RUNS` desugared copies of the program, each ready for checking, which must be clean.
fn prepared(files: &HashMap<String, String>) -> Vec<Program> {
    let (map, resolution) = resolve(files);
    (0..RUNS)
        .map(|_| {
            let out = desugar(&map, &resolution);
            assert!(
                out.diagnostics.is_empty() && out.bugs.is_empty(),
                "the generated program desugars cleanly: {:?}",
                out.diagnostics
                    .iter()
                    .map(|d| d.code.name())
                    .collect::<Vec<_>>()
            );
            out.program
        })
        .collect()
}

/// The fastest of the timings of inference and ownership, each run on its own copy.
fn best(copies: Vec<Program>) -> Duration {
    copies
        .into_iter()
        .map(|mut program| {
            let start = Instant::now();
            let mut diagnostics = black_box(iona_infer::infer(&mut program));
            diagnostics.extend(black_box(iona_check::check(&mut program)));
            let elapsed = start.elapsed();
            assert!(
                diagnostics.is_empty(),
                "the generated program checks: {:?}",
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
fn trait_checking_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the trait scaling check is skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    // A ratio over the limit is measured once more: a loaded machine can slow the small run alone.
    // The check fails only when the second measurement is over the limit too.
    let mut ratio = 0.0;
    for attempt in 1..=2 {
        let s = best(prepared(&program(BASE)));
        let l = best(prepared(&program(BASE * FACTOR)));
        ratio = l.as_secs_f64() / s.as_secs_f64();
        println!("trait   {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}  (attempt {attempt})");
        if ratio <= RATIO_LIMIT {
            return;
        }
    }
    panic!("trait checking ratio {ratio:.2} at {FACTOR}x the size exceeds {RATIO_LIMIT}");
}

#[test]
fn the_generated_trait_program_checks_at_a_small_size() {
    for mut program in prepared(&program(16)) {
        let mut diagnostics = iona_infer::infer(&mut program);
        diagnostics.extend(iona_check::check(&mut program));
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

/// The lower and monomorphize phases of a checked program, with the source map they read names from:
/// the copies are checked before the clock starts, and each timed run gets one.
fn checked(files: &HashMap<String, String>, copies: usize) -> (SourceMap, Vec<Program>) {
    let (map, resolution) = resolve(files);
    let programs = (0..copies)
        .map(|_| {
            let mut out = desugar(&map, &resolution);
            assert!(out.diagnostics.is_empty() && out.bugs.is_empty());
            let mut diagnostics = iona_infer::infer(&mut out.program);
            diagnostics.extend(iona_check::check(&mut out.program));
            assert!(diagnostics.is_empty(), "the generated program checks");
            out.program
        })
        .collect();
    (map, programs)
}

/// The fastest of the timings of lowering to SIR and monomorphizing, each run on its own copy.
fn best_mono(map: &SourceMap, copies: Vec<Program>) -> Duration {
    copies
        .into_iter()
        .map(|mut program| {
            let start = Instant::now();
            let (module, origins) =
                black_box(iona_sir::lower_with_defs(black_box(&program), map).expect("it lowers"));
            let mono =
                black_box(iona_sir::monomorphize(&mut program, &module, &origins).map(|_| ()));
            let elapsed = start.elapsed();
            assert!(mono.is_ok(), "the generated program monomorphizes");
            elapsed
        })
        .min()
        .expect("RUNS is nonzero")
}

#[test]
fn trait_monomorphization_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the trait monomorphization check is skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    // As for checking: a ratio over the limit is measured once more before the check fails.
    let mut ratio = 0.0;
    for attempt in 1..=2 {
        let (map, small) = checked(&program(BASE), RUNS);
        let s = best_mono(&map, small);
        let (map, large) = checked(&program(BASE * FACTOR), RUNS);
        let l = best_mono(&map, large);
        ratio = l.as_secs_f64() / s.as_secs_f64();
        println!("tmono   {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}  (attempt {attempt})");
        if ratio <= RATIO_LIMIT {
            return;
        }
    }
    panic!("trait monomorphization ratio {ratio:.2} at {FACTOR}x the size exceeds {RATIO_LIMIT}");
}

#[test]
fn the_generated_trait_program_monomorphizes_and_verifies_at_a_small_size() {
    let (map, copies) = checked(&program(16), 1);
    for mut program in copies {
        let (module, origins) = iona_sir::lower_with_defs(&program, &map).expect("it lowers");
        let (mono, _) =
            iona_sir::monomorphize(&mut program, &module, &origins).expect("it monomorphizes");
        iona_sir::verify(&mono).expect("the monomorphic module verifies");
        assert!(
            mono.fns.iter().all(|f| f.type_names.is_empty()),
            "no generic function is left"
        );
    }
}
