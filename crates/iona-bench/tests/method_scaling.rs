//! Scaling check of method calls: resolution, desugaring, inference and ownership of a program with
//! many types, each with many methods, and many method calls on their values must grow about
//! linearly with the program's size. The check is the one `scaling.rs` uses: the time at `8N` over
//! the time at `N` must stay below `RATIO_LIMIT`, where linear is about 8 and quadratic about 64.
//!
//! Each unit is a type with a generic method, methods that call one another, and a `get` that every
//! unit shares, so the name is one method of each type. Method calls are looked up by the receiver's
//! type, and the call graph has one edge per call, so a name shared by many types must not cost a
//! quadratic number of edges. `main` calls each unit's methods through a chain of lets.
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
const BASE: usize = 300;

/// A program of `n` units, each a type with four methods and a generic method, and `main` calling
/// every method of every unit.
fn program(n: usize) -> HashMap<String, String> {
    let mut source = String::new();
    for k in 0..n {
        source.push_str(&format!(
            "type Counter{k} {{\n\
             \x20 n : Int\n\
             \x20 pub fn get (self : view Self) -> Int = self.n\n\
             \x20 pub fn add{k} (self : view Self) (d : Int) -> Int = self.n + d\n\
             \x20 pub fn bump (self : edit Self) -> () = self.n := self.n + 1\n\
             \x20 pub fn both{k} (self : view Self) (d : Int) -> Int = self.get () + self.add{k} d\n\
             }}\n\
             type Cell{k}[A] {{\n\
             \x20 v : A\n\
             \x20 pub fn keep[B] (self : view Self) (x : B) -> B = x\n\
             }}\n\n"
        ));
    }
    source.push_str("fn main () -> Int = {\n  let s0 = 0\n");
    for k in 0..n {
        let prev = k;
        source.push_str(&format!(
            "  let c{k} = Counter{k} {{ n = {k} }}\n\
             \x20 c{k}.bump ()\n\
             \x20 let cell{k} = Cell{k} {{ v = {k} }}\n\
             \x20 let s{next} = s{prev} + c{k}.both{k} 1 + c{k}.get () + c{k}.add{k} 2 + cell{k}.keep {k}\n",
            next = k + 1
        ));
    }
    source.push_str(&format!("  s{n}\n}}\n"));
    let mut files = HashMap::new();
    files.insert("main.iona".to_string(), source);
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
        "the generated program resolves cleanly: {:?}",
        resolution
            .diagnostics
            .iter()
            .map(|d| d.code.name())
            .collect::<Vec<_>>()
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
fn method_calls_grow_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the method scaling check is skipped in a debug build; \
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
        println!("method {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}  (attempt {attempt})");
        if ratio <= RATIO_LIMIT {
            return;
        }
    }
    panic!("method call checking ratio {ratio:.2} at {FACTOR}x the size exceeds {RATIO_LIMIT}");
}

#[test]
fn the_generated_method_program_checks_at_a_small_size() {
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
