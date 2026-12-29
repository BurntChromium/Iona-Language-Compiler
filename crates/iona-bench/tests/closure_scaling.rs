//! Scaling checks for first-class closures, `Ty::Fn`, `Kind::FnRef`, and open function-value
//! effect rows (`{ℓ | e}`).
//!
//! Each check compares the time at `8N` over the time at `N` against `RATIO_LIMIT` (`20.0`),
//! where linear is ~8 and quadratic is ~64.
//!
//! Run with `cargo test -p iona-bench --release --test closure_scaling -- --nocapture`.
//! Debug builds print a note and pass.

use std::hint::black_box;
use std::io;
use std::path::Path;
use std::time::{Duration, Instant};

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_core::Program;
use iona_desugar::desugar;
use iona_resolve::{Resolution, resolve_entry};
use iona_vm::Limits;

const RATIO_LIMIT: f64 = 20.0;
const FACTOR: usize = 8;
const RUNS: usize = 5;
const BASE_CALLBACKS: usize = 500;
const BASE_CLOSURES: usize = 500;

/// Generates `n` functions mixing pure and effectful callbacks via open row tails and invoking
/// them under a `with` handler.
fn callback_program(n: usize) -> String {
    let mut src = String::from(
        "resource clock {\n\
           fn now -> Int\n\
         }\n\
         type FakeClock {\n\
           t : Int\n\
           fn now (self : view FakeClock) -> Int = self.t\n\
         }\n\
         fn pure_cb (x : Int) -> Int = x + 1\n\
         fn clock_cb (x : Int) -> Int ! {clock.now} = x + clock.now\n",
    );
    for k in 0..n {
        src.push_str(&format!(
            "fn pick{k} (c : Bool) -> fn (Int) -> Int ! {{clock.now}} =\n\
               if c {{ pure_cb }} else {{ clock_cb }}\n"
        ));
    }
    src.push_str("fn main () -> Int = with clock = FakeClock { t = 1 } {\n");
    for k in 0..n {
        src.push_str(&format!("  let f{k} = pick{k} False\n"));
    }
    src.push_str("  let acc = 0\n");
    for k in 0..n {
        src.push_str(&format!("  let acc = acc + f{k} 0\n"));
    }
    src.push_str("  acc\n}\n");
    src
}

/// Generates `n` functions that each bind a local and construct/invoke a capturing closure.
/// Stresses `iona-desugar` lambda capture framing when the module has O(N) total resolver locals.
fn closure_program(n: usize) -> String {
    let mut src = String::from("fn apply (f : fn (Int) -> Int) (x : Int) -> Int = f x\n");
    for k in 0..n {
        src.push_str(&format!(
            "fn h{k} (base : Int) -> Int = {{\n\
               let k = base + {k}\n\
               apply (fn (x : Int) -> x + k) 1\n\
             }}\n"
        ));
    }
    src.push_str("fn main () -> Int = {\n  let acc = 0\n");
    for k in 0..n {
        src.push_str(&format!("  let acc = acc + h{k} 1\n"));
    }
    src.push_str("  acc\n}\n");
    src
}

fn resolve(text: &str) -> (SourceMap, Resolution) {
    let mut map = SourceMap::new();
    let mut read = |path: &Path| -> io::Result<String> {
        if path.ends_with("main.iona") {
            Ok(text.to_string())
        } else {
            Err(io::Error::new(io::ErrorKind::NotFound, "no such file"))
        }
    };
    let resolution = resolve_entry(&mut map, Path::new("/src/main.iona"), &mut read);
    assert!(
        resolution.diagnostics.is_empty(),
        "resolve failed: {:?}",
        resolution.diagnostics
    );
    (map, resolution)
}

fn best_desugar(map: &SourceMap, resolution: &Resolution) -> Duration {
    (0..RUNS)
        .map(|_| {
            let start = Instant::now();
            let out = black_box(desugar(map, resolution));
            let elapsed = start.elapsed();
            assert!(
                out.diagnostics.is_empty() && out.bugs.is_empty(),
                "desugar failed: {:?} {:?}",
                out.diagnostics,
                out.bugs
            );
            elapsed
        })
        .min()
        .expect("RUNS > 0")
}

fn best_infer(copies: Vec<Program>) -> Duration {
    copies
        .into_iter()
        .map(|mut program| {
            let start = Instant::now();
            let diags = black_box(iona_infer::infer(&mut program));
            let elapsed = start.elapsed();
            assert!(diags.is_empty(), "infer failed: {diags:?}");
            elapsed
        })
        .min()
        .expect("RUNS > 0")
}

fn best_run_e2e(name: &str, text: &str) -> Duration {
    let dir = std::env::temp_dir().join(format!("iona-clo-scale-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("writable temp dir");
    let path = dir.join("main.iona");
    std::fs::write(&path, text).expect("write source");
    let result = (0..RUNS)
        .map(|_| {
            let start = Instant::now();
            let mut map = SourceMap::new();
            let read = load_program(&mut map, &path).expect("load_program");
            assert!(read.bugs.is_empty(), "bugs: {:?}", read.bugs);
            assert!(
                read.diagnostics.is_empty(),
                "diagnostics: {:?}",
                read.diagnostics
            );
            match run_main(&read.program, &map, &Limits::default()).expect("run_main") {
                Ran::Value { run, .. } => {
                    assert!(run.leaks.is_empty(), "leaks: {:?}", run.leaks);
                }
                Ran::Stop { name: stop, .. } => panic!("stopped: {stop}"),
            }
            start.elapsed()
        })
        .min()
        .expect("RUNS > 0");
    let _ = std::fs::remove_dir_all(&dir);
    result
}

#[test]
fn closure_programs_run_at_small_size() {
    let cb = callback_program(8);
    let _ = best_run_e2e("cb_small", &cb);
    let cl = closure_program(8);
    let _ = best_run_e2e("cl_small", &cl);
}

#[test]
fn open_row_callback_infer_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: closure scaling checks are skipped in debug builds; \
             run `cargo test -p iona-bench --release --test closure_scaling -- --nocapture`"
        );
        return;
    }
    let (s_map, s_res) = resolve(&callback_program(BASE_CALLBACKS));
    let (l_map, l_res) = resolve(&callback_program(BASE_CALLBACKS * FACTOR));
    let s_copies: Vec<Program> = (0..RUNS).map(|_| desugar(&s_map, &s_res).program).collect();
    let l_copies: Vec<Program> = (0..RUNS).map(|_| desugar(&l_map, &l_res).program).collect();
    let s = best_infer(s_copies);
    let l = best_infer(l_copies);
    let ratio = l.as_secs_f64() / s.as_secs_f64();
    println!("open_row_infer  {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
    assert!(
        ratio <= RATIO_LIMIT,
        "open_row_infer ratio {ratio:.2} at {FACTOR}x exceeds {RATIO_LIMIT}"
    );
}

#[test]
fn closure_desugar_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: closure scaling checks are skipped in debug builds; \
             run `cargo test -p iona-bench --release --test closure_scaling -- --nocapture`"
        );
        return;
    }
    let (s_map, s_res) = resolve(&closure_program(BASE_CLOSURES));
    let (l_map, l_res) = resolve(&closure_program(BASE_CLOSURES * FACTOR));
    let s = best_desugar(&s_map, &s_res);
    let l = best_desugar(&l_map, &l_res);
    let ratio = l.as_secs_f64() / s.as_secs_f64();
    println!("closure_desugar {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
    assert!(
        ratio <= RATIO_LIMIT,
        "closure_desugar ratio {ratio:.2} at {FACTOR}x exceeds {RATIO_LIMIT}"
    );
}

#[test]
fn closure_infer_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: closure scaling checks are skipped in debug builds; \
             run `cargo test -p iona-bench --release --test closure_scaling -- --nocapture`"
        );
        return;
    }
    let (s_map, s_res) = resolve(&closure_program(BASE_CLOSURES));
    let (l_map, l_res) = resolve(&closure_program(BASE_CLOSURES * FACTOR));
    let s_copies: Vec<Program> = (0..RUNS).map(|_| desugar(&s_map, &s_res).program).collect();
    let l_copies: Vec<Program> = (0..RUNS).map(|_| desugar(&l_map, &l_res).program).collect();
    let s = best_infer(s_copies);
    let l = best_infer(l_copies);
    let ratio = l.as_secs_f64() / s.as_secs_f64();
    println!("closure_infer   {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
    assert!(
        ratio <= RATIO_LIMIT,
        "closure_infer ratio {ratio:.2} at {FACTOR}x exceeds {RATIO_LIMIT}"
    );
}
