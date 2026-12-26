//! Scaling check of desugaring: turning a resolved program into the core must grow about linearly
//! with its size. The check is the one `scaling.rs` uses: the time at `8N` over the time at `N`
//! must stay below `RATIO_LIMIT`, where linear is about 8 and quadratic about 64. Resolution is
//! done before the clock starts, so only desugaring is timed.
//!
//! Run with `cargo test -p iona-bench --release`. A debug build prints a note and passes.

use std::collections::HashMap;
use std::hint::black_box;
use std::io;
use std::path::Path;
use std::time::{Duration, Instant};

use iona_base::SourceMap;
use iona_desugar::desugar;
use iona_resolve::{Resolution, resolve_entry};

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 5;
const FACTOR: usize = 8;
const BASE: usize = 1_000;

/// A program of `n` functions in one module. Each has two `let`s, an `if` on a comparison, a
/// boolean operator, a pipe into an imported function, and arithmetic.
fn program(n: usize) -> HashMap<String, String> {
    let mut main = String::from("import util.defs with helper\n\n");
    for k in 0..n {
        main.push_str(&format!(
            "pub fn f{k} (x : Int) -> Int = {{\n  let y = x + {k}\n  \
             let z = if y > 0 and x != 1 {{ y }} else {{ 0 - y }}\n  z |> helper\n}}\n\n"
        ));
    }
    let mut files = HashMap::new();
    files.insert("main.iona".to_string(), main);
    files.insert(
        "util/defs.iona".to_string(),
        "pub fn helper (x : Int) -> Int = x\n".to_string(),
    );
    files
}

/// Resolves a program of `n` functions, which must resolve cleanly.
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

/// The fastest of `RUNS` timings of `work`.
fn best(mut work: impl FnMut() -> Duration) -> Duration {
    (0..RUNS).map(|_| work()).min().expect("RUNS is nonzero")
}

/// Times desugaring an already resolved program, and checks that it desugars cleanly.
fn time_desugar(map: &SourceMap, resolution: &Resolution) -> Duration {
    let start = Instant::now();
    let out = black_box(desugar(map, resolution));
    let elapsed = start.elapsed();
    assert!(
        out.diagnostics.is_empty() && out.bugs.is_empty(),
        "the generated program desugars cleanly"
    );
    elapsed
}

#[test]
fn desugaring_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the desugaring scaling check is skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let (small_map, small) = resolve(&program(BASE));
    let (large_map, large) = resolve(&program(BASE * FACTOR));
    let s = best(|| time_desugar(&small_map, &small));
    let l = best(|| time_desugar(&large_map, &large));
    let ratio = l.as_secs_f64() / s.as_secs_f64();
    println!("desugar {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
    assert!(
        ratio <= RATIO_LIMIT,
        "desugaring ratio {ratio:.2} at {FACTOR}x the size exceeds {RATIO_LIMIT}"
    );
}
