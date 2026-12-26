//! Scaling check of name resolution: resolving a program must grow about linearly with its size.
//! The check is the one `scaling.rs` uses: the time at `8N` over the time at `N` must stay below
//! `RATIO_LIMIT`, where linear is about 8 and quadratic about 64.
//!
//! Run with `cargo test -p iona-bench --release`. A debug build prints a note and passes.

use std::collections::HashMap;
use std::hint::black_box;
use std::io;
use std::path::Path;
use std::time::{Duration, Instant};

use iona_base::SourceMap;
use iona_resolve::resolve_entry;

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 5;
const FACTOR: usize = 8;
const BASE: usize = 1_000;

/// A program of `n` functions in one module, each with two `let`s that shadow each other, a
/// use of an imported name and a use of a local, and a module that exports the imported name.
fn program(n: usize) -> HashMap<String, String> {
    let mut main = String::from("import util.defs with helper\n\n");
    for k in 0..n {
        main.push_str(&format!(
            "pub fn f{k} (x : Int) -> Int = {{\n  let y = x + {k}\n  let y = y + helper x\n  y\n}}\n\n"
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

/// The fastest of `RUNS` timings of `work`.
fn best(mut work: impl FnMut() -> Duration) -> Duration {
    (0..RUNS).map(|_| work()).min().expect("RUNS is nonzero")
}

/// Times resolving a program of `n` functions, from loading to the last diagnostic.
fn time_resolve(files: &HashMap<String, String>) -> Duration {
    let start = Instant::now();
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
    let resolution = black_box(resolve_entry(
        &mut map,
        Path::new("/src/main.iona"),
        &mut read,
    ));
    let elapsed = start.elapsed();
    assert!(
        resolution.diagnostics.is_empty(),
        "the generated program resolves cleanly"
    );
    elapsed
}

#[test]
fn resolution_grows_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the resolution scaling check is skipped in a debug build; \
             run `cargo test -p iona-bench --release`"
        );
        return;
    }
    let small = program(BASE);
    let large = program(BASE * FACTOR);
    let s = best(|| time_resolve(&small));
    let l = best(|| time_resolve(&large));
    let ratio = l.as_secs_f64() / s.as_secs_f64();
    println!("resolve {s:>10.3?}  {l:>10.3?}  ratio {ratio:>6.2}");
    assert!(
        ratio <= RATIO_LIMIT,
        "resolution ratio {ratio:.2} at {FACTOR}x the size exceeds {RATIO_LIMIT}"
    );
}
