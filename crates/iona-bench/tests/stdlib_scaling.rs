//! Linear scaling checks for the Phase 26 standard library (demo slice):
//! `HashMap` insert+lookup, `HashSet` insert+contains, `FoldHash`, `std.iter`, and
//! `LinuxHostBackend` file write+read.
//!
//! Follows the same check as `vm_scaling.rs`: time at `8N` over time at `N` must stay below
//! `RATIO_LIMIT` (linear ~ 8x, quadratic ~ 64x).
//!
//! Run with `cargo test -p iona-bench --release --test stdlib_scaling`. A debug build prints a note
//! and passes.

use std::hint::black_box;
use std::path::PathBuf;
use std::time::{Duration, Instant};

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;
#[cfg(target_os = "linux")]
use iona_vm::host::{HostBackend, LinuxHostBackend};

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 3;
const FACTOR: usize = 8;

fn compile(name: &str, text: &str) -> (iona_core::Program, SourceMap) {
    let dir = std::env::temp_dir().join(format!("iona-stdlib-scale-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temp dir");
    let path: PathBuf = dir.join("prog.iona");
    std::fs::write(&path, text).expect("program written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "{name}: bugs: {:?}", read.bugs);
    let errors: Vec<_> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    assert!(errors.is_empty(), "{name}: errors: {errors:?}");
    (read.program, map)
}

fn best_run(name: &str, text: &str) -> Duration {
    let (program, map) = compile(name, text);
    let limits = Limits::default();
    let mut best = Duration::MAX;
    for _ in 0..RUNS {
        let start = Instant::now();
        match run_main(&program, &map, &limits).expect("main runs") {
            Ran::Value { text, run } => {
                black_box(text);
                assert!(run.leaks.is_empty(), "{name}: leaks: {:?}", run.leaks);
            }
            Ran::Stop { name: stop, .. } => panic!("{name}: stopped with {stop}"),
        }
        best = best.min(start.elapsed());
    }
    best
}

fn hashmap_prog(n: usize) -> String {
    format!(
        "\
import std.containers.map with HashMap
partial fn main () -> Int = {{
  let m = HashMap.new ()
  for i in 0..{n} {{
    let _ = m.insert i (i * 3 + 1)
  }}
  let total = 0
  for i in 0..{n} {{
    match m.get i {{
      | Some v -> total := total + v
      | None -> ()
    }}
  }}
  total
}}
"
    )
}

fn hashset_prog(n: usize) -> String {
    format!(
        "\
import std.containers.set with HashSet
partial fn main () -> Int = {{
  let s = HashSet.new ()
  for i in 0..{n} {{
    let _ = s.insert i
  }}
  let hits = 0
  for i in 0..{n} {{
    if s.contains i {{ hits := hits + 1 }} else {{ () }}
  }}
  hits
}}
"
    )
}

fn foldhash_prog(n: usize) -> String {
    format!(
        "\
import std.hash with Hasher
import std.internals.bits with U64, u64_to_int
fn main () -> Int = {{
  let h = Hasher.new ()
  for i in 0..{n} {{
    h.write_int i
  }}
  u64_to_int h.finish
}}
"
    )
}

fn iter_prog(n: usize) -> String {
    format!(
        "\
import std.iter with sum_int, fold_slice, map_slice
import std.internals.buffers with buf_new, buf_push, buf_slice
fn main () -> Int = {{
  let b = buf_new {n}
  for i in 0..{n} {{
    let _ = buf_push b i
  }}
  let s = buf_slice b
  let total = sum_int s
  let doubled = map_slice s (fn (x : Int) -> x * 2)
  total + doubled.len
}}
"
    )
}

#[test]
fn stdlib_operations_scale_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: stdlib scaling checks are skipped in a debug build; \
             run `cargo test -p iona-bench --release --test stdlib_scaling`"
        );
        return;
    }

    let mut failures = Vec::new();
    let mut check = |name: &str, small: Duration, large: Duration| {
        let ratio = large.as_secs_f64() / small.as_secs_f64();
        println!("{name:<16} {small:>10.3?}  {large:>10.3?}  ratio {ratio:>6.2}");
        if ratio > RATIO_LIMIT {
            failures.push(format!("{name}: ratio {ratio:.2}"));
        }
    };

    check(
        "hashmap",
        best_run("hm_small", &hashmap_prog(500)),
        best_run("hm_large", &hashmap_prog(500 * FACTOR)),
    );
    check(
        "hashset",
        best_run("hs_small", &hashset_prog(500)),
        best_run("hs_large", &hashset_prog(500 * FACTOR)),
    );
    check(
        "foldhash",
        best_run("fh_small", &foldhash_prog(2_000)),
        best_run("fh_large", &foldhash_prog(2_000 * FACTOR)),
    );
    check(
        "iter",
        best_run("it_small", &iter_prog(2_000)),
        best_run("it_large", &iter_prog(2_000 * FACTOR)),
    );

    #[cfg(target_os = "linux")]
    {
        let mut backend = LinuxHostBackend;
        let dir = std::env::temp_dir().join(format!("iona-file-scale-{}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("temp dir");
        let path = dir.join("blob.txt");
        let path_s = path.to_str().expect("utf8 path");
        let small_data = "a".repeat(32_768);
        let large_data = "a".repeat(32_768 * FACTOR);
        let mut best_io = |data: &str| {
            let mut best = Duration::MAX;
            for _ in 0..RUNS {
                let start = Instant::now();
                backend.file_write(path_s, data).expect("write");
                let read = backend.file_read(path_s).expect("read");
                black_box(read);
                best = best.min(start.elapsed());
            }
            best
        };
        let small = best_io(&small_data);
        let large = best_io(&large_data);
        let _ = std::fs::remove_dir_all(&dir);
        check("file_io", small, large);
    }

    assert!(
        failures.is_empty(),
        "operations grow faster than {RATIO_LIMIT}x:\n{}",
        failures.join("\n")
    );
}
