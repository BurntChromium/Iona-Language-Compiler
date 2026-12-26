//! Scaling of the surface syntax: lexing and parsing a module must grow about linearly with its
//! size. The module at size `N` and at `8N` are timed (best of several runs), and the ratio must
//! stay under `RATIO_LIMIT`. Linear growth gives about 8, quadratic about 64.
//!
//! The check only means something with optimization, so a debug build prints a note and passes.
//! Run it with `cargo test -p iona-bench --release`.

use std::hint::black_box;
use std::time::{Duration, Instant};

use iona_base::SourceMap;
use iona_syntax::{lex, parse};

const RATIO_LIMIT: f64 = 20.0;
const RUNS: usize = 5;
const FACTOR: usize = 8;

/// A module of `items` functions, each with a match, a pipe, a record and a block, so that every
/// kind of construct is in the measured text.
fn module(items: usize) -> String {
    let mut text = String::new();
    for i in 0..items {
        text.push_str(&format!(
            "fn f{i} (x : Int) -> Int =\n  match x {{\n    | 0 -> {i}\n    | _ -> xs |> map (fn o -> o.total + {i}) |> take 3\n  }}\n\n"
        ));
        text.push_str(&format!("type T{i} {{ a : Int, b : Int }}\n\n"));
    }
    text
}

fn time_lex_and_parse(text: &str) -> Duration {
    let mut map = SourceMap::new();
    let file = map.add("scale.iona", text).unwrap();
    let mut best = Duration::MAX;
    for _ in 0..RUNS {
        let start = Instant::now();
        black_box(lex(file, black_box(text)));
        black_box(parse(file, black_box(text)));
        best = best.min(start.elapsed());
    }
    best
}

#[test]
fn lex_and_parse_grow_about_linearly() {
    if cfg!(debug_assertions) {
        println!(
            "note: the syntax scaling check is skipped in a debug build; run it with --release"
        );
        return;
    }
    let base = 1_000;
    let small = module(base);
    let large = module(base * FACTOR);
    let t_small = time_lex_and_parse(&small);
    let t_large = time_lex_and_parse(&large);
    let ratio = t_large.as_secs_f64() / t_small.as_secs_f64();
    println!(
        "syntax: {} bytes {:?}, {} bytes {:?}, ratio {ratio:.2}",
        small.len(),
        t_small,
        large.len(),
        t_large
    );
    assert!(
        ratio <= RATIO_LIMIT,
        "lex and parse grow with ratio {ratio:.2}"
    );
}
