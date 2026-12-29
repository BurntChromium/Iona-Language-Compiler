//! End-to-end tests for `std.iter` concrete pull iterators and counted-loop combinators.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-iter-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("test.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "{name}: bugs: {:?}", read.bugs);
    let errors: Vec<_> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    assert!(errors.is_empty(), "{name}: errors: {errors:?}");
    let ran = run_main(&read.program, &map, &Limits::default()).expect("main runs");
    match ran {
        Ran::Value { text, run } => {
            assert!(run.leaks.is_empty(), "{name}: leaks: {:?}", run.leaks);
            text
        }
        Ran::Stop { name: stop, .. } => panic!("{name}: stopped with {stop}"),
    }
}

#[test]
fn range_iter_pulls_in_order_and_terminates() {
    let text = "\
import std.iter with RangeIter
fn main () -> Int = {
  let it = RangeIter.new 3 7
  let rem0 = it.remaining
  let total = 0
  for _ in 0..10 {
    match it.next {
      | Some v -> total := total + v
      | None -> ()
    }
  }
  rem0 * 100 + total
}
";
    // remaining = 4, sum(3..7) = 3 + 4 + 5 + 6 = 18
    assert_eq!(run_ok("range_iter", text), "418");
}

#[test]
fn slice_iter_and_sum_int() {
    let text = "\
import std.iter with SliceIter, sum_int
import std.internals.buffers with buf_new, buf_push, buf_slice
fn main () -> Int = {
  let b = buf_new 5
  for i in 1..6 {
    let _ = buf_push b i
  }
  let s = buf_slice b
  let sum = sum_int s
  let it = SliceIter.new s
  let pulled = 0
  for _ in 0..6 {
    match it.next {
      | Some v -> pulled := pulled + v
      | None -> ()
    }
  }
  sum * 100 + pulled
}
";
    // sum(1..6) = 15
    assert_eq!(run_ok("slice_iter", text), "1515");
}

#[test]
fn slice_combinators_fold_map_filter_any_all_count() {
    let text = "\
import std.iter with fold_slice, map_slice, filter_slice, any_slice, all_slice, count_slice
import std.internals.buffers with buf_new, buf_push, buf_slice
fn main () -> Bool = {
  let b = buf_new 6
  for i in 1..7 {
    let _ = buf_push b i
  }
  let s = buf_slice b
  let total = fold_slice s 0 (fn (acc : Int) -> fn (x : Int) -> acc + x)
  let evens = count_slice s (fn (x : Int) -> (x % 2) == 0)
  let has_big = any_slice s (fn (x : Int) -> x > 5)
  let all_pos = all_slice s (fn (x : Int) -> x > 0)
  let doubled = map_slice s (fn (x : Int) -> x * 2)
  let bigs = filter_slice s (fn (x : Int) -> x >= 4)
  (total == 21) and (evens == 3) and has_big and all_pos and (doubled.len == 6) and (bigs.len == 3)
}
";
    assert_eq!(run_ok("combinators", text), "True");
}
