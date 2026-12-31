//! End-to-end regression tests for roadmap item 1 compiler bug fixes:
//! - Outer `Cap::Value` locals moved/consumed inside `for` loops (including `buf_at_edit` + `match`
//!   on a 3-variant generic sum).
//! - Calling function values (`Op::CallClo`) with `ref view T` arguments (including from `slice_at`).

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-reg-{}-{name}", std::process::id()));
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
fn buf_at_edit_for_match_generic_sum_preserves_key_val_across_probes() {
    let text = "\
import std.unit with Unit
import std.option with Option, Some, None
import std.result with Result, Ok, Err
import std.internals.bits with U64, u64_from_int, u64_to_int
import std.internals.buffers with Buf, buf_new, buf_push, buf_at, buf_at_edit

type S[K, V] {
  | E
  | T
  | O U64 K V
}

fn make_slots[K, V] (cap : Int) -> Buf[S[K, V]] = {
  let b = buf_new cap
  for _ in 0..cap {
    match buf_push b E { | Ok _ -> () | Err _ -> () }
  }
  b
}

fn put_at[K, V] (b : mut Buf[S[K, V]]) (start : Int) (cap : Int) (h : U64) (k : K) (v : V) -> Unit = {
  let done = 0
  for step in 0..cap {
    let idx = (start + step) % cap
    match done {
      | 0 -> match buf_at_edit b idx {
          | Some slot -> match slot {
              | E -> {
                  slot := O h k v
                  done := 1
                }
              | T -> {
                  slot := O h k v
                  done := 1
                }
              | O _ _ _ -> ()
            }
          | None -> ()
        }
      | _ -> ()
    }
  }
}

fn check_int (b : view Buf[S[Int, Int]]) (idx : Int) -> Int = match buf_at b idx {
  | Some slot -> match slot {
      | E -> 0 - 1
      | T -> 0 - 2
      | O h k v -> u64_to_int h * 10000 + k * 100 + v
    }
  | None -> 0 - 3
}

fn check_u64 (b : view Buf[S[U64, U64]]) (idx : Int) -> Int = match buf_at b idx {
  | Some slot -> match slot {
      | E -> 0 - 1
      | T -> 0 - 2
      | O h k v -> u64_to_int h * 10000 + u64_to_int k * 100 + u64_to_int v
    }
  | None -> 0 - 3
}

fn main () -> Int = {
  let bi = make_slots 4
  put_at bi 0 4 (u64_from_int 7) 1 11
  put_at bi 0 4 (u64_from_int 8) 2 22
  put_at bi 0 4 (u64_from_int 9) 3 33
  let bu = make_slots 4
  put_at bu 0 4 (u64_from_int 7) (u64_from_int 1) (u64_from_int 11)
  put_at bu 0 4 (u64_from_int 8) (u64_from_int 2) (u64_from_int 22)
  let ok_i = (check_int bi 0 == 70111) and (check_int bi 1 == 80222) and (check_int bi 2 == 90333)
  let ok_u = (check_u64 bu 0 == 70111) and (check_u64 bu 1 == 80222)
  match (ok_i, ok_u) {
    | (True, True) -> 1
    | _ -> 0
  }
}
";
    assert_eq!(run_ok("generic_sum_probe", text), "1");
}

#[test]
fn buf_at_edit_for_match_generic_sum_preserves_heap_value() {
    let text = "\
import std.unit with Unit
import std.option with Option, Some, None
import std.result with Result, Ok, Err
import std.internals.bits with U64, u64_from_int
import std.internals.buffers with Buf, buf_new, buf_push, buf_at, buf_at_edit, buf_len

type S[K, V] {
  | E
  | T
  | O U64 K V
}

fn make_slots[K, V] (cap : Int) -> Buf[S[K, V]] = {
  let b = buf_new cap
  for _ in 0..cap {
    match buf_push b E { | Ok _ -> () | Err _ -> () }
  }
  b
}

fn put_at[K, V] (b : mut Buf[S[K, V]]) (start : Int) (cap : Int) (h : U64) (k : K) (v : V) -> Unit = {
  let done = 0
  for step in 0..cap {
    let idx = (start + step) % cap
    match done {
      | 0 -> match buf_at_edit b idx {
          | Some slot -> match slot {
              | E -> {
                  slot := O h k v
                  done := 1
                }
              | T -> {
                  slot := O h k v
                  done := 1
                }
              | O _ _ _ -> ()
            }
          | None -> ()
        }
      | _ -> ()
    }
  }
}

fn slot_len (b : view Buf[S[Int, Buf[Int]]]) (idx : Int) -> Int = match buf_at b idx {
  | Some slot -> match slot {
      | E -> 0 - 1
      | T -> 0 - 2
      | O _ k v -> k * 100 + buf_len v
    }
  | None -> 0 - 3
}

fn main () -> Int = {
  let b = make_slots 4
  let v1 = buf_new 4
  let _ = buf_push v1 10
  let v2 = buf_new 4
  let _ = buf_push v2 20
  let _ = buf_push v2 30
  let _ = buf_push v2 40
  put_at b 0 4 (u64_from_int 1) 1 v1
  put_at b 0 4 (u64_from_int 2) 2 v2
  slot_len b 0 * 1000 + slot_len b 1
}
";
    // slot 0: k=1, len=1 -> 101; slot 1: k=2, len=3 -> 203
    assert_eq!(run_ok("generic_sum_heap", text), "101203");
}

#[test]
fn outer_value_option_matched_in_for_loop_survives_iterations() {
    let text = "\
import std.option with Option, Some, None
import std.internals.buffers with buf_new, buf_push, buf_len

fn main () -> Int = {
  let inner = buf_new 2
  let _ = buf_push inner 10
  let _ = buf_push inner 20
  let opt = Some inner
  let total = 0
  for _ in 0..4 {
    match opt {
      | Some b -> total := total + buf_len b
      | None -> ()
    }
  }
  total
}
";
    assert_eq!(run_ok("outer_opt_for", text), "8");
}

#[test]
fn callclo_with_view_arg_from_slice_at() {
    let text = "\
import std.option with Option, Some, None
import std.internals.buffers with Slice, buf_new, buf_push, buf_slice, slice_len, slice_at

fn fold_view[T, A] (s : view Slice[T]) (init : A) (f : fn (A) -> fn (view T) -> A) -> A = {
  let acc = init
  let n = slice_len s
  for i in 0..n {
    match slice_at s i {
      | Some v -> {
          let step = f acc
          acc := step v
        }
      | None -> ()
    }
  }
  acc
}

fn main () -> Int = {
  let b = buf_new 4
  let _ = buf_push b 10
  let _ = buf_push b 20
  let _ = buf_push b 12
  let s = buf_slice b
  fold_view s 0 (fn (acc : Int) -> fn (v : view Int) -> acc + v)
}
";
    assert_eq!(run_ok("callclo_slice_view", text), "42");
}

#[test]
fn callclo_with_local_view_arg_lambda_named_and_temp() {
    let text = "\
fn inc (v : view Int) -> Int = v + 1
fn apply1 (x : view Int) (f : fn (view Int) -> Int) -> Int = f x
fn apply2 (f : fn (view Int) -> Int) (x : view Int) -> Int = f x

fn main () -> Int = {
  let a = 10
  let r1 = apply1 a inc
  let r2 = apply2 inc a
  let r3 = apply1 a (fn (v : view Int) -> v + 2)
  let r4 = apply1 (10 + 5) (fn (v : view Int) -> v * 2)
  r1 * 1000000 + r2 * 10000 + r3 * 100 + r4
}
";
    // r1=11, r2=11, r3=12, r4=30
    assert_eq!(run_ok("callclo_local_view", text), "11111230");
}
