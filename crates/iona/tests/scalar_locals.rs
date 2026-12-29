//! Scalar locals and tags. A local whose type has no heap parts owns nothing, so the frame keeps
//! no drop flag for it; a local with heap parts, including a record or enum that holds one, is
//! still released at its scope's end. Each program checks its value, that no object is left
//! alive, and, for the loops, that a long chain of tail calls runs in constant stack: a call that
//! stopped being a tail call would hit the stack limit at this depth.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// Runs a program text: it must check cleanly, run to a value, and leave no object alive. Returns
/// the printed value. Panics with the stage that refused it otherwise.
fn run_value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-scalar-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let errors: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    assert!(
        read.bugs.is_empty(),
        "a compiler bug while checking: {:?}",
        read.bugs
    );
    assert!(errors.is_empty(), "rejected: {errors:?}\n{text}");
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            assert!(
                run.leaks.is_empty(),
                "{} objects left alive\n{text}",
                run.leaks.len()
            );
            text
        }
        Ok(Ran::Stop { name, .. }) => panic!("{name}: the program stopped\n{text}"),
        Err(Failure::Bug(message)) => panic!("{name}: bug: {message}\n{text}"),
        Err(Failure::Fault(message)) => panic!("{name}: fault: {message}\n{text}"),
        Err(Failure::Unsupported { what, .. }) => panic!("{name}: unsupported: {what}\n{text}"),
    }
}

#[test]
fn scalar_locals_hold_their_values() {
    let text = "fn f (n : Int) -> Int = {\n  let a = n * 2\n  let b = a + 1\n  let c = b - a\n  b * c\n}\n\
         fn main () -> Int = f 5 + f 0\n";
    // f 5: a = 10, b = 11, c = 1, so 11. f 0: a = 0, b = 1, c = 1, so 1.
    assert_eq!(run_value("scalar_values", text), "12");
}

#[test]
fn an_int_match_binder_and_a_tag_local_need_no_release() {
    let text = "type Color { | Red | Green | Blue }\n\
         fn code (c : Color) -> Int = match c {\n  | Red -> 1\n  | Green -> 2\n  | Blue -> 3\n}\n\
         fn f (n : Int) -> Int = {\n  let c = if n == 0 { Red } else { Blue }\n  let k = code c\n  k + n\n}\n\
         fn main () -> Int = f 0 + f 4\n";
    // f 0: code Red + 0 = 1. f 4: code Blue + 4 = 7.
    assert_eq!(run_value("tag_local", text), "8");
}

#[test]
fn a_scalar_tail_loop_runs_in_constant_stack() {
    let text = "partial fn sum (n : Int) (acc : Int) -> Int = if n == 0 { acc } else {\n  let k = n - 1\n  let s = acc + n\n  sum k s\n}\n\
         partial fn main () -> Int = sum 300000 0\n";
    // 1 + 2 + ... + 300000.
    assert_eq!(run_value("scalar_loop", text), "45000150000");
}

#[test]
fn a_scalar_tail_loop_with_a_tag_local_runs_in_constant_stack() {
    let text = "type Color { | Red | Green }\n\
         fn step (c : Color) -> Int = match c {\n  | Red -> 1\n  | Green -> 2\n}\n\
         partial fn count (n : Int) (acc : Int) -> Int = if n == 0 { acc } else {\n  let c = if n - (n / 2) * 2 == 0 { Red } else { Green }\n  let d = step c\n  count (n - 1) (acc + d)\n}\n\
         partial fn main () -> Int = count 300000 0\n";
    // Half the iterations add 1 and half add 2: 150000 + 300000.
    assert_eq!(run_value("tag_loop", text), "450000");
}

#[test]
fn a_heap_local_beside_scalars_is_still_released_in_a_tail_loop() {
    let text = "type Body { x : Int, y : Int }\n\
         partial fn run (n : Int) (acc : Int) -> Int = if n == 0 { acc } else {\n  let b = Body { x = n, y = 1 }\n  let k = n - 1\n  let s = acc + b.x\n  run k s\n}\n\
         partial fn main () -> Int = run 300000 0\n";
    assert_eq!(run_value("heap_beside_scalars", text), "45000150000");
}

#[test]
fn a_record_of_only_scalars_is_still_a_heap_value_and_is_released() {
    // A record is a heap object even when every field is a scalar: its own release must free it.
    let text = "type P { n : Int, m : Int }\n\
         fn f (n : Int) -> Int = {\n  let p = P { n = n, m = n + 1 }\n  p.n + p.m\n}\n\
         fn main () -> Int = f 1 + f 2\n";
    assert_eq!(run_value("record_scalars", text), "8");
}

#[test]
fn a_scalar_moved_out_of_a_match_arm_is_correct() {
    let text = "type L { | Nil | Cons Int L }\n\
         fn total (l : L) (acc : Int) -> Int = match l {\n  | Nil -> acc\n  | Cons x t -> total t (acc + x)\n}\n\
         partial fn build (n : Int) (acc : L) -> L = if n == 0 { acc } else { build (n - 1) (Cons n acc) }\n\
         partial fn main () -> Int = total (build 1000 Nil) 0\n";
    // 1 + 2 + ... + 1000.
    assert_eq!(run_value("scalar_match_binder", text), "500500");
}
