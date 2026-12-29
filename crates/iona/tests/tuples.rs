//! End-to-end tests for first-class tuple types, expressions, and patterns.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-tuples-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("tuples.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    let errors: Vec<_> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    assert!(errors.is_empty(), "{name}: unexpected errors: {errors:?}");
    let limits = Limits::default();
    match run_main(&read.program, &map, &limits).expect("main runs cleanly") {
        Ran::Value { text, run } => {
            assert!(
                run.leaks.is_empty(),
                "{name}: leaked objects: {:?}",
                run.leaks
            );
            text
        }
        Ran::Stop { name: stop, .. } => {
            panic!("{name}: stopped with {stop}");
        }
    }
}

#[test]
fn pair_return_and_let_destructure() {
    let src = "\
fn swap (p : (Int, Int)) -> (Int, Int) = {
  let (a, b) = p
  (b, a)
}
fn main () -> Int = {
  let (x, y) = swap (10, 32)
  x + y
}
";
    assert_eq!(run_ok("pair_swap", src), "42");
}

#[test]
fn nested_tuples_and_match_pattern() {
    let src = "\
fn main () -> Int = {
  let t = ((1, 20), (True, 21))
  match t {
    | ((a, b), (flag, c)) -> if flag { a + b + c } else { 0 }
  }
}
";
    assert_eq!(run_ok("nested_tuples", src), "42");
}

#[test]
fn triple_tuple_with_owned_string_has_no_leaks() {
    let src = "\
fn make () -> (Int, String, Int) = (19, \"hello\", 23)
fn main () -> Int = {
  let (a, s, b) = make ()
  a + b + s.len - 5
}
";
    assert_eq!(run_ok("triple_string", src), "42");
}
