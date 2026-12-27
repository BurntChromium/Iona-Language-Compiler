//! Reference soundness, probed in audit 7. The trait-method programs must be rejected as a use
//! after a kill; a copy, a `?` or a join of element values is a value and must run.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_at, buf_pop, \
buf_len\nimport std.option with Option, Some, None\nimport std.unit with Unit\n";

const POINT: &str = "type P { x : Int, y : Int }\ntype W { buf : Buf[P] }\n";

/// The error codes of a program's diagnostics. A compiler bug is a failure of the test.
fn codes(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-ref-sound-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    read.diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect()
}

/// The program is rejected because a reference is used after a kill.
fn rejected_as_killed(name: &str, text: &str) {
    let codes = codes(name, text);
    assert!(
        codes.iter().any(|c| c == "use-after-kill"),
        "{name} must be rejected as a use after a kill, got {codes:?}"
    );
}

#[test]
fn a_trait_method_that_returns_an_element_reference_keeps_its_origin() {
    rejected_as_killed(
        "trait_read",
        &format!(
            "{IMPORT}{POINT}trait Pick {{\n  fn pick (self : view Self) -> Option[view P]\n}}\n\
impl Pick for W {{\n  fn pick (self : view W) -> Option[view P] = buf_at self.buf 0\n}}\n\
fn main () -> Int = {{\n  let w = W {{ buf = buf_new 2 }}\n  let r = buf_push w.buf (P {{ x = 3, y = 4 }})\n  \
match w.pick {{\n    | Some v -> {{\n        let p = buf_pop w.buf\n        v.x\n      }}\n    | None -> 0\n  }}\n}}\n"
        ),
    );
}

#[test]
fn a_generic_bound_trait_method_that_returns_an_element_reference_keeps_its_origin() {
    rejected_as_killed(
        "trait_generic_read",
        &format!(
            "{IMPORT}{POINT}trait Pick {{\n  fn pick (self : view Self) -> Option[view P]\n}}\n\
impl Pick for W {{\n  fn pick (self : view W) -> Option[view P] = buf_at self.buf 0\n}}\n\
fn via[T] (v : view T) -> Option[view P] where T : Pick = v.pick\n\
fn main () -> Int = {{\n  let w = W {{ buf = buf_new 2 }}\n  let r = buf_push w.buf (P {{ x = 3, y = 4 }})\n  \
match via w {{\n    | Some v -> {{\n        let p = buf_pop w.buf\n        v.x\n      }}\n    | None -> 0\n  }}\n}}\n"
        ),
    );
}

#[test]
fn a_trait_method_that_writes_its_receiver_kills_the_references_into_it() {
    rejected_as_killed(
        "trait_write",
        &format!(
            "{IMPORT}{POINT}trait Clear {{\n  fn clear (self : edit Self) -> Unit\n}}\n\
impl Clear for W {{\n  fn clear (self : edit W) -> Unit = {{\n    let p = buf_pop self.buf\n    ()\n  }}\n}}\n\
fn main () -> Int = {{\n  let w = W {{ buf = buf_new 2 }}\n  let r = buf_push w.buf (P {{ x = 3, y = 4 }})\n  \
match buf_at w.buf 0 {{\n    | Some v -> {{\n        w.clear\n        v.x\n      }}\n    | None -> 0\n  }}\n}}\n"
        ),
    );
}

#[test]
fn a_generic_bound_trait_method_that_writes_kills_the_references_into_it() {
    rejected_as_killed(
        "trait_generic_write",
        &format!(
            "{IMPORT}{POINT}trait Clear {{\n  fn clear (self : edit Self) -> Unit\n}}\n\
impl Clear for W {{\n  fn clear (self : edit W) -> Unit = {{\n    let p = buf_pop self.buf\n    ()\n  }}\n}}\n\
fn wipe[T] (x : edit T) -> Unit where T : Clear = x.clear\n\
fn main () -> Int = {{\n  let w = W {{ buf = buf_new 2 }}\n  let r = buf_push w.buf (P {{ x = 3, y = 4 }})\n  \
match buf_at w.buf 0 {{\n    | Some v -> {{\n        wipe w\n        v.x\n      }}\n    | None -> 0\n  }}\n}}\n"
        ),
    );
}

/// Checks and runs a program, and returns its value. A program that does not check or run is a
/// failure.
fn value(name: &str, text: &str) -> String {
    let dir =
        std::env::temp_dir().join(format!("iona-ref-sound-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.diagnostics.is_empty() && read.bugs.is_empty(),
        "{name} checks cleanly: {:?}",
        read.diagnostics
    );
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            text
        }
        _ => panic!("{name} did not run to a value"),
    }
}

// A copy of an element is a value, not a reference: reading it after the element is popped is
// sound, so these programs are accepted and give the copied value.

#[test]
fn a_copy_of_an_element_is_a_value_and_survives_a_pop() {
    assert_eq!(
        value(
            "copy",
            &format!(
                "{IMPORT}{POINT}fn go (b : edit Buf[P]) -> Int = {{\n  match buf_at b 0 {{\n    \
| Some v -> {{\n        let n = v\n        let p = buf_pop b\n        n.x\n      }}\n    | None -> 0\n  }}\n}}\n\
fn main () -> Int = {{\n  let b = buf_new 2\n  let r = buf_push b (P {{ x = 3, y = 4 }})\n  go b\n}}\n"
            )
        ),
        "3"
    );
}

#[test]
fn a_question_mark_on_an_element_result_gives_a_value_that_survives_a_pop() {
    assert_eq!(
        value(
            "question",
            &format!(
                "{IMPORT}import std.result with Result, Ok, Err\n{POINT}fn first (b : view Buf[P]) -> Result[view P, Unit] = \
match buf_at b 0 {{\n  | Some v -> Ok v\n  | None -> Err ()\n}}\n\
fn go (b : edit Buf[P]) -> Result[Int, Unit] = {{\n  let n = (first b)?\n  let p = buf_pop b\n  Ok n.x\n}}\n\
fn main () -> Int = {{\n  let b = buf_new 2\n  let r = buf_push b (P {{ x = 3, y = 4 }})\n  \
match go b {{\n    | Ok k -> k\n    | Err u -> 0\n  }}\n}}\n"
            )
        ),
        "3"
    );
}

#[test]
fn a_match_that_joins_element_values_gives_a_value_that_survives_a_pop() {
    assert_eq!(
        value(
            "join",
            &format!(
                "{IMPORT}{POINT}fn go (b : edit Buf[P]) (c : view P) -> Int = {{\n  let n = match buf_at b 0 {{\n    \
| Some v -> v\n    | None -> c\n  }}\n  let p = buf_pop b\n  n.x\n}}\n\
fn main () -> Int = {{\n  let b = buf_new 2\n  let r = buf_push b (P {{ x = 3, y = 4 }})\n  \
let d = buf_new 2\n  let s = buf_push d (P {{ x = 5, y = 6 }})\n  \
match buf_at d 0 {{\n    | Some c -> go b c\n    | None -> 0\n  }}\n}}\n"
            )
        ),
        "3"
    );
}
