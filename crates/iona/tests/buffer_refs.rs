//! References to the elements of a buffer (roadmap item 15a, stage 4): `buf_at` and `buf_at_edit`
//! give a reference to an element below the fill mark, matched at once. A reference is killed by a
//! pop, a grow, a delete, a whole overwrite of the buffer, or a write through a parameter that may
//! alias it, and a declared disjointness keeps it. Reads of heap elements run without leaking.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_at, \
buf_at_edit, buf_pop, buf_grow, buf_delete\n";

const POINT: &str = "type P { x : Int, y : Int }\n";

/// The error codes of a program's diagnostics. A compiler bug is a failure of the test.
fn codes(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-buf-ref-{}-{name}", std::process::id()));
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

/// Checks and runs a program, and returns its value. A leaked object or a fault is a failure.
fn value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-buf-ref-run-{}-{name}", std::process::id()));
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

/// A program that reads through a reference to the element of a buffer, and matches it at once.
fn after_change(change: &str) -> String {
    format!(
        "{IMPORT}{POINT}fn main () -> Int = {{
  let b = buf_new 2
  let r = buf_push b (P {{ x = 3, y = 4 }})
  match buf_at b 0 {{
    | Some v -> {{
        {change}
        v.x
      }}
    | None -> 0
  }}
}}\n"
    )
}

#[test]
fn a_read_of_an_element_is_checked_at_its_index() {
    let text = format!(
        "{IMPORT}{POINT}fn main () -> Int = {{
  let b = buf_new 2
  let r = buf_push b (P {{ x = 3, y = 4 }})
  let past = match buf_at b 1 {{
    | Some v -> v.x
    | None -> 70
  }}
  let first = match buf_at b 0 {{
    | Some v -> v.y
    | None -> 0
  }}
  past * 10 + first
}}\n"
    );
    assert_eq!(value("index", &text), "704");
}

#[test]
fn an_edit_read_writes_through_to_the_element() {
    let text = format!(
        "{IMPORT}{POINT}fn main () -> Int = {{
  let b = buf_new 2
  let r = buf_push b (P {{ x = 3, y = 4 }})
  let s = buf_push b (P {{ x = 10, y = 20 }})
  let t = match buf_at b 1 {{
    | Some v -> v.x + v.y
    | None -> 0
  }}
  let u = match buf_at_edit b 0 {{
    | Some v -> v.x := 50
    | None -> ()
  }}
  let w = match buf_at b 0 {{
    | Some v -> v.x
    | None -> 0
  }}
  let z = match buf_pop b {{
    | Some p -> p.y
    | None -> 0
  }}
  t * 1000 + w * 10 + z
}}\n"
    );
    assert_eq!(value("edit", &text), "30520");
}

#[test]
fn reads_of_heap_elements_in_a_loop_leave_no_objects() {
    let text = format!(
        "{IMPORT}{POINT}fn first (b : view Buf[P]) -> Option[view P] =
  match buf_at b 0 {{
    | Some p -> Some(p)
    | None -> None
  }}
fn rounds (n : Int) -> Int =
  match n {{
    | 0 -> 0
    | k -> {{
        let b = buf_new 1
        let r = buf_push b (P {{ x = k, y = 1 }})
        let v = match first b {{
          | Some p -> p.x
          | None -> 0
        }}
        let w = match buf_pop b {{
          | Some p -> p.y
          | None -> 0
        }}
        let d = buf_delete b
        v + w + rounds (k - 1)
      }}
  }}
fn main () -> Int = {{
  let b = buf_new 2
  let r = buf_push b (P {{ x = 3, y = 4 }})
  let f = match first b {{
    | Some p -> p.y
    | None -> 0
  }}
  f * 100 + rounds 3
}}\n"
    );
    assert_eq!(value("loop", &text), "409");
}

#[test]
fn a_pop_kills_a_reference_to_an_element() {
    let text = after_change("let q = buf_pop b");
    assert_eq!(codes("pop", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_grow_kills_a_reference_to_an_element() {
    let text = after_change("buf_grow b 5");
    assert_eq!(codes("grow", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_delete_kills_a_reference_to_an_element() {
    let text = after_change("let d = buf_delete b");
    assert_eq!(codes("delete", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn an_overwrite_of_the_buffer_kills_a_reference_to_an_element() {
    let text = after_change("b := buf_new 4");
    assert_eq!(codes("overwrite", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_write_through_a_parameter_that_may_alias_kills_it() {
    let text = format!(
        "{IMPORT}{POINT}fn f (a : edit Buf[P]) (b : view Buf[P]) -> Int =
  match buf_at b 0 {{
    | Some v -> {{
        let q = buf_pop a
        v.x
      }}
    | None -> 0
  }}
fn main () -> Int = 0\n"
    );
    assert_eq!(codes("alias", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_declared_disjointness_keeps_the_reference() {
    let text = format!(
        "{IMPORT}{POINT}fn f (a : edit Buf[P]) (b : view Buf[P]) -> Int where disjoint a b =
  match buf_at b 0 {{
    | Some v -> {{
        let q = buf_pop a
        v.x
      }}
    | None -> 0
  }}
fn main () -> Int = 0\n"
    );
    assert!(codes("disjoint", &text).is_empty());
}

#[test]
fn an_element_reference_may_not_be_bound_unmatched() {
    let text = format!(
        "{IMPORT}{POINT}fn main () -> Int = {{
  let b = buf_new 2
  let r = buf_push b (P {{ x = 3, y = 4 }})
  let o = buf_at b 0
  0
}}\n"
    );
    assert_eq!(codes("bound", &text), vec!["stored-reference".to_owned()]);
}
