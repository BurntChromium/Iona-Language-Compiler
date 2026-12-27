//! What the slice operations do, observed by running programs: the length and the elements a slice
//! views, the swap and copy of its elements, and that a slice of a grown or popped buffer is never
//! read after the buffer changed (the checker rejects those programs; see `element_kills`).

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_len, buf_slice, \
buf_slice_edit, slice_len, slice_at, slice_at_edit, slice_swap, slice_copy, Slice\n\
import std.option with Option, Some, None\n";

/// Runs a program's `main` and returns its printed value. A program that is rejected, stops, faults
/// or leaks is a failure of the test.
fn value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-slice-run-{}-{name}", std::process::id()));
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
        Ok(Ran::Value { text, run, .. }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            text
        }
        Ok(Ran::Stop { name: stop, .. }) => panic!("{name} stopped: {stop}"),
        Err(Failure::Fault(fault)) => panic!("{name} faulted: {fault}"),
        Err(other) => panic!("{name} did not run: {other:?}"),
    }
}

#[test]
fn a_slice_views_every_full_slot_and_reads_their_elements() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 4
  let r1 = buf_push b 5
  let r2 = buf_push b 9
  let s = buf_slice b
  let n = slice_len s
  let first = match slice_at s 0 {{ | Some v -> v | None -> 0 - 1 }}
  let past = match slice_at s 2 {{ | Some v -> v | None -> 7 }}
  n * 100 + first * 10 + past
}}\n"
    );
    // Two full slots; the first holds 5; index 2 is past the slice, so it is 7.
    assert_eq!(value("view", &text), "257");
}
