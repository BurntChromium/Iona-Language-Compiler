//! What a frozen buffer does, observed by running programs: its slices view the elements of the
//! buffer it was frozen from, a copy of it shares them, and the elements are freed once, with no
//! object left alive.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_slice, \
freeze, frozen_slice, Frozen, Slice, slice_len, slice_at\n\
import std.option with Option, Some, None\n";

/// Runs a program's `main` and returns its printed value. A program that is rejected, stops, faults
/// or leaks is a failure of the test.
fn value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-frozen-run-{}-{name}", std::process::id()));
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
fn a_frozen_buffer_slices_the_elements_it_was_frozen_with() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 4
  let r1 = buf_push b 5
  let r2 = buf_push b 9
  let f = freeze b
  let s = frozen_slice f
  let n = slice_len s
  let first = match slice_at s 0 {{ | Some v -> v | None -> 0 - 1 }}
  let past = match slice_at s 2 {{ | Some v -> v | None -> 7 }}
  n * 100 + first * 10 + past
}}\n"
    );
    // Two full slots; the first holds 5; index 2 is past the slice, so it is 7.
    assert_eq!(value("view", &text), "257");
}

#[test]
fn a_copy_of_a_frozen_buffer_shares_its_elements() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 2
  let r1 = buf_push b 4
  let f = freeze b
  let g = f
  let s = frozen_slice g
  let t = frozen_slice f
  slice_len s * 10 + (match slice_at t 0 {{ | Some v -> v | None -> 0 }})
}}\n"
    );
    assert_eq!(value("copy", &text), "14");
}
