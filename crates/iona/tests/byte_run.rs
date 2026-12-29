//! What the byte primitive does, observed by running programs: a literal of type `Byte` is the value
//! it names, a value that does not fit in a byte is not a `Byte`, and a buffer of bytes holds them.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, Byte, buf_new, buf_push, buf_pop\n\
import std.option with Option, Some, None\n";

/// Loads a program. Returns its diagnostic count, and its printed value when it checks and runs.
fn check_and_run(name: &str, text: &str) -> (usize, Option<String>) {
    let dir = std::env::temp_dir().join(format!("iona-byte-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    let diagnostics = read.diagnostics.len() + read.bugs.len();
    if diagnostics > 0 {
        return (diagnostics, None);
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run, .. }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            (0, Some(text))
        }
        Ok(Ran::Stop { name: stop, .. }) => panic!("{name} stopped: {stop}"),
        Err(Failure::Fault(fault)) => panic!("{name} faulted: {fault}"),
        Err(other) => panic!("{name} did not run: {other:?}"),
    }
}

#[test]
fn a_literal_expected_as_a_byte_is_a_byte() {
    let text = format!("{IMPORT}fn main () -> Byte = 65\n");
    let (diagnostics, printed) = check_and_run("result", &text);
    assert_eq!(diagnostics, 0);
    assert_eq!(printed.as_deref(), Some("65"));
}

#[test]
fn a_byte_literal_at_the_edge_of_the_range_checks() {
    let text = format!("{IMPORT}fn main () -> Byte = 255\n");
    assert_eq!(check_and_run("edge", &text), (0, Some("255".to_string())));
}

#[test]
fn a_literal_out_of_the_byte_range_is_rejected_not_truncated() {
    let text = format!("{IMPORT}fn main () -> Byte = 256\n");
    let (diagnostics, printed) = check_and_run("range", &text);
    assert!(diagnostics > 0, "256 is not a Byte");
    assert_eq!(printed, None);
}

#[test]
fn a_negative_literal_is_not_a_byte() {
    let text = format!("{IMPORT}fn main () -> Byte = 0 - 1\n");
    let (diagnostics, _) = check_and_run("negative", &text);
    assert!(diagnostics > 0, "a negative value is not a Byte");
}

#[test]
fn a_buffer_of_bytes_holds_the_bytes_pushed_into_it() {
    let text = format!(
        "{IMPORT}fn main () -> Byte = {{
  let d : Byte = 200
  let b : Buf[Byte] = buf_new 2
  let r = buf_push b d
  match buf_pop b {{ | Some x -> x | None -> d }}
}}\n"
    );
    assert_eq!(check_and_run("buffer", &text), (0, Some("200".to_string())));
}

#[test]
fn a_literal_passed_where_a_byte_parameter_is_declared_is_a_byte() {
    let text = format!("{IMPORT}fn keep (x : Byte) -> Byte = x\n\nfn main () -> Byte = keep 7\n");
    assert_eq!(check_and_run("argument", &text), (0, Some("7".to_string())));
}

/// Pushes 1, 2 and 255 into a buffer of bytes, pops them in reverse, and returns the byte `last` names.
fn popped_byte(name: &str, last: &str) -> Option<String> {
    let text = format!(
        "{IMPORT}fn main () -> Byte = {{
  let d : Byte = 0
  let b : Buf[Byte] = buf_new 3
  let a : Byte = 1
  let c : Byte = 2
  let e : Byte = 255
  let r1 = buf_push b a
  let r2 = buf_push b c
  let r3 = buf_push b e
  let p1 = match buf_pop b {{ | Some x -> x | None -> d }}
  let p2 = match buf_pop b {{ | Some x -> x | None -> d }}
  let p3 = match buf_pop b {{ | Some x -> x | None -> d }}
  {last}
}}\n"
    );
    check_and_run(name, &text).1
}

#[test]
fn bytes_packed_in_a_buffer_do_not_disturb_their_neighbours() {
    // Popped in reverse: 255, then 2, then 1. The middle and the first byte read back unchanged.
    assert_eq!(popped_byte("first", "p3").as_deref(), Some("1"));
    assert_eq!(popped_byte("middle", "p2").as_deref(), Some("2"));
    assert_eq!(popped_byte("last", "p1").as_deref(), Some("255"));
}

/// A program that pushes the bytes of `xs` and `ys` into two buffers, and returns the comparison of
/// their slices.
fn compare_program(xs: &[i64], ys: &[i64]) -> String {
    let mut body = String::new();
    for (name, values) in [("a", xs), ("b", ys)] {
        body.push_str(&format!(
            "  let {name} : Buf[Byte] = buf_new {}\n",
            values.len().max(1)
        ));
        for (k, v) in values.iter().enumerate() {
            body.push_str(&format!(
                "  let {name}{k} : Byte = {v}\n  let {name}r{k} = buf_push {name} {name}{k}\n"
            ));
        }
        body.push_str(&format!("  let s{name} = buf_slice {name}\n"));
    }
    format!(
        "import std.internals.buffers with Buf, Byte, buf_new, buf_push, buf_slice, bytes_compare\n\
fn main () -> Int = {{\n{body}  bytes_compare sa sb\n}}\n"
    )
}

#[test]
fn bytes_compare_orders_bytes_as_unsigned_then_by_length() {
    let cases: [(&[i64], &[i64], &str); 5] = [
        (&[1, 2], &[1, 3], "-1"),
        (&[1, 2], &[1, 2], "0"),
        (&[1, 2, 0], &[1, 2], "1"),
        (&[255], &[1], "1"),
        (&[1], &[255], "-1"),
    ];
    for (xs, ys, want) in cases {
        let text = compare_program(xs, ys);
        assert_eq!(
            check_and_run("compare", &text),
            (0, Some(want.to_string())),
            "{xs:?} vs {ys:?}"
        );
    }
}

#[test]
fn bytes_compare_takes_only_slices_of_bytes() {
    let text = "import std.internals.buffers with Buf, buf_new, buf_push, buf_slice, bytes_compare\n\
fn main () -> Int = {\n  let a : Buf[Int] = buf_new 1\n  let r = buf_push a 1\n  let s = buf_slice a\n  bytes_compare s s\n}\n";
    let (diagnostics, printed) = check_and_run("ints", text);
    assert!(diagnostics > 0, "a slice of Int is not a slice of bytes");
    assert_eq!(printed, None);
}

#[test]
fn byte_converts_to_and_from_int() {
    let text = "import std.internals.buffers with Byte, byte_to_int, byte_from_int\n\
fn main () -> Int = {\n\
  let a : Byte = byte_from_int 65\n\
  let b : Byte = byte_from_int 300\n\
  byte_to_int a * 1000 + byte_to_int b\n\
}\n";
    assert_eq!(
        check_and_run("byte_conv", text),
        (0, Some("65044".to_string()))
    );
}
