//! What string literals and the string library do, observed by running programs: a literal is the
//! string its text names, whatever its escapes and characters, and the operations on a string read
//! its bytes. A program that runs leaves no object alive.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Byte\n\
import std.option with Option, Some, None\n";

/// Loads a program. Returns its diagnostics, as text, and its printed value when it checks and runs.
fn check_and_run(name: &str, text: &str) -> (String, Option<String>) {
    let dir = std::env::temp_dir().join(format!("iona-string-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    if !read.diagnostics.is_empty() || !read.bugs.is_empty() {
        return (format!("{:?}{:?}", read.diagnostics, read.bugs), None);
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            (String::new(), Some(text))
        }
        Ok(Ran::Stop { name: stop, .. }) => panic!("{name} stopped: {stop}"),
        Err(Failure::Fault(fault)) => panic!("{name} faulted: {fault}"),
        Err(other) => panic!("{name} did not run: {other:?}"),
    }
}

/// The printed value of an `Int` program, which must check and run.
fn int_of(name: &str, body: &str) -> String {
    let text = format!("{IMPORT}fn main () -> Int = {{\n{body}\n}}\n");
    let (diagnostics, printed) = check_and_run(name, &text);
    assert!(diagnostics.is_empty(), "{name} checks: {diagnostics}");
    printed.expect("the program runs")
}

#[test]
fn an_ascii_literal_has_one_byte_per_character() {
    assert_eq!(int_of("ascii", "  let s = \"abc\"\n  s.len"), "3");
}

#[test]
fn the_empty_literal_has_no_bytes() {
    assert_eq!(int_of("empty", "  let s = \"\"\n  s.len"), "0");
}

#[test]
fn a_non_ascii_literal_has_its_utf8_bytes() {
    // é is two bytes and € is three.
    assert_eq!(int_of("utf8", "  let s = \"é€\"\n  s.len"), "5");
}

#[test]
fn the_escapes_the_lexer_accepts_decode_to_their_bytes() {
    // a, newline, b; then a backslash and a quote; then U+1F600, four bytes.
    let body = "  let a = \"a\\nb\"\n  let b = \"\\\\\\\"\"\n  let c = \"\\u{1F600}\"\n  a.len * 100 + b.len * 10 + c.len";
    assert_eq!(int_of("escapes", body), "324");
}

#[test]
fn byte_at_reads_the_byte_in_range_and_none_past_the_end() {
    let text = "fn main () -> Option[Byte] = {\n  let s = \"abc\"\n  s.byte_at 1\n}\n";
    let (d, p) = check_and_run("byte_at", &format!("{IMPORT}{text}"));
    assert_eq!(p.as_deref(), Some("(Some 98)"), "{d}");
    let text = "fn main () -> Option[Byte] = {\n  let s = \"abc\"\n  s.byte_at 3\n}\n";
    assert_eq!(
        check_and_run("byte_past", &format!("{IMPORT}{text}"))
            .1
            .as_deref(),
        Some("None")
    );
}

#[test]
fn compare_orders_strings_by_bytes_then_length() {
    let body = "  let a = \"abc\"\n  let b = \"abd\"\n  let c = \"ab\"\n  let less = match (a.compare b) < 0 { | True -> 1 | False -> 0 }\n  let prefix = match (c.compare a) < 0 { | True -> 10 | False -> 0 }\n  let same = match (a.compare \"abc\") == 0 { | True -> 100 | False -> 0 }\n  less + prefix + same";
    assert_eq!(int_of("compare", body), "111");
}

#[test]
fn concat_joins_the_bytes_of_both_strings() {
    // "ab" then é, which is two bytes: four bytes, and the third is the first byte of é, 195.
    let text = "fn main () -> Option[Byte] = {\n  let a = \"ab\"\n  let s = a.concat \"é\"\n  s.byte_at 2\n}\n";
    let (d, p) = check_and_run("concat", &format!("{IMPORT}{text}"));
    assert_eq!(p.as_deref(), Some("(Some 195)"), "{d}");
    assert_eq!(
        int_of("concat_len", "  let s = \"ab\".concat \"é\"\n  s.len"),
        "4"
    );
}

#[test]
fn a_copy_of_a_string_shares_its_bytes() {
    let body = "  let s = \"hey\"\n  let t = s\n  s.len * 10 + t.len";
    assert_eq!(int_of("copy", body), "33");
}

#[test]
fn a_string_result_of_main_prints_as_the_string() {
    let text = "import std.string with String\nfn main () -> String = \"héllo\"\n";
    let (diagnostics, printed) = check_and_run("print", text);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert_eq!(printed.as_deref(), Some("héllo"));
}

#[test]
fn a_string_diagnostic_does_not_name_the_frozen_buffer() {
    let text = "fn main () -> Int = \"abc\"\n";
    let (diagnostics, _) = check_and_run("diagnostic", text);
    assert!(!diagnostics.is_empty(), "a string is not an Int");
    assert!(!diagnostics.contains("Frozen"), "{diagnostics}");
}

#[test]
fn a_long_literal_and_a_long_concatenation_run() {
    let long = "x".repeat(30000);
    let text = format!(
        "{IMPORT}fn main () -> Int = {{\n  let a = \"{long}\"\n  let b = a.concat a\n  b.len\n}}\n"
    );
    assert_eq!(
        check_and_run("long", &text),
        (String::new(), Some("60000".to_string()))
    );
}
