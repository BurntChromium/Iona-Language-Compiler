//! Error unions `A | B` (roadmap item 14): a member value is widened to the union by `?` and by a
//! constructor in a union position, and a match on the union names member constructors. Each
//! program states its result, and no object is left alive.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// Checks a program text: its error diagnostics, as code names and the 1-based line each starts on.
fn errors_of(name: &str, text: &str) -> Result<Vec<(String, u32)>, String> {
    let dir = std::env::temp_dir().join(format!("iona-error-union-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).map_err(|e| e.to_string())?;
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).map_err(|e| e.to_string());
    let _ = std::fs::remove_dir_all(&dir);
    let read = read?;
    if !read.bugs.is_empty() {
        return Err(format!("a compiler bug while checking: {:?}", read.bugs));
    }
    Ok(read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| {
            let at = d.primary.as_ref().map_or(0, |label| {
                let span = label.span;
                map.line_col(span.file, span.start).line
            });
            (d.code.name().to_owned(), at)
        })
        .collect())
}

/// Runs a program text: it must check cleanly, run to a value, and leave no object alive. Returns
/// the printed value. Panics with the stage that refused it otherwise.
fn run_value(name: &str, text: &str) -> String {
    match outcome(name, text) {
        Ok(value) => value,
        Err(message) => panic!("{name}: {message}\n{text}"),
    }
}

fn outcome(name: &str, text: &str) -> Result<String, String> {
    let errors = errors_of(name, text)?;
    if !errors.is_empty() {
        return Err(format!("refused: {errors:?}"));
    }
    let dir = std::env::temp_dir().join(format!(
        "iona-error-union-run-{}-{name}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).map_err(|e| e.to_string())?;
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).map_err(|e| e.to_string());
    let _ = std::fs::remove_dir_all(&dir);
    let read = read?;
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            if run.leaks.is_empty() {
                Ok(text)
            } else {
                Err(format!("{} objects left alive", run.leaks.len()))
            }
        }
        Ok(Ran::Stop { name, .. }) => Err(format!("stopped: {name}")),
        Err(Failure::Bug(message)) => Err(format!("bug: {message}")),
        Err(Failure::Fault(message)) => Err(format!("fault: {message}")),
        Err(Failure::Unsupported { what, .. }) => Err(format!("unsupported: {what}")),
    }
}

/// The 1-based line of the first line of `text` that holds `needle`.
fn line_of(text: &str, needle: &str) -> u32 {
    let at = text
        .lines()
        .position(|l| l.contains(needle))
        .expect("the needle is in the text");
    at as u32 + 1
}

/// Two error types, one with a field and one of tags only, and functions that fail with them.
const ERRS: &str = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
type ParseError {\n  | BadDigit\n  | Empty\n}\n\
fn open (n : Int) -> Result[Int, IoError] = if n == 0 { Err NotFound } else { Ok n }\n\
fn parse (n : Int) -> Result[Int, ParseError] = if n == 0 { Err Empty } else { Ok n }\n\
fn both (n : Int) -> Result[Int, IoError | ParseError] = {\n  let a = open n?\n  let b = parse a?\n  Ok b\n}\n";

#[test]
fn a_question_widens_a_member_and_the_success_path_runs() {
    let text =
        format!("{ERRS}fn main () -> Int = match both 3 {{\n  | Ok v -> v\n  | Err e -> 0\n}}\n");
    assert_eq!(run_value("question_ok", &text), "3");
}

#[test]
fn a_widened_member_is_matched_by_its_constructor() {
    let text = format!(
        "{ERRS}fn main () -> Int = match both 0 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("widened_ctor", &text), "1");
}

#[test]
fn a_tag_only_member_widens_into_a_union_with_fields() {
    let text = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
type ParseError {\n  | BadDigit\n  | Empty\n}\n\
fn parsed (n : Int) -> Result[Int, ParseError] = if n == 0 { Err Empty } else { Ok n }\n\
fn gate (n : Int) -> Result[Int, IoError | ParseError] = {\n  let a = parsed n?\n  Ok a\n}\n\
fn main () -> Int = match gate 0 {\n  | Ok v -> v\n  | Err Empty -> 5\n  | Err e -> 0\n}\n";
    assert_eq!(run_value("tag_only", text), "5");
}

#[test]
fn a_constructor_in_a_union_position_widens_its_member() {
    let text = format!(
        "{ERRS}fn direct (n : Int) -> Result[Int, IoError | ParseError] = if n == 0 {{ Err BadDigit }} else {{ Ok n }}\n\
         fn main () -> Int = match direct 0 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err BadDigit -> 2\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("ctor_position", &text), "2");
}

#[test]
fn a_member_with_a_field_keeps_its_field_when_widened() {
    let text = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
type ParseError {\n  | BadDigit\n  | Empty\n}\n\
fn deny (n : Int) -> Result[Int, IoError] = Err (Denied n)\n\
fn gate (n : Int) -> Result[Int, IoError | ParseError] = {\n  let a = deny n?\n  Ok a\n}\n\
fn main () -> Int = match gate 7 {\n  | Ok v -> v\n  | Err (Denied k) -> k\n  | Err e -> 0\n}\n";
    assert_eq!(run_value("field_kept", text), "7");
}

#[test]
fn a_union_with_the_same_member_twice_is_that_member() {
    let text = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
fn same (n : Int) -> Result[Int, IoError | IoError] = Err NotFound\n\
fn main () -> Int = match same 0 {\n  | Ok v -> v\n  | Err NotFound -> 4\n  | Err (Denied k) -> 0\n}\n";
    assert_eq!(run_value("idempotent", text), "4");
}

#[test]
fn the_order_of_union_members_does_not_matter() {
    let text = format!(
        "{ERRS}fn flipped (n : Int) -> Result[Int, ParseError | IoError] = {{\n  let a = open n?\n  Ok a\n}}\n\
         fn main () -> Int = match flipped 0 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("commutative", &text), "1");
}

#[test]
fn a_match_on_a_union_must_name_every_member() {
    let text = format!(
        "{ERRS}fn main () -> Int = match both 3 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n}}\n"
    );
    let errors = errors_of("missing_member", &text).expect("the program is read");
    assert_eq!(
        errors,
        vec![(
            "non-exhaustive-match".to_owned(),
            line_of(&text, "match both 3")
        )]
    );
}

#[test]
fn a_union_outside_an_error_position_is_refused() {
    let text =
        format!("{ERRS}fn bad (x : IoError | ParseError) -> Int = 0\nfn main () -> Int = 0\n");
    let errors = errors_of("outside", &text).expect("the program is read");
    assert!(
        errors.contains(&("type-mismatch".to_owned(), line_of(&text, "fn bad"))),
        "got {errors:?}"
    );
}

#[test]
fn a_member_result_is_not_widened_without_a_question() {
    let text = format!(
        "{ERRS}fn wrong (n : Int) -> Result[Int, IoError | ParseError] = open n\nfn main () -> Int = 0\n"
    );
    let errors = errors_of("no_question", &text).expect("the program is read");
    assert!(
        errors.contains(&("type-mismatch".to_owned(), line_of(&text, "fn wrong"))),
        "got {errors:?}"
    );
}

#[test]
fn a_function_with_an_early_exit_and_a_nested_match_on_a_union_runs() {
    let text = format!(
        "{ERRS}fn pick (n : Int) -> Result[Int, IoError | ParseError] = {{\n  let a = open n?\n  match both a {{\n    | Ok v -> Ok v\n    | Err NotFound -> Err NotFound\n    | Err e -> Ok 9\n  }}\n}}\n\
         fn main () -> Int = match pick 3 {{\n  | Ok v -> v\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("early_and_nested", &text), "3");
    let text = format!(
        "{ERRS}fn pick (n : Int) -> Result[Int, IoError | ParseError] = {{\n  let a = open n?\n  match both a {{\n    | Ok v -> Ok v\n    | Err NotFound -> Err NotFound\n    | Err e -> Ok 9\n  }}\n}}\n\
         fn main () -> Int = match pick 0 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("early_exit_taken", &text), "1");
}
