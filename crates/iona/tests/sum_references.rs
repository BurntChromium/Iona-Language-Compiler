//! Sums that hold references (roadmap item 15a): a function may return one, a call gives one, and a
//! match binds its references at once. Each rejection is a diagnostic, and each accepted program runs
//! and leaves no object alive.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// Checks and runs a program, and returns its value. A program with an error, a compiler bug, or a
/// leaked object is a panic.
fn value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-sum-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    let errors: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    assert!(
        read.bugs.is_empty() && errors.is_empty(),
        "{name}: {errors:?} {:?}",
        read.bugs
    );
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            text
        }
        _ => panic!("{name} did not run to a value"),
    }
}

/// The codes of the diagnostics a program's check gives, in order.
fn codes(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-sum-ref-{}-{name}", std::process::id()));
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
        .map(|d| d.code.name().to_owned())
        .collect()
}

const POINT: &str = "type P { x : Int, y : Int }\n";

#[test]
fn a_reference_argument_is_refused_outside_a_return_type() {
    let text = format!("{POINT}fn f (o : Option[view P]) -> Int = 0\nfn main () -> Int = 0\n");
    assert_eq!(codes("param", &text), vec!["not-supported-yet".to_owned()]);
}

#[test]
fn a_return_type_may_name_a_reference_argument() {
    // The constructor is the body's result, so it may hold the reference it is given.
    let text =
        format!("{POINT}fn pick (p : view P) -> Option[view P] = Some(p)\nfn main () -> Int = 0\n");
    assert_eq!(codes("ret", &text), Vec::<String>::new());
}

#[test]
fn a_view_argument_outside_a_return_is_read_not_stored() {
    // Outside a return type a field's type is the value's, so a view parameter in it is a read,
    // which an owned value cannot take out of its reference.
    let text = "type L {\n  | Nil\n  | Cons Int L\n}\n\
                fn bad (p : view L) -> Int = {\n  let o = Some(p)\n  0\n}\nfn main () -> Int = 0\n";
    // Under V2, `L` is `Cap::Value` (Perceus-retainable), so reading it from a `view` is allowed.
    assert_eq!(codes("stored", text), Vec::<String>::new());
}

const PICK: &str = "fn pick (p : view P) -> Option[view P] = Some(p)\n";

#[test]
fn a_call_result_holding_a_reference_is_allowed_in_v2() {
    let text = format!(
        "{POINT}{PICK}fn main () -> Int = {{\n  let q = P {{ x = 1, y = 2 }}\n  let o = pick(q)\n  0\n}}\n"
    );
    assert!(codes("bound", &text).is_empty());
}

#[test]
fn a_call_result_holding_a_reference_is_not_discarded() {
    // A statement must be unit, so the sum is refused by inference before Own sees it.
    let text = format!(
        "{POINT}{PICK}fn main () -> Int = {{\n  let q = P {{ x = 1, y = 2 }}\n  pick(q)\n  0\n}}\n"
    );
    assert_eq!(codes("discarded", &text), vec!["type-mismatch".to_owned()]);
}

#[test]
fn a_call_result_rooted_in_a_parameter_is_returned() {
    let text = format!(
        "{POINT}{PICK}fn again (p : view P) -> Option[view P] = pick(p)\nfn main () -> Int = 0\n"
    );
    assert!(codes("returned", &text).is_empty());
}

#[test]
fn a_call_result_rooted_in_a_local_may_not_be_returned() {
    let text = format!(
        "{POINT}{PICK}fn again () -> Option[view P] = {{\n  let q = P {{ x = 1, y = 2 }}\n  pick(q)\n}}\nfn main () -> Int = 0\n"
    );
    assert_eq!(codes("escape", &text), vec!["reference-escapes".to_owned()]);
}

#[test]
fn a_call_result_matched_at_once_runs() {
    let text = format!(
        "{POINT}{PICK}fn main () -> Int = {{\n  let q = P {{ x = 1, y = 2 }}\n  match pick(q) {{\n    | Some v -> v.x\n    | None -> 0\n  }}\n}}\n"
    );
    assert_eq!(value("matched", &text), "1");
}

#[test]
fn a_sum_without_references_is_unaffected() {
    let text = format!(
        "{POINT}fn keep (p : P) -> Option[P] = Some(p)\nfn main () -> Int = {{\n  let q = P {{ x = 1, y = 2 }}\n  let o = keep(q)\n  0\n}}\n"
    );
    assert_eq!(codes("owned", &text), Vec::<String>::new());
}
