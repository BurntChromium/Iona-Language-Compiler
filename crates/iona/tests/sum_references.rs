//! Sums that hold references (roadmap item 15a): a function may return one, and the references in
//! a sum are checked where the sum is made and where it is used. Until each stage is built, a use
//! that is not yet checked is a diagnostic, not a program that runs.

use std::path::PathBuf;

use iona::pipeline::load_program;
use iona_base::SourceMap;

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
    // The sum is returned, so the constructor is the body's result. The sum is not yet lowered, so
    // the check reports it as unsupported, and no other diagnostic is given for the declaration.
    let text =
        format!("{POINT}fn pick (p : view P) -> Option[view P] = Some(p)\nfn main () -> Int = 0\n");
    assert_eq!(codes("ret", &text), vec!["not-supported-yet".to_owned()]);
}

#[test]
fn a_view_argument_outside_a_return_is_read_not_stored() {
    // Outside a return type a field's type is the value's, so a view parameter in it is a read,
    // which an owned value cannot take out of its reference.
    let text = "type L {\n  | Nil\n  | Cons Int L\n}\n\
                fn bad (p : view L) -> Int = {\n  let o = Some(p)\n  0\n}\nfn main () -> Int = 0\n";
    assert_eq!(
        codes("stored", text),
        vec!["move-out-of-reference".to_owned()]
    );
}

const PICK: &str = "fn pick (p : view P) -> Option[view P] = Some(p)\n";

fn sorted(mut codes: Vec<String>) -> Vec<String> {
    codes.sort();
    codes
}

#[test]
fn a_call_result_holding_a_reference_is_not_bound() {
    let text = format!(
        "{POINT}{PICK}fn main () -> Int = {{\n  let q = P {{ x = 1, y = 2 }}\n  let o = pick(q)\n  0\n}}\n"
    );
    assert_eq!(
        sorted(codes("bound", &text)),
        sorted(vec![
            "not-supported-yet".to_owned(),
            "stored-reference".to_owned()
        ])
    );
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
fn a_call_result_holding_a_reference_is_not_returned_unmatched() {
    let text = format!(
        "{POINT}{PICK}fn again (p : view P) -> Option[view P] = pick(p)\nfn main () -> Int = 0\n"
    );
    assert_eq!(
        sorted(codes("returned", &text)),
        sorted(vec![
            "not-supported-yet".to_owned(),
            "stored-reference".to_owned()
        ])
    );
}

#[test]
fn a_call_result_matched_at_once_is_accepted_until_it_is_lowered() {
    // The arms bind the reference, which is checked; lowering a sum that holds one is not built yet.
    let text = format!(
        "{POINT}{PICK}fn main () -> Int = {{\n  let q = P {{ x = 1, y = 2 }}\n  match pick(q) {{\n    | Some v -> v.x\n    | None -> 0\n  }}\n}}\n"
    );
    assert_eq!(
        sorted(codes("matched", &text)),
        sorted(vec![
            "not-supported-yet".to_owned(),
            "not-supported-yet".to_owned()
        ])
    );
}

#[test]
fn a_sum_without_references_is_unaffected() {
    let text = format!(
        "{POINT}fn keep (p : P) -> Option[P] = Some(p)\nfn main () -> Int = {{\n  let q = P {{ x = 1, y = 2 }}\n  let o = keep(q)\n  0\n}}\n"
    );
    assert_eq!(codes("owned", &text), Vec::<String>::new());
}
