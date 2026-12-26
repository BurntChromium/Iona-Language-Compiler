//! Tests of diagnostic ordering and the exit status.

use iona_base::{Code, Diagnostic, SourceMap, Span, exit_status, sort_diagnostics};

fn at(file: iona_base::FileId, start: u32, end: u32, code: Code, message: &str) -> Diagnostic {
    Diagnostic::new(code, message).with_primary(Span { file, start, end }, "here")
}

#[test]
fn sorts_by_path_then_span_then_code_then_message() {
    let mut map = SourceMap::new();
    // `b.iona` is added first, so its id is smaller. The order must still follow the paths.
    let b = map.add("b.iona", "x y\n").unwrap();
    let a = map.add("a.iona", "one\ntwo\n").unwrap();
    let mut diagnostics = vec![
        at(b, 0, 1, Code::UnknownName, "two"),
        at(a, 5, 6, Code::UnknownName, "three"),
        Diagnostic::new(Code::UnknownName, "one"),
        at(a, 5, 6, Code::SyntaxError, "four"),
        at(a, 0, 1, Code::UnknownName, "six"),
        at(a, 5, 6, Code::UnknownName, "five"),
        Diagnostic::new(Code::SyntaxError, "seven"),
    ];
    sort_diagnostics(&mut diagnostics, &map);
    let order: Vec<&str> = diagnostics.iter().map(|d| d.message.as_str()).collect();
    // Without a primary first; then `a.iona` by start, and at equal spans by code name and
    // message; then `b.iona`.
    assert_eq!(
        order,
        ["seven", "one", "six", "four", "five", "three", "two"]
    );
}

#[test]
fn exit_status_is_101_for_a_bug_then_1_for_an_error_then_0() {
    let error = Diagnostic::new(Code::UnknownName, "e");
    assert_eq!(exit_status(&[], true), 101);
    assert_eq!(exit_status(std::slice::from_ref(&error), true), 101);
    assert_eq!(exit_status(&[error], false), 1);
    assert_eq!(exit_status(&[], false), 0);
}
