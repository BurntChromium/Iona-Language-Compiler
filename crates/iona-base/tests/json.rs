//! Exact-output tests of the JSON renderer.

use iona_base::{
    Applicability, Bug, Code, Diagnostic, Fix, Phase, SourceMap, Span, bug_to_json, to_json,
};

#[test]
fn diagnostic_with_labels_notes_and_a_fix() {
    let mut map = SourceMap::new();
    let file = map.add("m.iona", "let x = 1\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "a \"b\"\\c\nd\u{1}")
        .with_primary(
            Span {
                file,
                start: 4,
                end: 5,
            },
            "unknown",
        )
        .with_secondary(
            Span {
                file,
                start: 8,
                end: 9,
            },
            "other",
        )
        .with_note("a note")
        .with_help("a help")
        .with_fix(Fix::new("rename", Applicability::Safe).with_edit(
            Span {
                file,
                start: 4,
                end: 5,
            },
            "y",
        ));
    let expected = r#"{"kind":"diagnostic","code":"unknown-name","severity":"error","message":"a \"b\"\\c\nd\u0001","primary":{"file":"m.iona","start":4,"end":5,"line":1,"column":5,"end_line":1,"end_column":6,"text":"unknown"},"secondary":[{"file":"m.iona","start":8,"end":9,"line":1,"column":9,"end_line":1,"end_column":10,"text":"other"}],"notes":["a note"],"helps":["a help"],"fixes":[{"title":"rename","applicability":"safe","edits":[{"file":"m.iona","start":4,"end":5,"line":1,"column":5,"end_line":1,"end_column":6,"replacement":"y"}]}]}"#;
    assert_eq!(to_json(&diagnostic, &map), expected);
}

#[test]
fn diagnostic_without_a_primary_has_null_and_empty_lists() {
    let map = SourceMap::new();
    let diagnostic = Diagnostic::new(Code::SyntaxError, "no location");
    let expected = r#"{"kind":"diagnostic","code":"syntax-error","severity":"error","message":"no location","primary":null,"secondary":[],"notes":[],"helps":[],"fixes":[]}"#;
    assert_eq!(to_json(&diagnostic, &map), expected);
}

#[test]
fn fixes_report_their_applicability() {
    let mut map = SourceMap::new();
    let file = map.add("m.iona", "x\n").unwrap();
    let span = Span {
        file,
        start: 0,
        end: 1,
    };
    let diagnostic = Diagnostic::new(Code::SyntaxError, "m")
        .with_fix(Fix::new("u", Applicability::Unsure).with_edit(span, "a"))
        .with_fix(Fix::new("t", Applicability::Template).with_edit(span, "<b>"));
    let json = to_json(&diagnostic, &map);
    assert!(
        json.contains(r#""title":"u","applicability":"unsure""#),
        "{json}"
    );
    assert!(
        json.contains(r#""title":"t","applicability":"template""#),
        "{json}"
    );
    assert!(json.contains(r#""replacement":"<b>""#), "{json}");
}

#[test]
fn bug_with_a_span() {
    let mut map = SourceMap::new();
    let file = map.add("m.iona", "let x = 1\n").unwrap();
    let bug = Bug::new(Phase::Lower, "check", "detail\twith tab").with_span(Span {
        file,
        start: 4,
        end: 5,
    });
    let expected = r#"{"kind":"bug","phase":"lower","check":"check","detail":"detail\twith tab","span":{"file":"m.iona","start":4,"end":5,"line":1,"column":5,"end_line":1,"end_column":6}}"#;
    assert_eq!(bug_to_json(&bug, &map), expected);
}

#[test]
fn bug_without_a_span() {
    let map = SourceMap::new();
    let bug = Bug::new(Phase::Emit, "c", "d");
    let expected = r#"{"kind":"bug","phase":"emit","check":"c","detail":"d","span":null}"#;
    assert_eq!(bug_to_json(&bug, &map), expected);
}
