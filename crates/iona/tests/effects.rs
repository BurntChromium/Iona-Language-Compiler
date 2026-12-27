//! Effect rows in surface programs. A row names host labels, which need resource declarations
//! (not supported yet), so these programs use only the forms that carry no label: no annotation,
//! `!!`, and an empty `! {}`. Each of the others is rejected with the diagnostic of its rule.

use std::path::PathBuf;

use iona::pipeline::load_program;
use iona_base::{Severity, SourceMap};

/// The error codes a program gets, in order, and the bugs the compiler reports.
fn errors(name: &str, text: &str) -> (Vec<&'static str>, Vec<&'static str>) {
    let dir = std::env::temp_dir().join(format!("iona-effects-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("effects.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let found = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    (found, read.bugs.iter().map(|b| b.check).collect())
}

#[test]
fn no_annotation_and_empty_and_inferred_rows_are_accepted() {
    for (name, text) in [
        ("none", "fn f () -> Int = 1\nfn main () -> Int = f ()\n"),
        (
            "empty",
            "fn f () -> Int ! {} = 1\nfn main () -> Int = f ()\n",
        ),
        (
            "inferred",
            "fn f () -> Int !! = 1\nfn main () -> Int = f ()\n",
        ),
    ] {
        let (found, bugs) = errors(name, text);
        assert!(bugs.is_empty(), "{name}: a compiler bug: {bugs:?}");
        assert_eq!(found, Vec::<&str>::new(), "{name}");
    }
}

#[test]
fn a_body_less_declaration_cannot_infer_its_row() {
    let (found, bugs) = errors(
        "required",
        "trait Show {\n  fn show (self : view Self) -> Int !!\n}\nfn main () -> Int = 1\n",
    );
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, ["inferred-row-without-body"]);
}

#[test]
fn a_row_alias_is_not_supported_yet() {
    let (found, bugs) = errors(
        "alias",
        "alias Io = { }\nfn f () -> Int ! Io = 1\nfn main () -> Int = f ()\n",
    );
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, ["not-supported-yet"]);
}
