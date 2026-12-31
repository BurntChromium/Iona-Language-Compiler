//! Tests of the `iona explain` subcommand.

use std::process::Command;

fn iona(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_iona"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn explains_a_known_code() {
    let out = iona(&["explain", "unknown-name"]);
    assert_eq!(out.status.code(), Some(0));
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(
        text.starts_with("A name is used where no definition"),
        "{text}"
    );
    assert!(text.ends_with(".\n") && !text.ends_with("\n\n"), "{text:?}");
}

#[test]
fn unknown_code_lists_the_known_names_and_fails() {
    let out = iona(&["explain", "no-such-code"]);
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(text.contains("syntax-error, unknown-name"), "{text}");
}

#[test]
fn missing_or_unknown_subcommand_prints_usage_and_fails() {
    for args in [&[][..], &["explain"][..], &["frobnicate"][..]] {
        let out = iona(args);
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert_eq!(
            String::from_utf8(out.stderr).unwrap(),
            "usage: iona explain <code>\n       iona parse <file>\n       iona resolve <file>\n       iona desugar <file>\n       iona check <file>\n       iona run [--stats] [--manifest <path>] [--workers <N>] [-O0|-O1|-O2] <file>\n       iona test [--workers <N>] [-O0|-O1|-O2] <file>\n"
        );
    }
}
