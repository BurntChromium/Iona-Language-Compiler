//! Tests of the `iona parse` subcommand.

use std::process::Command;

/// Runs `iona parse` on `source`, in a directory of its own named after the test.
fn parse_file(name: &str, source: &str) -> std::process::Output {
    let dir = std::env::temp_dir().join(format!("iona-parse-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("input.iona");
    std::fs::write(&path, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_iona"))
        .args(["parse", path.to_str().unwrap()])
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).ok();
    out
}

#[test]
fn a_clean_file_exits_zero_with_no_output() {
    let out = parse_file("clean", "fn main () -> Int = 1 + 2\n");
    assert_eq!(out.status.code(), Some(0));
    assert!(
        out.stderr.is_empty(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn a_file_with_a_syntax_error_prints_it_and_exits_one() {
    let out = parse_file("error", "fn main () -> Int = (1 +\n");
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(text.contains("error[syntax-error]"), "{text}");
}

#[test]
fn a_missing_file_exits_one() {
    let out = Command::new(env!("CARGO_BIN_EXE_iona"))
        .args(["parse", "/nonexistent/none.iona"])
        .output()
        .unwrap();
    assert_eq!(out.status.code(), Some(1));
}
