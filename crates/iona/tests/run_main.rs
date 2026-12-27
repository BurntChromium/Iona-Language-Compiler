//! Tests of a program with no `main`: it checks, and `run` reports the missing `main` as a user
//! diagnostic with the code the textual reader gives, rather than as a compiler bug.

use std::process::{Command, Output};

/// Runs `iona <subcommand>` on `source`, in a directory of its own named after the test. The file
/// has the given extension.
fn run_on(subcommand: &str, name: &str, extension: &str, source: &str) -> Output {
    let dir = std::env::temp_dir().join(format!("iona-main-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("input.{extension}"));
    std::fs::write(&path, source).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_iona"))
        .args([subcommand, path.to_str().unwrap()])
        .output()
        .unwrap();
    std::fs::remove_dir_all(&dir).ok();
    out
}

#[test]
fn a_surface_program_without_main_checks() {
    let out = run_on("check", "check", "iona", "fn f () -> Int = 1\n");
    assert_eq!(out.status.code(), Some(0));
}

#[test]
fn a_surface_program_without_main_is_a_user_error_to_run() {
    let out = run_on("run", "surface", "iona", "fn f () -> Int = 1\n");
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(text.contains("error[unknown-name]"), "{text}");
    assert!(
        text.contains("the program has no `main` function"),
        "{text}"
    );
    assert!(!text.contains("compiler bug"), "{text}");
}

#[test]
fn an_empty_surface_program_is_a_user_error_to_run() {
    let out = run_on("run", "empty", "iona", "");
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(text.contains("error[unknown-name]"), "{text}");
}

#[test]
fn a_textual_program_without_main_is_the_same_user_error() {
    let out = run_on("run", "textual", "core", "(fn f () Int 1)\n");
    assert_eq!(out.status.code(), Some(1));
    let text = String::from_utf8(out.stderr).unwrap();
    assert!(text.contains("error[unknown-name]"), "{text}");
    assert!(
        text.contains("the program has no `main` function"),
        "{text}"
    );
}
