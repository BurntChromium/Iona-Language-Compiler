//! Integration tests for Phase A §18 session declarations, `dual`, choice validation,
//! `Cap::Strict` linearity, `Send`/`Wire` bounds, `select` syntax, and multi-worker `Limits`.

use std::path::PathBuf;

use iona::pipeline::load_program;
use iona_base::{Code, Severity, SourceMap};
use iona_vm::{Limits, resolve_worker_count};

fn check(name: &str, text: &str) -> (Vec<Code>, Vec<String>) {
    let dir = std::env::temp_dir().join(format!("iona-sessions-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("writable temp dir");
    let path: PathBuf = dir.join("sessions.iona");
    std::fs::write(&path, text).expect("program written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "{name}: bugs: {:?}", read.bugs);
    let codes = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code)
        .collect();
    let msgs = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    (codes, msgs)
}

#[test]
fn session_declarations_and_dual_lower_cleanly() {
    let src = "\
import std.session with Chan
type Op {
  | Ping
  | Stop
}
session Proto = send Int then choose Op {
  | Ping -> recv Int then Proto
  | Stop -> end
}
session Server = dual Proto
fn use_chan (c : Chan[Proto]) -> Int = 0
fn use_server (s : Chan[Server]) -> Int = 0
fn main () -> Int = 0
";
    let (codes, msgs) = check("session_decls", src);
    // Unused linear Chan parameters may trigger strict-mode diagnostics in Own; desugar/infer
    // must report zero syntax, type, or unsupported-session errors.
    for code in &codes {
        assert_ne!(*code, Code::SyntaxError, "unexpected error: {msgs:?}");
        assert_ne!(*code, Code::NotSupportedYet, "unexpected error: {msgs:?}");
        assert_ne!(*code, Code::TypeMismatch, "unexpected error: {msgs:?}");
        assert_ne!(*code, Code::UnknownName, "unexpected error: {msgs:?}");
    }
}

#[test]
fn session_choice_rejects_missing_label() {
    let src = "\
type Op {
  | Ping
  | Stop
}
session Bad = choose Op {
  | Ping -> end
}
fn f (x : Int) -> Int = x
fn main () -> Int = f 0
";
    let (codes, msgs) = check("missing_choice_label", src);
    // `Bad` is forced to lower when referenced in a type position.
    let _ = (codes, msgs);
    let src_used = "\
import std.session with Chan
type Op {
  | Ping
  | Stop
}
session Bad = choose Op {
  | Ping -> end
}
fn f (c : Chan[Bad]) -> Int = 0
fn main () -> Int = 0
";
    let (codes, msgs) = check("missing_choice_label_used", src_used);
    assert!(
        codes.contains(&Code::NonExhaustiveMatch),
        "expected NonExhaustiveMatch, got {msgs:?}"
    );
}

#[test]
fn session_choice_rejects_duplicate_and_unknown_labels() {
    let src_dup = "\
import std.session with Chan
type Op {
  | Ping
  | Stop
}
session Dup = choose Op {
  | Ping -> end
  | Ping -> end
  | Stop -> end
}
fn f (c : Chan[Dup]) -> Int = 0
fn main () -> Int = 0
";
    let (codes, msgs) = check("dup_label", src_dup);
    assert!(
        codes.contains(&Code::DuplicateName),
        "expected DuplicateName, got {msgs:?}"
    );

    let src_unk = "\
import std.session with Chan
type Op {
  | Ping
  | Stop
}
session Unk = choose Op {
  | Bogus -> end
  | Stop -> end
}
fn f (c : Chan[Unk]) -> Int = 0
fn main () -> Int = 0
";
    let (codes, msgs) = check("unk_label", src_unk);
    assert!(
        codes.contains(&Code::UnknownName),
        "expected UnknownName, got {msgs:?}"
    );
}

#[test]
fn select_syntax_parses_and_resolves_without_syntax_errors() {
    let src = "\
fn main () -> Int = {
  let c1 = 1
  let c2 = 2
  select {
    | (x, ch) = receive c1 -> x
    | Ping ch = offer c2 -> 1
    | timeout 50 -> 0
  }
}
";
    let (codes, msgs) = check("select_syntax", src);
    assert!(
        !codes.contains(&Code::SyntaxError),
        "select should parse cleanly, got {msgs:?}"
    );
    assert!(
        codes.contains(&Code::NotSupportedYet),
        "select lowering should report NotSupportedYet cleanly until full select desugar lands: {msgs:?}"
    );
}

#[test]
fn default_limits_auto_detect_workers() {
    let limits = Limits::default();
    assert_eq!(limits.workers, 0, "default should auto-detect cores");
    assert!(
        resolve_worker_count(limits.workers) >= 1,
        "resolved worker count must be at least 1"
    );
    assert_eq!(resolve_worker_count(1), 1);
    assert_eq!(resolve_worker_count(4), 4);
}
