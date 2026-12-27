//! The reference rules of `docs/iona-semantics.md` (callee aliasing, invalidation, joins) checked
//! against programs the checker must reject, or must run without reading through a dangling
//! reference. Each test names the rule it probes.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_at, \
buf_at_edit, buf_pop, buf_len\nimport std.option with Option, Some, None\n";

/// The error codes of a program's diagnostics. A compiler bug is a failure of the test.
fn codes(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-ref-rules-{}-{name}", std::process::id()));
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
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect()
}

/// Checks and runs a program, and returns its value text.
fn value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-ref-rules-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.diagnostics.is_empty() && read.bugs.is_empty(),
        "{name} checks cleanly: {:?}",
        read.diagnostics
    );
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, .. }) => text,
        other => panic!("{name} did not run to a value: {:?}", other.is_ok()),
    }
}

/// Callee aliasing (semantics: "A write through rho_i ... kills ... every reference under another,
/// not disjoint, root whose type sits inside ... the contents of a buffer in tau"). Here `clobber`
/// pops a `Buf[E]` through `a` while `p` is a view of a `P` that lives in the inner buffer of an
/// element of `a`. `P` is inside `Buf[P]` inside `E`, so it is a type inside the contents of a
/// buffer in `Buf[E]`, and the pop must kill `p`.
#[test]
fn alias_kill_reaches_a_type_inside_a_buffer_nested_in_a_buffer_element() {
    let text = format!(
        "{IMPORT}type P {{ x : Int, y : Int }}\ntype E {{ v : Int, inner : Buf[P] }}\n\
fn clobber (a : edit Buf[E]) (p : view P) -> Int = {{\n  let r = buf_pop a\n  p.x\n}}\n\
fn go (a : edit Buf[E]) -> Int = {{\n  match buf_at a 0 {{\n    | Some e -> match buf_at e.inner 0 {{\n        \
| Some p -> clobber a p\n        | None -> 0\n      }}\n    | None -> 0\n  }}\n}}\n\
fn main () -> Int = {{\n  let inner = buf_new 2\n  let q = buf_push inner (P {{ x = 3, y = 4 }})\n  \
let a = buf_new 2\n  let s = buf_push a (E {{ v = 1, inner = inner }})\n  go a\n}}\n"
    );
    let codes = codes("nested_buffer_alias", &text);
    assert!(
        codes.iter().any(|c| c == "use-after-kill"),
        "the pop kills p, so p.x must be rejected as a use after a kill, got {codes:?}"
    );
}

#[test]
fn control_direct_element_is_rejected() {
    let text = format!(
        "{IMPORT}type P {{ x : Int, y : Int }}\n\
fn clobber (a : edit Buf[P]) (p : view P) -> Int = {{\n  let r = buf_pop a\n  p.x\n}}\n\
fn go (a : edit Buf[P]) -> Int = {{\n  match buf_at a 0 {{\n    | Some p -> clobber a p\n    | None -> 0\n  }}\n}}\n\
fn main () -> Int = {{\n  let a = buf_new 2\n  let s = buf_push a (P {{ x = 3, y = 4 }})\n  go a\n}}\n"
    );
    let codes = codes("control_direct", &text);
    assert!(codes.iter().any(|c| c == "use-after-kill"), "got {codes:?}");
}
