//! Integration tests for V2 capability bounds (`where T: Plain`, etc.) and optional
//! `unique`/`local` boundary qualifiers.

use iona::pipeline::load_program;
use iona_base::{Code, SourceMap, has_errors};
use iona_core::BoundaryQual;

fn check_surface(name: &str, text: &str) -> (iona_core::Program, Vec<iona_base::Diagnostic>) {
    let dir = std::env::temp_dir().join(format!("iona-v2-bounds-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join("main.iona");
    std::fs::write(&path, text).expect("write source");
    let mut sources = SourceMap::new();
    let loaded = load_program(&mut sources, &path).expect("load_program");
    let _ = std::fs::remove_dir_all(&dir);
    (loaded.program, loaded.diagnostics)
}

#[test]
fn plain_cap_bound_accepts_int() {
    let src = "fn keep[T] (x : T) -> T where T : Plain = x\nfn main () -> Int = keep 42\n";
    let (_, diags) = check_surface("plain_ok.iona", src);
    assert!(
        !has_errors(&diags),
        "expected Int to satisfy Plain, got: {diags:?}"
    );
}

#[test]
fn plain_cap_bound_rejects_buf() {
    let src = "import std.internals.buffers with Buf, buf_new\n\
fn keep[T] (x : T) -> T where T : Plain = x\n\
fn main () -> Buf[Int] = keep (buf_new 4)\n";
    let (_, diags) = check_surface("plain_err.iona", src);
    assert!(
        diags.iter().any(|d| d.code == Code::TraitNotImplemented),
        "expected TraitNotImplemented for Buf[Int]: Plain, got: {diags:?}"
    );
}

#[test]
fn unique_and_local_parameter_qualifiers_lower_to_named_qual() {
    let src = "import std.internals.buffers with Buf\n\
fn take_uniq (b : unique Buf[Int]) -> Int = 1\n\
fn take_local (x : local view Int) -> Int = 2\n\
fn main () -> Int = 0\n";
    let (program, diags) = check_surface("quals.iona", src);
    assert!(!has_errors(&diags), "unexpected diagnostics: {diags:?}");

    let take_uniq = program
        .defs
        .iter()
        .find(|d| d.name == "take_uniq")
        .expect("take_uniq def");
    match &take_uniq.kind {
        iona_core::DefKind::Fn { params, .. } => {
            assert_eq!(params[0].qual, BoundaryQual::Unique);
        }
        other => panic!("expected Fn, got {other:?}"),
    }

    let take_local = program
        .defs
        .iter()
        .find(|d| d.name == "take_local")
        .expect("take_local def");
    match &take_local.kind {
        iona_core::DefKind::Fn { params, .. } => {
            assert_eq!(params[0].qual, BoundaryQual::Local);
        }
        other => panic!("expected Fn, got {other:?}"),
    }
}

#[test]
fn nonzero_int_new_and_get_run() {
    let src = "import std.nonzero with NonZeroInt\n\
fn main () -> Int = {\n\
  let a = match NonZeroInt.new 0 { | Some _ -> 100 | None -> 0 }\n\
  let b = match NonZeroInt.new 7 { | Some x -> x.get | None -> 0 }\n\
  a + b\n\
}\n";
    let dir = std::env::temp_dir().join(format!("iona-v2-nonzero-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("temp dir");
    let path = dir.join("main.iona");
    std::fs::write(&path, src).expect("write source");
    let mut sources = SourceMap::new();
    let loaded = load_program(&mut sources, &path).expect("load_program");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        !has_errors(&loaded.diagnostics),
        "unexpected diagnostics: {:?}",
        loaded.diagnostics
    );
    let ran = iona::pipeline::run_main(&loaded.program, &sources, &iona_vm::Limits::default())
        .expect("run_main");
    match ran {
        iona::pipeline::Ran::Value { text, .. } => assert_eq!(text, "7"),
        iona::pipeline::Ran::Stop { name, .. } => panic!("expected Value, stopped with {name}"),
    }
}
