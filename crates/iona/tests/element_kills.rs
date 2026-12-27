//! The adversarial matrix of element references (roadmap item 15a): every write that can kill a
//! reference, by every kind of reference to a buffer's element, in every context that can reach it.
//! A cell is rejected with the kill it makes, or, when the write leaves the reference valid, it runs
//! with no fault. Element `E` holds a nested buffer, so a reference can name the element, its payload,
//! or an element of the nested buffer.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_at, \
buf_at_edit, buf_pop, buf_grow, buf_delete, buf_len\n";

const HEAD: &str = "type E { | Full Buf[Int] | Nil }
fn mkin () -> Buf[Int] = {
  let c = buf_new 2
  let r = buf_push c 5
  c
}
fn mk () -> Buf[E] = {
  let b = buf_new 2
  let r = buf_push b (Full (mkin ()))
  b
}
";

/// The write of a cell, on the buffer named `n`.
fn write(kind: &str, n: &str) -> String {
    match kind {
        "element" => {
            format!("match buf_at_edit {n} 0 {{\n | Some w -> {{ w := Nil }}\n | None -> ()\n }}")
        }
        "pop" => format!("let q = buf_pop {n}"),
        "grow" => format!("buf_grow {n} 5"),
        "overwrite" => format!("{n} := buf_new 4"),
        "move" => format!("let m = {n}"),
        _ => unreachable!("a write of the matrix"),
    }
}

/// The arms that take a reference of `reference` from `source`, write, and use the reference.
fn arms(source: &str, write: &str, reference: &str) -> String {
    match reference {
        "element" => format!(
            "match {source} {{\n | Some v -> {{\n {write}\n match v {{ | Full i -> 1 | Nil -> 2 }}\n }}\n | None -> 0\n }}"
        ),
        "payload" => format!(
            "match {source} {{\n | Some v -> match v {{\n | Full inner -> {{\n {write}\n buf_len inner }}\n | Nil -> 1\n }}\n | None -> 0\n }}"
        ),
        "nested" => format!(
            "match {source} {{\n | Some v -> match v {{\n | Full inner -> match buf_at inner 0 {{\n | Some x -> {{\n {write}\n x + 1 }}\n | None -> 3\n }}\n | Nil -> 1\n }}\n | None -> 0\n }}"
        ),
        _ => unreachable!("a reference of the matrix"),
    }
}

/// The program of a cell: the context that reaches the reference and performs the write.
fn program(context: &str, write_kind: &str, reference: &str) -> String {
    let body = match context {
        "same" => format!(
            "fn main () -> Int = {{\n let b = mk ()\n {}\n}}\n",
            arms("buf_at b 0", &write(write_kind, "b"), reference)
        ),
        "alias" => format!(
            "fn go (a : edit Buf[E]) (r : view Buf[E]) -> Int = {{\n {}\n}}\nfn main () -> Int = {{\n let b = mk ()\n go b b\n}}\n",
            arms("buf_at r 0", &write(write_kind, "a"), reference)
        ),
        "accessor" => format!(
            "fn acc (b : view Buf[E]) -> Option[view E] = buf_at b 0\nfn acc2 (b : view Buf[E]) -> Option[view E] = acc b\nfn main () -> Int = {{\n let b = mk ()\n {}\n}}\n",
            arms("acc2 b", &write(write_kind, "b"), reference)
        ),
        "callee" => format!(
            "fn clob (c : edit Buf[E]) -> Int = {{\n {}\n 0\n}}\nfn main () -> Int = {{\n let b = mk ()\n {}\n}}\n",
            write(write_kind, "c"),
            arms("buf_at b 0", "let z = clob b", reference)
        ),
        _ => unreachable!("a context of the matrix"),
    };
    format!("{IMPORT}{HEAD}{body}")
}

/// The outcome of a cell: the error codes it is rejected with, or that it runs.
enum Outcome {
    Rejected(Vec<String>),
    Ran,
}

fn outcome(name: &str, text: &str) -> Outcome {
    let dir = std::env::temp_dir().join(format!("iona-kill-{}-{name}", std::process::id()));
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
    let codes: Vec<String> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect();
    if !codes.is_empty() {
        return Outcome::Rejected(codes);
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { run, .. }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            Outcome::Ran
        }
        _ => panic!("{name} faulted or did not run to a value"),
    }
}

/// The expected outcome of a cell. A whole-element write leaves a view of the element itself valid:
/// the element keeps its place. A move through a parameter is a move out of a reference.
fn expected(context: &str, write_kind: &str, reference: &str) -> &'static str {
    if write_kind == "element" && reference == "element" {
        return "ran";
    }
    if write_kind == "move" && matches!(context, "alias" | "callee") {
        return "move-out-of-reference";
    }
    "use-after-kill"
}

#[test]
fn every_cell_of_the_matrix_has_its_outcome() {
    let mut failures = Vec::new();
    for context in ["same", "alias", "accessor", "callee"] {
        for write_kind in ["element", "pop", "grow", "overwrite", "move"] {
            for reference in ["element", "payload", "nested"] {
                let name = format!("{context}-{write_kind}-{reference}");
                let text = program(context, write_kind, reference);
                let want = expected(context, write_kind, reference);
                let got = match outcome(&name, &text) {
                    Outcome::Ran => "ran".to_string(),
                    Outcome::Rejected(codes) => codes.join(","),
                };
                if got != want {
                    failures.push(format!("{name}: expected {want}, got {got}"));
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "matrix cells differ:\n{}",
        failures.join("\n")
    );
}
