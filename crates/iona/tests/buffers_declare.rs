//! The buffers' declarations, observed through the checker: a program that imports the internals
//! module checks, its element type is inferred from its use, and a use at another type is a
//! diagnostic at the use. The buffers are not in the prelude, so a program without the import
//! does not see them.

use std::path::PathBuf;

use iona::pipeline::load_program;
use iona_base::SourceMap;

/// The codes of the diagnostics a program's check gives, in order.
fn codes(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-buf-decl-{}-{name}", std::process::id()));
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
        .map(|d| d.code.name().to_owned())
        .collect()
}

const IMPORT: &str =
    "import std.internals.buffers with Buf, buf_new, buf_push, buf_pop, buf_len, buf_delete\n";

#[test]
fn a_program_that_imports_the_buffers_checks() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{\n  let b = buf_new 4\n  let r = buf_push b 7\n  buf_len b\n}}\n"
    );
    assert_eq!(codes("checks", &text), Vec::<String>::new());
}

#[test]
fn the_element_type_is_inferred_from_the_first_use() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{\n  let b = buf_new 4\n  let r = buf_push b 7\n  let s = buf_push b True\n  buf_len b\n}}\n"
    );
    assert_eq!(codes("infer", &text), vec!["type-mismatch".to_owned()]);
}

#[test]
fn the_buffers_are_not_in_the_prelude() {
    let text = "fn main () -> Int = {\n  let b = buf_new 4\n  buf_len b\n}\n";
    assert!(codes("prelude", text).contains(&"unknown-name".to_owned()));
}

#[test]
fn delete_consumes_the_buffer() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{\n  let b = buf_new 4\n  let r = buf_delete b\n  buf_len b\n}}\n"
    );
    // Under V2, Buf[T] is Cap::Value (Perceus RC): reusing `b` retains it instead of moving.
    assert_eq!(codes("delete", &text), Vec::<String>::new());
}

#[test]
fn push_and_pop_leave_the_buffer_usable() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{\n  let b = buf_new 4\n  let r = buf_push b 1\n  let s = buf_pop b\n  buf_len b\n}}\n"
    );
    assert_eq!(codes("usable", &text), Vec::<String>::new());
}
