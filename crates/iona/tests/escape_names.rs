//! What a reference-escapes diagnostic calls the value that ends. A local is named; a temporary
//! the source does not name is "a temporary value"; a user's local is named even when it is called
//! `temporary`, which is what the checker calls its own temporaries.

use std::path::PathBuf;

use iona::pipeline::load_program;
use iona_base::{Code, SourceMap};

/// The messages of the reference-escapes diagnostics a program gets.
fn escape_messages(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-escape-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    read.diagnostics
        .iter()
        .filter(|d| d.code == Code::ReferenceEscapes)
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn a_let_bound_local_is_named() {
    let text = "type P { n : Int }\n\
         fn f (a : view P) -> view P = {\n  let b = a\n  b\n}\n\
         fn main () -> Int = 0\n";
    let messages = escape_messages("named_local", text);
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(messages[0].contains("`b`"), "{messages:?}");
}

#[test]
fn a_temporary_is_called_a_temporary_value() {
    let text = "type P { n : Int }\n\
         fn mk (n : Int) -> P = P { n = n }\n\
         fn g (a : view P) -> view P = a\n\
         fn h (n : Int) -> view P = g (mk n)\n\
         fn main () -> Int = 0\n";
    let messages = escape_messages("temporary_value", text);
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(messages[0].contains("a temporary value"), "{messages:?}");
    assert!(!messages[0].contains("`temporary`"), "{messages:?}");
}

#[test]
fn a_user_local_named_temporary_keeps_its_name() {
    let text = "type P { n : Int }\n\
         fn f (a : view P) -> view P = {\n  let temporary = a\n  temporary\n}\n\
         fn main () -> Int = 0\n";
    let messages = escape_messages("user_temporary", text);
    assert_eq!(messages.len(), 1, "{messages:?}");
    assert!(messages[0].contains("`temporary`"), "{messages:?}");
    assert!(!messages[0].contains("a temporary value"), "{messages:?}");
}
