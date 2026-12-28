//! What `opaque` hides from another module: a type's fields and constructors. Each program is two
//! modules, the type's and the user's, and a use of a hidden name is reported with the
//! hidden-by-opaque diagnostic at the name.

use std::path::PathBuf;

use iona::pipeline::load_program;
use iona_base::{Code, SourceMap};

/// The type's module, which the user's module imports as `hide`.
const HIDE: &str = "pub opaque type T {\n  n : Int\n\n  pub fn get (self : view Self) -> Int = self.n\n}\n\n\
pub fn mk () -> T = T { n = 7 }\n";

/// Loads the user's module beside the type's, and returns each diagnostic's code and the text it
/// points at.
fn diagnostics(name: &str, user: &str) -> Vec<(Code, String)> {
    let dir = std::env::temp_dir().join(format!("iona-opaque-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("hide.iona"), HIDE).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, user).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the files read");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    read.diagnostics
        .iter()
        .map(|d| {
            let span = d.primary.as_ref().expect("a primary span").span;
            let text = map.text(span.file)[span.start as usize..span.end as usize].to_string();
            (d.code, text)
        })
        .collect()
}

#[test]
fn a_field_read_of_an_opaque_type_is_hidden() {
    let user = "import hide with T, mk\nfn main () -> Int = (mk ()).n\n";
    assert_eq!(
        diagnostics("read", user),
        vec![(Code::PrivateAccess, "n".to_string())]
    );
}

#[test]
fn a_method_of_an_opaque_type_is_still_callable() {
    let user = "import hide with T, mk\nfn main () -> Int = (mk ()).get\n";
    assert_eq!(diagnostics("method", user), vec![]);
}

#[test]
fn a_record_pattern_of_an_opaque_type_is_hidden_at_its_constructor() {
    let user =
        "import hide with T, mk\nfn main () -> Int = match mk () {\n  | T { n = x } -> x\n}\n";
    assert_eq!(
        diagnostics("pattern", user),
        vec![(Code::PrivateAccess, "T".to_string())]
    );
}

#[test]
fn a_record_literal_of_an_opaque_type_is_hidden_at_its_constructor() {
    let user = "import hide with T\nfn main () -> Int = (T { n = 1 }).get ()\n";
    assert_eq!(
        diagnostics("literal", user),
        vec![(Code::PrivateAccess, "T".to_string())]
    );
}

#[test]
fn the_frozen_buffer_of_a_string_is_not_reachable_from_user_code() {
    let user = "import std.string with String\nfn main () -> Int = \"abc\".bytes.len\n";
    let found = diagnostics("string", user);
    assert_eq!(found, vec![(Code::PrivateAccess, "bytes".to_string())]);
}
