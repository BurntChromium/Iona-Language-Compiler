//! Error unions `A | B` (roadmap item 14): a value of a member is widened to the union by `?` and
//! by a constructor's field in a union position, and a match on the union names member constructors.

use std::path::PathBuf;

use iona::pipeline::load_program;
use iona_base::{Severity, SourceMap};

/// The codes of the errors a program is refused with, or none when it checks.
fn check(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-union-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).expect("a scratch file");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path);
    let _ = std::fs::remove_dir_all(&dir);
    let read = read.expect("the program is read");
    read.diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect()
}

const ERRS: &str = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
type ParseError {\n  | BadDigit\n  | Empty\n}\n";

#[test]
fn scratch_widen_by_question() {
    let text = format!(
        "{ERRS}fn open (n : Int) -> Result[Int, IoError] = if n == 0 {{ Err NotFound }} else {{ Ok n }}\n\
         fn parse (n : Int) -> Result[Int, ParseError] = if n == 0 {{ Err Empty }} else {{ Ok n }}\n\
         fn both (n : Int) -> Result[Int, IoError | ParseError] = {{\n  let a = open n?\n  let b = parse a?\n  Ok b\n}}\n\
         fn main () -> Int = match both 3 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err (Denied k) -> k\n  | Err BadDigit -> 2\n  | Err Empty -> 3\n}}\n"
    );
    assert_eq!(check("widen_question", &text), Vec::<String>::new());
}
