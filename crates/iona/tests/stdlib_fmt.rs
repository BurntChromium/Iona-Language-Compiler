//! End-to-end tests for `std.fmt` (`Display` and `Debug` traits and helpers).

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-stdfmt-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("test.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "{name}: bugs: {:?}", read.bugs);
    let errors: Vec<_> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    assert!(errors.is_empty(), "{name}: errors: {errors:?}");
    let ran = run_main(&read.program, &map, &Limits::default()).expect("main runs");
    match ran {
        Ran::Value { text, run } => {
            assert!(run.leaks.is_empty(), "{name}: leaks: {:?}", run.leaks);
            text
        }
        Ran::Stop { name: stop, .. } => panic!("{name}: stopped with {stop}"),
    }
}

#[test]
fn display_and_debug_format_builtin_and_stdlib_types() {
    let text = "\
import std.effects with IoError, NotFound, PermissionDenied, Other
import std.fs with FileMeta
import std.internals.bits with u64_from_int
import std.internals.buffers with byte_from_int

fn main () -> Bool = {
  let i1 = display 42 == \"42\"
  let i2 = display (0 - 17) == \"-17\"
  let b1 = display True == \"True\"
  let b2 = debug False == \"False\"
  let u1 = display () == \"()\"
  let by = display (byte_from_int 7) == \"7\"
  let u64 = display (u64_from_int 123) == \"123\"
  let s1 = display \"hi\" == \"hi\"
  let s2 = debug \"hi\" == \"\\\"hi\\\"\"
  let bs1 = display (\"abc\".as_bytes) == \"<3 bytes>\"
  let bs2 = debug (\"abc\".as_bytes) == \"Bytes(len=3)\"
  let e1 = display NotFound == \"not found\"
  let e2 = debug PermissionDenied == \"PermissionDenied\"
  let e3 = debug (Other \"boom\") == \"Other(\\\"boom\\\")\"
  let fm = FileMeta { size = 10, is_dir = False, is_file = True }
  let fm1 = display fm == \"FileMeta(size=10, is_dir=False, is_file=True)\"
  let fm2 = debug fm == \"FileMeta { size = 10, is_dir = False, is_file = True }\"
  let m1 = 42.display == \"42\"
  let m2 = Display.display 42 == \"42\"
  let m3 = Debug.debug \"hi\" == \"\\\"hi\\\"\"
  i1 and i2 and b1 and b2 and u1 and by and u64 and s1 and s2 and bs1 and bs2 and e1 and e2 and e3 and fm1 and fm2 and m1 and m2 and m3
}
";
    assert_eq!(run_ok("display_debug_all", text), "True");
}
