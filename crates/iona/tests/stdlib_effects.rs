//! End-to-end tests for stdlib host effect resources (`console`, `file`, `env`, `rand`):
//! least-privilege lattice checks, `with`-provider pure overrides, and pure-by-default HashMap.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn error_codes(name: &str, text: &str) -> Vec<&'static str> {
    let dir = std::env::temp_dir().join(format!("iona-stdeff-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("test.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "{name}: bugs: {:?}", read.bugs);
    read.diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect()
}

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-stdeff-ok-{}-{name}", std::process::id()));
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
fn file_and_console_ops_are_orthogonal_under_least_privilege() {
    let write_under_read = "\
import std.io with IoError
import std.fs with file
import std.unit with Unit
import std.result with Result
fn f () -> Result[Unit, IoError] ! {file.read} = file.write \"a\" \"b\"
fn main () -> Int = 0
";
    assert_eq!(
        error_codes("file_write_under_read", write_under_read),
        ["undeclared-effect"]
    );

    let read_under_write = "\
import std.io with IoError, console
import std.string with String
import std.result with Result
fn f () -> Result[String, IoError] ! {console.write} = console.read_line ()
fn main () -> Int = 0
";
    assert_eq!(
        error_codes("console_read_under_write", read_under_write),
        ["undeclared-effect"]
    );

    let wildcard_covers = "\
import std.io with IoError, console
import std.fs with file, FileMeta
import std.os with env, rand
import std.unit with Unit
import std.option with Option
import std.result with Result
import std.string with String
import std.internals.bits with U64
fn use_fs () -> Result[FileMeta, IoError] ! {file.*} = file.metadata \"/tmp\"
fn use_con () -> Result[Unit, IoError] ! {console.*} = console.write_line \"hi\"
fn use_env () -> Option[String] ! {env.*} = env.get \"HOME\"
fn use_rand () -> U64 ! {rand.*} = rand.u64 ()
fn main () -> Int = 0
";
    assert_eq!(
        error_codes("wildcards", wildcard_covers),
        Vec::<&str>::new()
    );
}

#[test]
fn with_overrides_discharge_console_and_file_effects() {
    let text = "\
import std.io with IoError, console
import std.unit with Unit
import std.string with String
import std.result with Result, Ok
type FakeConsole {
  reply : String
  fn read_line (self : view FakeConsole) -> Result[String, IoError] = Ok self.reply
  fn write (self : view FakeConsole) (text : view String) -> Result[Unit, IoError] = Ok ()
  fn write_line (self : view FakeConsole) (text : view String) -> Result[Unit, IoError] = Ok ()
}
fn greet () -> Result[String, IoError] ! {console.read_line, console.write_line} = {
  let _ = console.write_line \"hello\"
  console.read_line ()
}
fn main () -> String ! {} = with console = FakeConsole { reply = \"iona\" } {
  match greet () {
    | Ok s -> s
    | Err e -> \"err\"
  }
}
";
    assert_eq!(run_ok("fake_console", text), "iona");
}

#[test]
fn hashmap_new_is_pure_and_with_seed_accepts_rand_effect() {
    let text = "\
import std.containers.map with HashMap
import std.os with rand
import std.internals.bits with U64, u64_from_int
import std.string with Bytes
import std.io with IoError
import std.result with Result, Ok
type FakeRand {
  seed : U64
  fn u64 (self : view FakeRand) -> U64 = self.seed
  fn bytes (self : view FakeRand) (len : Int) -> Result[Bytes, IoError] = Ok (\"\".as_bytes)
}
partial fn pure_map () -> Int ! {} = {
  let m = HashMap.new ()
  let _ = m.insert \"k\" 42
  match m.get \"k\" { | Some v -> v | None -> 0 }
}
partial fn seeded_map () -> Int ! {rand.u64} = {
  let m = HashMap.with_seed (rand.u64 ())
  let _ = m.insert \"k\" 99
  match m.get \"k\" { | Some v -> v | None -> 0 }
}
partial fn main () -> Int ! {} = {
  let a = pure_map ()
  let b = with rand = FakeRand { seed = u64_from_int 123 } { seeded_map () }
  a + b
}
";
    assert_eq!(run_ok("pure_and_seeded_map", text), "141");
}
