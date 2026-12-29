//! End-to-end tests for `std.containers.map` (`HashMap`) and `std.containers.set` (`HashSet`).

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-map-set-{}-{name}", std::process::id()));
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
fn hashmap_insert_overwrite_get_remove() {
    let text = "\
import std.containers.map with HashMap
partial fn main () -> Bool = {
  let m = HashMap.new ()
  let r1 = match m.insert \"a\" 1 { | None -> True | Some x -> False }
  let r2 = match m.insert \"b\" 2 { | None -> True | Some x -> False }
  let r3 = match m.insert \"a\" 10 { | Some 1 -> True | _ -> False }
  let g1 = match m.get \"a\" { | Some 10 -> True | _ -> False }
  let g2 = match m.get \"b\" { | Some 2 -> True | _ -> False }
  let g3 = match m.get \"missing\" { | None -> True | _ -> False }
  let len_ok = m.len == 2
  let rm1 = match m.remove \"a\" { | Some 10 -> True | _ -> False }
  let rm2 = match m.remove \"a\" { | None -> True | _ -> False }
  let len_after = m.len == 1
  r1 and r2 and r3 and g1 and g2 and g3 and len_ok and rm1 and rm2 and len_after
}
";
    assert_eq!(run_ok("basic", text), "True");
}

#[test]
fn hashmap_grows_and_preserves_all_entries() {
    let text = "\
import std.containers.map with HashMap
partial fn main () -> Bool = {
  let m = HashMap.new ()
  for i in 0..150 {
    let _ = m.insert i (i * 3 + 1)
  }
  let all_ok = True
  for i in 0..150 {
    match m.get i {
      | Some v -> if v == (i * 3 + 1) { () } else { all_ok := False }
      | None -> all_ok := False
    }
  }
  (m.len == 150) and all_ok
}
";
    assert_eq!(run_ok("grow", text), "True");
}

#[test]
fn hashmap_with_seed_and_tombstone_reuse() {
    let text = "\
import std.containers.map with HashMap
import std.internals.bits with u64_from_int
partial fn main () -> Bool = {
  let m = HashMap.with_seed (u64_from_int 777)
  for i in 0..40 {
    let _ = m.insert i i
  }
  for i in 0..20 {
    let _ = m.remove i
  }
  for i in 40..60 {
    let _ = m.insert i i
  }
  let ok = m.len == 40
  for i in 0..20 {
    if m.contains_key i { ok := False } else { () }
  }
  for i in 20..60 {
    if m.contains_key i { () } else { ok := False }
  }
  ok
}
";
    assert_eq!(run_ok("seed_tomb", text), "True");
}

#[test]
fn hashset_deduplicates_and_removes() {
    let text = "\
import std.containers.set with HashSet
partial fn main () -> Bool = {
  let s = HashSet.new ()
  let a = s.insert \"alpha\"
  let b = if s.insert \"alpha\" { False } else { True }
  let c = s.insert \"beta\"
  let has = (s.contains \"alpha\") and (s.contains \"beta\")
  let rm = s.remove \"alpha\"
  let gone = if s.contains \"alpha\" { False } else { True }
  let len_ok = s.len == 1
  a and b and c and has and rm and gone and len_ok
}
";
    assert_eq!(run_ok("set_basic", text), "True");
}
