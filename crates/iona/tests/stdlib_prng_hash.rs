//! End-to-end tests for `std.prng` (WyRand) and `std.hash` (FoldHash).

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-prng-hash-{}-{name}", std::process::id()));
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
fn prng_is_deterministic_and_matches_wyrand_reference() {
    let mut state: u64 = 12345;
    state = state.wrapping_add(0xa076_1d64_78bd_642f);
    let p = u128::from(state) * u128::from(state ^ 0xe703_7ed1_a0b4_28db);
    let expected = (p as u64) ^ ((p >> 64) as u64);

    let text = "\
import std.prng with Rng
import std.internals.bits with U64
fn main () -> U64 = {
  let rng = Rng.from_int 12345
  rng.next_u64
}
";
    assert_eq!(run_ok("wyrand_ref", text), expected.to_string());
}

#[test]
fn prng_different_seeds_diverge_and_bounded_handles_invalid() {
    let text = "\
import std.prng with Rng
import std.internals.bits with u64_eq
fn main () -> Bool = {
  let a = Rng.from_int 1
  let b = Rng.from_int 2
  let diff = if u64_eq a.next_u64 b.next_u64 { False } else { True }
  let bad_zero = match a.next_bounded 0 { | None -> True | Some x -> False }
  let bad_neg = match a.next_bounded (0 - 5) { | None -> True | Some x -> False }
  let ok = match a.next_bounded 100 { | None -> False | Some x -> (x >= 0) and (x < 100) }
  diff and bad_zero and bad_neg and ok
}
";
    assert_eq!(run_ok("prng_props", text), "True");
}

#[test]
fn foldhash_is_deterministic_and_sensitive_to_input_and_seed() {
    let text = "\
import std.hash with Hasher, hash_value, hash_with_seed
import std.internals.bits with u64_from_int, u64_eq
fn main () -> Bool = {
  let s1 = \"hello world, this is a longer foldhash input!\"
  let s2 = \"hello world, this is a longer foldhash input?\"
  let h1a = hash_value s1
  let h1b = hash_value s1
  let h2 = hash_value s2
  let h1_alt = hash_with_seed (u64_from_int 999) s1
  let same = u64_eq h1a h1b
  let flip_diff = if u64_eq h1a h2 { False } else { True }
  let seed_diff = if u64_eq h1a h1_alt { False } else { True }
  same and flip_diff and seed_diff
}
";
    assert_eq!(run_ok("foldhash_props", text), "True");
}

#[test]
fn foldhash_handles_ints_options_and_empty_strings() {
    let text = "\
import std.hash with hash_value
import std.option with Option, Some, None
import std.internals.bits with u64_eq
fn main () -> Bool = {
  let h_empty = hash_value \"\"
  let h_a = hash_value \"a\"
  let h_i1 = hash_value 1
  let h_i2 = hash_value 2
  let none_i : Option[Int] = None
  let h_none = hash_value none_i
  let h_some = hash_value (Some 0)
  (if u64_eq h_empty h_a { False } else { True })
    and (if u64_eq h_i1 h_i2 { False } else { True })
    and (if u64_eq h_none h_some { False } else { True })
}
";
    assert_eq!(run_ok("foldhash_types", text), "True");
}
