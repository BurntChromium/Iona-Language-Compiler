//! End-to-end tests for `std.internals.bits` (`U64` primitive and wrapping/bitwise/fold_mul ops).

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-bits-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("bits.iona");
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
fn u64_round_trip_and_negative_wrap() {
    let text = "\
import std.internals.bits with U64, u64_from_int, u64_to_int
fn main () -> U64 = u64_from_int (0 - 1)
";
    assert_eq!(run_ok("neg_wrap", text), u64::MAX.to_string());

    let text2 = "\
import std.internals.bits with U64, u64_from_int, u64_to_int
fn main () -> Int = u64_to_int (u64_from_int (0 - 1))
";
    assert_eq!(run_ok("neg_to_int", text2), u64::MAX.to_string());
}

#[test]
fn u64_wrapping_arith_and_bitwise_ops() {
    let text = "\
import std.internals.bits with U64, u64_from_int, u64_wrapping_add, u64_wrapping_sub, u64_wrapping_mul, u64_and, u64_or, u64_xor, u64_shl, u64_shr, u64_not
fn main () -> U64 = {
  let max = u64_from_int (0 - 1)
  let one = u64_from_int 1
  let wrapped = u64_wrapping_add max one
  let sub = u64_wrapping_sub wrapped one
  let a = u64_shl (u64_from_int 255) (u64_from_int 8)
  let b = u64_or a (u64_from_int 15)
  let c = u64_and b (u64_from_int 4095)
  let d = u64_xor c (u64_from_int 255)
  let e = u64_shr d (u64_from_int 64)
  u64_wrapping_add (u64_wrapping_mul sub (u64_from_int 0)) (u64_and e (u64_not wrapped))
}
";
    let max = u64::MAX;
    let wrapped = max.wrapping_add(1);
    let sub = wrapped.wrapping_sub(1);
    let a = 255u64 << 8;
    let b = a | 15;
    let c = b & 4095;
    let d = c ^ 255;
    let e = d.wrapping_shr(64);
    let expected = sub.wrapping_mul(0).wrapping_add(e & !wrapped);
    assert_eq!(run_ok("arith_bits", text), expected.to_string());
}

#[test]
fn u64_fold_mul_matches_u128_reference() {
    let x: u64 = 0xa076_1d64_78bd_642f;
    let y: u64 = 0xe703_7ed1_a0b4_28db;
    let p = u128::from(x) * u128::from(y);
    let expected = (p as u64) ^ ((p >> 64) as u64);
    let text = format!(
        "\
import std.internals.bits with U64, u64_from_pair, u64_fold_mul
fn main () -> U64 = u64_fold_mul (u64_from_pair {} {}) (u64_from_pair {} {})
",
        x >> 32,
        x & 0xffff_ffff,
        y >> 32,
        y & 0xffff_ffff,
    );
    assert_eq!(run_ok("fold_mul", &text), expected.to_string());
}

#[test]
fn u64_comparisons_are_unsigned() {
    let text = "\
import std.internals.bits with U64, u64_from_int, u64_eq, u64_lt
fn main () -> Bool = {
  let max = u64_from_int (0 - 1)
  let zero = u64_from_int 0
  u64_lt zero max and u64_eq max max
}
";
    assert_eq!(run_ok("cmp", text), "True");
}
