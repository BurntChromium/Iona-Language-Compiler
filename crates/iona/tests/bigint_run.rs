//! End-to-end tests for arbitrary-precision `Int` (tagged `i63` fast path, Perceus-RC'd heap
//! `BigInt` cold path) and operator traits operating off `wrap` mode.
//!
//! Every test verifies both the printed observable result and zero live heap leaks at exit.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-bigint-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let errors: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    assert!(
        read.bugs.is_empty(),
        "a compiler bug while checking: {:?}",
        read.bugs
    );
    assert!(errors.is_empty(), "rejected: {errors:?}\n{text}");
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            assert!(
                run.leaks.is_empty(),
                "{name}: {} objects left alive: {:?}\n{text}",
                run.leaks.len(),
                run.leaks
            );
            text
        }
        Ok(Ran::Stop { name: stop, .. }) => panic!("{name}: stopped with {stop}\n{text}"),
        Err(Failure::Bug(message)) => panic!("{name}: bug: {message}\n{text}"),
        Err(Failure::Fault(message)) => panic!("{name}: fault: {message}\n{text}"),
        Err(Failure::Unsupported { what, .. }) => panic!("{name}: unsupported: {what}\n{text}"),
    }
}

#[test]
fn bigint_arithmetic_beyond_i63_and_i64() {
    // 2^62 = 4611686018427387904 = I63_MAX + 1
    let text = "fn two62 () -> Int = 4611686018427387903 + 1\n\
         fn main () -> Int = two62 () * two62 ()\n";
    assert_eq!(
        run_value("two62_sq", text),
        "21267647932558653966460912964485513216"
    );

    let text = "fn main () -> Int = (-4611686018427387904) - 1\n";
    assert_eq!(run_value("i63_min_sub_1", text), "-4611686018427387905");

    let text = "fn main () -> Int = -(-4611686018427387904)\n";
    assert_eq!(run_value("neg_i63_min", text), "4611686018427387904");

    // Overflow promotion followed by demotion back to tagged i63.
    let text = "fn main () -> Int = (4611686018427387903 + 10) - 10\n";
    assert_eq!(run_value("promote_demote", text), "4611686018427387903");
}

#[test]
fn bigint_div_and_rem_preserve_identity() {
    let text = "fn main () -> Int = {\n\
           let big = (4611686018427387903 + 1) * 1000 + 77\n\
           let d = 4611686018427387903 + 1\n\
           let q = big / d\n\
           let r = big % d\n\
           q * 100 + r\n\
         }\n";
    assert_eq!(run_value("bigint_div_rem", text), "100077");

    // Total division by zero keeps x = (x / 0) * 0 + x % 0.
    let text = "fn main () -> Int = (7 / 0) + (7 % 0)\n";
    assert_eq!(run_value("div_rem_zero", text), "7");
}

#[test]
fn bigint_comparisons_mix_tagged_and_heap_values() {
    let text = "fn bool_to_int (b : Bool) -> Int = if b { 1 } else { 0 }\n\
         fn main () -> Int = {\n\
           let max = 4611686018427387903\n\
           let big = max + 1\n\
           let neg_big = (-4611686018427387904) - 1\n\
           bool_to_int (max < big)\n\
             + bool_to_int (big > max) * 2\n\
             + bool_to_int (neg_big < max) * 4\n\
             + bool_to_int (big == (max + 1)) * 8\n\
             + bool_to_int (big <= (max + 1)) * 16\n\
             + bool_to_int (big != max) * 32\n\
             + bool_to_int (neg_big >= big) * 64\n\
         }\n";
    assert_eq!(run_value("bigint_cmp", text), "63");
}

#[test]
fn operator_traits_do_not_wrap_on_int() {
    let text = "import std.ops with Add, Sub, Mul, Neg, Ord, Eq\n\
         fn add_it[T] (a : T) (b : T) -> T where T : Add = a + b\n\
         fn mul_it[T] (a : T) (b : T) -> T where T : Mul = a * b\n\
         fn neg_it[T] (a : T) -> T where T : Neg = -a\n\
         fn less[T] (a : T) (b : T) -> Bool where T : Ord = a < b\n\
         fn main () -> Int = {\n\
           let a = add_it 4611686018427387903 1\n\
           let b = mul_it a 2\n\
           let c = neg_it b\n\
           if less c a { b } else { 0 }\n\
         }\n";
    assert_eq!(run_value("traits_no_wrap", text), "9223372036854775808");
}

#[test]
fn bigint_in_records_and_enums_is_rc_safe_and_prints() {
    let text = "type Pair { a : Int, b : Int }\n\
         type Boxed { | Small Int | Big Int }\n\
         fn main () -> Pair = {\n\
           let big = (4611686018427387903 + 1) * 3\n\
           let p = Pair { a = big, b = big + 1 }\n\
           let b = Big (p.a)\n\
           let out = match b {\n\
             | Small x -> x\n\
             | Big y -> y\n\
           }\n\
           Pair { a = out, b = p.b }\n\
         }\n";
    assert_eq!(
        run_value("bigint_record_enum", text),
        "(Pair 13835058055282163712 13835058055282163713)"
    );
}

#[test]
fn bigint_in_vec_is_released_on_pop_and_drop() {
    let text = "import std.vec with Vec\n\
         fn main () -> Int = {\n\
           let v = Vec.new\n\
           let big = (4611686018427387903 + 1) * 5\n\
           v.push big\n\
           v.push (big + 1)\n\
           let popped = match v.pop {\n\
             | Some x -> x\n\
             | None -> 0\n\
           }\n\
           popped - big\n\
         }\n";
    assert_eq!(run_value("bigint_vec", text), "1");
}

#[test]
fn bigint_tail_loop_pow2_does_not_leak() {
    let text = "partial fn pow2 (n : Int) (acc : Int) -> Int = if n == 0 { acc } else { pow2 (n - 1) (acc * 2) }\n\
         partial fn main () -> Int = pow2 100 1\n";
    assert_eq!(
        run_value("bigint_pow2_100", text),
        "1267650600228229401496703205376"
    );
}

#[test]
fn bigint_match_falls_through_to_default() {
    let text = "fn main () -> Int = {\n\
           let big = (4611686018427387903 + 1) * 2\n\
           match big {\n\
             | 0 -> 10\n\
             | 1 -> 20\n\
             | _ -> 99\n\
           }\n\
         }\n";
    assert_eq!(run_value("bigint_match", text), "99");
}

#[test]
fn bigint_buffer_slice_indices_and_byte_from_int() {
    let text = "import std.internals.buffers with buf_new, buf_push, buf_at, buf_slice, slice_at, slice_swap, slice_split_mut, byte_from_int, byte_to_int\n\
         fn main () -> Int = {\n\
           let b = buf_new 4\n\
           let _ = buf_push b 10\n\
           let _ = buf_push b 20\n\
           let huge = (4611686018427387903 + 1) * 10 + 5\n\
           let neg = (-4611686018427387904) - 1\n\
           let oob1 = match buf_at b huge { | Some _ -> 1 | None -> 0 }\n\
           let oob2 = match buf_at b neg { | Some _ -> 2 | None -> 0 }\n\
           let s = buf_slice b\n\
           let oob3 = match slice_at s huge { | Some _ -> 4 | None -> 0 }\n\
           let swapped = if slice_swap s 0 huge { 8 } else { 0 }\n\
           let sp = slice_split_mut s huge\n\
           let low = byte_to_int (byte_from_int huge)\n\
           oob1 + oob2 + oob3 + swapped + low\n\
         }\n";
    // huge = 2^62 * 10 + 5 -> lowest byte is 5 (since 2^62 is divisible by 256).
    assert_eq!(run_value("bigint_indices_byte", text), "5");
}

#[test]
fn for_loop_over_int_range_works() {
    let text = "import std.vec with Vec\n\
         fn main () -> Int = {\n\
           let v = Vec.new\n\
           for i in (-3)..4 {\n\
             v.push i\n\
           }\n\
           v.len\n\
         }\n";
    assert_eq!(run_value("for_int_range", text), "7");
}
