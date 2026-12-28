//! What string literals and the string library do, observed by running programs: a literal is the
//! string its text names, whatever its escapes and characters, and the operations on a string read
//! its bytes. A program that runs leaves no object alive.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Byte\n\
import std.option with Option, Some, None\n";

/// Loads a program. Returns its diagnostics, as text, and its printed value when it checks and runs.
fn check_and_run(name: &str, text: &str) -> (String, Option<String>) {
    let dir = std::env::temp_dir().join(format!("iona-string-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    if !read.diagnostics.is_empty() || !read.bugs.is_empty() {
        return (format!("{:?}{:?}", read.diagnostics, read.bugs), None);
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            (String::new(), Some(text))
        }
        Ok(Ran::Stop { name: stop, .. }) => panic!("{name} stopped: {stop}"),
        Err(Failure::Fault(fault)) => panic!("{name} faulted: {fault}"),
        Err(other) => panic!("{name} did not run: {other:?}"),
    }
}

/// The printed value of an `Int` program, which must check and run.
fn int_of(name: &str, body: &str) -> String {
    let text = format!("{IMPORT}fn main () -> Int = {{\n{body}\n}}\n");
    let (diagnostics, printed) = check_and_run(name, &text);
    assert!(diagnostics.is_empty(), "{name} checks: {diagnostics}");
    printed.expect("the program runs")
}

#[test]
fn an_ascii_literal_has_one_byte_per_character() {
    assert_eq!(int_of("ascii", "  let s = \"abc\"\n  s.len"), "3");
}

#[test]
fn the_empty_literal_has_no_bytes() {
    assert_eq!(int_of("empty", "  let s = \"\"\n  s.len"), "0");
}

#[test]
fn a_non_ascii_literal_has_its_utf8_bytes() {
    // é is two bytes and € is three.
    assert_eq!(int_of("utf8", "  let s = \"é€\"\n  s.len"), "5");
}

#[test]
fn the_escapes_the_lexer_accepts_decode_to_their_bytes() {
    // a, newline, b; then a backslash and a quote; then U+1F600, four bytes.
    let body = "  let a = \"a\\nb\"\n  let b = \"\\\\\\\"\"\n  let c = \"\\u{1F600}\"\n  a.len * 100 + b.len * 10 + c.len";
    assert_eq!(int_of("escapes", body), "324");
}

#[test]
fn byte_at_reads_the_byte_in_range_and_none_past_the_end() {
    let text = "fn main () -> Option[Byte] = {\n  let s = \"abc\"\n  s.byte_at 1\n}\n";
    let (d, p) = check_and_run("byte_at", &format!("{IMPORT}{text}"));
    assert_eq!(p.as_deref(), Some("(Some 98)"), "{d}");
    let text = "fn main () -> Option[Byte] = {\n  let s = \"abc\"\n  s.byte_at 3\n}\n";
    assert_eq!(
        check_and_run("byte_past", &format!("{IMPORT}{text}"))
            .1
            .as_deref(),
        Some("None")
    );
}

#[test]
fn compare_orders_strings_by_bytes_then_length() {
    let body = "  let a = \"abc\"\n  let b = \"abd\"\n  let c = \"ab\"\n  let less = match (a.compare b) < 0 { | True -> 1 | False -> 0 }\n  let prefix = match (c.compare a) < 0 { | True -> 10 | False -> 0 }\n  let same = match (a.compare \"abc\") == 0 { | True -> 100 | False -> 0 }\n  less + prefix + same";
    assert_eq!(int_of("compare", body), "111");
}

#[test]
fn concat_joins_the_bytes_of_both_strings() {
    // "ab" then é, which is two bytes: four bytes, and the third is the first byte of é, 195.
    let text = "fn main () -> Option[Byte] = {\n  let a = \"ab\"\n  let s = a.concat \"é\"\n  s.byte_at 2\n}\n";
    let (d, p) = check_and_run("concat", &format!("{IMPORT}{text}"));
    assert_eq!(p.as_deref(), Some("(Some 195)"), "{d}");
    assert_eq!(
        int_of("concat_len", "  let s = \"ab\".concat \"é\"\n  s.len"),
        "4"
    );
}

#[test]
fn a_copy_of_a_string_shares_its_bytes() {
    let body = "  let s = \"hey\"\n  let t = s\n  s.len * 10 + t.len";
    assert_eq!(int_of("copy", body), "33");
}

#[test]
fn a_string_result_of_main_prints_as_the_string() {
    let text = "import std.string with String\nfn main () -> String = \"héllo\"\n";
    let (diagnostics, printed) = check_and_run("print", text);
    assert!(diagnostics.is_empty(), "{diagnostics}");
    assert_eq!(printed.as_deref(), Some("héllo"));
}

#[test]
fn a_string_diagnostic_does_not_name_the_frozen_buffer() {
    let text = "fn main () -> Int = \"abc\"\n";
    let (diagnostics, _) = check_and_run("diagnostic", text);
    assert!(!diagnostics.is_empty(), "a string is not an Int");
    assert!(!diagnostics.contains("Frozen"), "{diagnostics}");
}

#[test]
fn a_long_literal_and_a_long_concatenation_run() {
    let long = "x".repeat(30000);
    let text = format!(
        "{IMPORT}fn main () -> Int = {{\n  let a = \"{long}\"\n  let b = a.concat a\n  b.len\n}}\n"
    );
    assert_eq!(
        check_and_run("long", &text),
        (String::new(), Some("60000".to_string()))
    );
}

#[test]
fn a_string_in_a_user_sum_runs() {
    let text = "import std.string with String\ntype P { | P String }\nfn main () -> Int = match P \"a\" { | P s -> s.len }\n";
    let (d, p) = check_and_run("sum", text);
    assert_eq!(p.as_deref(), Some("1"), "{d}");
}

#[test]
fn a_record_with_a_string_field_runs() {
    let text = "import std.string with String\ntype R { name : String, n : Int }\nfn main () -> Int = {\n  let r = R { name = \"abc\", n = 2 }\n  r.name.len * 10 + r.n\n}\n";
    let (d, p) = check_and_run("record", text);
    assert_eq!(p.as_deref(), Some("32"), "{d}");
}

#[test]
fn a_constructor_with_two_strings_runs() {
    let text = "import std.string with String\ntype Q { | Q String String }\nfn main () -> Int = match Q \"ab\" \"c\" {\n  | Q a b -> a.len * 10 + b.len\n}\n";
    let (d, p) = check_and_run("two", text);
    assert_eq!(p.as_deref(), Some("21"), "{d}");
}

#[test]
fn a_generic_type_instantiated_at_a_string_runs() {
    let text = "import std.string with String\ntype Box[A] { | Full A | Empty }\nfn main () -> Int = match Full \"abc\" {\n  | Full s -> s.len\n  | Empty -> 0\n}\n";
    let (d, p) = check_and_run("generic", text);
    assert_eq!(p.as_deref(), Some("3"), "{d}");
}

#[test]
fn an_option_holding_a_string_runs() {
    let text = "import std.string with String\nfn main () -> Int = match Some \"abcd\" {\n  | Some s -> s.len\n  | None -> 0\n}\n";
    let (d, p) = check_and_run("option", text);
    assert_eq!(p.as_deref(), Some("4"), "{d}");
}

#[test]
fn a_recursive_type_holding_strings_runs() {
    let text = "import std.string with String\ntype L { | Nil | Cons String L }\nfn total (l : L) -> Int = match l {\n  | Nil -> 0\n  | Cons s rest -> s.len + total rest\n}\nfn main () -> Int = total (Cons \"ab\" (Cons \"cde\" Nil))\n";
    let (d, p) = check_and_run("list", text);
    assert_eq!(p.as_deref(), Some("5"), "{d}");
}

/// Prints a program's `main`, which must check, run and leave no object alive.
fn printed(name: &str, text: &str) -> String {
    let (diagnostics, value) = check_and_run(name, text);
    assert!(diagnostics.is_empty(), "{name} checks: {diagnostics}");
    value.expect("the program runs")
}

#[test]
fn a_string_shared_twice_in_a_result_prints_both_times() {
    let text = "import std.string with String\ntype P { | P String String }\nfn dup (s : String) -> P = P s s\nfn main () -> P = dup \"a\"\n";
    assert_eq!(printed("dup", text), "(P \"a\" \"a\")");
}

#[test]
fn a_string_shared_many_times_prints_every_time() {
    let text = "import std.string with String\ntype M { | M String String String String }\nfn four (s : String) -> M = M s s s s\nfn main () -> M = four \"ab\"\n";
    assert_eq!(printed("four", text), "(M \"ab\" \"ab\" \"ab\" \"ab\")");
}

#[test]
fn a_string_shared_inside_a_recursive_type_prints_every_time() {
    let text = "import std.string with String\ntype L { | Nil | Cons String L }\nfn twice (s : String) -> L = Cons s (Cons s Nil)\nfn main () -> L = twice \"x\"\n";
    assert_eq!(printed("list", text), "(Cons \"x\" (Cons \"x\" Nil))");
}

#[test]
fn a_shared_frozen_buffer_in_a_result_is_released_once_per_reference() {
    let text = "import std.internals.buffers with Buf, Frozen, buf_new, buf_push, freeze\n\
type R { | R Frozen[Int] Frozen[Int] }\n\
fn mk () -> R = {\n  let b = buf_new 2\n  let r = buf_push b 5\n  let f = freeze b\n  R f f\n}\n\
fn main () -> R = mk ()\n";
    assert_eq!(printed("frozen", text), "(R <frozen> <frozen>)");
}

#[test]
fn a_string_copied_at_the_top_is_printed_and_released() {
    let text = "import std.string with String\nfn main () -> String = {\n  let s = \"ab\"\n  let u = s\n  s.concat u\n}\n";
    assert_eq!(printed("top", text), "abab");
}

#[test]
fn a_shared_frozen_buffer_nested_in_a_recursive_type_is_released_once_per_reference() {
    let text = "import std.internals.buffers with Buf, Frozen, buf_new, buf_push, freeze\n\
type L { | Nil | Cons Frozen[Int] L }\n\
fn mk () -> L = {\n  let b = buf_new 1\n  let r = buf_push b 9\n  let f = freeze b\n  Cons f (Cons f Nil)\n}\n\
fn main () -> L = mk ()\n";
    assert_eq!(
        printed("frozen_list", text),
        "(Cons <frozen> (Cons <frozen> Nil))"
    );
}

/// Each test below imports the string type and reads its operators' results as `Int` digits.
const STRING_IMPORT: &str = "import std.string with String\n";

#[test]
fn equality_operators_compare_string_bytes() {
    let body = "  let a = \"abc\"\n  let b = \"abc\"\n  let c = \"abd\"\n  let eq = match a == b { | True -> 1 | False -> 0 }\n  let ne = match a != c { | True -> 10 | False -> 0 }\n  let miss = match a == c { | True -> 100 | False -> 0 }\n  eq + ne + miss";
    let text = format!("{STRING_IMPORT}{IMPORT}fn main () -> Int = {{\n{body}\n}}\n");
    let (d, p) = check_and_run("eq_ops", &text);
    assert_eq!(p.as_deref(), Some("11"), "{d}");
}

#[test]
fn order_operators_follow_compare() {
    // "ab" < "abc" (a prefix is less), "abc" < "abd", and equal strings are <= and >= each other.
    let body = "  let ab = \"ab\"\n  let abc = \"abc\"\n  let abd = \"abd\"\n  let lt = match ab < abc { | True -> 1 | False -> 0 }\n  let le = match abc <= abc { | True -> 10 | False -> 0 }\n  let gt = match abd > abc { | True -> 100 | False -> 0 }\n  let ge = match abc >= abc { | True -> 1000 | False -> 0 }\n  let nlt = match abd < abc { | True -> 10000 | False -> 0 }\n  lt + le + gt + ge + nlt";
    let text = format!("{STRING_IMPORT}{IMPORT}fn main () -> Int = {{\n{body}\n}}\n");
    let (d, p) = check_and_run("ord_ops", &text);
    assert_eq!(p.as_deref(), Some("1111"), "{d}");
}

#[test]
fn a_non_ascii_string_orders_by_its_bytes() {
    // "é" is 195, 169 in UTF-8, which is above "z" (122) as a byte.
    let body = "  let e = \"é\"\n  let z = \"z\"\n  match e > z { | True -> 1 | False -> 0 }";
    let text = format!("{STRING_IMPORT}{IMPORT}fn main () -> Int = {{\n{body}\n}}\n");
    let (d, p) = check_and_run("ord_utf8", &text);
    assert_eq!(p.as_deref(), Some("1"), "{d}");
}

#[test]
fn operands_are_usable_after_a_comparison() {
    let body = "  let a = \"xy\"\n  let b = \"xy\"\n  let same = match a == b { | True -> 1 | False -> 0 }\n  let order = match a < \"xz\" { | True -> 1 | False -> 0 }\n  same * 10 + order * 100 + a.len * 1000 + b.len";
    let text = format!("{STRING_IMPORT}{IMPORT}fn main () -> Int = {{\n{body}\n}}\n");
    let (d, p) = check_and_run("reuse", &text);
    assert_eq!(p.as_deref(), Some("2112"), "{d}");
}

#[test]
fn a_generic_eq_and_ord_bound_runs_at_string() {
    let text = format!(
        "{STRING_IMPORT}{IMPORT}\
         fn same[T] (a : view T) (b : view T) -> Bool where T : Eq = a == b\n\
         fn below[T] (a : view T) (b : view T) -> Bool where T : Ord = a < b\n\
         fn main () -> Int = {{\n\
           let a = \"hi\"\n  let b = \"hi\"\n  let c = \"ho\"\n\
           let s = match same a b {{ | True -> 1 | False -> 0 }}\n\
           let t = match below a c {{ | True -> 10 | False -> 0 }}\n\
           s + t + a.len * 100 + c.len * 1000\n\
         }}\n"
    );
    let (d, p) = check_and_run("generic_bound", &text);
    assert_eq!(p.as_deref(), Some("2211"), "{d}");
}

#[test]
fn plus_joins_strings_and_the_operands_stay_usable() {
    let text = format!(
        "{STRING_IMPORT}{IMPORT}fn main () -> Int = {{\n  let a = \"ab\"\n  let b = \"é\"\n  let c = a + b\n  match c.byte_at 2 {{ | Some v -> c.len * 1000 + a.len * 100 + b.len * 10 + 1 | None -> 0 }}\n}}\n"
    );
    let (d, p) = check_and_run("plus", &text);
    assert_eq!(p.as_deref(), Some("4221"), "{d}");
}

#[test]
fn a_generic_add_bound_runs_at_string() {
    let text = format!(
        "{STRING_IMPORT}{IMPORT}fn join[T] (a : T) (b : T) -> T where T : Add = a + b\n\
         fn main () -> Int = {{\n  let a = \"ab\"\n  let b = \"c\"\n  let c = join a b\n  c.len * 100 + a.len * 10 + b.len\n}}\n"
    );
    let (d, p) = check_and_run("generic_add", &text);
    assert_eq!(p.as_deref(), Some("321"), "{d}");
}
