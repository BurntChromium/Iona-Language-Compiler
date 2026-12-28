//! What the slice operations do, observed by running programs: the length and the elements a slice
//! views, the swap and copy of its elements, and that a slice of a grown or popped buffer is never
//! read after the buffer changed (the checker rejects those programs; see `element_kills`).

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_len, buf_slice, \
buf_slice_edit, buf_pop, slice_len, slice_at, slice_at_edit, slice_swap, slice_copy, Slice\n\
import std.option with Option, Some, None\n";

/// Runs a program's `main` and returns its printed value. A program that is rejected, stops, faults
/// or leaks is a failure of the test.
fn value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-slice-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.diagnostics.is_empty() && read.bugs.is_empty(),
        "{name} checks cleanly: {:?}",
        read.diagnostics
    );
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run, .. }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            text
        }
        Ok(Ran::Stop { name: stop, .. }) => panic!("{name} stopped: {stop}"),
        Err(Failure::Fault(fault)) => panic!("{name} faulted: {fault}"),
        Err(other) => panic!("{name} did not run: {other:?}"),
    }
}

#[test]
fn a_slice_views_every_full_slot_and_reads_their_elements() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 4
  let r1 = buf_push b 5
  let r2 = buf_push b 9
  let s = buf_slice b
  let n = slice_len s
  let first = match slice_at s 0 {{ | Some v -> v | None -> 0 - 1 }}
  let past = match slice_at s 2 {{ | Some v -> v | None -> 7 }}
  n * 100 + first * 10 + past
}}\n"
    );
    // Two full slots; the first holds 5; index 2 is past the slice, so it is 7.
    assert_eq!(value("view", &text), "257");
}

#[test]
fn a_slice_of_a_buffer_is_read_and_changed_through_its_elements() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 4
  let r1 = buf_push b 5
  let r2 = buf_push b 9
  let r3 = buf_push b 7
  let s = buf_slice_edit b
  let swapped = slice_swap s 0 2
  let first = match slice_at s 0 {{ | Some v -> v | None -> 0 - 1 }}
  let past = match slice_at s 3 {{ | Some v -> v | None -> 100 }}
  let d = buf_new 3
  let p1 = buf_push d 0
  let p2 = buf_push d 0
  let p3 = buf_push d 0
  let dst = buf_slice_edit d
  let copied = slice_copy (buf_slice b) dst
  let e = buf_new 2
  let q1 = buf_push e 1
  let q2 = buf_push e 1
  let short = slice_copy (buf_slice b) (buf_slice_edit e)
  let got = match slice_at dst 0 {{ | Some v -> v | None -> 0 - 1 }}
  let ok = match swapped {{ | True -> 1 | False -> 0 }}
  let cp = match copied {{ | True -> 1 | False -> 0 }}
  let sh = match short {{ | True -> 1 | False -> 0 }}
  first * 1000 + past * 10 + got + ok * 100000 + cp * 200000 + sh * 300000
}}\n"
    );
    // After the swap the buffer holds 7, 9, 5: `first` is 7, `past` is 100, and the copy into `d` makes
    // `got` 7. The swap and the copy both succeed (7000 + 1000 + 7 + 100000 + 200000); the copy into
    // the two-slot buffer does not, since the lengths differ.
    assert_eq!(value("edit", &text), "308007");
}

#[test]
fn a_push_leaves_a_slice_valid_and_a_pop_is_checked_by_the_kill_matrix() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 4
  let r1 = buf_push b 1
  let s = buf_slice b
  let r2 = buf_push b 2
  slice_len s
}}\n"
    );
    // A push adds an element past the fill mark, so the slice still views one slot.
    assert_eq!(value("push", &text), "1");
}

/// The codes of the errors a program is rejected with.
fn rejected(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-slice-rej-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    read.diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect()
}

#[test]
fn a_function_cannot_return_a_slice_of_its_parameter() {
    let text = format!(
        "{IMPORT}fn f (b : view Buf[Int]) -> view Slice[Int] = buf_slice b
fn main () -> Int = {{
  let b = buf_new 1
  let s = f b
  slice_len s
}}\n"
    );
    assert_eq!(
        rejected("escape", &text),
        vec!["reference-escapes".to_owned()]
    );
}

#[test]
fn a_slice_copy_of_owned_elements_is_rejected() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 1
  let r1 = buf_push b (buf_new 1)
  let d = buf_new 1
  let r2 = buf_push d (buf_new 1)
  let c = slice_copy (buf_slice b) (buf_slice_edit d)
  0
}}\n"
    );
    assert_eq!(rejected("copy", &text), vec!["not-copyable".to_owned()]);
}

/// A trait method that pops the buffer it is given, reached through the method's own implementation:
/// a slice of the buffer taken before the call must not be read after it.
#[test]
fn a_trait_method_that_pops_kills_a_slice_taken_before_the_call() {
    let text = format!(
        "{IMPORT}import std.unit with Unit\ntype Holder {{ b : Buf[Int] }}
trait Shrink {{
  fn shrink (self : mut Self) -> Unit
}}
impl Shrink for Holder {{
  fn shrink (self : mut Holder) -> Unit = {{
    let q = buf_pop self.b
    ()
  }}
}}
fn main () -> Int = {{
  let h = Holder {{ b = buf_new 2 }}
  let r = buf_push h.b 1
  let s = buf_slice h.b
  let u = h.shrink
  slice_len s
}}\n"
    );
    assert_eq!(rejected("trait", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_slice_passed_to_callees_is_read_and_changed_there() {
    let text = format!(
        "{IMPORT}fn total (s : view Slice[Int]) -> Int = {{
  let n = slice_len s
  let a = match slice_at s 0 {{ | Some v -> v | None -> 0 }}
  let z = match slice_at s 1 {{ | Some v -> v | None -> 0 }}
  n * 100 + a * 10 + z
}}
fn flip (s : mut Slice[Int]) -> Bool = slice_swap s 0 1
fn main () -> Int = {{
  let b = buf_new 2
  let r1 = buf_push b 4
  let r2 = buf_push b 6
  let s = buf_slice_edit b
  let f = flip s
  total (buf_slice b)
}}\n"
    );
    // The swap makes the buffer 6, 4, so the total is 2 * 100 + 6 * 10 + 4.
    assert_eq!(value("callees", &text), "264");
}

#[test]
fn a_slice_reference_cannot_be_rebound_as_a_value() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 1
  let r = buf_push b 3
  let s = buf_slice b
  let c = s
  slice_len c
}}\n"
    );
    // A slice has no value to copy, so binding one moves it out of its reference, as for a buffer.
    assert_eq!(
        rejected("rebind", &text),
        vec!["move-out-of-reference".to_owned()]
    );
}

/// The error codes a program is rejected with, by name, in the order reported.
fn error_codes(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-slice-codes-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    read.diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect()
}

#[test]
fn first_class_slice_is_accepted_in_declarations() {
    let owned = [
        (
            "param",
            format!("{IMPORT}fn f (s : Slice[Int]) -> Int = 0\nfn main () -> Int = 0\n"),
        ),
        (
            "field",
            format!("{IMPORT}type H {{ s : Slice[Int] }}\nfn main () -> Int = 0\n"),
        ),
        (
            "arg",
            format!("{IMPORT}fn f (o : Option[Slice[Int]]) -> Int = 0\nfn main () -> Int = 0\n"),
        ),
        (
            "assoc",
            format!(
                "{IMPORT}trait Iter {{\n  type Item\n}}\ntype Counter {{ n : Int }}\n\
                 impl Iter for Counter {{\n  type Item = Slice[Int]\n}}\nfn main () -> Int = 0\n"
            ),
        ),
    ];
    for (name, text) in owned {
        assert!(
            error_codes(name, &text).is_empty(),
            "{name}: {:?}",
            error_codes(name, &text)
        );
    }
}

#[test]
fn a_borrowed_slice_is_accepted_as_a_parameter() {
    let borrowed = format!(
        "{IMPORT}fn f (s : view Slice[Int]) -> Int = slice_len s\n\
         fn main () -> Int = 0\n"
    );
    assert!(error_codes("borrowed", &borrowed).is_empty());
}
