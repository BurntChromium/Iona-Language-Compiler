//! The reference rules of `docs/iona-semantics.md` (callee aliasing, invalidation, joins) checked
//! against programs the checker must reject, or must run without reading through a dangling
//! reference. Each test names the rule it probes.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_at, \
buf_at_edit, buf_pop, buf_len\nimport std.option with Option, Some, None\n";

/// The error codes of a program's diagnostics. A compiler bug is a failure of the test.
fn codes(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-ref-rules-{}-{name}", std::process::id()));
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

/// Checks and runs a program, and returns its value text.
fn value(name: &str, text: &str) -> String {
    let dir =
        std::env::temp_dir().join(format!("iona-ref-rules-run-{}-{name}", std::process::id()));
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
        Ok(Ran::Value { text, .. }) => text,
        other => panic!("{name} did not run to a value: {:?}", other.is_ok()),
    }
}

/// Callee aliasing (semantics: "A write through rho_i ... kills ... every reference under another,
/// not disjoint, root whose type sits inside ... the contents of a buffer in tau"). Here `clobber`
/// pops a `Buf[E]` through `a` while `p` is a view of a `P` that lives in the inner buffer of an
/// element of `a`. `P` is inside `Buf[P]` inside `E`, so it is a type inside the contents of a
/// buffer in `Buf[E]`, and the pop must kill `p`.
#[test]
fn alias_kill_reaches_a_type_inside_a_buffer_nested_in_a_buffer_element() {
    let text = format!(
        "{IMPORT}type P {{ x : Int, y : Int }}\ntype E {{ v : Int, inner : Buf[P] }}\n\
fn clobber (a : edit Buf[E]) (p : view P) -> Int = {{\n  let r = buf_pop a\n  p.x\n}}\n\
fn go (a : edit Buf[E]) -> Int = {{\n  match buf_at a 0 {{\n    | Some e -> match buf_at e.inner 0 {{\n        \
| Some p -> clobber a p\n        | None -> 0\n      }}\n    | None -> 0\n  }}\n}}\n\
fn main () -> Int = {{\n  let inner = buf_new 2\n  let q = buf_push inner (P {{ x = 3, y = 4 }})\n  \
let a = buf_new 2\n  let s = buf_push a (E {{ v = 1, inner = inner }})\n  go a\n}}\n"
    );
    let codes = codes("nested_buffer_alias", &text);
    assert!(
        codes.iter().any(|c| c == "use-after-kill"),
        "the pop kills p, so p.x must be rejected as a use after a kill, got {codes:?}"
    );
}

#[test]
fn control_direct_element_is_rejected() {
    let text = format!(
        "{IMPORT}type P {{ x : Int, y : Int }}\n\
fn clobber (a : edit Buf[P]) (p : view P) -> Int = {{\n  let r = buf_pop a\n  p.x\n}}\n\
fn go (a : edit Buf[P]) -> Int = {{\n  match buf_at a 0 {{\n    | Some p -> clobber a p\n    | None -> 0\n  }}\n}}\n\
fn main () -> Int = {{\n  let a = buf_new 2\n  let s = buf_push a (P {{ x = 3, y = 4 }})\n  go a\n}}\n"
    );
    let codes = codes("control_direct", &text);
    assert!(codes.iter().any(|c| c == "use-after-kill"), "got {codes:?}");
}

/// Callee aliasing at a trait call: the method may run any implementation, and this one declares
/// `disjoint a b` while the trait does not. The caller must satisfy it, so passing one buffer for
/// both arguments is rejected; a read of `v` after the pop would reach freed memory.
#[test]
fn a_trait_call_checks_the_disjointness_each_implementation_declares() {
    let text = format!(
        "{IMPORT}type P {{ x : Int, y : Int }}\ntype W {{ k : Int }}\n\
trait T {{\n  fn m (self : view Self) (a : edit Buf[P]) (b : view Buf[P]) -> Int\n}}\n\
impl T for W {{\n  fn m (self : view W) (a : edit Buf[P]) (b : view Buf[P]) -> Int where disjoint a b =\n\
    match buf_at b 0 {{\n      | Some v -> {{\n          let q = buf_pop a\n          v.x\n        }}\n      | None -> 0\n    }}\n}}\n\
fn main () -> Int = {{\n  let w = W {{ k = 1 }}\n  let buf = buf_new 2\n  let r = buf_push buf (P {{ x = 3, y = 4 }})\n  \
w.m buf buf\n}}\n"
    );
    let codes = codes("trait_extra_disjoint", &text);
    assert!(codes.iter().any(|c| c == "not-disjoint"), "got {codes:?}");
}

/// Joins: a reference an arm returns is judged by the kills of its own arm. The other arm writes
/// `a`, which kills a reference into `a` made in the first arm, if the first arm's reference were
/// judged by the other arm's kills. The first arm never runs that write, so the program is valid and
/// reads `a.x` as it was.
#[test]
fn a_result_of_one_arm_is_not_killed_by_another_arms_write() {
    let text = "type P { x : Int, y : Int }
fn pick (a : edit P) (c : Bool) -> edit Int = if c { a.x } else { a := P { x = 1, y = 2 }
  a.y }
fn get (a : edit P) (c : Bool) -> Int = pick a c
fn main () -> Int = {
  let p = P { x = 3, y = 4 }
  get p True
}
";
    assert_eq!(value("join_other_arm", text), "3");
}

/// Joins: a reference an arm makes and then kills in its own arm is still dead after the join.
#[test]
fn a_result_of_one_arm_killed_in_that_arm_is_rejected() {
    let text = "type P { x : Int, y : Int }
fn first (a : edit P) -> edit Int = a.x
fn pick (a : edit P) (c : Bool) -> edit Int = if c {
    let r = first a
    a := P { x = 1, y = 2 }
    r
  } else { a.y }
fn get (a : edit P) (c : Bool) -> Int = pick a c
fn main () -> Int = {
  let p = P { x = 3, y = 4 }
  get p True
}
";
    let codes = codes("join_own_arm", text);
    assert!(codes.iter().any(|c| c == "use-after-kill"), "got {codes:?}");
}

/// Copies: a binder of a match by reference whose type is copyable is a copy taken on arm entry, so
/// a write of the scrutinee after the entry does not reach it.
#[test]
fn a_copied_binder_of_a_match_by_reference_survives_a_write_of_the_scrutinee() {
    let text = "type S { | A Int | B }
fn go (s : edit S) -> Int = {
  match s {
    | A i -> {
        s := B
        i + 1
      }
    | B -> 0
  }
}
fn main () -> Int = {
  let s = A 3
  go s
}
";
    assert_eq!(value("copied_binder", text), "4");
}

/// Returned references rooted at several parameters: the result refers to `a` and to `b`, so a write
/// to `b` kills it.
#[test]
fn a_result_rooted_at_two_parameters_dies_with_either() {
    let text = "type P { x : Int, y : Int }
fn pick (a : edit P) (b : edit P) (c : Bool) -> edit Int = if c { a.x } else { b.x }
fn bad (a : edit P) (b : edit P) -> Int = {
  let r = pick a b True
  b := P { x = 1, y = 2 }
  r
}
fn main () -> Int = {
  let p = P { x = 3, y = 4 }
  let q = P { x = 5, y = 6 }
  bad p q
}
";
    let codes = codes("multi_root_return", text);
    assert!(codes.iter().any(|c| c == "use-after-kill"), "got {codes:?}");
}

/// A reference carried through a tail recursion: the call's callee writes the buffer the reference
/// points into, so the recursive call's argument is dead.
#[test]
fn a_reference_carried_through_a_recursive_call_dies_with_a_write_of_its_buffer() {
    let text = format!(
        "{IMPORT}type P {{ x : Int, y : Int }}\n\
fn shrink (b : edit Buf[P]) -> Int = {{\n  let r = buf_pop b\n  0\n}}\n\
fn go (b : edit Buf[P]) (p : view P) (n : Int) -> Int = if n == 0 {{\n  p.x\n}} else {{\n  let r = shrink b\n  go b p (n - 1)\n}}\n\
fn main () -> Int = {{\n  let b = buf_new 2\n  let r = buf_push b (P {{ x = 3, y = 4 }})\n  0\n}}\n"
    );
    let codes = codes("loop_carried", &text);
    assert!(codes.iter().any(|c| c == "use-after-kill"), "got {codes:?}");
}

/// Mutual recursion: the contract of `pong`, which writes the buffer, reaches `ping` only at the fixed
/// point, and the use of `p` after the call is rejected.
#[test]
fn a_write_in_a_mutual_recursion_reaches_the_caller_at_the_fixed_point() {
    let text = format!(
        "{IMPORT}type P {{ x : Int, y : Int }}\n\
fn ping (b : edit Buf[P]) (p : view P) (n : Int) -> Int = if n == 0 {{\n  p.x\n}} else {{\n  let r = pong b p (n - 1)\n  p.x\n}}\n\
fn pong (b : edit Buf[P]) (p : view P) (n : Int) -> Int = {{\n  let r = buf_pop b\n  ping b p n\n}}\n\
fn main () -> Int = 0\n"
    );
    let codes = codes("mutual_contract", &text);
    assert!(codes.iter().any(|c| c == "use-after-kill"), "got {codes:?}");
}

/// Callee aliasing at a call: the arguments are references that come from accessor calls. Two
/// accessors of different fields are disjoint, so the call is accepted; the same field twice is not.
#[test]
fn a_disjointness_check_sees_references_returned_by_accessors() {
    let head = "type P { x : Int, y : Int }\ntype W { l : P, r : P }\n\
fn lft (w : edit W) -> edit P = w.l\n\
fn rgt (w : edit W) -> edit P = w.r\n\
fn two (a : edit P) (b : edit P) -> Int where disjoint a b = {\n  a.x := 1\n  b.x\n}\n";
    let good =
        format!("{head}fn ok (w : edit W) -> Int = two (lft w) (rgt w)\nfn main () -> Int = 0\n");
    let bad =
        format!("{head}fn bad (w : edit W) -> Int = two (lft w) (lft w)\nfn main () -> Int = 0\n");
    assert!(codes("accessor_disjoint_ok", &good).is_empty());
    let codes = codes("accessor_disjoint_bad", &bad);
    assert!(codes.iter().any(|c| c == "not-disjoint"), "got {codes:?}");
}

/// The error codes of a textual program's ownership diagnostics.
fn textual_codes(name: &str, text: &str) -> Vec<String> {
    let mut map = SourceMap::new();
    let file = map
        .add(format!("{name}.core"), text)
        .expect("a generated file");
    let mut read = iona_infer::read_textual(&mut map, &[file]);
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    if let Some(first) = read
        .diagnostics
        .iter()
        .find(|d| d.severity() == Severity::Error)
    {
        return vec![format!("unreadable: {}", first.message)];
    }
    iona_check::check(&mut read.program)
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect()
}

/// An early exit returns its value from the function, so the value is checked as the result is: a
/// reference to a local of the function may not leave it.
#[test]
fn an_early_exit_may_not_return_a_reference_to_a_local() {
    let text = "(fn leak ((k Int)) (ref view Int) (let (bind u Int) (copy k) (exit (view u))))\n(fn main () Int 3)\n";
    let codes = textual_codes("exit_escape", text);
    assert!(
        !codes.is_empty(),
        "accepted: a reference to a local leaves the function"
    );
    assert!(
        codes.iter().any(|c| c == "reference-escapes"),
        "got {codes:?}"
    );
}

#[test]
fn an_early_exit_may_return_a_reference_to_a_parameter() {
    let text = "(data P (Pt (x Int) (y Int)))\n(fn pass ((a (ref view P))) (ref view Int) (exit (view a.x)))\n(fn main () Int 3)\n";
    let codes = textual_codes("exit_param", text);
    assert!(codes.is_empty(), "got {codes:?}");
}
