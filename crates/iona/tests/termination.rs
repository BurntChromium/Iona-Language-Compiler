//! The size-change check of recursive components: which functions it shows terminate, and which it
//! rejects. Each test asserts the names of the functions the termination diagnostics name.

use std::path::PathBuf;

use iona::pipeline::load_program;
use iona_base::{Code, SourceMap};
use iona_infer::read_textual;

const LIST: &str = "(data List (Nil) (Cons (head Int) (tail List)))\n";

/// The names of the functions the termination check rejects in a textual program, sorted.
fn rejected_core(name: &str, text: &str) -> Vec<String> {
    let mut map = SourceMap::new();
    let file = map.add(name.to_string(), text).expect("a test program");
    let read = read_textual(&mut map, &[file]);
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    assert!(
        read.diagnostics.iter().all(|d| d.code != Code::SyntaxError),
        "{name}: the program does not read: {:?}",
        read.diagnostics
    );
    names(iona_check::termination(&read.program))
}

/// The names the termination diagnostics name, sorted. Each is `` `name` may not terminate ``, or
/// the component is too complex to check.
fn names(diagnostics: Vec<iona_base::Diagnostic>) -> Vec<String> {
    let mut out: Vec<String> = diagnostics
        .iter()
        .map(|d| {
            assert_eq!(d.code, Code::UnprovenTermination, "{}", d.message);
            d.message
                .split('`')
                .nth(1)
                .expect("the message names the function")
                .to_string()
        })
        .collect();
    out.sort();
    out
}

#[test]
fn structural_recursion_on_a_payload_terminates() {
    let text = format!(
        "{LIST}(fn len ((l List)) Int
  (match (move l)
    ((Cons (bind h Int) (bind t List)) (call add (move h) (call len (move t))))
    ((Nil) 0)))
(fn main () Int (call len (new Cons 1 (new Nil))))
"
    );
    assert_eq!(rejected_core("len.core", &text), Vec::<String>::new());
}

#[test]
fn mutual_recursion_that_descends_on_every_cycle_terminates() {
    let text = format!(
        "{LIST}(fn even ((l List)) Bool
  (match (move l)
    ((Nil) (new True))
    ((Cons (bind h Int) (bind t List)) (call odd (move t)))))
(fn odd ((l List)) Bool
  (match (move l)
    ((Nil) (new False))
    ((Cons (bind h Int) (bind t List)) (call even (move t)))))
(fn main () Int 0)
"
    );
    assert_eq!(rejected_core("parity.core", &text), Vec::<String>::new());
}

#[test]
fn counting_down_an_int_is_rejected() {
    // The check has no measure on `Int` yet: `n - 1` is not a part of `n`.
    let text = format!(
        "{LIST}(fn build ((n Int)) List
  (match (call eq (copy n) 0)
    ((True) (new Nil))
    ((False) (new Cons (copy n) (call build (call sub (copy n) 1))))))
(fn main () Int 0)
"
    );
    assert_eq!(rejected_core("build.core", &text), ["build"]);
}

#[test]
fn a_call_that_passes_its_own_argument_is_rejected() {
    let text = "(fn spin ((n Int)) Int (call spin (copy n)))
(fn main () Int 0)
";
    assert_eq!(rejected_core("spin.core", text), ["spin"]);
}

#[test]
fn mutual_recursion_without_descent_is_rejected() {
    let text = format!(
        "{LIST}(fn ping ((l List)) Int
  (match (move l)
    ((Nil) 0)
    ((Cons (bind h Int) (bind t List)) (call pong (new Cons (move h) (move t))))))
(fn pong ((l List)) Int (call ping (move l)))
(fn main () Int 0)
"
    );
    assert_eq!(rejected_core("pingpong.core", &text), ["ping", "pong"]);
}

#[test]
fn a_write_to_a_sibling_does_not_stop_a_later_call_on_another_part() {
    // `bump` writes below its left subtree, then recurses into the right one: the right subtree is
    // a different place, so its relation to the parameter still holds.
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/corpus/tree_update_both_subtrees.core"
    );
    let text = std::fs::read_to_string(path).expect("the corpus file");
    let mut map = SourceMap::new();
    let file = map.add(path.to_string(), &text).expect("a corpus file");
    let read = read_textual(&mut map, &[file]);
    assert!(read.bugs.is_empty());
    assert_eq!(
        names(iona_check::termination(&read.program)),
        Vec::<String>::new()
    );
}

#[test]
fn a_write_of_an_int_leaves_later_calls_as_they_were() {
    // `inc` writes an `Int` leaf of each cell and recurses into the tail. Only `build`, which counts
    // down an `Int`, is rejected.
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../tests/corpus/list_map_assign_first.core"
    );
    let text = std::fs::read_to_string(path).expect("the corpus file");
    let mut map = SourceMap::new();
    let file = map.add(path.to_string(), &text).expect("a corpus file");
    let read = read_textual(&mut map, &[file]);
    assert!(read.bugs.is_empty());
    assert_eq!(
        names(iona_check::termination(&read.program)),
        Vec::<String>::new()
    );
}

#[test]
fn a_call_on_a_place_the_body_has_just_written_is_rejected() {
    // The tail is replaced before the call, so the argument is no longer a part of the parameter.
    let text = format!(
        "{LIST}(fn grow ((l (ref mut List))) Unit
  (match (move l)
    ((Nil) (new Unit))
    ((Cons (bind h (ref mut Int)) (bind t (ref mut List)))
      (seq (assign t (new Cons 0 (new Nil))) (call grow (move t))))))
(fn main () Int 0)
"
    );
    assert_eq!(rejected_core("grow.core", &text), ["grow"]);
}

#[test]
fn recursion_through_a_trait_method_is_reported() {
    // The implementation's call goes to the trait method, which may run this implementation again.
    let dir: PathBuf =
        std::env::temp_dir().join(format!("iona-termination-trait-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("input.iona");
    std::fs::write(
        &path,
        "trait Walk {
  fn walk (self : Self) -> Int
}

type Box { | B Int }

impl Walk for Box {
  fn walk (self : Self) -> Int = match self {
    | B n -> (B n).walk
  }
}

fn main () -> Int = (B 1).walk
",
    )
    .unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(read.bugs.is_empty(), "a compiler bug: {:?}", read.bugs);
    assert_eq!(names(iona_check::termination(&read.program)), ["walk"]);
}

#[test]
fn the_check_is_enforced_by_default() {
    let text = "(fn spin ((n Int)) Int (call spin (copy n)))
(fn main () Int 0)
";
    let mut map = SourceMap::new();
    let file = map
        .add("spin.core".to_string(), text)
        .expect("a test program");
    let mut read = read_textual(&mut map, &[file]);
    let owned = iona_check::check(&mut read.program);
    assert!(
        owned.iter().any(|d| d.code == Code::UnprovenTermination),
        "the termination check should be enforced: {owned:?}"
    );
}

fn rejected_surface(name: &str, text: &str) -> Vec<String> {
    let dir: PathBuf =
        std::env::temp_dir().join(format!("iona-termination-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    assert!(
        read.diagnostics.iter().all(|d| d.code != Code::SyntaxError),
        "{name}: syntax error: {:?}",
        read.diagnostics
    );
    names(iona_check::termination(&read.program))
}

#[test]
fn partial_fn_allows_general_recursion() {
    let text = "partial fn countdown (n : Int) -> Int = if n <= 0 { 0 } else { countdown (n - 1) }
partial fn main () -> Int = countdown 5
";
    assert_eq!(rejected_surface("partial-ok", text), Vec::<String>::new());
}

#[test]
fn total_fn_cannot_call_partial_fn_across_sccs() {
    let text = "partial fn spin (n : Int) -> Int = spin n
fn caller (n : Int) -> Int = spin n
fn main () -> Int = caller 0
";
    assert_eq!(rejected_surface("total-calls-partial", text), ["caller"]);
}

#[test]
fn partial_fn_can_call_partial_and_total() {
    let text = "fn inc (x : Int) -> Int = x + 1
partial fn a (n : Int) -> Int = if n <= 0 { 0 } else { b (n - 1) }
partial fn b (n : Int) -> Int = inc (a n)
partial fn main () -> Int = a 3
";
    assert_eq!(
        rejected_surface("partial-calls-both", text),
        Vec::<String>::new()
    );
}

#[test]
fn for_loop_over_range_is_total_and_runs() {
    let text = "import std.internals.buffers with Buf, buf_new, buf_push, buf_len
fn fill_n (n : Int) -> Int = {
  let b = buf_new n
  for i in 0..n {
    let r = buf_push b i
    ()
  }
  buf_len b
}
fn main () -> Int = fill_n 5
";
    assert_eq!(rejected_surface("for-total", text), Vec::<String>::new());
    let dir: PathBuf =
        std::env::temp_dir().join(format!("iona-termination-for-run-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(read.diagnostics.is_empty() && read.bugs.is_empty());
    let ran = iona::pipeline::run_main(&read.program, &map, &iona_vm::Limits::default())
        .expect("program runs");
    match ran {
        iona::pipeline::Ran::Value { text, run } => {
            assert!(run.leaks.is_empty(), "program leaked");
            assert_eq!(text, "5");
        }
        iona::pipeline::Ran::Stop { name, .. } => panic!("program stopped: {name}"),
    }
}
