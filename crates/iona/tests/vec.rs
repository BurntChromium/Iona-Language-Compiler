//! `Vec[T]` (roadmap item 15a): a growable library type over `Buf[T]`, and the index syntax
//! `v[i]`, which reads as `v.get i`. Programs are checked and run, and a rejected program is
//! checked for its diagnostic. A reference from `get` or `v[i]` dies with any call that may grow,
//! pop or overwrite the vector, because the library's contracts say so.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_core::Read;
use iona_vm::Limits;

const IMPORT: &str = "import std.vec with Vec\nimport std.option with Option, Some, None\n\
import std.unit with Unit\n";

const POINT: &str = "type P { x : Int, y : Int }\n";

/// Writes a program to a fresh temporary directory and loads it.
fn load(name: &str, text: &str) -> (Read, SourceMap) {
    let dir = std::env::temp_dir().join(format!("iona-vec-{}-{name}", std::process::id()));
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
    (read, map)
}

/// The error codes of a program's diagnostics.
fn codes(name: &str, text: &str) -> Vec<String> {
    let (read, _) = load(name, text);
    read.diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect()
}

/// Checks and runs a program, and returns its value. A leaked object or a fault is a failure.
fn value(name: &str, text: &str) -> String {
    let (read, map) = load(name, text);
    assert!(
        read.diagnostics.is_empty(),
        "{name} checks cleanly: {:?}",
        read.diagnostics
    );
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            text
        }
        _ => panic!("{name} did not run to a value"),
    }
}

/// A program that holds the element at index 0 of a vector, makes a change, and then reads it.
fn after_change(change: &str) -> String {
    format!(
        "{IMPORT}{POINT}fn main () -> Int = {{
  let v = Vec.new ()
  v.push (P {{ x = 3, y = 4 }})
  match v[0] {{
    | Some p -> {{
        {change}
        p.x
      }}
    | None -> 0
  }}
}}\n"
    )
}

#[test]
fn push_pop_len_and_get_follow_the_length() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let v = Vec.new ()
  v.push 5
  v.push 9
  v.push 11
  let x = match v.pop {{
    | Some e -> e
    | None -> 0 - 1
  }}
  let a = match v.get 1 {{
    | Some e -> e
    | None -> 0
  }}
  let b = match v.get 2 {{
    | Some e -> 100
    | None -> 1
  }}
  x * 1000 + a * 10 + b + v.len
}}\n"
    );
    // The pop takes 11; the element at 1 is 9; index 2 is past the end, which gives 1; the length is 2.
    assert_eq!(value("basic", &text), "11093");
}

#[test]
fn an_index_is_get_and_gives_an_option() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let v = Vec.new ()
  v.push 4
  v.push 6
  let a = match v[1] {{
    | Some e -> e
    | None -> 0
  }}
  let b = match v[2] {{
    | Some e -> e
    | None -> 70
  }}
  a * 100 + b
}}\n"
    );
    assert_eq!(value("index", &text), "670");
}

#[test]
fn an_index_reads_a_field_holding_a_vector() {
    let text = format!(
        "{IMPORT}type Bag {{ items : Vec[Int], tag : Int }}
fn add (b : edit Bag) (x : Int) -> Unit = b.items.push x
fn second (b : view Bag) -> Option[view Int] = b.items[1]
fn main () -> Int = {{
  let b = Bag {{ items = Vec.new (), tag = 7 }}
  add b 3
  add b 4
  let s = match second b {{
    | Some x -> x
    | None -> 0
  }}
  s * 10 + b.tag
}}\n"
    );
    assert_eq!(value("field", &text), "47");
}

#[test]
fn an_edit_read_writes_through_the_element() {
    let text = format!(
        "{IMPORT}{POINT}fn main () -> Int = {{
  let v = Vec.new ()
  v.push (P {{ x = 3, y = 4 }})
  let u = match v.get_mut 0 {{
    | Some p -> p.x := 50
    | None -> ()
  }}
  match v[0] {{
    | Some p -> p.x
    | None -> 0
  }}
}}\n"
    );
    assert_eq!(value("edit_read", &text), "50");
}

#[test]
fn a_vector_grows_past_its_first_capacities() {
    let text = format!(
        "{IMPORT}fn sum (v : view Vec[Int]) (i : Int) (acc : Int) -> Int = match v[i] {{
  | Some e -> sum v (i + 1) (acc + e)
  | None -> acc
}}
fn fill (v : edit Vec[Int]) (n : Int) -> Unit = if n == 0 {{ () }} else {{
  let u = v.push n
  fill v (n - 1)
}}
fn main () -> Int = {{
  let v = Vec.new ()
  let u = fill v 100
  sum v 0 0 + v.len
}}\n"
    );
    // The sum of 1 to 100 is 5050, and the length is 100.
    assert_eq!(value("grow", &text), "5150");
}

#[test]
fn a_million_pushes_keep_every_element() {
    let text = format!(
        "{IMPORT}fn fill (v : edit Vec[Int]) (n : Int) -> Unit = if n == 0 {{ () }} else {{
  let u = v.push n
  fill v (n - 1)
}}
fn main () -> Int = {{
  let v = Vec.new ()
  let u = fill v 1000000
  match v[999999] {{
    | Some e -> e * 10 + v.len / 100000
    | None -> 0 - 1
  }}
}}\n"
    );
    // The first element pushed is 1000000 and the last is 1; the element at index 999999 is 1.
    assert_eq!(value("million", &text), "20");
}

#[test]
fn heap_elements_are_freed_by_pop_and_by_dropping_the_vector() {
    // The run fails with a leak unless every element is dropped or popped.
    let text = format!(
        "{IMPORT}type List {{ | Nil | Cons Int List }}
fn total (l : List) -> Int = match l {{
  | Nil -> 0
  | Cons h t -> h + total t
}}
fn main () -> Int = {{
  let v = Vec.new ()
  v.push (Cons 1 (Cons 2 Nil))
  v.push (Cons 10 Nil)
  v.push (Cons 100 Nil)
  match v.pop {{
    | Some l -> total l
    | None -> 0 - 1
  }}
}}\n"
    );
    assert_eq!(value("heap_pop", &text), "100");
    let dropped = format!(
        "{IMPORT}type List {{ | Nil | Cons Int List }}
fn main () -> Int = {{
  let v = Vec.new ()
  v.push (Cons 1 (Cons 2 Nil))
  v.push (Cons 3 Nil)
  v.len
}}\n"
    );
    assert_eq!(value("heap_drop", &dropped), "2");
}

#[test]
fn a_loop_of_pushes_and_pops_leaves_no_live_object() {
    let text = format!(
        "{IMPORT}fn spin (v : edit Vec[Int]) (n : Int) -> Int = if n == 0 {{ 0 }} else {{
  let u = v.push n
  let p = v.pop
  spin v (n - 1)
}}
fn main () -> Int = {{
  let v = Vec.new ()
  spin v 100000
}}\n"
    );
    assert_eq!(value("loop", &text), "0");
}

#[test]
fn a_reference_from_get_dies_when_a_push_may_grow() {
    let text = after_change("let u = v.push (P { x = 1, y = 1 })");
    assert_eq!(codes("push", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_reference_from_an_index_dies_when_a_push_does_not_grow() {
    // The element reference dies with any push: the call's contract includes the growth.
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let v = Vec.new ()
  v.push 1
  match v[0] {{
    | Some e -> {{
        let u = v.push 2
        e
      }}
    | None -> 0
  }}
}}\n"
    );
    assert_eq!(
        codes("push_plain", &text),
        vec!["use-after-kill".to_owned()]
    );
}

#[test]
fn a_reference_dies_when_the_vector_is_popped() {
    let text = after_change("let q = v.pop");
    assert_eq!(codes("pop", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_reference_dies_when_the_vector_is_overwritten() {
    let text = after_change("v := Vec.new ()");
    assert_eq!(codes("overwrite", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_reference_dies_when_an_edit_read_is_taken_and_the_vector_pushed() {
    let text = format!(
        "{IMPORT}{POINT}fn main () -> Int = {{
  let v = Vec.new ()
  v.push (P {{ x = 3, y = 4 }})
  match v.get_mut 0 {{
    | Some p -> {{
        let u = v.push (P {{ x = 1, y = 1 }})
        p.x := 9
      }}
    | None -> ()
  }}
  0
}}\n"
    );
    assert_eq!(codes("edit_push", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_reference_from_an_index_may_not_leave_the_function() {
    let text = format!(
        "{IMPORT}{POINT}fn bad () -> Option[view P] = {{
  let v = Vec.new ()
  v.push (P {{ x = 3, y = 4 }})
  v[0]
}}
fn main () -> Int = 0\n"
    );
    assert_eq!(codes("escape", &text), vec!["reference-escapes".to_owned()]);
}

#[test]
fn a_reference_from_a_parameter_vector_may_be_returned() {
    let text = format!(
        "{IMPORT}{POINT}fn first (v : view Vec[P]) -> Option[view P] = v[0]
fn main () -> Int = {{
  let v = Vec.new ()
  v.push (P {{ x = 3, y = 4 }})
  match first v {{
    | Some p -> p.y
    | None -> 0
  }}
}}\n"
    );
    assert_eq!(value("param", &text), "4");
    assert!(codes("param_check", &text).is_empty());
}

#[test]
fn an_index_of_a_vector_pushed_through_another_name_is_checked() {
    // The write goes through a parameter that may alias the vector, so the reference dies.
    let text = format!(
        "{IMPORT}fn f (a : edit Vec[Int]) (b : view Vec[Int]) -> Int = match b[0] {{
  | Some e -> {{
      let u = a.push 1
      e
    }}
  | None -> 0
}}
fn main () -> Int = 0\n"
    );
    assert_eq!(codes("alias", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn a_declared_disjointness_keeps_the_reference() {
    let text = format!(
        "{IMPORT}fn f (a : edit Vec[Int]) (b : view Vec[Int]) -> Int where disjoint a b = match b[0] {{
  | Some e -> {{
      let u = a.push 1
      e
    }}
  | None -> 0
}}
fn main () -> Int = 0\n"
    );
    assert!(codes("disjoint", &text).is_empty());
}

#[test]
fn a_program_that_uses_an_index_without_a_vector_is_an_error() {
    let text = format!("{IMPORT}fn main () -> Int = {{\n  let n = 3\n  n[0]\n}}\n");
    assert!(!codes("no_vector", &text).is_empty());
}

#[test]
fn a_type_argument_list_still_names_a_function_instance() {
    // `f[Int, ...]` is not an index: it is parsed as type arguments and rejected, not read as one.
    let text = format!("{IMPORT}fn f[A] (x : A) -> A = x\nfn main () -> Int = f[Int, {{}}] 3\n");
    assert!(!codes("targs", &text).is_empty());
}

#[test]
fn a_reference_dies_when_a_helper_pops_the_vector_it_was_taken_from() {
    // The helper's contract says it pops the field, so the caller's reference into the field dies.
    let text = format!(
        "{IMPORT}type Bag {{ items : Vec[Int] }}
fn drop_last (b : edit Bag) -> Unit = {{
  let q = b.items.pop
}}
fn main () -> Int = {{
  let b = Bag {{ items = Vec.new () }}
  b.items.push 3
  match b.items[0] {{
    | Some e -> {{
        drop_last b
        e
      }}
    | None -> 0
  }}
}}\n"
    );
    assert_eq!(codes("helper", &text), vec!["use-after-kill".to_owned()]);
}

#[test]
fn an_index_past_the_end_after_pops_is_none_not_a_fault() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let v = Vec.new ()
  v.push 1
  let q = v.pop
  let r = v.pop
  match v[0] {{
    | Some e -> e
    | None -> 42
  }}
}}\n"
    );
    assert_eq!(value("empty_index", &text), "42");
}
