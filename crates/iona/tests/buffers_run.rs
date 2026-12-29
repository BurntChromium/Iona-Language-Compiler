//! What the buffer operations do, observed by running programs: the results of push, pop, length,
//! capacity, grow and delete, the elements of heap types, the drop of a buffer that still holds
//! elements, and that a long run leaves no live heap object. Push and pop are checked for constant
//! cost by scaling: ten times the work takes far less than a hundred times the time.

use std::path::PathBuf;
use std::time::Instant;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_pop, buf_len, \
buf_capacity, buf_grow, buf_delete\n";

/// Runs a program's `main` and returns its printed value. A program that stops, faults or leaks is a
/// failure of the test.
fn value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-buf-run-{}-{name}", std::process::id()));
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
        Ok(Ran::Stop { name: stop, .. }) => panic!("{name} stopped: {stop}"),
        Err(Failure::Fault(fault)) => panic!("{name} faulted: {fault}"),
        Err(other) => panic!("{name} did not run: {other:?}"),
    }
}

#[test]
fn push_pop_length_and_capacity_follow_the_fill_mark() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 2
  let r1 = buf_push b 5
  let r2 = buf_push b 9
  let full = match buf_push b 11 {{
    | Ok u -> 100
    | Err v -> v
  }}
  let x = match buf_pop b {{
    | Some v -> v
    | None -> 0 - 1
  }}
  full * 1000 + x * 10 + buf_len b + buf_capacity b
}}\n"
    );
    // The push at capacity gives 11 back; the pop takes 9; one element is left; the capacity is 2.
    assert_eq!(value("mark", &text), "11093");
}

#[test]
fn grow_raises_the_capacity_and_never_below_the_fill_mark() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let b = buf_new 1
  let r = buf_push b 3
  buf_grow b 4
  let s = buf_push b 4
  buf_grow b 0
  buf_capacity b * 10 + buf_len b
}}\n"
    );
    // The capacity is raised from 1 to 4. A grow to 0 does not shrink it, and the two elements stay.
    assert_eq!(value("grow", &text), "42");
}

#[test]
fn an_empty_buffer_deletes_and_a_full_one_is_given_back() {
    let text = format!(
        "{IMPORT}fn main () -> Int = {{
  let empty = buf_new 3
  let gone = match buf_delete empty {{
    | Ok u -> 1
    | Err c -> 0
  }}
  let kept = buf_new 3
  let r = buf_push kept 7
  let back = match buf_delete kept {{
    | Ok u -> 0
    | Err c -> buf_len c + 10
  }}
  gone * 100 + back
}}\n"
    );
    assert_eq!(value("delete", &text), "111");
}

#[test]
fn elements_of_a_heap_type_come_back_whole() {
    let text = format!(
        "{IMPORT}type List {{ | Nil | Cons Int List }}
fn total (l : List) -> Int = match l {{
  | Nil -> 0
  | Cons h t -> h + total t
}}
fn main () -> Int = {{
  let b = buf_new 2
  let r1 = buf_push b (Cons 1 (Cons 2 Nil))
  let r2 = buf_push b (Cons 10 Nil)
  match buf_pop b {{
    | Some l -> total l
    | None -> 0 - 1
  }}
}}\n"
    );
    assert_eq!(value("heap", &text), "10");
}

#[test]
fn a_buffer_dropped_with_elements_frees_them() {
    // The run fails with a leak if the elements or the buffer are not dropped.
    let text = format!(
        "{IMPORT}type List {{ | Nil | Cons Int List }}
fn main () -> Int = {{
  let b = buf_new 4
  let r1 = buf_push b (Cons 1 (Cons 2 Nil))
  let r2 = buf_push b (Cons 3 Nil)
  buf_len b
}}\n"
    );
    assert_eq!(value("drop", &text), "2");
}

#[test]
fn a_long_run_of_pushes_and_pops_leaves_no_live_object() {
    // A loop of 100000 pushes and pops: the run fails with a leak unless every result is freed.
    let text = format!(
        "{IMPORT}partial fn spin (b : mut Buf[Int]) (n : Int) -> Int = if n == 0 {{ 0 }} else {{
  let r = buf_push b n
  let p = buf_pop b
  spin b (n - 1)
}}
partial fn main () -> Int = {{
  let b = buf_new 4
  spin b 100000
}}\n"
    );
    assert_eq!(value("loop", &text), "0");
}

#[test]
fn push_and_pop_cost_does_not_grow_with_the_buffer() {
    let program = |n: u32| {
        format!(
            "{IMPORT}partial fn spin (b : mut Buf[Int]) (n : Int) -> Int = if n == 0 {{ 0 }} else {{
  let r = buf_push b n
  let p = buf_pop b
  spin b (n - 1)
}}
partial fn main () -> Int = {{
  let b = buf_new 2
  spin b {n}
}}\n"
        )
    };
    let time = |n: u32| {
        let start = Instant::now();
        value(&format!("scale{n}"), &program(n));
        start.elapsed().as_secs_f64()
    };
    // Warm up, then compare a run ten times longer: linear work takes about ten times as long,
    // quadratic work about a hundred times. The bound is far from both, so timing noise does not decide it.
    time(2_000);
    let small = time(20_000).max(1e-6);
    let large = time(200_000);
    assert!(
        large / small < 40.0,
        "scaling: {small}s for 20000, {large}s for 200000"
    );
}

#[test]
fn a_generic_buffer_operation_runs_at_each_element_type() {
    // The element of each instance is the instance's own, so the words and the drops of an `Int`
    // buffer and of a heap-element buffer both come out right; a leak or a wrong length fails it.
    let text = format!(
        "{IMPORT}type List {{ | Nil | Cons Int List }}
fn fill[A] (x : A) -> Int = {{
  let b = buf_new 2
  let r = buf_push b x
  buf_len b
}}
fn main () -> Int = fill 3 + fill (Cons 1 (Cons 2 Nil))\n"
    );
    assert_eq!(value("generic", &text), "2");
}
