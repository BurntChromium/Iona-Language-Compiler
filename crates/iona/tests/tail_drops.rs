//! Tail calls and the owned values live at them. A call in tail position that no argument borrows
//! from runs in constant space: the values the frame still owns are dropped before it. Each
//! program iterates a few hundred thousand times, so a call that stayed an ordinary call would
//! stop with stack-depth-exceeded, and a value kept alive across the calls would make the peak of
//! live objects grow with the iterations. The tests assert the result and a bounded peak.

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

/// Runs a surface program, as `iona run` does, and returns its printed value and the heap's
/// counters. `name` keeps the temporary directory of each test apart from the others.
fn run(name: &str, text: &str) -> (String, iona_vm::HeapStats) {
    let dir = std::env::temp_dir().join(format!("iona-tail-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("tail.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.diagnostics.is_empty() && read.bugs.is_empty());
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => (text, run.heap),
        Ok(Ran::Stop { name, .. }) => panic!("the program stopped: {name}"),
        Err(_) => panic!("the program does not run to a value"),
    }
}

/// Asserts the value and that no more than `bound` objects were live at once.
fn check(name: &str, text: &str, value: &str, bound: usize) {
    let (got, heap) = run(name, text);
    assert_eq!(got, value);
    assert!(
        heap.peak_objects <= bound,
        "peak live objects {} exceeds {bound}: {heap:?}",
        heap.peak_objects
    );
}

const BODY: &str = "type Body { x : Int, y : Int }\n";

#[test]
fn a_record_accumulator_is_dropped_before_the_call() {
    let text = format!(
        "{BODY}partial fn run (s : Body) (n : Int) -> Int = if n == 0 {{ 0 }} else {{ run (Body {{ x = s.x + 1, y = 2 }}) (n - 1) }}\n\
         partial fn main () -> Int = run (Body {{ x = 1, y = 2 }}) 300000\n"
    );
    check("record", &text, "0", 4);
}

#[test]
fn a_list_accumulator_is_dropped_before_the_call() {
    let text = "type L { | Nil | Cons Int L }\n\
         partial fn f (n : Int) (l : L) -> Int = if n == 0 { 0 } else { f (n - 1) (Cons n Nil) }\n\
         partial fn main () -> Int = f 300000 Nil\n";
    check("list", text, "0", 6);
}

#[test]
fn a_nested_sum_accumulator_is_dropped_before_the_call() {
    let text = format!(
        "{BODY}type Opt {{ | None | Some Body }}\n\
         partial fn g (n : Int) (o : Opt) -> Int = if n == 0 {{ 0 }} else {{ g (n - 1) (Some (Body {{ x = n, y = 1 }})) }}\n\
         partial fn main () -> Int = g 300000 None\n"
    );
    check("nested", &text, "0", 6);
}

#[test]
fn a_match_binder_not_moved_is_dropped_before_the_call() {
    let text = "type L { | Nil | Cons Int L }\n\
         partial fn h (n : Int) (l : L) -> Int = if n == 0 { 0 } else { match l {\n\
           | Nil -> h (n - 1) Nil\n\
           | Cons x t -> h (n - 1) (Cons (x + 1) Nil)\n\
         } }\n\
         partial fn main () -> Int = h 300000 (Cons 1 Nil)\n";
    check("binder", text, "0", 8);
}

#[test]
fn a_value_used_in_one_branch_is_dropped_in_the_other() {
    let text = format!(
        "{BODY}partial fn k (n : Int) (s : Body) -> Int = if n == 0 {{ s.x }} else {{ k (n - 1) (Body {{ x = n, y = 1 }}) }}\n\
         partial fn main () -> Int = k 300000 (Body {{ x = 7, y = 1 }})\n"
    );
    // The last body built is the one at n = 1, whose x is 1.
    check("one_branch", &text, "1", 6);
}

#[test]
fn a_let_local_dead_at_the_call_is_dropped_before_it() {
    let text = format!(
        "{BODY}partial fn m (n : Int) -> Int = {{\n  let b = Body {{ x = n, y = 2 }}\n  if n == 0 {{ 0 }} else {{ m (n - 1) }}\n}}\n\
         partial fn main () -> Int = m 300000\n"
    );
    check("let_local", &text, "0", 6);
}

#[test]
fn mutual_recursion_drops_the_frame_before_each_call() {
    let text = format!(
        "{BODY}partial fn ev (n : Int) (s : Body) -> Int = if n == 0 {{ s.x }} else {{ od (n - 1) (Body {{ x = s.x + 1, y = 2 }}) }}\n\
         partial fn od (n : Int) (s : Body) -> Int = if n == 0 {{ s.x }} else {{ ev (n - 1) (Body {{ x = s.x + 1, y = 2 }}) }}\n\
         partial fn main () -> Int = ev 300000 (Body {{ x = 0, y = 1 }})\n"
    );
    check("mutual", &text, "300000", 6);
}

#[test]
fn a_tail_call_passing_a_reference_parameter_is_a_loop() {
    let text = format!(
        "{BODY}partial fn last (b : view Body) (n : Int) -> Int = if n == 0 {{ b.x }} else {{ last b (n - 1) }}\n\
         partial fn main () -> Int = {{\n  let b = Body {{ x = 42, y = 0 }}\n  last b 300000\n}}\n"
    );
    check("ref_param", &text, "42", 6);
}

#[test]
fn a_tail_call_passing_a_reference_to_a_local_is_not_made_early() {
    // The call borrows the local `b`, so `b` outlives the call: the value is read before the frame
    // is gone, and the result is still the local's field.
    let text = format!(
        "{BODY}partial fn last (b : view Body) (n : Int) -> Int = if n == 0 {{ b.x }} else {{ last b (n - 1) }}\n\
         partial fn w (n : Int) -> Int = {{\n  let b = Body {{ x = n, y = 2 }}\n  last b 5\n}}\n\
         partial fn main () -> Int = w 7 + w 1\n"
    );
    check("ref_local", &text, "8", 1000);
}

#[test]
fn a_self_tail_loop_allocates_nothing() {
    let text = "partial fn loop (n : Int) (a : Int) -> Int = if n == 0 { a } else { loop (n - 1) (a + n) }\n\
         partial fn main () -> Int = loop 1000 0\n";
    let (got, heap) = run("loop", text);
    assert_eq!(got, "500500");
    assert_eq!(heap.allocations, 0);
}

#[test]
fn a_block_let_at_one_tail_site_is_released_there() {
    // The block's `z` is in scope at one site only: the shared block of `f` must not release it.
    let text = "type L { | Nil | Cons Int L }\n\
         partial fn f (k : Int) -> Int = if k == 0 { 0 } else {\n\
           let v = Cons 1 Nil\n\
           match k % 2 {\n\
             | 0 -> { let z = 5; f (k - z + 4) }\n\
             | _ -> f (k - 1)\n\
           }\n\
         }\n\
         partial fn main () -> Int = f 10\n";
    check("block_let_site", text, "0", 8);
}

#[test]
fn a_tail_call_whose_value_argument_borrows_a_temporary_stays_a_tail_call() {
    // The temporary is for `show`, which returns a value, so the tail call borrows nothing from the
    // frame. Each iteration is a tail call, so the frames stay constant over the million iterations.
    let text = "type P { x : Int, y : Int }\n\
         fn fst (p : view P) -> view Int = p.x\n\
         fn show (n : view Int) -> Int = n + 0\n\
         partial fn f (n : Int) -> Int = if n == 0 { 0 } else { f (n - 1 + show (fst (P { x = 0, y = 0 }))) }\n\
         partial fn main () -> Int = f 1100000\n";
    check("tail_value_argument", text, "0", 8);
}

#[test]
fn a_tail_call_that_borrows_a_temporary_keeps_its_frame_and_its_value() {
    // The call passes a reference to its caller's temporary, so it is an ordinary call: each frame
    // keeps its record alive until it returns, so the peak grows with the iterations, as it should.
    // The frames of the recursion are still within the limit, so the value is the one the loop gives.
    let text = "type P { x : Int, y : Int }\n\
         partial fn pass (p : view P) -> Int = h (p.x - 1)\n\
         partial fn h (n : Int) -> Int = if n == 0 { 0 } else { pass (P { x = n, y = 0 }) }\n\
         partial fn main () -> Int = h 300000\n";
    let (got, heap) = run("tail_borrowed_temporary", text);
    assert_eq!(got, "0");
    assert!(
        heap.peak_objects > 1000,
        "the frames keep their records alive: {heap:?}"
    );
}
