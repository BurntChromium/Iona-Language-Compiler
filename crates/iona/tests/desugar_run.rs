//! What the desugaring does, observed by running programs. Each rule the desugarer applies (`if`,
//! `and`, `or`, `not`, the comparisons, pipes, record literals written out of order, and the `let`
//! bindings the operands get) must give the value, or the stop, that its written form gives.
//!
//! A deep recursion that is never shorter than the frame limit stops the run with
//! `stack-depth-exceeded`, so a program that evaluates it shows as a stop, and one that does not
//! shows as a value. That is how short-circuiting and the choice of a branch are observed.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

/// A recursion too deep for the frame limit: running it stops the run.
const DEEP: &str = "partial fn deep (n : Int) -> Int = if n == 0 { 0 } else { 1 + deep(n - 1) }\n";

/// The outcome of a program: its printed value, or the name of the stop it reached.
#[derive(Debug, PartialEq)]
enum Outcome {
    Value(String),
    Stopped(&'static str),
}

/// Writes a program to a file of its own named after the test, checks it, and runs `main`. The
/// program must check cleanly.
fn outcome(name: &str, text: &str) -> Outcome {
    let dir = std::env::temp_dir().join(format!("iona-desugar-run-{}-{name}", std::process::id()));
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
        Ok(Ran::Value { text, .. }) => Outcome::Value(text),
        Ok(Ran::Stop { name: stop, .. }) => Outcome::Stopped(stop),
        Err(Failure::Fault(fault)) => panic!("{name} faulted: {fault}"),
        Err(other) => panic!("{name} did not run: {other:?}"),
    }
}

/// The value of a program that runs to one.
fn value(name: &str, text: &str) -> String {
    match outcome(name, text) {
        Outcome::Value(text) => text,
        Outcome::Stopped(stop) => panic!("{name} stopped: {stop}"),
    }
}

/// The heap's allocations over a run of a program that runs to a value.
fn allocations(name: &str, text: &str) -> u64 {
    let dir =
        std::env::temp_dir().join(format!("iona-desugar-alloc-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(read.diagnostics.is_empty(), "{name} checks cleanly");
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { run, .. }) => run.heap.allocations,
        _ => panic!("{name} runs to a value"),
    }
}

/// Makes `text` a program: the recursion, then the given lines.
fn with_deep(body: &str) -> String {
    format!("{DEEP}{body}")
}

// ----- Short-circuit and branch choice -----

#[test]
fn and_does_not_evaluate_its_right_operand_when_the_left_is_false() {
    let text = with_deep("partial fn main () -> Bool = False and (deep(1000000000) == 0)\n");
    assert_eq!(outcome("and_false", &text), Outcome::Value("False".into()));
}

#[test]
fn and_evaluates_its_right_operand_when_the_left_is_true() {
    let text = with_deep("partial fn main () -> Bool = True and (deep(1000000000) == 0)\n");
    assert_eq!(
        outcome("and_true", &text),
        Outcome::Stopped("stack-depth-exceeded")
    );
}

#[test]
fn or_does_not_evaluate_its_right_operand_when_the_left_is_true() {
    let text = with_deep("partial fn main () -> Bool = True or (deep(1000000000) == 0)\n");
    assert_eq!(outcome("or_true", &text), Outcome::Value("True".into()));
}

#[test]
fn or_evaluates_its_right_operand_when_the_left_is_false() {
    let text = with_deep("partial fn main () -> Bool = False or (deep(1000000000) == 0)\n");
    assert_eq!(
        outcome("or_false", &text),
        Outcome::Stopped("stack-depth-exceeded")
    );
}

#[test]
fn if_evaluates_only_the_branch_its_condition_chooses() {
    let taken = with_deep("partial fn main () -> Int = if True { 1 } else { deep(1000000000) }\n");
    assert_eq!(outcome("if_true", &taken), Outcome::Value("1".into()));
    let not_taken =
        with_deep("partial fn main () -> Int = if False { deep(1000000000) } else { 2 }\n");
    assert_eq!(outcome("if_false", &not_taken), Outcome::Value("2".into()));
}

// ----- Boolean operators and comparisons -----

/// `b2i` turns a Bool into 1 or 0, so that a program's result is a sum of the checks it makes.
const B2I: &str = "fn b2i (b : Bool) -> Int = if b { 1 } else { 0 }\n";

#[test]
fn and_or_not_bind_in_the_written_order() {
    // `a and not b or b` is `(a and not b) or b`: a truth table, weighted by the case.
    let text = format!(
        "{B2I}fn both (a : Bool) (b : Bool) -> Bool = a and not b or b\n\
         fn main () -> Int = b2i(both (True) (False)) * 8 + b2i(both (True) (True)) * 4 \
         + b2i(both (False) (False)) * 2 + b2i(both (False) (True))\n"
    );
    assert_eq!(value("and_or_not", &text), "13");
}

#[test]
fn comparisons_have_their_meaning_with_operands_in_order() {
    let text = format!(
        "{B2I}fn main () -> Int = b2i(3 > 2) * 1 + b2i(2 >= 2) * 2 + b2i(2 != 3) * 4 + b2i(2 > 3) * 8 \
         + b2i(2 <= 1) * 16\n"
    );
    assert_eq!(value("comparisons", &text), "7");
}

#[test]
fn arithmetic_follows_its_precedence() {
    // `a * b - a % b / 2` is `(a * b) - ((a % b) / 2)`.
    let text = "fn f (a : Int) (b : Int) -> Int = a * b - a % b / 2\n\
                fn main () -> Int = f (11) (4)\n";
    assert_eq!(value("arithmetic", text), "43");
}

#[test]
fn a_negative_literal_and_a_negated_name_have_their_values() {
    // `m 4` is -4, and the literal -3 is added to it.
    let text = "fn m (a : Int) -> Int = -a\nfn main () -> Int = m(4) + -3\n";
    assert_eq!(value("negation", text), "-7");
}

// ----- Pipes and calls -----

#[test]
fn a_pipe_puts_the_piped_value_first() {
    let text = "fn sub2 (a : Int) (b : Int) -> Int = a - b\n\
                fn main () -> Int = 10 |> sub2(3)\n";
    assert_eq!(value("pipe_first", text), "7");
}

#[test]
fn a_pipe_through_several_stages_applies_them_in_order() {
    let text = "fn add (a : Int) (b : Int) -> Int = a + b\n\
                fn mul (a : Int) (b : Int) -> Int = a * b\n\
                fn chain (a : Int) -> Int = a |> add(1) |> mul(2)\n\
                fn main () -> Int = chain(3)\n";
    assert_eq!(value("pipe_chain", text), "8");
}

// ----- Records, constructors and the operands bound for them -----

#[test]
fn a_record_literal_written_out_of_order_has_its_fields_in_their_names() {
    let text = "type P { x : Int, y : Int }\n\
                fn main () -> Int = {\n  let p = P { y = 2, x = 1 }\n  p.x * 10 + p.y\n}\n";
    assert_eq!(value("record_order", text), "12");
}

#[test]
fn a_record_literal_written_out_of_order_evaluates_each_operand_once() {
    // Written out of order, the values are bound in the written order, once each: the program
    // allocates what the same record written in declared order allocates.
    let in_order = "type P { x : Int, y : Int }\n\
                    fn mk (n : Int) -> Int = n\n\
                    fn main () -> Int = {\n  let p = P { x = mk(1), y = mk(2) }\n  p.x + p.y\n}\n";
    let out_of_order = "type P { x : Int, y : Int }\n\
                        fn mk (n : Int) -> Int = n\n\
                        fn main () -> Int = {\n  let p = P { y = mk(2), x = mk(1) }\n  p.x + p.y\n}\n";
    assert_eq!(value("order_in", in_order), "3");
    assert_eq!(value("order_out", out_of_order), "3");
    assert_eq!(
        allocations("order_in_count", in_order),
        allocations("order_out_count", out_of_order)
    );
}

#[test]
fn a_read_of_a_call_result_evaluates_the_call_once() {
    // `xof (mk 3) == 3` reads the field of one value: it allocates what binding that value once does.
    let once = "type P { x : Int, y : Int }\n\
                fn mk (n : Int) -> P = P { x = n, y = n }\n\
                fn xof (p : view P) -> Int = p.x\n\
                fn main () -> Bool = {\n  let p = mk(3)\n  xof(p) == 3\n}\n";
    let inline = "type P { x : Int, y : Int }\n\
                  fn mk (n : Int) -> P = P { x = n, y = n }\n\
                  fn xof (p : view P) -> Int = p.x\n\
                  fn main () -> Bool = xof(mk(3)) == 3\n";
    assert_eq!(value("field_once", inline), "True");
    assert_eq!(
        allocations("field_once_count", inline),
        allocations("field_once_let", once)
    );
}

#[test]
fn a_pipe_into_a_function_value_runs() {
    let text = "fn main () -> Int = {\n\
  let inc = fn (x : Int) -> x + 1\n\
  let dbl = fn (x : Int) -> x * 2\n\
  5 |> inc |> dbl\n\
}\n";
    assert_eq!(value("pipe_fn_val", text), "12");
}

#[test]
fn a_pipe_into_a_function_value_with_extra_args_and_capture_runs() {
    let text = "fn add1 (x : Int) -> Int = x + 1\n\
fn main () -> Int = {\n\
  let base = 10\n\
  let f = fn (x : Int) (y : Int) -> x + y + base\n\
  5 |> add1 |> f 4\n\
}\n";
    assert_eq!(value("pipe_fn_cap", text), "20");
}
