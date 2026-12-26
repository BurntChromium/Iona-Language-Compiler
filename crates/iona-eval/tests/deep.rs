//! Deep inputs and deep values: none of them may overflow the Rust stack.

use iona_base::SourceMap;
use iona_core::read;
use iona_eval::{Options, Outcome, run};

fn outcome(text: &str) -> Outcome {
    let mut map = SourceMap::new();
    let file = map.add("deep.core", text).unwrap();
    let read = read(&mut map, &[file]);
    assert!(read.diagnostics.is_empty(), "{:?}", read.diagnostics);
    run(&read.program, Options::default())
}

#[test]
fn a_list_of_100_000_cells_is_built_and_printed_in_full() {
    let text = "(data List (Nil) (Cons (head Int) (tail List)))
(fn build ((n Int)) List
  (match (call eq (copy n) 0)
    ((True) (new Nil))
    ((False) (new Cons (copy n) (call build (call sub (copy n) 1))))))
(fn main () List (call build 100000))";
    let Outcome::Value(printed) = outcome(text) else {
        panic!("the program returns its list");
    };
    // The list is 100000, 99999, ..., 1, each cell in parentheses, then Nil.
    let mut expected = String::from("Nil");
    for n in 1..=100_000 {
        expected = format!("(Cons {n} {expected})");
    }
    // Compared whole, and not printed on failure, since the text is over a megabyte.
    assert!(
        printed == expected,
        "the printed list differs from the expected list"
    );
}

#[test]
fn an_expression_100_000_calls_deep_is_evaluated() {
    let depth = 100_000;
    let mut text = String::from("(fn main () Int ");
    for _ in 0..depth {
        text.push_str("(call add 1 ");
    }
    text.push('0');
    for _ in 0..depth {
        text.push(')');
    }
    text.push(')');
    assert!(matches!(outcome(&text), Outcome::Value(ref v) if v == "100000"));
}
