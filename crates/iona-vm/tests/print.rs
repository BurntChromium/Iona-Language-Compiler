//! Printing a returned value from the unit alone: a unit is assembled, encoded to bytes, decoded,
//! loaded and run, and its result is printed from its type descriptors. Nothing else is given to
//! the printer, so the text is what the unit itself says.

use iona_bc::asm::assemble;
use iona_bc::codec::{decode, encode};
use iona_vm::{Limits, Outcome, load, render, run_consuming};

/// The layouts and data types every test uses: a tree, a tag type, a pair holding a tag, and a
/// list. A test adds its own entries and functions.
const TYPES: &str = r#"
module printing
layout leaf 8 8
layout node 32 8 ptrs 8 24
layout pair 24 8
layout nil 8 8
layout cons 24 8 ptrs 16

type Tree
type Color
type Pair
type List
ctor Tree Leaf leaf
ctor Tree Node node left : Tree value : int right : Tree
ctor Color Red -
ctor Color Green -
ctor Color Blue -
ctor Pair Pair pair first : int second : Color
ctor List Nil nil
ctor List Cons cons head : int tail : List
"#;

/// Runs the entry `entry` of the unit text, printing its result from the decoded unit.
fn print_entry(text: &str, entry: &str) -> String {
    let unit = assemble(text).expect("the unit assembles");
    let bytes = encode(&unit);
    let unit = decode(&bytes).expect("the unit decodes");
    let program = load(unit).expect("the unit loads");
    let result = program
        .verified
        .unit
        .entries
        .iter()
        .find(|e| e.name == entry)
        .unwrap_or_else(|| panic!("no entry {entry}"))
        .result
        .expect("the entry has a printed result");
    let (run, text) = run_consuming(&program, entry, &[], &Limits::default(), |heap, words| {
        let mut out = String::new();
        render(&program.verified.unit, heap, words, result, &mut out).map(|()| out)
    })
    .expect("the entry runs");
    assert!(
        matches!(run.outcome, Outcome::Returned(_)),
        "the entry returns: {:?}",
        run.outcome
    );
    assert!(run.leaks.is_empty(), "printing frees the result");
    text.expect("the value is printed").expect("it prints")
}

#[test]
fn nested_data_prints_from_the_unit() {
    let text = format!(
        "{TYPES}
entry tree_value build_tree -> Tree

fn leaf_value() -> 1 regs 3
  alloc r0, leaf
  loadi r1, 0
  st64 r0[0], r1
  ret r0, 1
end

fn node(l, v, r) -> 1 regs 6
  alloc r3, node
  loadi r4, 1
  st64 r3[0], r4
  st64 r3[1], r0
  st64 r3[2], r1
  st64 r3[3], r2
  ret r3, 1
end

fn inner() -> 1 regs 8
  call r0, leaf_value
  loadi r1, 15
  call r2, leaf_value
  call r0, node
  ret r0, 1
end

fn build_tree() -> 1 regs 8
  call r0, leaf_value
  loadi r1, 11
  call r2, inner
  call r0, node
  ret r0, 1
end
"
    );
    assert_eq!(
        print_entry(&text, "tree_value"),
        "(Node Leaf 5 (Node Leaf 7 Leaf))"
    );
}

#[test]
fn a_tag_type_prints_its_constructor() {
    let text = format!(
        "{TYPES}
entry blue_value blue -> Color

fn blue() -> 1 regs 1
  loadi r0, 2
  ret r0, 1
end
"
    );
    assert_eq!(print_entry(&text, "blue_value"), "Blue");
}

#[test]
fn a_heap_object_with_a_tag_field_prints_both() {
    let text = format!(
        "{TYPES}
entry pair_value make_pair -> Pair

fn make_pair() -> 1 regs 3
  alloc r0, pair
  loadi r1, 0
  st64 r0[0], r1
  loadi r1, 85
  st64 r0[1], r1
  loadi r1, 2
  st64 r0[2], r1
  ret r0, 1
end
"
    );
    assert_eq!(print_entry(&text, "pair_value"), "(Pair 42 Blue)");
}

#[test]
fn an_integer_and_a_reference_print_as_themselves() {
    let text = format!(
        "{TYPES}
entry int_value minus_five -> int
entry ref_value null_ref -> ref

fn minus_five() -> 1 regs 1
  loadi r0, -9
  ret r0, 1
end

fn null_ref() -> 1 regs 1
  loadi r0, 0
  ret r0, 1
end
"
    );
    assert_eq!(print_entry(&text, "int_value"), "-5");
    assert_eq!(print_entry(&text, "ref_value"), "&?");
}

#[test]
fn a_long_list_prints_from_the_encoded_unit() {
    // The list is built by a tail-recursive loop, so no frame grows with its length, and the
    // printer must walk it without recursing.
    const COUNT: usize = 100_000;
    const TAGGED_COUNT: usize = COUNT * 2 + 1;
    let text = format!(
        "{TYPES}
entry list_value make_list -> List

fn nil_value() -> 1 regs 2
  alloc r0, nil
  loadi r1, 0
  st64 r0[0], r1
  ret r0, 1
end

fn build(n, acc) -> 1 regs 5
  loadi r2, 1
  eq r3, n, r2
  jf r3, step
  ret acc, 1
step:
  alloc r2, cons
  loadi r3, 1
  st64 r2[0], r3
  st64 r2[1], n
  st64 r2[2], acc
  addi r3, n, -2
  mov r0, r3
  mov r1, r2
  tail r0, build
end

fn make_list() -> 1 regs 4
  loadi r0, {TAGGED_COUNT}
  call r1, nil_value
  call r0, build
  ret r0, 1
end
"
    );
    let mut expected = String::new();
    for k in 1..=COUNT {
        expected.push_str(&format!("(Cons {k} "));
    }
    expected.push_str("Nil");
    expected.push_str(&")".repeat(COUNT));
    assert_eq!(print_entry(&text, "list_value"), expected);
}
