//! The verifier's checks of the type table and of entry results: references are in range, each
//! data type is all-nullary or all heap, a layout fits its fields, and a pointer map is exactly
//! the heap fields. Each rejection is checked by its problem, at the descriptor it concerns.

use iona_bc::asm::assemble;
use iona_bc::unit::{DescTy, Unit};
use iona_bc::verify::{Location, Problem, verify};

/// A unit with a heap type `T` and a tag type `Color`, and a function returning one word.
const VALID: &str = r#"
layout box 24 8 ptrs 8
layout flat 16 8
layout leaf 8 8
type T
type Color
ctor T Leaf leaf
ctor T Node box left : T value : int
ctor Color Red -
ctor Color Blue -
entry main main -> int
fn main() -> 1 regs 1
  loadi r0, 0
  ret r0, 1
end
"#;

fn problem_of(text: &str) -> Problem {
    let unit = assemble(text).expect("the test text assembles");
    verify(unit).expect_err("the unit must be rejected").problem
}

fn problem_of_unit(unit: Unit) -> (Location, Problem) {
    let error = verify(unit).expect_err("the unit must be rejected");
    (error.at, error.problem)
}

#[test]
fn the_valid_unit_verifies() {
    let unit = assemble(VALID).expect("assembles");
    verify(unit).expect("verifies");
}

#[test]
fn a_data_type_that_mixes_nullary_and_heap_constructors_is_rejected() {
    let text = "
layout box 16 8
type T
ctor T A -
ctor T B box
fn main() -> 0 regs 1
  ret r0, 0
end
";
    assert!(matches!(problem_of(text), Problem::Descriptor(_)));
}

#[test]
fn a_nullary_constructor_with_fields_is_rejected() {
    let text = "
type Color
ctor Color Red - weight : int
fn main() -> 0 regs 1
  ret r0, 0
end
";
    assert!(matches!(problem_of(text), Problem::Descriptor(_)));
}

#[test]
fn a_layout_too_small_for_its_fields_is_rejected() {
    let text = "
layout small 8 8
type T
ctor T C small a : int b : int
fn main() -> 0 regs 1
  ret r0, 0
end
";
    assert!(matches!(problem_of(text), Problem::Descriptor(_)));
}

#[test]
fn a_pointer_map_missing_a_heap_field_is_rejected() {
    let text = "
layout flat 16 8
type T
ctor T C flat child : T
fn main() -> 0 regs 1
  ret r0, 0
end
";
    assert!(matches!(problem_of(text), Problem::Descriptor(_)));
}

#[test]
fn a_pointer_word_under_a_scalar_field_is_rejected() {
    let text = "
layout flat 16 8 ptrs 8
type T
ctor T C flat count : int
fn main() -> 0 regs 1
  ret r0, 0
end
";
    assert!(matches!(problem_of(text), Problem::Descriptor(_)));
}

#[test]
fn a_printed_entry_result_must_be_a_single_word() {
    let text = "
entry main main -> int
fn main() -> 2 regs 2
  loadi r0, 1
  loadi r1, 2
  ret r0, 2
end
";
    assert!(matches!(
        problem_of(text),
        Problem::Arity {
            what: "entry result",
            expected: 1,
            found: 2
        }
    ));
}

#[test]
fn a_field_naming_an_undeclared_type_is_an_assembly_error() {
    let text = "
type T
ctor T C x : Missing
";
    assert!(assemble(text).is_err());
}

#[test]
fn a_field_type_outside_the_table_is_rejected() {
    let mut unit = assemble(VALID).expect("assembles");
    unit.types[0].constructors[1].fields[0].ty = DescTy::Data(99);
    let (at, problem) = problem_of_unit(unit);
    assert_eq!(at, Location::Descriptor(0));
    assert!(matches!(
        problem,
        Problem::Reference {
            what: "type",
            index: 99,
            ..
        }
    ));
}

#[test]
fn a_constructor_layout_outside_the_layouts_is_rejected() {
    let mut unit = assemble(VALID).expect("assembles");
    unit.types[0].constructors[1].layout = Some(99);
    let (at, problem) = problem_of_unit(unit);
    assert_eq!(at, Location::Descriptor(0));
    assert!(matches!(
        problem,
        Problem::Reference {
            what: "layout",
            index: 99,
            ..
        }
    ));
}

#[test]
fn an_entry_result_outside_the_table_is_rejected() {
    let mut unit = assemble(VALID).expect("assembles");
    unit.entries[0].result = Some(DescTy::Data(7));
    let (at, problem) = problem_of_unit(unit);
    assert_eq!(at, Location::Entry(0));
    assert!(matches!(
        problem,
        Problem::Reference {
            what: "type",
            index: 7,
            ..
        }
    ));
}
