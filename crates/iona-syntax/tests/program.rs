//! The example program of the implementation document parses without diagnostics.

mod common;

use common::{check, well_formed};

const PROGRAM: &str = include_str!("data/program.iona");

#[test]
fn the_example_program_parses_cleanly() {
    let checked = check(PROGRAM);
    assert_eq!(checked.diagnostics(), Vec::<String>::new());
    assert!(well_formed(&checked.parsed.tree));
}
