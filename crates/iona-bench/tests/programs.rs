//! The generators produce the programs they describe: each one reads, runs or fails as its
//! case says, at a small size.

use iona_bench::{programs, read_text, run_program};
use iona_eval::Outcome;

fn codes(read: &iona_core::Read) -> Vec<&'static str> {
    read.diagnostics.iter().map(|d| d.code.name()).collect()
}

#[test]
fn many_small_functions_sum_their_results() {
    let (_, read) = read_text(&programs::many_small_functions(50));
    assert!(read.diagnostics.is_empty(), "{:?}", codes(&read));
    // f_i(i) = 2i, summed over i in 0..50.
    let expected: i64 = (0..50).map(|i| 2 * i).sum();
    assert!(matches!(
        run_program(&read.program),
        Outcome::Value(ref v) if *v == expected.to_string()
    ));
}

#[test]
fn deep_nesting_adds_one_per_call() {
    let (_, read) = read_text(&programs::deep_nesting(500));
    assert!(read.diagnostics.is_empty(), "{:?}", codes(&read));
    assert!(matches!(
        run_program(&read.program),
        Outcome::Value(ref v) if v == "500"
    ));
}

#[test]
fn wide_declarations_report_each_wrong_call() {
    let (_, read) = read_text(&programs::wide_declarations(30));
    let wrong = codes(&read)
        .iter()
        .filter(|code| **code == "wrong-argument-count")
        .count();
    assert_eq!(wrong, 30, "{:?}", codes(&read));
    assert_eq!(read.diagnostics.len(), 30);
}

#[test]
fn long_line_errors_are_all_on_one_line() {
    let text = programs::long_line_errors(40);
    assert_eq!(text.trim_end().lines().count(), 1);
    let (_, read) = read_text(&text);
    assert_eq!(codes(&read), vec!["unknown-name"; 40]);
}

#[test]
fn owned_list_sums_its_cells() {
    let (_, read) = read_text(&programs::owned_list(300));
    assert!(read.diagnostics.is_empty(), "{:?}", codes(&read));
    // The list holds 300, 299, ..., 1.
    assert!(matches!(
        run_program(&read.program),
        Outcome::Value(ref v) if v == "45150"
    ));
}
