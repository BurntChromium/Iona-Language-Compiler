//! The generators produce the programs they describe: each one reads, runs or fails as its
//! case says, at a small size.

use iona::pipeline::Ran;
use iona_bench::{check_ownership, programs, read_text, run_program};

fn codes(read: &iona_core::Read) -> Vec<&'static str> {
    read.diagnostics.iter().map(|d| d.code.name()).collect()
}

/// Runs a program's `main` on the VM, after the ownership check it needs.
fn run_checked(text: &str) -> Result<Ran, iona::pipeline::Failure> {
    let (map, mut read) = read_text(text);
    assert!(read.diagnostics.is_empty(), "{:?}", codes(&read));
    assert!(check_ownership(&mut read.program).is_empty());
    run_program(&map, &read.program)
}

#[test]
fn many_small_functions_sum_their_results() {
    // f_i(i) = 2i, summed over i in 0..50.
    let expected: i64 = (0..50).map(|i| 2 * i).sum();
    assert!(matches!(
        run_checked(&programs::many_small_functions(50)),
        Ok(Ran::Value { ref text, .. }) if *text == expected.to_string()
    ));
}

#[test]
fn deep_nesting_adds_one_per_call() {
    assert!(matches!(
        run_checked(&programs::deep_nesting(500)),
        Ok(Ran::Value { ref text, .. }) if text == "500"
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
    // The list holds 300, 299, ..., 1.
    assert!(matches!(
        run_checked(&programs::owned_list(300)),
        Ok(Ran::Value { ref text, .. }) if text == "45150"
    ));
}

#[test]
fn wide_reference_join_takes_the_last_arm() {
    // Past the origin cap the join's origins merge; the value is still the last arm's local.
    assert!(matches!(
        run_checked(&programs::wide_reference_join(20)),
        Ok(Ran::Value { ref text, .. }) if text == "19"
    ));
}

/// The surface generator's program checks cleanly, and runs to the value of its one chain of calls.
/// Each call checks its branch and passes the value on, so the value depends on every function.
#[test]
fn the_surface_mixed_program_checks_and_runs() {
    for n in [1usize, 3, 40] {
        let dir = std::env::temp_dir().join(format!("iona-mixed-{}-{n}", std::process::id()));
        std::fs::create_dir_all(&dir).expect("a writable temporary directory");
        let path = dir.join("mixed.iona");
        std::fs::write(&path, iona_bench::surface::mixed(n)).expect("the program is written");
        let mut map = iona_base::SourceMap::new();
        let read = iona::pipeline::load_program(&mut map, &path).expect("the file reads");
        let _ = std::fs::remove_dir_all(&dir);
        assert!(
            read.diagnostics.is_empty() && read.bugs.is_empty(),
            "size {n}: {:?}",
            codes(&read)
        );
        assert!(matches!(
            iona::pipeline::run_main(&read.program, &map, &iona_vm::Limits::default()),
            Ok(Ran::Value { .. })
        ));
    }
}
