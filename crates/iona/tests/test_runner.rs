//! Tests of `iona test`, and of how `check` and `run` treat the tests of a file.

use std::path::PathBuf;
use std::process::Command;

/// Writes `source` to a file of its own under the test's temporary directory, and returns its path.
fn source_file(name: &str, source: &str) -> PathBuf {
    let path = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join(format!("{name}.iona"));
    std::fs::write(&path, source).unwrap();
    path
}

/// Runs the driver with `args`, and returns its exit code, standard output and standard error.
fn iona(args: &[&str]) -> (Option<i32>, String, String) {
    let out = Command::new(env!("CARGO_BIN_EXE_iona"))
        .args(args)
        .output()
        .unwrap();
    (
        out.status.code(),
        String::from_utf8(out.stdout).unwrap(),
        String::from_utf8(out.stderr).unwrap(),
    )
}

#[test]
fn every_test_runs_in_source_order_and_a_failure_shows_both_operands() {
    let path = source_file(
        "order",
        "fn double (x : Int) -> Int = x + x\n\
         fn main () -> Int = double 2\n\
         tests {\n\
           test \"doubles\" { double 2 == 4 }\n\
           test \"wrong\" { double 2 == 5 }\n\
           test \"ordered\" { 1 < 2 }\n\
         }\n",
    );
    let (code, out, _) = iona(&["test", path.to_str().unwrap()]);
    assert_eq!(code, Some(1), "{out}");
    let names: Vec<&str> = out
        .lines()
        .filter(|line| line.contains("test \""))
        .collect();
    assert_eq!(names.len(), 3, "{out}");
    assert!(names[0].ends_with("test \"doubles\" ... ok"), "{out}");
    assert!(names[1].ends_with("test \"wrong\" ... FAILED"), "{out}");
    assert!(names[2].ends_with("test \"ordered\" ... ok"), "{out}");
    assert!(out.contains("left = 4, right = 5"), "{out}");
    assert!(
        out.ends_with("test result: FAILED. 2 passed; 1 failed; 0 stopped; 0 bugs\n"),
        "{out}"
    );
}

#[test]
fn a_file_whose_tests_pass_exits_zero_and_needs_no_main() {
    let path = source_file("nomain", "tests {\n  test \"sum\" { 1 + 1 == 2 }\n}\n");
    let (code, out, err) = iona(&["test", path.to_str().unwrap()]);
    assert_eq!(code, Some(0), "{out}{err}");
    assert!(
        out.ends_with("test result: ok. 1 passed; 0 failed; 0 stopped; 0 bugs\n"),
        "{out}"
    );
}

#[test]
fn a_stopped_test_is_reported_and_the_others_still_run() {
    let path = source_file(
        "stops",
        "partial fn deep (n : Int) -> Int = deep (n + 1) + 1\n\
         fn main () -> Int = 0\n\
         tests {\n\
           test \"stops\" { deep 0 == 0 }\n\
           test \"after\" { 5 == 5 }\n\
         }\n",
    );
    let (code, out, _) = iona(&["test", path.to_str().unwrap()]);
    assert_eq!(code, Some(1), "{out}");
    assert!(out.contains("... STOPPED"), "{out}");
    assert!(out.contains("stack-depth-exceeded"), "{out}");
    assert!(out.contains("test \"after\" ... ok"), "{out}");
}

#[test]
fn a_test_is_checked_and_its_names_stay_inside_the_block() {
    let wrong_type = source_file("wrong_type", "tests {\n  test \"not bool\" { 3 }\n}\n");
    let (code, _, err) = iona(&["check", wrong_type.to_str().unwrap()]);
    assert_eq!(code, Some(1));
    assert!(err.contains("type-mismatch"), "{err}");

    let hidden = source_file(
        "hidden",
        "tests {\n  fn helper () -> Int = 3\n}\nfn outside () -> Int = helper ()\n",
    );
    let (code, _, err) = iona(&["check", hidden.to_str().unwrap()]);
    assert_eq!(code, Some(1));
    assert!(err.contains("unknown-name"), "{err}");
}

#[test]
fn run_ignores_the_tests_of_a_checked_program() {
    let path = source_file(
        "run_ignores",
        "fn main () -> Int = 4\ntests {\n  test \"fails\" { 1 == 2 }\n}\n",
    );
    let (code, out, err) = iona(&["run", path.to_str().unwrap()]);
    assert_eq!(code, Some(0), "{out}{err}");
    assert_eq!(out, "4\n");
}

#[test]
fn a_test_name_has_its_escapes_read() {
    let path = source_file(
        "escapes",
        "tests {\n  test \"say \\\"hi\\\"\" { 1 == 1 }\n}\n",
    );
    let (code, out, _) = iona(&["test", path.to_str().unwrap()]);
    assert_eq!(code, Some(0), "{out}");
    assert!(out.contains("test \"say \"hi\"\" ... ok"), "{out}");
}

#[test]
fn a_comparison_after_lets_sees_their_values_and_leaves_no_leak() {
    // The block's earlier items bind the operands: a comparison desugared alone used them before
    // their binders. Each heap local is live at the comparison and freed when the block ends.
    let path = source_file(
        "after_lets",
        "type P { n : Int }\n\
         type Pair { | Two Int Int }\n\
         fn mk (n : Int) -> P = P { n = n }\n\
         fn rd (p : view P) -> Int = p.n\n\
         fn first (q : Pair) -> Int = match q {\n\
           | Two a _ -> a\n\
         }\n\
         tests {\n\
           test \"several lets\" {\n\
             let a = 1\n\
             let b = a + 2\n\
             let c = b * 2\n\
             c == 6\n\
           }\n\
           test \"pattern let\" {\n\
             let Two x y = Two 1 2\n\
             x + y == 3\n\
           }\n\
           test \"outer lets\" {\n\
             let k = 5\n\
             let p = mk k\n\
             rd p == k\n\
           }\n\
           test \"heap local live\" {\n\
             let p = mk 7\n\
             let r = rd p\n\
             rd p == r\n\
           }\n\
           test \"nested block\" {\n\
             let a = 1\n\
             { let b = 2\n\
               a + b == 3 }\n\
           }\n\
           test \"fails with lets\" {\n\
             let p = mk 3\n\
             let q = mk 9\n\
             rd p + rd q < 10\n\
           }\n\
           test \"match on heap\" {\n\
             let q = Two 4 5\n\
             first q == 5\n\
           }\n\
         }\n",
    );
    let (code, out, err) = iona(&["test", path.to_str().unwrap()]);
    assert_eq!(code, Some(1), "{out}{err}");
    assert!(!out.contains("BUG") && !out.contains("leaked"), "{out}");
    assert!(out.contains("\"several lets\" ... ok"), "{out}");
    assert!(out.contains("\"pattern let\" ... ok"), "{out}");
    assert!(out.contains("\"outer lets\" ... ok"), "{out}");
    assert!(out.contains("\"heap local live\" ... ok"), "{out}");
    assert!(out.contains("\"nested block\" ... ok"), "{out}");
    assert!(out.contains("left = 12, right = 10"), "{out}");
    assert!(out.contains("left = 4, right = 5"), "{out}");
}
