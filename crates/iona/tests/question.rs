//! The postfix `?` on `Result` (roadmap item 14): `e?` gives the `Ok` value, or leaves the function
//! with its `Err`. The cases run from any expression position, hold owned values across the exit,
//! and check that the exit drops each value once and that no object is left alive.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// Runs a program text: it must check cleanly, run to a value, and leave no object alive. Returns
/// the printed value. Panics with the stage that refused it otherwise.
fn run_value(name: &str, text: &str) -> String {
    match outcome(name, text) {
        Ok(value) => value,
        Err(message) => panic!("{name}: {message}\n{text}"),
    }
}

/// Checks a program text and returns the codes of its errors, for a program that must be refused.
fn refused(name: &str, text: &str) -> Vec<String> {
    let dir = std::env::temp_dir().join(format!("iona-question-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a scratch directory");
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).expect("a scratch file");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path);
    let _ = std::fs::remove_dir_all(&dir);
    let read = read.expect("the program is read");
    read.diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect()
}

fn outcome(name: &str, text: &str) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("iona-question-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).map_err(|e| e.to_string())?;
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).map_err(|e| e.to_string());
    let _ = std::fs::remove_dir_all(&dir);
    let read = read?;
    if !read.bugs.is_empty() {
        return Err(format!("a compiler bug while checking: {:?}", read.bugs));
    }
    let errors: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    if !errors.is_empty() {
        return Err(format!("rejected: {errors:?}"));
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            if run.leaks.is_empty() {
                Ok(text)
            } else {
                Err(format!("{} objects left alive", run.leaks.len()))
            }
        }
        Ok(Ran::Stop { name, .. }) => Err(format!("stopped: {name}")),
        Err(Failure::Bug(message)) => Err(format!("bug: {message}")),
        Err(Failure::Fault(message)) => Err(format!("fault: {message}")),
        Err(Failure::Unsupported { what, .. }) => Err(format!("unsupported: {what}")),
    }
}

const LIST: &str = "type L {\n  | Nil\n  | Cons Int L\n}\n\
fn len (xs : L) -> Int = match xs {\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}\n\
fn check (n : Int) -> Result[Int, Int] = if n == 0 { Err 99 } else { Ok n }\n\
fn wrap (xs : L) (n : Int) -> Result[L, Int] = if n == 0 { Err 5 } else { Ok (Cons n xs) }\n\
fn pair (a : L) (b : Int) -> Int = len a + b\n\
fn show (r : Result[Int, Int]) -> Int = match r {\n  | Ok v -> v\n  | Err e -> 0 - e\n}\n";

/// A program over `LIST` and the given functions, whose `main` sums `show` of each call in `calls`.
fn program(functions: &str, calls: &[&str]) -> String {
    let sum = calls
        .iter()
        .map(|c| format!("show ({c})"))
        .collect::<Vec<_>>()
        .join(" + ");
    format!("{LIST}{functions}fn main () -> Int = {sum}\n")
}

#[test]
fn ok_and_err_pass_through_a_question() {
    let text = program(
        "fn half (n : Int) -> Result[Int, Int] = if n == 0 { Err 1 } else { Ok (n / 2) }\n\
         fn twice (n : Int) -> Result[Int, Int] = {\n  let h = half n?\n  Ok (h + h)\n}\n",
        &["twice 8", "twice 0"],
    );
    assert_eq!(run_value("pass_through", &text), "7");
}

#[test]
fn a_question_in_an_argument_position_holds_the_pending_owned_argument() {
    let text = program(
        "fn f (n : Int) -> Result[Int, Int] = Ok (pair (Cons 1 (Cons 2 Nil)) (check n?))\n",
        &["f 4", "f 0"],
    );
    // 2 + 4 = 6, then the error 99 is shown as -99.
    assert_eq!(run_value("pending_argument", &text), "-93");
}

#[test]
fn a_value_moved_before_the_question_is_not_dropped_twice() {
    let text = program(
        "fn f (n : Int) -> Result[Int, Int] = {\n  let xs = Cons 1 (Cons 2 Nil)\n  let ys = xs\n  let k = check n?\n  Ok (len ys + k)\n}\n",
        &["f 3", "f 0"],
    );
    assert_eq!(run_value("moved_before", &text), "-94");
}

#[test]
fn a_value_consumed_only_after_the_question_is_dropped_on_the_exit_path() {
    let text = program(
        "fn f (n : Int) -> Result[Int, Int] = {\n  let xs = Cons 1 (Cons 2 Nil)\n  let k = check n?\n  Ok (len xs + k)\n}\n",
        &["f 3", "f 0"],
    );
    assert_eq!(run_value("consumed_after", &text), "-94");
}

#[test]
fn nested_questions_leave_from_the_inner_and_the_outer_position() {
    let text = program(
        "fn nested (n : Int) -> Result[Int, Int] = Ok (check (check n?)?)\n",
        &["nested 2", "nested 0"],
    );
    assert_eq!(run_value("nested", &text), "-97");
}

#[test]
fn a_question_in_a_match_arm_and_a_branch() {
    let text = program(
        "fn in_arm (n : Int) -> Result[Int, Int] = match n {\n  | 1 -> Ok (check n?)\n  | _ -> Ok 7\n}\n\
         fn in_branch (n : Int) -> Result[Int, Int] = if n > 100 { Ok (check n?) } else { Ok 0 }\n",
        &["in_arm 1", "in_arm 0", "in_branch 200", "in_branch 5"],
    );
    assert_eq!(run_value("arm_and_branch", &text), "208");
}

#[test]
fn a_question_at_a_pipe_stage_applies_to_the_stage_call() {
    let text = program(
        "fn stage (n : Int) -> Result[Int, Int] = Ok (n |> check?)\n",
        &["stage 0", "stage 9"],
    );
    assert_eq!(run_value("pipe_stage", &text), "-90");
}

#[test]
fn owned_results_are_unwrapped_and_leak_free_on_both_paths() {
    let text = program(
        "fn owned (n : Int) -> Result[Int, Int] = {\n  let w = wrap (Cons 9 Nil) n?\n  match w {\n    | Cons h t -> Ok (h + len t)\n    | Nil -> Ok 0\n  }\n}\n\
         fn lst (n : Int) -> Result[L, Int] = {\n  let v = wrap Nil n?\n  Ok v\n}\n\
         fn back (n : Int) -> Result[Int, Int] = match lst n {\n  | Ok v -> Ok (len v)\n  | Err e -> Err e\n}\n",
        &["owned 3", "owned 0", "back 2", "back 0"],
    );
    assert_eq!(run_value("owned_both_paths", &text), "-5");
}

#[test]
fn a_question_in_a_tail_call_argument_keeps_the_recursion() {
    let text = format!(
        "{LIST}fn sum (xs : L) (acc : Int) -> Result[Int, Int] = match xs {{\n  | Nil -> Ok acc\n  | Cons h t -> sum t (acc + check h?)\n}}\n\
         fn main () -> Int = show (sum (Cons 1 (Cons 2 (Cons 3 Nil))) 0) + show (sum (Cons 4 (Cons 0 Nil)) 0)\n"
    );
    // 1 + 2 + 3 = 6; the zero element is the error 99, shown as -99.
    assert_eq!(run_value("tail_argument", &text), "-93");
}

#[test]
fn a_question_on_a_local_result_moves_it_and_leaves_no_object_alive() {
    let text = program(
        "fn f (n : Int) -> Result[Int, Int] = {\n  let keep = Cons 1 Nil\n  let inner = wrap (Cons 2 Nil) n\n  let q = inner?\n  Ok (len q + len keep)\n}\n",
        &["f 1", "f 0"],
    );
    assert_eq!(run_value("local_result", &text), "-2");
}

#[test]
fn a_question_refused_on_an_option_and_in_a_function_that_is_not_a_result() {
    let option = "fn f (o : Option[Int]) -> Result[Int, Int] = Ok (o?)\n\
                  fn main () -> Int = 0\n";
    assert!(!refused("option", option).is_empty());
    let plain = "fn check (n : Int) -> Result[Int, Int] = Ok n\n\
                 fn f (n : Int) -> Int = check n?\n\
                 fn main () -> Int = f 1\n";
    assert!(!refused("plain", plain).is_empty());
}

#[test]
fn a_question_on_a_view_parameter_matches_by_reference() {
    let text = program(
        "fn peek (r : view Result[Int, Int]) -> Result[Int, Int] = {\n  let v = r?\n  Ok (v + 1)\n}\n\
         fn scrut_owned (n : Int) -> Result[Int, Int] = match wrap_it (Cons 1 Nil) n {\n  | Ok x -> Ok (len x + 1)\n  | Err e -> Err e\n}\n\
         fn wrap_it (xs : L) (n : Int) -> Result[L, Int] = if n == 0 { Err 7 } else { Ok (Cons n xs) }\n\
         fn consume_then (xs : L) (n : Int) -> Result[Int, Int] = {\n  let m = len xs\n  let k = check n?\n  Ok (m + k)\n}\n",
        &[
            "peek (Ok 4)",
            "peek (Err 3)",
            "consume_then (Cons 1 Nil) 5",
            "consume_then (Cons 2 (Cons 3 Nil)) 0",
            "scrut_owned 2",
            "scrut_owned 0",
        ],
    );
    assert_eq!(run_value("view_parameter", &text), "-95");
}

#[test]
fn an_exit_does_not_drop_a_local_declared_after_it() {
    // `b` is declared after the exit, and the exit's chain releases every owned local of the body:
    // on the exit path `b` was never bound, so it holds nothing and is not dropped. In `g`, the
    // local `d` is bound only on the other branch, so the exit of the first branch leaves it alone.
    let text = program(
        "fn f (n : Int) -> Result[Int, Int] = {\n  let a = Cons 1 Nil\n  let k = check n?\n  \
         let b = Cons k (Cons 2 Nil)\n  Ok (len a + len b)\n}\n\
         fn g (n : Int) -> Result[Int, Int] = if n > 0 {\n  let c = Cons 3 Nil\n  \
         Ok (len c + check (n - 3)?)\n} else {\n  let d = Cons 5 Nil\n  Ok (len d)\n}\n",
        &["f 4", "f 0", "g 3", "g 0"],
    );
    // f 4 = 1 + 2 = 3, f 0 = -99, g 3 = -99, g 0 = 1.
    assert_eq!(run_value("later_local", &text), "-194");
}
