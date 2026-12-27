//! The type with no values (`Never`, roadmap item 14, the unconstrained type parameter): a type
//! parameter that nothing constrains is `Never`, so a value with an unfixed type argument checks and
//! runs. Each program here states its result, and no object is left alive.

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

fn outcome(name: &str, text: &str) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("iona-never-{}-{name}", std::process::id()));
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

const LIST: &str = "type L[A] {\n  | Nil\n  | Cons A L[A]\n  pub fn len (self : view Self) -> Int = match self {\n    | Nil -> 0\n    | Cons h t -> 1 + t.len\n  }\n}\n";

#[test]
fn a_method_on_an_empty_list_of_unconstrained_elements_runs() {
    let text = format!("{LIST}fn main () -> Int = Nil.len\n");
    assert_eq!(run_value("nil_len", &text), "0");
}

#[test]
fn a_none_that_is_matched_is_accepted() {
    let text = "fn main () -> Int = match None {\n  | Some x -> 1\n  | None -> 7\n}\n";
    assert_eq!(run_value("none_matched", text), "7");
}

#[test]
fn a_none_passed_on_to_a_generic_function_runs() {
    let text = "fn pass[A] (o : Option[A]) -> Option[A] = o\n\
                fn main () -> Int = match pass None {\n  | Some x -> 1\n  | None -> 8\n}\n";
    assert_eq!(run_value("none_passed", text), "8");
}

#[test]
fn a_result_whose_error_type_never_appears_runs() {
    let text = "fn main () -> Int = {\n  let r = Ok 3\n  match r {\n    | Ok x -> x\n    | Err e -> 0\n  }\n}\n";
    assert_eq!(run_value("result_ok", text), "3");
}

#[test]
fn nested_empty_constructors_run() {
    let text =
        format!("{LIST}fn main () -> Int = (Cons Nil Nil).len + (Cons (Cons Nil Nil) Nil).len\n");
    assert_eq!(run_value("nested", &text), "2");
}

#[test]
fn a_branch_that_binds_a_never_value_is_type_correct_and_never_runs() {
    // `Cons h t` binds an element of type `Never` in a `List[Never]`; that arm is never taken.
    let text = format!(
        "{LIST}fn first_or[A] (xs : L[A]) (d : Int) -> Int = match xs {{\n  | Nil -> d\n  | Cons h t -> 100\n}}\n\
         fn main () -> Int = first_or Nil 5\n"
    );
    assert_eq!(run_value("never_arm", &text), "5");
}

#[test]
fn an_explicit_never_is_written_and_used() {
    let text = "fn ok_only () -> Result[Int, Never] = Ok 5\n\
                fn never_arm (x : Never) -> Int = match x {\n  | _ -> 3\n}\n\
                fn main () -> Int = match ok_only () {\n  | Ok v -> v\n  | Err e -> never_arm e\n}\n";
    assert_eq!(run_value("explicit", text), "5");
}

#[test]
fn a_value_of_never_can_be_copied_and_dropped() {
    let text = "fn twice (x : Never) -> Int = {\n  let a = x\n  let b = x\n  2\n}\n\
                fn main () -> Int = match Some None {\n  | Some v -> 1\n  | None -> 0\n}\n";
    assert_eq!(run_value("copy_drop", text), "1");
}

#[test]
fn a_private_function_with_an_unconstrained_result_runs() {
    let text = "fn make () = None\nfn main () -> Int = match make () {\n  | Some x -> 0\n  | None -> 9\n}\n";
    assert_eq!(run_value("private_result", text), "9");
}

#[test]
fn a_generic_function_called_on_unconstrained_arguments_runs() {
    let text = format!(
        "{LIST}fn len_of[A] (xs : L[A]) -> Int = xs.len\n\
         fn main () -> Int = len_of (Cons None Nil) + len_of Nil\n"
    );
    assert_eq!(run_value("generic_call", &text), "1");
}
