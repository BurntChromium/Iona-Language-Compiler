//! Error unions `A | B` (roadmap item 14): a member value is widened to the union by `?` and by a
//! constructor in a union position, and a match on the union names member constructors. Each
//! program states its result, and no object is left alive.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// Checks a program text: its error diagnostics, as code names and the 1-based line each starts on.
fn errors_of(name: &str, text: &str) -> Result<Vec<(String, u32)>, String> {
    let dir = std::env::temp_dir().join(format!("iona-error-union-{}-{name}", std::process::id()));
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
    Ok(read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| {
            let at = d.primary.as_ref().map_or(0, |label| {
                let span = label.span;
                map.line_col(span.file, span.start).line
            });
            (d.code.name().to_owned(), at)
        })
        .collect())
}

/// Runs a program text: it must check cleanly, run to a value, and leave no object alive. Returns
/// the printed value. Panics with the stage that refused it otherwise.
fn run_value(name: &str, text: &str) -> String {
    match outcome(name, text) {
        Ok(value) => value,
        Err(message) => panic!("{name}: {message}\n{text}"),
    }
}

fn outcome(name: &str, text: &str) -> Result<String, String> {
    let errors = errors_of(name, text)?;
    if !errors.is_empty() {
        return Err(format!("refused: {errors:?}"));
    }
    let dir = std::env::temp_dir().join(format!(
        "iona-error-union-run-{}-{name}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).map_err(|e| e.to_string())?;
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).map_err(|e| e.to_string());
    let _ = std::fs::remove_dir_all(&dir);
    let read = read?;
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

/// The 1-based line of the first line of `text` that holds `needle`.
fn line_of(text: &str, needle: &str) -> u32 {
    let at = text
        .lines()
        .position(|l| l.contains(needle))
        .expect("the needle is in the text");
    at as u32 + 1
}

/// Two error types, one with a field and one of tags only, and functions that fail with them.
const ERRS: &str = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
type ParseError {\n  | BadDigit\n  | Empty\n}\n\
fn open (n : Int) -> Result[Int, IoError] = if n == 0 { Err NotFound } else { Ok n }\n\
fn parse (n : Int) -> Result[Int, ParseError] = if n == 0 { Err Empty } else { Ok n }\n\
fn both (n : Int) -> Result[Int, IoError | ParseError] = {\n  let a = open n?\n  let b = parse a?\n  Ok b\n}\n";

#[test]
fn a_question_widens_a_member_and_the_success_path_runs() {
    let text =
        format!("{ERRS}fn main () -> Int = match both 3 {{\n  | Ok v -> v\n  | Err e -> 0\n}}\n");
    assert_eq!(run_value("question_ok", &text), "3");
}

#[test]
fn a_widened_member_is_matched_by_its_constructor() {
    let text = format!(
        "{ERRS}fn main () -> Int = match both 0 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("widened_ctor", &text), "1");
}

#[test]
fn a_tag_only_member_widens_into_a_union_with_fields() {
    let text = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
type ParseError {\n  | BadDigit\n  | Empty\n}\n\
fn parsed (n : Int) -> Result[Int, ParseError] = if n == 0 { Err Empty } else { Ok n }\n\
fn gate (n : Int) -> Result[Int, IoError | ParseError] = {\n  let a = parsed n?\n  Ok a\n}\n\
fn main () -> Int = match gate 0 {\n  | Ok v -> v\n  | Err Empty -> 5\n  | Err e -> 0\n}\n";
    assert_eq!(run_value("tag_only", text), "5");
}

#[test]
fn a_constructor_in_a_union_position_widens_its_member() {
    let text = format!(
        "{ERRS}fn direct (n : Int) -> Result[Int, IoError | ParseError] = if n == 0 {{ Err BadDigit }} else {{ Ok n }}\n\
         fn main () -> Int = match direct 0 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err BadDigit -> 2\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("ctor_position", &text), "2");
}

#[test]
fn a_member_with_a_field_keeps_its_field_when_widened() {
    let text = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
type ParseError {\n  | BadDigit\n  | Empty\n}\n\
fn deny (n : Int) -> Result[Int, IoError] = Err (Denied n)\n\
fn gate (n : Int) -> Result[Int, IoError | ParseError] = {\n  let a = deny n?\n  Ok a\n}\n\
fn main () -> Int = match gate 7 {\n  | Ok v -> v\n  | Err (Denied k) -> k\n  | Err e -> 0\n}\n";
    assert_eq!(run_value("field_kept", text), "7");
}

#[test]
fn a_union_with_the_same_member_twice_is_that_member() {
    let text = "type IoError {\n  | NotFound\n  | Denied Int\n}\n\
fn same (n : Int) -> Result[Int, IoError | IoError] = Err NotFound\n\
fn main () -> Int = match same 0 {\n  | Ok v -> v\n  | Err NotFound -> 4\n  | Err (Denied k) -> 0\n}\n";
    assert_eq!(run_value("idempotent", text), "4");
}

#[test]
fn the_order_of_union_members_does_not_matter() {
    let text = format!(
        "{ERRS}fn flipped (n : Int) -> Result[Int, ParseError | IoError] = {{\n  let a = open n?\n  Ok a\n}}\n\
         fn main () -> Int = match flipped 0 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("commutative", &text), "1");
}

#[test]
fn a_match_on_a_union_must_name_every_member() {
    let text = format!(
        "{ERRS}fn main () -> Int = match both 3 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n}}\n"
    );
    let errors = errors_of("missing_member", &text).expect("the program is read");
    assert_eq!(
        errors,
        vec![(
            "non-exhaustive-match".to_owned(),
            line_of(&text, "match both 3")
        )]
    );
}

#[test]
fn a_union_in_a_field_is_refused() {
    let text =
        format!("{ERRS}type Holder {{\n  x : IoError | ParseError\n}}\nfn main () -> Int = 0\n");
    let errors = errors_of("field", &text).expect("the program is read");
    assert!(
        errors.contains(&("type-mismatch".to_owned(), line_of(&text, "x : IoError"))),
        "got {errors:?}"
    );
}

#[test]
fn a_union_in_an_alias_is_refused() {
    let text = format!(
        "{ERRS}type Errs = IoError | ParseError\nfn bad (n : Int) -> Result[Int, Errs] = Err NotFound\nfn main () -> Int = 0\n"
    );
    let errors = errors_of("alias", &text).expect("the program is read");
    assert!(
        errors.contains(&("type-mismatch".to_owned(), line_of(&text, "type Errs"))),
        "got {errors:?}"
    );
}

#[test]
fn a_union_as_a_type_argument_is_refused() {
    let text = format!(
        "{ERRS}fn bad (x : Option[IoError | ParseError]) -> Int = 0\nfn main () -> Int = 0\n"
    );
    let errors = errors_of("type_argument", &text).expect("the program is read");
    assert!(
        errors.contains(&("type-mismatch".to_owned(), line_of(&text, "fn bad"))),
        "got {errors:?}"
    );
}

#[test]
fn a_union_parameter_takes_a_union_value_and_matches_it() {
    let text = format!(
        "{ERRS}fn code (e : view (IoError | ParseError)) -> Int = match e {{\n  | NotFound -> 1\n  | Denied k -> k\n  | BadDigit -> 2\n  | Empty -> 3\n}}\n\
         fn main () -> Int = match both 0 {{\n  | Ok v -> v\n  | Err e -> code e\n}}\n"
    );
    assert_eq!(run_value("union_param_view", &text), "1");
}

#[test]
fn an_owned_union_parameter_and_result_run() {
    let text = format!(
        "{ERRS}fn keep (e : IoError | ParseError) -> IoError | ParseError = e\n\
         fn main () -> Int = match both 0 {{\n  | Ok v -> v\n  | Err e -> match keep e {{\n    | NotFound -> 1\n    | Denied k -> k\n    | BadDigit -> 2\n    | Empty -> 3\n  }}\n}}\n"
    );
    assert_eq!(run_value("owned_union", &text), "1");
}

#[test]
fn a_question_widens_a_union_into_a_union_with_all_its_members() {
    let text = format!(
        "{ERRS}type Ne {{\n  | Missing\n}}\n\
         fn three (a : Int) -> Result[Int, Ne | IoError | ParseError] = {{\n  let x = both a?\n  Ok x\n}}\n\
         fn main () -> Int = match three 0 {{\n  | Ok v -> v\n  | Err Missing -> 4\n  | Err NotFound -> 1\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("superset", &text), "1");
}

#[test]
fn a_member_variable_is_not_widened_to_a_union_parameter() {
    let text = format!(
        "{ERRS}fn code (e : IoError | ParseError) -> Int = 0\n\
         fn main () -> Int = {{\n  let n = NotFound\n  code n\n}}\n"
    );
    let errors = errors_of("member_var", &text).expect("the program is read");
    assert!(
        errors.contains(&("type-mismatch".to_owned(), line_of(&text, "code n"))),
        "got {errors:?}"
    );
}

#[test]
fn a_member_variable_is_not_widened_into_an_error_result() {
    let text = format!(
        "{ERRS}fn wrap (n : Int) -> Result[Int, IoError | ParseError] = {{\n  let e = NotFound\n  Err e\n}}\n\
         fn main () -> Int = 0\n"
    );
    let errors = errors_of("member_var_err", &text).expect("the program is read");
    assert!(
        errors.contains(&("type-mismatch".to_owned(), line_of(&text, "Err e"))),
        "got {errors:?}"
    );
}

#[test]
fn an_ambiguous_constructor_needs_its_type() {
    let text = "type A {\n  | Bad\n}\ntype B {\n  | Bad\n}\n\
fn f (n : Int) -> Result[Int, A | B] = Err Bad\n\
fn main () -> Int = 0\n";
    let errors = errors_of("ambiguous", text).expect("the program is read");
    assert_eq!(
        errors,
        vec![("ambiguous-constructor".to_owned(), line_of(text, "Err Bad"))]
    );
}

#[test]
fn a_qualified_constructor_names_its_member() {
    let text = "type A {\n  | Bad\n}\ntype B {\n  | Bad\n}\n\
fn f (n : Int) -> Result[Int, A | B] = Err B.Bad\n\
fn main () -> Int = match f 0 {\n  | Ok v -> v\n  | Err A.Bad -> 1\n  | Err B.Bad -> 2\n}\n";
    assert_eq!(run_value("qualified", text), "2");
}

#[test]
fn a_field_read_on_a_union_is_refused() {
    let text = format!(
        "{ERRS}fn main () -> Int = {{\n  let e = both 0\n  match e {{\n    | Ok v -> v\n    | Err x -> x.n\n  }}\n}}\n"
    );
    let errors = errors_of("field_read", &text).expect("the program is read");
    assert!(!errors.is_empty(), "a field read on a union is refused");
}

#[test]
fn a_method_call_on_a_union_is_refused() {
    let text = format!(
        "{ERRS}fn main () -> Int = match both 0 {{\n  | Ok v -> v\n  | Err x -> x.describe\n}}\n"
    );
    let errors = errors_of("method_call", &text).expect("the program is read");
    assert!(!errors.is_empty(), "a method call on a union is refused");
}

#[test]
fn a_member_result_is_not_widened_without_a_question() {
    let text = format!(
        "{ERRS}fn wrong (n : Int) -> Result[Int, IoError | ParseError] = open n\nfn main () -> Int = 0\n"
    );
    let errors = errors_of("no_question", &text).expect("the program is read");
    assert!(
        errors.contains(&("type-mismatch".to_owned(), line_of(&text, "fn wrong"))),
        "got {errors:?}"
    );
}

#[test]
fn a_function_with_an_early_exit_and_a_nested_match_on_a_union_runs() {
    let text = format!(
        "{ERRS}fn pick (n : Int) -> Result[Int, IoError | ParseError] = {{\n  let a = open n?\n  match both a {{\n    | Ok v -> Ok v\n    | Err NotFound -> Err NotFound\n    | Err e -> Ok 9\n  }}\n}}\n\
         fn main () -> Int = match pick 3 {{\n  | Ok v -> v\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("early_and_nested", &text), "3");
    let text = format!(
        "{ERRS}fn pick (n : Int) -> Result[Int, IoError | ParseError] = {{\n  let a = open n?\n  match both a {{\n    | Ok v -> Ok v\n    | Err NotFound -> Err NotFound\n    | Err e -> Ok 9\n  }}\n}}\n\
         fn main () -> Int = match pick 0 {{\n  | Ok v -> v\n  | Err NotFound -> 1\n  | Err e -> 0\n}}\n"
    );
    assert_eq!(run_value("early_exit_taken", &text), "1");
}

#[test]
fn a_constructor_widens_in_every_position_that_forwards_a_union() {
    let text = "type Io {\n  | NotFound\n  | Denied Int\n}\ntype Pe {\n  | Bad Int\n  | Eof\n}\n\
fn g (e : view (Io | Pe)) -> Int = match e {\n  | NotFound -> 1\n  | Denied k -> k\n  | Bad k -> k\n  | Eof -> 7\n}\n\
fn h (e : mut (Io | Pe)) -> Int = match e {\n  | NotFound -> 1\n  | Denied k -> k\n  | Bad k -> k\n  | Eof -> 7\n}\n\
fn pick (n : Int) -> Io | Pe = if n == 0 { NotFound } else { Bad n }\n\
fn blk (n : Int) -> Io | Pe = {\n  let k = n + 1\n  (Denied k)\n}\n\
fn mt (n : Int) -> Io | Pe = match n {\n  | 0 -> Eof\n  | 1 -> (Denied 2)\n  | _ -> Bad 9\n}\n\
fn res (n : Int) -> Result[Int, Io | Pe] = if n == 0 { Err (Eof) } else { Ok (n) }\n\
fn code (r : Result[Int, Io | Pe]) -> Int = match r {\n  | Ok v -> v\n  | Err e -> g e\n}\n\
fn piped (n : Int) -> Int = Eof |> g\n\
fn main () -> Int = g Eof + g (pick 0) + g (blk 4) + g (mt 1) + h (Bad 2) + g (Denied 0) + code (res 0) + code (res 3) + piped 1\n";
    assert_eq!(run_value("every_position", text), "34");
}

#[test]
fn a_member_held_in_a_variable_is_not_widened_by_a_union_parameter() {
    let text = "type Io {\n  | NotFound\n}\ntype Pe {\n  | Bad Int\n}\n\
fn g (e : view (Io | Pe)) -> Int = match e {\n  | NotFound -> 1\n  | Bad k -> k\n}\n\
fn main () -> Int = {\n  let e = Bad 2\n  g e\n}\n";
    let errors = errors_of("held_member", text).expect("the program is read");
    assert!(
        errors.iter().any(|(code, _)| code == "type-mismatch"),
        "got {errors:?}"
    );
}

#[test]
fn a_non_contiguous_union_widening_remaps_tags_inline() {
    let text = "type Ea {\n  | A0\n  | A1 Int\n}\n\
type Eb {\n  | B0\n  | B1 Int\n}\n\
type Ec {\n  | C0\n  | C1 Int\n}\n\
fn narrow (n : Int) -> Result[Int, Ea | Ec] = match n {\n  | 0 -> Err A0\n  | 1 -> Err (A1 10)\n  | 2 -> Err C0\n  | 3 -> Err (C1 20)\n  | _ -> Ok n\n}\n\
fn widen (n : Int) -> Result[Int, Ea | Eb | Ec] = {\n  let v = narrow n?\n  Ok v\n}\n\
fn code (n : Int) -> Int = match widen n {\n  | Ok v -> v\n  | Err A0 -> 1\n  | Err (A1 x) -> x\n  | Err B0 -> 100\n  | Err (B1 x) -> 100 + x\n  | Err C0 -> 2\n  | Err (C1 x) -> x\n}\n\
fn main () -> Int = code 0 * 1000 + code 1 * 10 + code 2 * 100 + code 3 + code 5\n";
    assert_eq!(run_value("non_contiguous", text), "1325");
}

#[test]
fn an_error_union_alias_works_directly_and_inside_another_union() {
    let text = "type Ea {\n  | A0\n}\n\
type Eb {\n  | B0\n}\n\
type Ec {\n  | C0\n}\n\
alias Eab = Ea | Eb\n\
alias Eabc = Eab | Ec\n\
fn narrow (n : Int) -> Result[Int, Eab] = if n == 0 { Err A0 } else { Err B0 }\n\
fn wide (n : Int) -> Result[Int, Eabc] = {\n  if n == 2 { Err C0 } else { let v = narrow n?\n    Ok v }\n}\n\
fn code (n : Int) -> Int = match wide n {\n  | Ok v -> v\n  | Err A0 -> 1\n  | Err B0 -> 2\n  | Err C0 -> 3\n}\n\
fn main () -> Int = code 0 * 100 + code 1 * 10 + code 2\n";
    assert_eq!(run_value("union_alias", text), "123");
}
