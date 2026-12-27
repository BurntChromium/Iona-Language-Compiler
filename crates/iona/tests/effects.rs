//! Effect rows in surface programs. A row names host labels, and a resource declaration gives
//! each of its operations the label `resource.op`: a call to the operation performs it. Each
//! program is checked by its diagnostic codes and the lines they are reported on.

use std::path::PathBuf;

use iona::pipeline::{Failure, load_program, run_main, run_main_and_tests, unsupported_diagnostic};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// The error codes a program gets, in order, and the bugs the compiler reports.
fn errors(name: &str, text: &str) -> (Vec<&'static str>, Vec<&'static str>) {
    let dir = std::env::temp_dir().join(format!("iona-effects-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("effects.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let found = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    (found, read.bugs.iter().map(|b| b.check).collect())
}

#[test]
fn no_annotation_and_empty_and_inferred_rows_are_accepted() {
    for (name, text) in [
        ("none", "fn f () -> Int = 1\nfn main () -> Int = f ()\n"),
        (
            "empty",
            "fn f () -> Int ! {} = 1\nfn main () -> Int = f ()\n",
        ),
        (
            "inferred",
            "fn f () -> Int !! = 1\nfn main () -> Int = f ()\n",
        ),
    ] {
        let (found, bugs) = errors(name, text);
        assert!(bugs.is_empty(), "{name}: a compiler bug: {bugs:?}");
        assert_eq!(found, Vec::<&str>::new(), "{name}");
    }
}

#[test]
fn a_body_less_declaration_cannot_infer_its_row() {
    let (found, bugs) = errors(
        "required",
        "trait Show {\n  fn show (self : view Self) -> Int !!\n}\nfn main () -> Int = 1\n",
    );
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, ["inferred-row-without-body"]);
}

#[test]
fn a_row_alias_is_not_supported_yet() {
    let (found, bugs) = errors(
        "alias",
        "alias Io = { }\nfn f () -> Int ! Io = 1\nfn main () -> Int = f ()\n",
    );
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, ["not-supported-yet"]);
}

/// The error codes a program gets, each with the line of its primary label, and the bugs.
fn located(name: &str, text: &str) -> (Vec<(&'static str, u32)>, Vec<&'static str>) {
    let dir = std::env::temp_dir().join(format!("iona-effects-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("effects.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let found = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| {
            let label = d.primary.as_ref().expect("an error has a primary label");
            (
                d.code.name(),
                map.line_col(label.span.file, label.span.start).line,
            )
        })
        .collect();
    (found, read.bugs.iter().map(|b| b.check).collect())
}

const FILE: &str = "resource file {
  fn read (path : Int) -> Int
  fn write (path : Int) -> Int
}
";

#[test]
fn a_row_covers_the_calls_of_its_operations() {
    let text = format!(
        "{FILE}fn load () -> Int ! {{file.read}} = file.read 1
fn save () -> Int ! {{file.*}} = file.write 1
fn both () -> Int ! {{file.read, file.write}} = load () + save ()
fn main () -> Int ! {{file.*}} = both ()
"
    );
    let (found, bugs) = located("covers", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [], "a row that names the operations covers them");
}

#[test]
fn a_call_outside_the_row_is_reported_at_the_call() {
    let text = format!(
        "{FILE}fn save () -> Int ! {{file.read}} = file.write 1
fn main () -> Int ! {{file.*}} = save ()
"
    );
    let (found, bugs) = located("outside", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("undeclared-effect", 5)]);
}

#[test]
fn an_empty_row_performs_nothing() {
    let text = format!(
        "{FILE}fn main () -> Int ! {{}} = file.read 1
"
    );
    let (found, bugs) = located("empty", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("undeclared-effect", 5)]);
}

#[test]
fn an_inferred_row_carries_the_operations_it_calls() {
    let text = format!(
        "{FILE}fn helper () -> Int !! = file.read 1
fn main () -> Int ! {{}} = helper ()
"
    );
    let (found, bugs) = located("inferred", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("undeclared-effect", 6)]);
}

#[test]
fn an_indexed_label_does_not_cover_an_unindexed_call() {
    // The index of a call is a value, not a literal, so a call performs the unindexed label.
    let text = format!(
        "{FILE}fn main () -> Int ! {{file.read[\"x\"]}} = file.read 1
"
    );
    let (found, bugs) = located("indexed", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("undeclared-effect", 5)]);
}

#[test]
fn commute_is_not_supported_yet() {
    let text = "resource file {\n  fn read (path : Int) -> Int\n  commute read\n}\nfn main () -> Int = 1\n";
    let (found, bugs) = located("commute", text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("not-supported-yet", 3)]);
}

/// A resource and a trait whose `load` performs `file.read`, with a `Point` to implement it for.
const STORE: &str = "resource file {
  fn read (path : Int) -> Int
  fn write (path : Int) -> Int
}
trait Store {
  fn load (self : view Self) -> Int ! {file.read}
}
type Point {
  x : Int
}
";

#[test]
fn an_implementation_within_the_trait_row_is_accepted() {
    let text = format!(
        "{STORE}impl Store for Point {{
  fn load (self : view Point) -> Int !! = file.read self.x
}}
fn twice[T] (v : view T) -> Int ! {{file.read}} where T : Store = v.load + v.load
fn main () -> Int = 0
"
    );
    let (found, bugs) = located("within", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, []);
}

#[test]
fn an_implementation_outside_the_trait_row_is_reported_at_the_implementation() {
    let text = format!(
        "{STORE}impl Store for Point {{
  fn load (self : view Point) -> Int !! = file.write self.x
}}
fn main () -> Int = 0
"
    );
    let (found, bugs) = located("outside", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("undeclared-effect", 12)]);
}

#[test]
fn an_implementation_must_fit_both_its_own_row_and_the_trait_row() {
    // Its own row allows `file.write`, which the trait's row does not.
    let text = format!(
        "{STORE}impl Store for Point {{
  fn load (self : view Point) -> Int ! {{file.read, file.write}} = file.write self.x
}}
fn main () -> Int = 0
"
    );
    let (found, bugs) = located("both", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("undeclared-effect", 12)]);
}

#[test]
fn a_call_through_a_bound_brings_the_trait_row() {
    let text = format!(
        "{STORE}impl Store for Point {{
  fn load (self : view Point) -> Int !! = 1
}}
fn twice[T] (v : view T) -> Int ! {{}} where T : Store = v.load
fn main () -> Int = 0
"
    );
    let (found, bugs) = located("bound", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("undeclared-effect", 14)]);
}

#[test]
fn an_inferred_row_on_a_trait_method_is_not_supported_yet() {
    let text =
        "trait Store {\n  fn load (self : view Self) -> Int !! = 1\n}\nfn main () -> Int = 0\n";
    let (found, bugs) = located("inferred-trait", text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, [("not-supported-yet", 2)]);
}

/// Loads a program, and runs `main` (and the tests, as `iona test` does, when `tests` is set). Returns
/// the check errors by code, and the failure of the run, if any, as its code and the line and text
/// of its span.
fn run_failure(
    name: &str,
    text: &str,
    tests: bool,
) -> (Vec<&'static str>, Option<(&'static str, u32, String)>) {
    let dir = std::env::temp_dir().join(format!("iona-effects-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("effects.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    let errors: Vec<&'static str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    if !errors.is_empty() {
        return (errors, None);
    }
    let limits = Limits::default();
    let failure = if tests {
        run_main_and_tests(&read.program, &map, &limits, false).err()
    } else {
        run_main(&read.program, &map, &limits).err()
    };
    let failure = failure.map(|failure| match failure {
        Failure::Unsupported { span, item, what } => {
            let diagnostic = unsupported_diagnostic(what, item, span);
            let line = map.line_col(span.file, span.start).line;
            let at = map.text(span.file)[span.start as usize..span.end as usize].to_owned();
            (diagnostic.code.name(), line, at)
        }
        other => panic!("{name}: not an unsupported form: {other:?}"),
    });
    (errors, failure)
}

#[test]
fn a_resource_call_checks_and_is_reported_as_not_supported_by_run() {
    let text =
        "resource clock {\n  fn now -> Int\n}\nfn main () -> Int ! {clock.now} = clock.now\n";
    let (check, run) = run_failure("main", text, false);
    assert_eq!(check, Vec::<&str>::new(), "`iona check` stays clean");
    assert_eq!(run, Some(("not-supported-yet", 4, "clock".to_owned())));
}

#[test]
fn an_uncalled_function_with_a_resource_call_is_still_reported() {
    let text = "resource clock {\n  fn now -> Int\n}\nfn helper () -> Int ! {clock.now} = clock.now\nfn main () -> Int = 1\n";
    let (check, run) = run_failure("uncalled", text, false);
    assert_eq!(check, Vec::<&str>::new());
    assert_eq!(run, Some(("not-supported-yet", 4, "clock".to_owned())));
}

#[test]
fn a_resource_call_in_an_implementation_is_reported_at_the_call() {
    let text = "resource clock {\n  fn now -> Int\n}\ntype Point {\n  x : Int\n}\ntrait Store {\n  fn load (self : view Self) -> Int ! {clock.now}\n}\nimpl Store for Point {\n  fn load (self : view Point) -> Int !! = clock.now\n}\nfn main () -> Int = 1\n";
    let (check, run) = run_failure("impl", text, false);
    assert_eq!(check, Vec::<&str>::new());
    assert_eq!(run, Some(("not-supported-yet", 11, "clock".to_owned())));
}

#[test]
fn a_resource_call_in_a_generic_function_is_reported_at_the_call() {
    let text = "resource clock {\n  fn now -> Int\n}\nfn g[T] (x : T) -> Int ! {clock.now} = clock.now\nfn main () -> Int = 1\n";
    let (check, run) = run_failure("generic", text, false);
    assert_eq!(check, Vec::<&str>::new());
    assert_eq!(run, Some(("not-supported-yet", 4, "clock".to_owned())));
}

#[test]
fn an_uncalled_resource_call_is_reported_by_iona_test_too() {
    let text = "resource clock {\n  fn now -> Int\n}\nfn helper () -> Int ! {clock.now} = clock.now\nfn main () -> Int = 1\ntests {\n  test \"t\" {\n    1 == 1\n  }\n}\n";
    let (check, run) = run_failure("test", text, true);
    assert_eq!(check, Vec::<&str>::new());
    assert_eq!(run, Some(("not-supported-yet", 4, "clock".to_owned())));
}
