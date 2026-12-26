//! A sweep over every combination of the forms a pattern can take. Each program matches one
//! scrutinee with one pattern, in one form, and every combination must end in one of two ways:
//! a user diagnostic from the reader or the ownership checker, or a run to a value. A compiler
//! bug, a form the compiler does not lower, or a fault fails the sweep.
//!
//! The dimensions are the scrutinee's mode (moved, viewed, edited, or a reference-typed
//! expression that is not a place), its type (Int, a nullary data type, a data type with one
//! field, and a recursive type), the pattern's kind (literal, constructor, nested, binder, and
//! wildcard), and the form (a match with a catch-all arm, a match alone, and a `let`). Some
//! combinations are ill-typed, such as a constructor pattern on Int; those must be diagnostics.

use std::collections::BTreeMap;

use iona::pipeline::{self, Failure, Ran};
use iona_base::{Severity, SourceMap};
use iona_core::read;
use iona_vm::Limits;

const HEADER: &str = "(data Flag (On) (Off))
(data Opt (None) (Some (v Int)))
(data List (Nil) (Cons (h Int) (t List)))
(fn same_int ((p (ref view Int))) (ref view Int) (view p))
(fn same_flag ((p (ref view Flag))) (ref view Flag) (view p))
(fn same_opt ((p (ref view Opt))) (ref view Opt) (view p))
(fn same_list ((p (ref view List))) (ref view List) (view p))
";

/// The scrutinee types: the type's name, a value of it, and the function that returns a
/// reference to its argument.
const TYPES: [(&str, &str, &str); 4] = [
    ("Int", "3", "same_int"),
    ("Flag", "(new On)", "same_flag"),
    ("Opt", "(new Some 3)", "same_opt"),
    ("List", "(new Cons 3 (new Nil))", "same_list"),
];

/// How the scrutinee is taken.
#[derive(Clone, Copy, Debug)]
enum Mode {
    Move,
    View,
    Edit,
    /// A reference-typed expression that is not a place: a call that returns a reference.
    RefExpr,
}

const MODES: [Mode; 4] = [Mode::Move, Mode::View, Mode::Edit, Mode::RefExpr];

/// The form the pattern takes.
#[derive(Clone, Copy, Debug)]
enum Form {
    /// `(match scrut (pat 1) (_ 0))`.
    CatchAll,
    /// `(match scrut (pat 1))`.
    Alone,
    /// `(let pat scrut 1)`.
    Let,
}

const FORMS: [Form; 3] = [Form::CatchAll, Form::Alone, Form::Let];

/// The pattern's kind.
#[derive(Clone, Copy, Debug)]
enum Kind {
    Literal,
    Ctor,
    Nested,
    Binder,
    Wildcard,
}

const KINDS: [Kind; 5] = [
    Kind::Literal,
    Kind::Ctor,
    Kind::Nested,
    Kind::Binder,
    Kind::Wildcard,
];

/// The type of the scrutinee as the pattern's binder sees it: owned, or a reference of the mode.
fn binder_type(mode: Mode, ty: &str) -> String {
    match mode {
        Mode::Move => ty.to_string(),
        Mode::View | Mode::RefExpr => format!("(ref view {ty})"),
        Mode::Edit => format!("(ref edit {ty})"),
    }
}

/// The pattern text for a kind, on a scrutinee of the given type. Some kinds are ill-typed on
/// some types, and those are meant to be diagnosed.
fn pattern(kind: Kind, ty: &str, binder: &str) -> String {
    match (kind, ty) {
        (Kind::Wildcard, _) => "_".to_string(),
        (Kind::Binder, _) => format!("(bind b {binder})"),
        (Kind::Literal, "Opt") => "(Some 3)".to_string(),
        (Kind::Literal, "List") => "(Cons 3 _)".to_string(),
        (Kind::Literal, _) => "3".to_string(),
        (Kind::Ctor, "Flag") => "(On)".to_string(),
        (Kind::Ctor, "Opt") => "(Some _)".to_string(),
        (Kind::Ctor, "List") => "(Cons _ _)".to_string(),
        (Kind::Ctor, _) => "(On)".to_string(),
        (Kind::Nested, "List") => "(Cons _ (Cons _ _))".to_string(),
        (Kind::Nested, "Opt") => "(Some (Some 3))".to_string(),
        (Kind::Nested, "Flag") => "(On)".to_string(),
        (Kind::Nested, _) => "(Some (Some 3))".to_string(),
    }
}

/// One program of the sweep.
struct Case {
    text: String,
    label: String,
}

fn case(mode: Mode, form: Form, kind: Kind, index: usize) -> Case {
    let (ty, init, same) = TYPES[index];
    let binder = binder_type(mode, ty);
    let pat = pattern(kind, ty, &binder);
    let scrut = match mode {
        Mode::Move => "(move x)".to_string(),
        Mode::View => "(view x)".to_string(),
        Mode::Edit => "(edit x)".to_string(),
        Mode::RefExpr => format!("(call {same} (view x))"),
    };
    let body = match form {
        Form::CatchAll => format!("(match {scrut} ({pat} 1) (_ 0))"),
        Form::Alone => format!("(match {scrut} ({pat} 1))"),
        Form::Let => format!("(let {pat} {scrut} 1)"),
    };
    let text = format!(
        "{HEADER}(fn main () Int
  (let (bind x {ty}) {init}
    {body}))
"
    );
    Case {
        text,
        label: format!("{mode:?} {ty} {kind:?} {form:?}"),
    }
}

/// What a sweep program did, for the tally.
#[derive(Debug, Default)]
struct Tally {
    generated: usize,
    ran: usize,
    diagnosed: BTreeMap<String, usize>,
    bugs: Vec<String>,
}

fn check(case: &Case, tally: &mut Tally) {
    let mut map = SourceMap::new();
    let file = map
        .add("sweep.core".to_string(), &case.text)
        .expect("a generated file");
    let mut read = read(&mut map, &[file]);
    read.diagnostics
        .extend(pipeline::intrinsic_diagnostics(&read.program));
    if let Some(first) = read
        .diagnostics
        .iter()
        .find(|d| d.severity() == Severity::Error)
    {
        *tally
            .diagnosed
            .entry(first.code.name().to_string())
            .or_default() += 1;
        return;
    }
    let owned = iona_check::check(&mut read.program);
    if let Some(first) = owned.iter().find(|d| d.severity() == Severity::Error) {
        *tally
            .diagnosed
            .entry(first.code.name().to_string())
            .or_default() += 1;
        return;
    }
    match pipeline::run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { .. }) => tally.ran += 1,
        Ok(Ran::Stop { name, .. }) => tally
            .bugs
            .push(format!("{}: stopped on {name}\n{}", case.label, case.text)),
        Err(Failure::Unsupported { what, .. }) => tally.bugs.push(format!(
            "{}: not supported: {what}\n{}",
            case.label, case.text
        )),
        Err(Failure::Fault(message)) => tally
            .bugs
            .push(format!("{}: faulted: {message}\n{}", case.label, case.text)),
        Err(Failure::Bug(message)) => tally.bugs.push(format!(
            "{}: compiler bug: {message}\n{}",
            case.label, case.text
        )),
    }
}

#[test]
fn every_combination_runs_or_is_a_user_diagnostic() {
    let mut tally = Tally::default();
    for mode in MODES {
        for form in FORMS {
            for kind in KINDS {
                for index in 0..TYPES.len() {
                    let c = case(mode, form, kind, index);
                    tally.generated += 1;
                    check(&c, &mut tally);
                }
            }
        }
    }
    eprintln!("pattern sweep: {tally:?}");
    assert!(
        tally.bugs.is_empty(),
        "combinations with a compiler bug or an unsupported form:\n{}",
        tally.bugs.join("\n---\n")
    );
    assert!(tally.ran > 0, "no combination ran");
    assert!(!tally.diagnosed.is_empty(), "no combination was diagnosed");
}
