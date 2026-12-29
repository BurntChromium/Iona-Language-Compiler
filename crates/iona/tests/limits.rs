//! Pushes each of the back end's limits past its edge. No program may end in a compiler bug: each
//! program either runs to its value, stops on a limit the program states, or is rejected with a
//! user diagnostic. A frame that does not fit is the `frame` diagnostic at the source span.
//!
//! The programs are generated here, so the boundary is stated next to the size that crosses it.

use iona::pipeline::{self, Failure, Ran};
use iona_base::{Code, Severity, SourceMap};
use iona_infer::read_textual;
use iona_vm::Limits;

#[derive(Debug, PartialEq)]
enum Outcome {
    Value(String),
    Stop(&'static str),
    Rejected(Vec<Code>),
    Bug(String),
    Fault(String),
    Unsupported(String),
}

/// Reads, checks and runs a program text, as `iona run` does.
fn outcome(text: &str) -> Outcome {
    let mut map = SourceMap::new();
    let file = map
        .add("limits.core".to_string(), text)
        .expect("a generated file");
    let mut read = read_textual(&mut map, &[file]);
    if !read.bugs.is_empty() {
        return Outcome::Bug(format!("the reader: {:?}", read.bugs));
    }
    if !read
        .diagnostics
        .iter()
        .any(|d| d.severity() == Severity::Error)
    {
        let owned = iona_check::check(&mut read.program);
        read.diagnostics.extend(owned);
    }
    let errors: Vec<Code> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code)
        .collect();
    if !errors.is_empty() {
        return Outcome::Rejected(errors);
    }
    match pipeline::run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, .. }) => Outcome::Value(text),
        Ok(Ran::Stop { name, .. }) => Outcome::Stop(name),
        Err(Failure::Bug(message)) => Outcome::Bug(message),
        Err(Failure::Fault(message)) => Outcome::Fault(message),
        Err(Failure::Unsupported { what, .. }) => Outcome::Unsupported(what.to_string()),
    }
}

fn ints(from: usize, count: usize) -> String {
    (from..from + count)
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

fn params(prefix: &str, count: usize) -> String {
    (0..count)
        .map(|i| format!("({prefix}{i} Int)"))
        .collect::<Vec<_>>()
        .join(" ")
}

/// A function of `p` parameters that returns its first one (or 0), called from `main` with
/// literal arguments.
fn parameter_count(p: usize) -> String {
    let body = if p == 0 {
        "0".to_string()
    } else {
        "(copy p0)".to_string()
    };
    format!(
        "(fn g ({}) Int {body})\n(fn main () Int (call g {}))\n",
        params("p", p),
        ints(0, p)
    )
}

/// A caller of `p` parameters that calls a `k`-parameter function with `k` literal arguments.
fn call_width(p: usize, k: usize) -> String {
    format!(
        "(fn g ({}) Int (copy x0))\n(fn h ({}) Int (call g {}))\n(fn main () Int (call h {}))\n",
        params("x", k),
        params("p", p),
        ints(0, k),
        ints(0, p)
    )
}

#[test]
fn parameters_fit_up_to_the_frame_bound() {
    assert_eq!(outcome(&parameter_count(251)), Outcome::Value("0".into()));
    assert_eq!(outcome(&parameter_count(120)), Outcome::Value("0".into()));
    assert_eq!(
        outcome(&parameter_count(252)),
        Outcome::Rejected(vec![Code::Frame])
    );
}

#[test]
fn a_call_fits_when_the_frame_holds_its_window() {
    // A caller of p parameters has p + 4 registers below its window, so a call of k arguments
    // fits when p + 4 + k <= 256.
    assert_eq!(outcome(&call_width(0, 251)), Outcome::Value("0".into()));
    assert_eq!(outcome(&call_width(100, 152)), Outcome::Value("0".into()));
    assert_eq!(outcome(&call_width(200, 52)), Outcome::Value("0".into()));
    assert_eq!(
        outcome(&call_width(100, 153)),
        Outcome::Rejected(vec![Code::Frame])
    );
    assert_eq!(
        outcome(&call_width(200, 53)),
        Outcome::Rejected(vec![Code::Frame])
    );
}

#[test]
fn a_zero_argument_tail_call_runs() {
    assert_eq!(
        outcome("(fn f () Int 1)\n(fn main () Int (call f))\n"),
        Outcome::Value("1".into())
    );
}

/// A reference type nested `depth` times around `Int`, as a parameter type.
fn nested_reference(depth: usize) -> String {
    let ty = format!("{}Int{}", "(ref view ".repeat(depth), ")".repeat(depth));
    format!("(fn f ((x {ty})) Int 0)\n(fn main () Int 0)\n")
}

/// `n` distinct constants, summed.
fn many_constants(n: usize) -> String {
    // Left-nested: `(call add (call add 0 c0) c1) ...`, built from both ends.
    let mut text = "(fn main () Int ".to_string();
    text.push_str(&"(call add ".repeat(n));
    text.push('0');
    for i in 0..n {
        text.push_str(&format!(" {})", 1_000_000_000 + i * 7));
    }
    text.push_str(")\n");
    text
}

/// `n` functions, each returning its index, and `main` calling the last.
fn many_functions(n: usize) -> String {
    let mut text: String = (0..n).map(|i| format!("(fn f{i} () Int {i})\n")).collect();
    text.push_str(&format!("(fn main () Int (call f{}))\n", n - 1));
    text
}

/// A constructor of `n` nullary constructors, matched on its last.
fn many_constructors(n: usize) -> String {
    let ctors: String = (0..n).map(|i| format!("(C{i}) ")).collect();
    format!(
        "(data E {ctors})\n(fn main () Int (match (new C{}) ((C{}) 1) (_ 0)))\n",
        n - 1,
        n - 1
    )
}

/// A constructor of `n` Int fields, built and taken apart.
fn many_fields(n: usize) -> String {
    let fields: String = (0..n).map(|i| format!("(f{i} Int) ")).collect();
    let binds: String = (0..n).map(|i| format!("(bind f{i} Int) ")).collect();
    format!(
        "(data R (Mk {fields}))\n(fn sum ((r R)) Int (match (move r) ((Mk {binds}) (copy f0))))\n\
         (fn main () Int (call sum (new Mk {})))\n",
        ints(0, n)
    )
}

/// A loop whose recursive arm is a body of `n` operations, so the jump over it is long.
fn long_arm(n: usize) -> String {
    let body = format!("{}(copy n){}", "(call add ".repeat(n), " 1)".repeat(n));
    format!(
        "(partial (fn loop ((n Int) (acc Int)) Int (match (call eq (copy n) 0) \
         ((True) (copy acc)) ((False) (call loop (call sub (copy n) 1) {body})))))\n\
         (partial (fn main () Int (call loop 2 0)))\n"
    )
}

/// `n` live locals, all summed at the end: more values than the registers, so some are spilled.
fn many_live_locals(n: usize) -> String {
    let mut body = "0".to_string();
    for i in 0..n {
        body = format!("(call add {body} (copy x{i}))");
    }
    for i in (0..n).rev() {
        body = format!("(let (bind x{i} Int) {i} {body})");
    }
    format!("(fn main () Int {body})\n")
}

/// `n` nested calls, the innermost reading a literal.
fn deep_calls(n: usize) -> String {
    let body = format!("{}1{}", "(call add ".repeat(n), " 1)".repeat(n));
    format!("(fn main () Int {body})\n")
}

/// A match on a value of a unary type, nested `depth` deep, with an exhaustive second arm.
fn deep_pattern(depth: usize) -> String {
    let pat = format!("{}(Z){}", "(S ".repeat(depth), ")".repeat(depth));
    format!(
        "(data N (Z) (S (n N)))\n\
         (fn f ((x N)) Int (match (move x) ({pat} 1) ((Z) 0) ((S (bind m N)) 2)))\n\
         (fn main () Int 0)\n"
    )
}

/// Each limit, pushed past the size the back end is tested at. Every case states its outcome, so
/// a case that changes behaviour fails, not only one that ends in a bug.
#[test]
fn every_limit_has_its_outcome() {
    let v = |s: &str| Outcome::Value(s.to_string());
    let cases: Vec<(&str, String, Outcome)> = vec![
        ("reference types", nested_reference(200_000), v("0")),
        ("constants", many_constants(70_000), v("70017149755000")),
        ("functions", many_functions(20_000), v("19999")),
        ("constructors", many_constructors(5_000), v("1")),
        ("fields", many_fields(1_000), v("0")),
        ("jump range", long_arm(70_000), v("70001")),
        ("live locals", many_live_locals(1_000), v("499500")),
        ("nested calls", deep_calls(100_000), v("100001")),
        (
            "deep pattern",
            deep_pattern(50_000),
            Outcome::Rejected(vec![Code::MatchTooComplex]),
        ),
    ];
    for (name, text, want) in cases {
        assert_eq!(outcome(&text), want, "the {name} limit");
    }
}

#[test]
fn an_exhaustive_pattern_past_the_budget_is_a_diagnostic() {
    assert_eq!(
        outcome(&deep_pattern(300)),
        Outcome::Rejected(vec![Code::MatchTooComplex])
    );
    assert_eq!(outcome(&deep_pattern(200)), Outcome::Value("0".into()));
}
