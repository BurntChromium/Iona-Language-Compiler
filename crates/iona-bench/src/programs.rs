//! Program generators for the scaling checks and the benchmarks.
//!
//! Each generator takes a size `n` and returns a program whose size grows with `n`. They use
//! only the standard library, and build their text with loops rather than recursion, so that
//! the generator itself is never the slow part.

use std::fmt::Write;

/// Writes `expression` as a chain of `add` calls over `terms`, the last one added to `0`.
///
/// The chain is nested, so the terms are the arguments of the innermost calls.
fn sum_of(out: &mut String, terms: &[String]) {
    for term in terms {
        write!(out, "(call add {term} ").unwrap();
    }
    out.push('0');
    for _ in terms {
        out.push(')');
    }
}

/// `n` one-line functions, and a `main` that calls each of them once.
pub fn many_small_functions(n: usize) -> String {
    let mut out = String::new();
    for i in 0..n {
        writeln!(out, "(fn f{i} ((x Int)) Int (call add (copy x) {i}))").unwrap();
    }
    let terms: Vec<String> = (0..n).map(|i| format!("(call f{i} {i})")).collect();
    out.push_str("(fn main () Int ");
    sum_of(&mut out, &terms);
    out.push_str(")\n");
    out
}

/// One function whose body is a single expression `n` calls deep.
pub fn deep_nesting(n: usize) -> String {
    let mut out = String::from("(fn main () Int ");
    for _ in 0..n {
        out.push_str("(call add 1 ");
    }
    out.push('0');
    for _ in 0..n {
        out.push(')');
    }
    out.push_str(")\n");
    out
}

/// A function with `n` parameters, called with no arguments `n` times, and called correctly
/// three times. Each wrong call is one diagnostic that names the declaration.
pub fn wide_declarations(n: usize) -> String {
    let mut out = String::from("(fn wide (");
    for i in 0..n {
        if i > 0 {
            out.push(' ');
        }
        write!(out, "(p{i} Int)").unwrap();
    }
    out.push_str(") Int 0)\n");
    let correct = format!("(call wide{})", " 0".repeat(n));
    let mut terms = vec![correct.clone(), correct.clone(), correct];
    terms.extend((0..n).map(|_| "(call wide)".to_string()));
    out.push_str("(fn main () Int ");
    sum_of(&mut out, &terms);
    out.push_str(")\n");
    out
}

/// A single line with `n` uses of an unknown local, each its own error.
pub fn long_line_errors(n: usize) -> String {
    let terms: Vec<String> = (0..n).map(|_| "(move x)".to_string()).collect();
    let mut out = String::from("(fn main () Int ");
    sum_of(&mut out, &terms);
    out.push_str(")\n");
    out
}

/// Builds a list of `n` cells by recursion, then sums it by recursion over the owned list.
pub fn owned_list(n: usize) -> String {
    format!(
        "(data List (Nil) (Cons (head Int) (tail List)))
(fn build ((n Int)) List
  (match (call eq (copy n) 0)
    ((True) (new Nil))
    ((False) (new Cons (copy n) (call build (call sub (copy n) 1))))))
(fn sum ((l List)) Int
  (match (move l)
    ((Nil) 0)
    ((Cons (bind h Int) (bind t List)) (call add (move h) (call sum (move t))))))
(fn main () Int (call sum (call build {n})))
"
    )
}
