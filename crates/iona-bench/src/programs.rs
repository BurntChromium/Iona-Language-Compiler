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
(partial (fn build ((n Int)) List
  (match (call eq (copy n) 0)
    ((True) (new Nil))
    ((False) (new Cons (copy n) (call build (call sub (copy n) 1)))))))
(fn sum ((l List)) Int
  (match (move l)
    ((Nil) 0)
    ((Cons (bind h Int) (bind t List)) (call add (move h) (call sum (move t))))))
(partial (fn main () Int (call sum (call build {n}))))
"
    )
}

/// `n` references, each viewing a field of one owned record, all live across `n` writes to the
/// record's other field. Each liveness check walks the place's ancestors, so the cost must not
/// grow with the number of writes.
pub fn live_references(n: usize) -> String {
    let refs = n.max(2) / 2;
    let writes = n.max(2) / 2;
    let mut out = String::from(
        "(data Point (P (x Int) (y Int)))\n(fn main () Int\n  (let (bind p Point) (new P 1 2)\n",
    );
    for i in 0..refs {
        writeln!(out, "(let (bind r{i} (ref view Int)) (view p.x)").unwrap();
    }
    for i in 0..writes {
        writeln!(out, "(seq (assign p.y {i})").unwrap();
    }
    out.push_str("(copy r0)");
    for _ in 0..writes {
        out.push(')');
    }
    for _ in 0..refs + 2 {
        out.push(')');
    }
    out.push('\n');
    out
}

/// `n` matches, each nested in the first arm of the last, all by reference on one owned sum.
/// Each match joins its arms, so the cost must be linear in the nesting.
pub fn nested_matches(n: usize) -> String {
    let depth = n.max(1);
    let mut out = String::from(
        "(data Opt (None) (Some (v Int)))\n(fn main () Int\n  (let (bind o Opt) (new Some 1)\n",
    );
    for i in 0..depth {
        writeln!(out, "(match (view o) ((Some (bind v{i} (ref view Int)))").unwrap();
    }
    out.push_str("(copy v0)");
    for _ in 0..depth {
        out.push_str(") ((None) 0))");
    }
    out.push_str("))\n");
    out
}

/// A match with `n` arms, each a constructor nested with a literal, and a catch-all last. The
/// scrutinee selects the last constructor arm, so the lowering walks every arm's pattern and the
/// cost must be linear in the number of arms.
pub fn wide_nested_arms(n: usize) -> String {
    let n = n.max(1);
    let mut out = format!(
        "(data Opt (None) (Some (v Int)))\n(data Pr (Pa (l Opt) (r Opt)))\n\
         (fn main () Int\n  (let (bind p Pr) (new Pa (new Some {}) (new None))\n    (match (move p)\n",
        n - 1
    );
    for i in 0..n {
        writeln!(out, "      ((Pa (Some {i}) (None)) {i})").unwrap();
    }
    out.push_str("      (_ 0))))\n");
    out
}

/// A match of `n` nested arms with no catch-all: each arm names one left payload, and a final
/// arm takes the rest. The match is exhaustive, so the check must read every arm, and its cost
/// must be linear in the number of arms.
pub fn wide_nested_exhaustive(n: usize) -> String {
    let n = n.max(1);
    let mut out = format!(
        "(data Opt (None) (Some (v Int)))\n(data Pr (Pa (l Opt) (r Opt)))\n\
         (fn main () Int\n  (let (bind p Pr) (new Pa (new Some {}) (new None))\n    (match (move p)\n",
        n - 1
    );
    for i in 0..n {
        writeln!(out, "      ((Pa (Some {i}) _) {i})").unwrap();
    }
    out.push_str("      ((Pa _ _) 0))))\n");
    out
}

/// A match with `n` arms, where arm `i` moves local `i` and leaves the others owned. Each join
/// releases the `n - 1` locals that the taken arm did not move.
pub fn wide_match_each_arm_moves_one(n: usize) -> String {
    let n = n.max(1);
    let ctors: String = (0..n).map(|i| format!(" (C{i})")).collect();
    let mut out = format!("(data Pick{ctors})\n(fn main () Int\n");
    for i in 0..n {
        writeln!(out, "  (let (bind x{i} Int) {i}").unwrap();
    }
    out.push_str("  (match (new C0)\n");
    for i in 0..n {
        writeln!(out, "    ((C{i}) (let (bind t Int) (move x{i}) (copy t)))").unwrap();
    }
    out.push_str("  ))");
    out.push_str(&")".repeat(n));
    out.push('\n');
    out
}

/// `n` functions, each passing a reference to the next and returning it: a chain of contracts,
/// each one built from the next.
pub fn call_chain(n: usize) -> String {
    let n = n.max(1);
    let mut out = String::from("(data Point (P (x Int) (y Int)))\n");
    for i in 0..n - 1 {
        writeln!(
            out,
            "(fn g{i} ((p (ref view Point))) (ref view Int) (call g{} (view p)))",
            i + 1
        )
        .unwrap();
    }
    writeln!(
        out,
        "(fn g{} ((p (ref view Point))) (ref view Int) (view p.x))",
        n - 1
    )
    .unwrap();
    out.push_str(
        "(fn main () Int
  (let (bind p Point) (new P 1 2)
    (let (bind r (ref view Int)) (call g0 (view p))
      (copy r))))
",
    );
    out
}

/// `n` mutually recursive functions, each returning a reference to a payload or the result of
/// the next. They form one strongly connected component, whose contracts are iterated to a
/// fixed point.
pub fn recursive_component(n: usize) -> String {
    let n = n.max(2);
    let mut out =
        String::from("(data Point (P (x Int) (y Int)))\n(data Opt (None) (Some (v Int)))\n");
    for i in 0..n {
        write!(
            out,
            "(fn h{i} ((p (ref view Point)) (q (ref view Opt))) (ref view Int)
  (match (view q)
    ((Some (bind v (ref view Int))) (view v))
    ((None) (call h{} (view p) (view q)))))
",
            (i + 1) % n
        )
        .unwrap();
    }
    out.push_str(
        "(fn main () Int
  (let (bind p Point) (new P 1 2)
    (let (bind o Opt) (new None)
      (let (bind r (ref view Int)) (call h0 (view p) (view o))
        (copy r)))))
",
    );
    out
}

/// A match with `n` arms, where arm `i` borrows local `i`, and the result is a reference joined
/// from all of them. Past the origin cap the join merges the origins, so the cost of the join
/// must stay linear in the number of arms. The last arm is taken, so the result is `n - 1`.
pub fn wide_reference_join(n: usize) -> String {
    let n = n.max(1);
    let ctors: String = (0..n).map(|i| format!(" (C{i})")).collect();
    let mut out = format!("(data Pick{ctors})\n(fn main () Int\n");
    for i in 0..n {
        writeln!(out, "  (let (bind a{i} Int) {i}").unwrap();
    }
    out.push_str("  (let (bind r (ref view Int)) (match (new C");
    writeln!(out, "{})", n - 1).unwrap();
    for i in 0..n {
        writeln!(out, "    ((C{i}) (view a{i}))").unwrap();
    }
    out.push_str("  ) (copy r)))");
    out.push_str(&")".repeat(n));
    out.push('\n');
    out
}

/// A match on an `Int` with `n` distinct literal arms, and a catch-all last. Each arm is compared
/// once per call, so the lowering must find the literals distinct in linear time.
pub fn wide_literal_match(n: usize) -> String {
    let n = n.max(1);
    let mut out = String::from("(fn pick ((x Int)) Int\n  (match (copy x)\n");
    for i in 0..n {
        writeln!(out, "    ({} {i})", i * 3).unwrap();
    }
    out.push_str("    (_ 0)))\n");
    writeln!(out, "(fn main () Int (call pick {}))", (n - 1) * 3).unwrap();
    out
}

/// A data type of `n` nullary constructors, and a match with one arm for each. The match is
/// exhaustive and flat, so the lowering must check that each constructor is named once in linear
/// time.
pub fn wide_constructor_match(n: usize) -> String {
    let n = n.max(1);
    let mut out = String::from("(data E");
    for i in 0..n {
        write!(out, " (C{i})").unwrap();
    }
    out.push_str(")\n(fn pick ((x E)) Int\n  (match (move x)\n");
    for i in 0..n {
        writeln!(out, "    ((C{i}) {i})").unwrap();
    }
    out.push_str("))\n");
    writeln!(out, "(fn main () Int (call pick (new C{})))", n - 1).unwrap();
    out
}

/// A data type of `n` nullary constructors, and a second type with `n` fields of the first. The
/// second type is built and dropped, so its glue visits every field: each field's word-or-heap
/// decision must cost a constant, not a scan of the first type's constructors.
pub fn product_types(n: usize) -> String {
    let n = n.max(1);
    let mut out = String::from("(data Big");
    for i in 0..n {
        write!(out, " (C{i})").unwrap();
    }
    out.push_str(")\n(data H (H");
    for i in 0..n {
        write!(out, " (f{i} Big)").unwrap();
    }
    out.push_str("))\n(fn main () Int (let (bind h H) (new H");
    for _ in 0..n {
        out.push_str(" (new C0)");
    }
    out.push_str(") 0))\n");
    out
}

/// The locals that `deep_chain_matches` moves in its innermost arm.
const CHAIN_LOCALS: usize = 400;

/// `n` matches nested in one another, each a chain-form match (a catch-all second arm), with
/// `CHAIN_LOCALS` owned locals moved in the innermost arm. Each level's arm changes every local,
/// so the cost of a level must not grow with the open blocks above it times the locals changed:
/// it must be the changes its own paths make.
pub fn deep_chain_matches(n: usize) -> String {
    let depth = n.max(1);
    let mut out = String::from(
        "(data Opt (None) (Some (v Opt)))\n(fn main () Int\n  (let (bind o Opt) (new None)\n",
    );
    for i in 0..CHAIN_LOCALS {
        writeln!(out, "  (let (bind x{i} Opt) (new None)").unwrap();
    }
    for level in 0..depth {
        write!(
            out,
            "(match (view o) ((Some (bind w{level} (ref view Opt)))"
        )
        .unwrap();
    }
    for i in 0..CHAIN_LOCALS {
        write!(out, "(let (bind t{i} Opt) (move x{i}) ").unwrap();
    }
    out.push('1');
    for _ in 0..CHAIN_LOCALS {
        out.push(')');
    }
    for _ in 0..depth {
        out.push_str(") (_ 0))");
    }
    out.push_str(&")".repeat(CHAIN_LOCALS + 2));
    out.push('\n');
    out
}

/// A function with `n` live owned locals and a match of `n` arms. No arm uses a local, and each
/// arm's value is a call, so every arm leaves the function with all `n` locals still to release.
/// The arms are not tail calls.
/// Lowering must release each local once, not once per arm.
pub fn live_locals_match(n: usize) -> String {
    let n = n.max(1);
    let mut out =
        String::from("(data L (Nil) (Cons (h Int) (t L)))\n(fn sink ((k Int)) Int (copy k))\n");
    out.push_str("(fn f ((k Int)) Int\n");
    for i in 0..n {
        writeln!(out, "  (let (bind v{i} L) (new Cons 0 (new Nil))").unwrap();
    }
    out.push_str("    (match (copy k)\n");
    for i in 0..n {
        writeln!(out, "      ({i} (call add (call sink {i}) 0))").unwrap();
    }
    out.push_str("      (_ (call sink 0))");
    for _ in 0..n {
        out.push(')');
    }
    out.push_str("))\n(fn main () Int (call f 1))\n");
    out
}

/// The same locals as [`live_locals_match`], and each arm is a tail call. A tail call must release
/// the locals before it, so the releases are written once for the body, and each arm only exits
/// to them and names its call.
pub fn live_locals_tail_calls(n: usize) -> String {
    let n = n.max(1);
    let mut out =
        String::from("(data L (Nil) (Cons (h Int) (t L)))\n(fn sink ((k Int)) Int (copy k))\n");
    out.push_str("(fn f ((k Int)) Int\n");
    for i in 0..n {
        writeln!(out, "  (let (bind v{i} L) (new Cons 0 (new Nil))").unwrap();
    }
    out.push_str("    (match (copy k)\n");
    for i in 0..n {
        writeln!(out, "      ({i} (call sink {i}))").unwrap();
    }
    out.push_str("      (_ (call sink 0))");
    for _ in 0..n {
        out.push(')');
    }
    out.push_str("))\n(fn main () Int (call f 1))\n");
    out
}

/// The same locals, and a self-recursive match: every arm but the first calls `f` in tail position
/// with `k - 1`, and the first returns. A tail call to `f` releases the `n` locals before it, so
/// the releases must be written once for the body, not once per arm. The call from `main` is
/// short, so the run stays linear in `n`.
pub fn live_locals_self_tail(n: usize) -> String {
    let n = n.max(2);
    let mut out =
        String::from("(data L (Nil) (Cons (h Int) (t L)))\n(fn sink ((k Int)) Int (copy k))\n");
    out.push_str("(fn f ((k Int)) Int\n");
    for i in 0..n {
        writeln!(out, "  (let (bind v{i} L) (new Cons 0 (new Nil))").unwrap();
    }
    out.push_str("    (match (copy k)\n");
    out.push_str("      (0 (call sink 0))\n");
    for i in 1..n {
        writeln!(out, "      ({i} (call f (call sub (copy k) 1)))").unwrap();
    }
    out.push_str("      (_ (call f (call sub (copy k) 1)))");
    for _ in 0..n {
        out.push(')');
    }
    out.push_str("))\n(fn main () Int (call f 3))\n");
    out
}
