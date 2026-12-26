//! A property test of pattern matching against an oracle. The generator makes one match per
//! program: a scrutinee holding two options, and arms whose patterns nest constructors, literals
//! and catch-alls, from fixed seeds. The oracle works out, over the values the scrutinee can
//! hold, whether the arms are exhaustive and which arm is selected for the value it holds.
//!
//! A program whose arms cover every value must be accepted by the reader and the ownership
//! checker, and must run to the oracle's value, with no compiler bug. A program with a gap must
//! be rejected by the reader as a non-exhaustive match.

use std::collections::BTreeMap;

use iona::pipeline::{self, Failure, Ran};
use iona_base::{Code, Severity, SourceMap};
use iona_core::read;
use iona_vm::Limits;

const HEADER: &str = "(data Opt (None) (Some (v Int)))
(data Pr (Pa (l Opt) (r Opt)))
";

/// The values an option can hold, as the generator and the oracle see them. The literals the
/// patterns name are among them, and one value is named by no pattern.
const DOMAIN: [Option<i64>; 6] = [None, Some(0), Some(1), Some(2), Some(3), Some(9)];

/// A xorshift generator, as in the ownership property: small, deterministic, and std only.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

/// The pattern of an option.
#[derive(Clone, Copy, Debug, PartialEq)]
enum OptPat {
    Wild,
    NoneP,
    SomeWild,
    /// `(Some (bind name Int))`: binds the payload.
    SomeBind,
    /// `(Some n)`: a literal payload.
    SomeLit(i64),
}

/// The pattern of the pair: a catch-all, a binder of the whole value (which moves it), or the
/// constructor with a pattern for each option.
#[derive(Clone, Copy, Debug, PartialEq)]
enum PrPat {
    Wild,
    Bind,
    Pa(OptPat, OptPat),
}

/// An arm's result: a literal, or the first payload the pattern binds.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Body {
    Lit(i64),
    FirstBinder,
}

#[derive(Clone, Debug)]
struct Arm {
    pat: PrPat,
    body: Body,
}

/// A generated program and what the oracle expects of it.
struct Case {
    text: String,
    expect: Expect,
}

#[derive(Debug, PartialEq)]
enum Expect {
    /// The arms cover every value, and the scrutinee selects an arm with this result.
    Value(i64),
    /// Some value matches no arm.
    NonExhaustive,
}

/// The names a binder takes in an arm: `l` for the left option, `r` for the right, and `t` for a
/// whole-value binder. They are unique per arm, so a program never names one twice.
fn binder_names(arm: usize) -> (String, String, String) {
    (format!("bl{arm}"), format!("br{arm}"), format!("bt{arm}"))
}

/// What a pattern binds and whether it matches: `None` when it does not match, else the first
/// payload it binds in left-to-right order (`Some(None)` when it binds none).
fn opt_matches(pat: OptPat, value: Option<i64>) -> Option<Option<i64>> {
    match (pat, value) {
        (OptPat::Wild, _) => Some(None),
        (OptPat::NoneP, None) => Some(None),
        (OptPat::SomeWild, Some(_)) => Some(None),
        (OptPat::SomeBind, Some(x)) => Some(Some(x)),
        (OptPat::SomeLit(n), Some(x)) if n == x => Some(None),
        _ => None,
    }
}

fn pr_matches(pat: PrPat, value: (Option<i64>, Option<i64>)) -> Option<Option<i64>> {
    match pat {
        PrPat::Wild | PrPat::Bind => Some(None),
        PrPat::Pa(l, r) => {
            let first = opt_matches(l, value.0)?;
            let second = opt_matches(r, value.1)?;
            Some(first.or(second))
        }
    }
}

/// The result of the first arm that matches a value, if any arm does.
fn select(arms: &[Arm], value: (Option<i64>, Option<i64>)) -> Option<i64> {
    arms.iter().find_map(|arm| {
        let captured = pr_matches(arm.pat, value)?;
        Some(match arm.body {
            Body::Lit(n) => n,
            Body::FirstBinder => captured.expect("a copied binder is bound by its arm"),
        })
    })
}

/// The oracle: whether the arms cover the whole domain, and what the scrutinee selects.
fn oracle(arms: &[Arm], scrutinee: (Option<i64>, Option<i64>)) -> Expect {
    let exhaustive = DOMAIN
        .iter()
        .all(|&l| DOMAIN.iter().all(|&r| select(arms, (l, r)).is_some()));
    if !exhaustive {
        return Expect::NonExhaustive;
    }
    Expect::Value(select(arms, scrutinee).expect("exhaustive arms select every value"))
}

fn opt_text(value: Option<i64>) -> String {
    match value {
        None => "(new None)".to_string(),
        Some(x) => format!("(new Some {x})"),
    }
}

fn opt_pattern(pat: OptPat, bind: &str) -> String {
    match pat {
        OptPat::Wild => "_".to_string(),
        OptPat::NoneP => "(None)".to_string(),
        OptPat::SomeWild => "(Some _)".to_string(),
        OptPat::SomeBind => format!("(Some (bind {bind} Int))"),
        OptPat::SomeLit(n) => format!("(Some {n})"),
    }
}

fn arm_text(arm: &Arm, index: usize) -> String {
    let (bl, br, bt) = binder_names(index);
    let pat = match arm.pat {
        PrPat::Wild => "_".to_string(),
        PrPat::Bind => format!("(bind {bt} Pr)"),
        PrPat::Pa(l, r) => format!("(Pa {} {})", opt_pattern(l, &bl), opt_pattern(r, &br)),
    };
    let body = match arm.body {
        Body::Lit(n) => n.to_string(),
        Body::FirstBinder => {
            // The first binder in left-to-right order is the left option's, when it binds one.
            let name = match arm.pat {
                PrPat::Pa(OptPat::SomeBind, _) => bl,
                _ => br,
            };
            format!("(copy {name})")
        }
    };
    format!("({pat} {body})")
}

/// Whether a pattern binds an integer, which an arm may copy as its result.
fn binds_int(pat: PrPat) -> bool {
    matches!(
        pat,
        PrPat::Pa(OptPat::SomeBind, _) | PrPat::Pa(_, OptPat::SomeBind)
    )
}

fn random_opt_pat(rng: &mut Rng) -> OptPat {
    match rng.below(7) {
        0 | 1 => OptPat::Wild,
        2 => OptPat::NoneP,
        3 => OptPat::SomeWild,
        4 | 5 => OptPat::SomeBind,
        _ => OptPat::SomeLit(rng.below(4) as i64),
    }
}

fn random_arm(rng: &mut Rng) -> Arm {
    let pat = match rng.below(8) {
        0 => PrPat::Wild,
        1 => PrPat::Bind,
        _ => PrPat::Pa(random_opt_pat(rng), random_opt_pat(rng)),
    };
    let body = if binds_int(pat) && rng.below(3) != 0 {
        Body::FirstBinder
    } else {
        Body::Lit(rng.below(10) as i64)
    };
    Arm { pat, body }
}

fn generate(seed: u64) -> (Case, Vec<Arm>, (Option<i64>, Option<i64>)) {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let count = 1 + rng.below(4);
    let mut arms: Vec<Arm> = (0..count).map(|_| random_arm(&mut rng)).collect();
    if rng.below(3) == 0 {
        // A catch-all last arm makes the arms exhaustive.
        arms.push(Arm {
            pat: PrPat::Wild,
            body: Body::Lit(rng.below(10) as i64),
        });
    }
    let scrutinee = (
        DOMAIN[rng.below(DOMAIN.len())],
        DOMAIN[rng.below(DOMAIN.len())],
    );
    let arm_texts: Vec<String> = arms
        .iter()
        .enumerate()
        .map(|(i, arm)| arm_text(arm, i))
        .collect();
    let text = format!(
        "{HEADER}(fn main () Int
  (let (bind p Pr) (new Pa {} {})
    (match (move p)
      {})))
",
        opt_text(scrutinee.0),
        opt_text(scrutinee.1),
        arm_texts.join("\n      ")
    );
    let expect = oracle(&arms, scrutinee);
    (Case { text, expect }, arms, scrutinee)
}

#[derive(Default, Debug)]
struct Tally {
    generated: usize,
    exhaustive: usize,
    non_exhaustive: usize,
    accepted: usize,
    ran_to_value: usize,
    rejected_by: BTreeMap<String, usize>,
    bugs: Vec<String>,
}

/// Reads, checks and runs one program, and compares it with the oracle.
fn check_case(case: &Case, tally: &mut Tally) {
    let mut map = SourceMap::new();
    let file = map
        .add("generated.core".to_string(), &case.text)
        .expect("a generated file");
    let mut read = read(&mut map, &[file]);
    read.diagnostics
        .extend(pipeline::intrinsic_diagnostics(&read.program));
    let read_errors: Vec<Code> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code)
        .collect();
    match &case.expect {
        Expect::NonExhaustive => {
            tally.non_exhaustive += 1;
            if read_errors != [Code::NonExhaustiveMatch] {
                tally.bugs.push(format!(
                    "a match with a gap was not reported as non-exhaustive: {read_errors:?}\n{}",
                    case.text
                ));
            }
            return;
        }
        Expect::Value(_) => tally.exhaustive += 1,
    }
    if !read_errors.is_empty() {
        tally.bugs.push(format!(
            "an exhaustive match was rejected by the reader: {read_errors:?}\n{}",
            case.text
        ));
        return;
    }
    let owned = iona_check::check(&mut read.program);
    if let Some(first) = owned.iter().find(|d| d.severity() == Severity::Error) {
        *tally
            .rejected_by
            .entry(first.code.name().to_string())
            .or_default() += 1;
        tally.bugs.push(format!(
            "a valid match was rejected by the ownership checker: {}\n{}",
            first.code.name(),
            case.text
        ));
        return;
    }
    tally.accepted += 1;
    let Expect::Value(expected) = case.expect else {
        unreachable!("a gap is returned before the checks");
    };
    match pipeline::run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, .. }) => {
            tally.ran_to_value += 1;
            if text != expected.to_string() {
                tally.bugs.push(format!(
                    "the program returned {text}, the oracle expects {expected}\n{}",
                    case.text
                ));
            }
        }
        Ok(Ran::Stop { name, .. }) => tally
            .bugs
            .push(format!("the program stopped on {name}\n{}", case.text)),
        Err(Failure::Fault(message)) => tally
            .bugs
            .push(format!("the program faulted: {message}\n{}", case.text)),
        Err(other) => tally.bugs.push(format!("{other:?}\n{}", case.text)),
    }
}

/// How many generated programs a run checks: `IONA_DIFF_PROGRAMS`, or a default that keeps the
/// test fast.
fn programs() -> u64 {
    std::env::var("IONA_DIFF_PROGRAMS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(2000)
}

#[test]
fn nested_and_catch_all_matches_agree_with_the_oracle() {
    let mut tally = Tally::default();
    let mut shapes = BTreeMap::new();
    for seed in 1..=programs() {
        let (case, arms, _) = generate(seed);
        tally.generated += 1;
        for arm in &arms {
            let shape = match arm.pat {
                PrPat::Wild => "catch-all arm",
                PrPat::Bind => "binder catch-all arm",
                PrPat::Pa(l, r) if l == OptPat::Wild || r == OptPat::Wild => {
                    "constructor arm with a catch-all part"
                }
                PrPat::Pa(..) => "constructor arm with nested patterns",
            };
            *shapes.entry(shape).or_insert(0usize) += 1;
        }
        check_case(&case, &mut tally);
    }
    eprintln!("pattern property: {tally:?}\nshapes: {shapes:?}");
    assert!(
        tally.bugs.is_empty(),
        "pattern bugs:\n{}",
        tally.bugs.join("\n---\n")
    );
    assert!(
        tally.ran_to_value > 0,
        "the generator produced no runnable match"
    );
    assert!(
        tally.non_exhaustive > 0,
        "the generator never produced a gap"
    );
    for shape in [
        "catch-all arm",
        "binder catch-all arm",
        "constructor arm with nested patterns",
        "constructor arm with a catch-all part",
    ] {
        assert!(
            shapes.get(shape).is_some_and(|&n| n > 0),
            "the generator never offers: {shape}"
        );
    }
}
