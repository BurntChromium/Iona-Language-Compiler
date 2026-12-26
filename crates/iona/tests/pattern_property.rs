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

// Owned recursive parts: a pair of lists, matched by move, by view, or by edit.

const LIST_HEADER: &str = "(data List (Nil) (Cons (h Int) (t List)))
(data Pr (Pa (l List) (r List)))
";

/// The elements a list can hold, and the lengths it can have, bound the owned domain. Patterns
/// are at most three constructors deep, so a list longer than three behaves like one of three.
const ELEMS: [i64; 3] = [0, 1, 9];
const MAX_LEN: usize = 3;

/// A pattern for an element.
#[derive(Clone, Debug, PartialEq)]
enum Elem {
    Wild,
    /// A binder of the element, numbered within its arm.
    Bind(u8),
    Lit(i64),
}

/// A pattern for a list.
#[derive(Clone, Debug, PartialEq)]
enum ListPat {
    Wild,
    /// A binder of the whole list (the tail of a constructor, or a top-level part).
    Bind(u8),
    Nil,
    Cons(Elem, Box<ListPat>),
}

/// The mode a list pair is matched in. A move takes owned parts; a view or an edit binds
/// references to them.
#[derive(Clone, Copy, Debug, PartialEq)]
enum OwnedMode {
    Move,
    View,
    Edit,
}

/// What an arm's body does with the parts it binds.
#[derive(Clone, Debug, PartialEq)]
enum OwnedBody {
    Lit(i64),
    /// Copies the head of the left list, which the arm binds.
    CopyHead,
    /// Moves the tail of the left list (by move only), drops it, and yields the literal.
    MoveTail(u8, i64),
    /// Replaces the tail of the left list through its edit binder (by edit only), then yields
    /// the literal.
    EditTail(u8, i64),
}

#[derive(Clone, Debug)]
struct OwnedArm {
    /// The left list's pattern, the right list's pattern, or a whole-value catch-all.
    pat: OwnedPat,
    body: OwnedBody,
}

#[derive(Clone, Debug)]
enum OwnedPat {
    Pair(ListPat, ListPat),
    /// `_`, or a binder of the whole pair (`(bind w Pr)`) which is dropped unread.
    Catch {
        bind: Option<u8>,
    },
}

fn gen_elem(rng: &mut Rng, next: &mut u8) -> Elem {
    match rng.below(4) {
        0 => Elem::Wild,
        1 | 2 => {
            *next += 1;
            Elem::Bind(*next)
        }
        _ => Elem::Lit(ELEMS[rng.below(2)]),
    }
}

fn gen_list(rng: &mut Rng, depth: usize, next: &mut u8) -> ListPat {
    if depth == 0 {
        return match rng.below(3) {
            0 => ListPat::Wild,
            1 => {
                *next += 1;
                ListPat::Bind(*next)
            }
            _ => ListPat::Nil,
        };
    }
    match rng.below(6) {
        0 => ListPat::Wild,
        1 => {
            *next += 1;
            ListPat::Bind(*next)
        }
        2 => ListPat::Nil,
        _ => {
            let head = gen_elem(rng, next);
            let tail = gen_list(rng, depth - 1, next);
            ListPat::Cons(head, Box::new(tail))
        }
    }
}

fn elem_ok(pat: &Elem, value: i64) -> bool {
    match pat {
        Elem::Wild | Elem::Bind(_) => true,
        Elem::Lit(n) => *n == value,
    }
}

fn list_ok(pat: &ListPat, value: &[i64]) -> bool {
    match pat {
        ListPat::Wild | ListPat::Bind(_) => true,
        ListPat::Nil => value.is_empty(),
        ListPat::Cons(head, tail) => match value.split_first() {
            Some((first, rest)) => elem_ok(head, *first) && list_ok(tail, rest),
            None => false,
        },
    }
}

fn owned_arm_matches(arm: &OwnedArm, left: &[i64], right: &[i64]) -> bool {
    match &arm.pat {
        OwnedPat::Catch { .. } => true,
        OwnedPat::Pair(l, r) => list_ok(l, left) && list_ok(r, right),
    }
}

/// The value of an arm on a matching pair: the literal, or the left head, which the arm binds
/// only when its pattern says so, and which is therefore present.
fn owned_arm_value(arm: &OwnedArm, left: &[i64]) -> i64 {
    match arm.body {
        OwnedBody::Lit(n) | OwnedBody::MoveTail(_, n) | OwnedBody::EditTail(_, n) => n,
        OwnedBody::CopyHead => left[0],
    }
}

/// The oracle over the owned domain: whether the arms cover every pair in it, and the value the
/// scrutinee selects.
fn owned_oracle(arms: &[OwnedArm], left: &[i64], right: &[i64]) -> Expect {
    let select = |l: &[i64], r: &[i64]| {
        arms.iter()
            .find(|arm| owned_arm_matches(arm, l, r))
            .map(|arm| owned_arm_value(arm, l))
    };
    let lists = domain_lists();
    let exhaustive = lists
        .iter()
        .all(|l| lists.iter().all(|r| select(l, r).is_some()));
    if !exhaustive {
        return Expect::NonExhaustive;
    }
    Expect::Value(select(left, right).expect("exhaustive arms select every pair"))
}

/// Every list the owned domain holds, of length at most `MAX_LEN` over `ELEMS`.
fn domain_lists() -> Vec<Vec<i64>> {
    let mut out: Vec<Vec<i64>> = vec![Vec::new()];
    let mut frontier = vec![Vec::new()];
    for _ in 0..MAX_LEN {
        let mut next = Vec::new();
        for list in &frontier {
            for &e in &ELEMS {
                let mut grown = list.clone();
                grown.push(e);
                next.push(grown);
            }
        }
        out.extend(next.iter().cloned());
        frontier = next;
    }
    out
}

fn list_text(value: &[i64]) -> String {
    let mut text = "(new Nil)".to_string();
    for &e in value.iter().rev() {
        text = format!("(new Cons {e} {text})");
    }
    text
}

fn mode_binder(mode: OwnedMode, ty: &str) -> String {
    match mode {
        OwnedMode::Move => ty.to_string(),
        OwnedMode::View => format!("(ref view {ty})"),
        OwnedMode::Edit => format!("(ref edit {ty})"),
    }
}

fn render_elem(pat: &Elem, arm: usize, mode: OwnedMode) -> String {
    match pat {
        Elem::Wild => "_".to_string(),
        Elem::Bind(id) => format!("(bind b{arm}_{id} {})", mode_binder(mode, "Int")),
        Elem::Lit(n) => n.to_string(),
    }
}

fn render_list(pat: &ListPat, arm: usize, mode: OwnedMode) -> String {
    match pat {
        ListPat::Wild => "_".to_string(),
        ListPat::Bind(id) => format!("(bind b{arm}_{id} {})", mode_binder(mode, "List")),
        ListPat::Nil => "(Nil)".to_string(),
        ListPat::Cons(head, tail) => format!(
            "(Cons {} {})",
            render_elem(head, arm, mode),
            render_list(tail, arm, mode)
        ),
    }
}

fn render_owned_arm(arm: &OwnedArm, index: usize, mode: OwnedMode) -> String {
    let pat = match &arm.pat {
        OwnedPat::Catch { bind: None } => "_".to_string(),
        OwnedPat::Catch { bind: Some(id) } => {
            format!("(bind b{index}_{id} {})", mode_binder(mode, "Pr"))
        }
        OwnedPat::Pair(l, r) => format!(
            "(Pa {} {})",
            render_list(l, index, mode),
            render_list(r, index, mode)
        ),
    };
    let body = match &arm.body {
        OwnedBody::Lit(n) => n.to_string(),
        OwnedBody::CopyHead => {
            let OwnedPat::Pair(ListPat::Cons(Elem::Bind(id), _), _) = arm.pat else {
                unreachable!("a head copy binds the left head");
            };
            format!("(copy b{index}_{id})")
        }
        OwnedBody::MoveTail(id, n) => {
            format!("(let (bind z{index} List) (move b{index}_{id}) {n})")
        }
        OwnedBody::EditTail(id, n) => {
            format!("(seq (assign b{index}_{id} (new Nil)) {n})")
        }
    };
    format!("({pat} {body})")
}

/// The left tail binder of an arm, when its left pattern is `(Cons _ (bind t))`.
fn left_tail_binder(pat: &OwnedPat) -> Option<u8> {
    match pat {
        OwnedPat::Pair(ListPat::Cons(_, tail), _) => match **tail {
            ListPat::Bind(id) => Some(id),
            _ => None,
        },
        _ => None,
    }
}

fn left_head_binder(pat: &OwnedPat) -> Option<u8> {
    match pat {
        OwnedPat::Pair(ListPat::Cons(Elem::Bind(id), _), _) => Some(*id),
        _ => None,
    }
}

fn random_owned_arm(rng: &mut Rng, mode: OwnedMode) -> OwnedArm {
    let mut next = 0u8;
    let pat = match rng.below(7) {
        0 => OwnedPat::Catch { bind: None },
        1 => {
            next += 1;
            OwnedPat::Catch { bind: Some(next) }
        }
        _ => OwnedPat::Pair(gen_list(rng, 3, &mut next), gen_list(rng, 2, &mut next)),
    };
    let body = match rng.below(5) {
        0 => OwnedBody::CopyHead,
        1 => match (mode, left_tail_binder(&pat)) {
            (OwnedMode::Move, Some(id)) => OwnedBody::MoveTail(id, rng.below(10) as i64),
            (OwnedMode::Edit, Some(id)) => OwnedBody::EditTail(id, rng.below(10) as i64),
            _ => OwnedBody::Lit(rng.below(10) as i64),
        },
        _ => OwnedBody::Lit(rng.below(10) as i64),
    };
    // A head copy needs a left head binder, and a catch-all cannot bind a body value it does not
    // have; both fall back to a literal.
    let body = match body {
        OwnedBody::CopyHead if left_head_binder(&pat).is_none() => {
            OwnedBody::Lit(rng.below(10) as i64)
        }
        other => other,
    };
    OwnedArm { pat, body }
}

fn generate_owned(seed: u64) -> (Case, Vec<OwnedArm>, OwnedMode, Vec<i64>, Vec<i64>) {
    let mut rng = Rng(seed.wrapping_mul(0xD1B5_4A32_D192_ED03) | 1);
    let mode = [OwnedMode::Move, OwnedMode::View, OwnedMode::Edit][rng.below(3)];
    let count = 1 + rng.below(4);
    let mut arms: Vec<OwnedArm> = (0..count)
        .map(|_| random_owned_arm(&mut rng, mode))
        .collect();
    if rng.below(3) == 0 {
        arms.push(OwnedArm {
            pat: OwnedPat::Catch { bind: None },
            body: OwnedBody::Lit(rng.below(10) as i64),
        });
    }
    let random_list = |rng: &mut Rng| -> Vec<i64> {
        let len = rng.below(MAX_LEN + 1);
        (0..len).map(|_| ELEMS[rng.below(ELEMS.len())]).collect()
    };
    let left = random_list(&mut rng);
    let right = random_list(&mut rng);
    let scrut = match mode {
        OwnedMode::Move => "(move p)",
        OwnedMode::View => "(view p)",
        OwnedMode::Edit => "(edit p)",
    };
    let arm_texts: Vec<String> = arms
        .iter()
        .enumerate()
        .map(|(i, arm)| render_owned_arm(arm, i, mode))
        .collect();
    let text = format!(
        "{LIST_HEADER}(fn main () Int
  (let (bind p Pr) (new Pa {} {})
    (match {scrut}
      {})))
",
        list_text(&left),
        list_text(&right),
        arm_texts.join("\n      ")
    );
    let expect = owned_oracle(&arms, &left, &right);
    (Case { text, expect }, arms, mode, left, right)
}

#[test]
fn owned_matches_agree_with_the_oracle_and_leave_no_leak() {
    let mut tally = Tally::default();
    let mut shapes: BTreeMap<&'static str, usize> = BTreeMap::new();
    for seed in 1..=programs() {
        let (case, arms, mode, _, _) = generate_owned(seed);
        tally.generated += 1;
        for arm in &arms {
            let shape = match (&arm.body, mode) {
                (OwnedBody::MoveTail(..), _) => "moved tail, then dropped",
                (OwnedBody::EditTail(..), _) => "edit through a nested reference binder",
                (OwnedBody::CopyHead, _) => "copy of a nested reference or element",
                _ => "literal body",
            };
            *shapes.entry(shape).or_insert(0) += 1;
            if let OwnedPat::Pair(l, r) = &arm.pat
                && (has_unbound_owned(l) || has_unbound_owned(r))
            {
                *shapes.entry("owned part left unbound").or_insert(0) += 1;
            }
            if matches!(arm.pat, OwnedPat::Catch { bind: Some(_) }) {
                *shapes
                    .entry("whole value bound by a catch-all")
                    .or_insert(0) += 1;
            }
        }
        check_case(&case, &mut tally);
    }
    eprintln!("owned pattern property: {tally:?}\nshapes: {shapes:?}");
    assert!(
        tally.bugs.is_empty(),
        "owned pattern bugs:\n{}",
        tally.bugs.join("\n---\n")
    );
    assert!(
        tally.ran_to_value > 0,
        "the generator produced no runnable match"
    );
    for shape in [
        "moved tail, then dropped",
        "edit through a nested reference binder",
        "owned part left unbound",
        "whole value bound by a catch-all",
    ] {
        assert!(
            shapes.get(shape).is_some_and(|&n| n > 0),
            "the generator never offers: {shape}"
        );
    }
}

/// Whether a list pattern leaves an owned part unbound: a wildcard or a constructor's tail that
/// no binder takes.
fn has_unbound_owned(pat: &ListPat) -> bool {
    match pat {
        ListPat::Wild => true,
        ListPat::Bind(_) | ListPat::Nil => false,
        ListPat::Cons(_, tail) => has_unbound_owned(tail),
    }
}
