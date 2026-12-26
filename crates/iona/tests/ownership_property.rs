//! A property test of the ownership checker against the VM. The generator makes small
//! programs over records, sums, references, writes, moves, matches and calls, from fixed seeds,
//! so every run checks the same programs. Each program the checker accepts must run without a
//! compiler bug: the checker may reject more than it must, but it must not accept a program
//! that the interpreter cannot run.

use std::collections::{BTreeMap, BTreeSet};

use iona::pipeline::{self, Failure, Ran};
use iona_base::{Severity, SourceMap};
use iona_core::read;
use iona_vm::Limits;
// Temporary, for the differential run against the interpreter: removed with iona-eval.
use iona_eval::{Options, Outcome as InterpOutcome, check_intrinsics, run as interpret};

const HEADER: &str = "(data Point (P (x Int) (y Int)))
(data Opt (None) (Some (v Int)))
(fn bump ((p (ref edit Point))) Unit (seq (assign p.x 9) (new Unit)))
(fn setopt ((o (ref edit Opt))) Unit (seq (assign o (new None)) (new Unit)))
(fn get ((p (ref view Point))) (ref view Int) (view p.x))
(fn pair ((a (ref edit Int)) (b (ref view Int))) Int (disjoint a b)
  (seq (assign a 1) (copy b)))
(fn viewtwo ((a (ref view Int)) (b (ref view Int))) Int (let (bind u Int) (copy a) (copy b)))
(fn both ((a (ref edit Point)) (b (ref edit Point))) Int (seq (assign a.x 1) (copy b.x)))
(fn bothd ((a (ref edit Point)) (b (ref edit Point))) Int (disjoint a b)
  (seq (assign a.x 1) (copy b.x)))
";

/// A xorshift generator: small, deterministic, and std only.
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

    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
}

/// What a name in scope holds.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Kind {
    Int,
    Point,
    Opt,
    ViewInt,
    EditInt,
    ViewPoint,
    EditPoint,
}

struct Gen {
    rng: Rng,
    next_name: usize,
    scope: Vec<(String, Kind)>,
    /// The shapes the program under construction contains, for the tally.
    features: BTreeSet<&'static str>,
}

impl Gen {
    fn fresh(&mut self) -> String {
        self.next_name += 1;
        format!("v{}", self.next_name)
    }

    /// The places holding an integer that can be read, as paths.
    fn readable_ints(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (name, kind) in &self.scope {
            match kind {
                Kind::Int | Kind::ViewInt | Kind::EditInt => out.push(name.clone()),
                Kind::Point | Kind::ViewPoint | Kind::EditPoint => {
                    out.push(format!("{name}.x"));
                    out.push(format!("{name}.y"));
                }
                Kind::Opt => {}
            }
        }
        out
    }

    /// The places holding an integer that can be written: owned, or reached by an edit.
    fn writable_ints(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (name, kind) in &self.scope {
            match kind {
                Kind::Int | Kind::EditInt => out.push(name.clone()),
                Kind::Point | Kind::EditPoint => {
                    out.push(format!("{name}.x"));
                    out.push(format!("{name}.y"));
                }
                _ => {}
            }
        }
        out
    }

    /// Names of one kind, for the forms that take a specific kind.
    fn names_of(&self, wanted: &[Kind]) -> Vec<String> {
        self.scope
            .iter()
            .filter(|(_, k)| wanted.contains(k))
            .map(|(n, _)| n.clone())
            .collect()
    }

    fn pick(&mut self, items: &[String]) -> Option<String> {
        if items.is_empty() {
            None
        } else {
            Some(items[self.rng.below(items.len())].clone())
        }
    }

    fn literal(&mut self) -> String {
        self.rng.below(10).to_string()
    }

    /// An expression of type `Int`.
    fn int_expr(&mut self, depth: usize) -> String {
        if depth == 0 || self.rng.chance(20) {
            return match self.pick(&self.readable_ints()) {
                Some(place) if self.rng.chance(70) => format!("(copy {place})"),
                _ => self.literal(),
            };
        }
        match self.rng.below(14) {
            0 | 1 => {
                let a = self.int_expr(depth - 1);
                let b = self.int_expr(depth - 1);
                format!("(call add {a} {b})")
            }
            2 => {
                let name = self.fresh();
                let value = self.int_expr(depth - 1);
                self.scope.push((name.clone(), Kind::Int));
                let body = self.int_expr(depth - 1);
                self.scope.pop();
                format!("(let (bind {name} Int) {value} {body})")
            }
            3 => {
                let Some(place) = self.pick(&self.readable_ints()) else {
                    return self.literal();
                };
                let name = self.fresh();
                let view = self.rng.chance(60);
                let (mode, kind) = if view {
                    ("view", Kind::ViewInt)
                } else {
                    ("edit", Kind::EditInt)
                };
                let placed = if view || self.writable_ints().contains(&place) {
                    place
                } else {
                    return self.literal();
                };
                self.scope.push((name.clone(), kind));
                let body = self.int_expr(depth - 1);
                self.scope.pop();
                format!("(let (bind {name} (ref {mode} Int)) ({mode} {placed}) {body})")
            }
            4 => {
                let names = self.names_of(&[Kind::Point, Kind::ViewPoint, Kind::EditPoint]);
                let Some(point) = self.pick(&names) else {
                    return self.literal();
                };
                let name = self.fresh();
                if self.rng.chance(50) {
                    self.scope.push((name.clone(), Kind::ViewInt));
                    let body = self.int_expr(depth - 1);
                    self.scope.pop();
                    format!("(let (bind {name} (ref view Int)) (call get (view {point})) {body})")
                } else {
                    let owned = self.names_of(&[Kind::Point]);
                    let Some(source) = self.pick(&owned) else {
                        return self.literal();
                    };
                    let mode = if self.rng.chance(50) { "view" } else { "edit" };
                    let kind = if mode == "view" {
                        Kind::ViewPoint
                    } else {
                        Kind::EditPoint
                    };
                    self.scope.push((name.clone(), kind));
                    let body = self.int_expr(depth - 1);
                    self.scope.pop();
                    format!("(let (bind {name} (ref {mode} Point)) ({mode} {source}) {body})")
                }
            }
            5 => {
                let names = self.names_of(&[Kind::Point]);
                let Some(point) = self.pick(&names) else {
                    return self.literal();
                };
                let name = self.fresh();
                self.scope.push((name.clone(), Kind::Point));
                let body = self.int_expr(depth - 1);
                self.scope.pop();
                let value = if self.rng.chance(50) {
                    format!("(move {point})")
                } else {
                    let a = self.int_expr(depth - 1);
                    format!("(new P {a} 2)")
                };
                format!("(let (bind {name} Point) {value} {body})")
            }
            6 => {
                let names = self.names_of(&[Kind::Opt]);
                let Some(opt) = self.pick(&names) else {
                    return self.literal();
                };
                let name = self.fresh();
                let view = self.rng.chance(50);
                let arm1 = if view && self.rng.chance(40) {
                    // The option is overwritten while a view of its payload is live.
                    self.features.insert("write under a live payload view");
                    format!("(seq (call setopt (edit {opt})) (copy {name}))")
                } else {
                    let kind = if view { Kind::ViewInt } else { Kind::Int };
                    self.scope.push((name.clone(), kind));
                    let e = self.int_expr(depth - 1);
                    self.scope.pop();
                    e
                };
                let arm2 = self.int_expr(depth - 1);
                if !view {
                    format!(
                        "(match (move {opt}) ((Some (bind {name} Int)) {arm1}) ((None) {arm2}))"
                    )
                } else {
                    format!(
                        "(match (view {opt}) ((Some (bind {name} (ref view Int))) {arm1}) ((None) {arm2}))"
                    )
                }
            }
            7 => {
                let stmt = self.stmt(depth - 1);
                let body = self.int_expr(depth - 1);
                format!("(seq {stmt} {body})")
            }
            8 => {
                let Some(target) = self.pick(&self.writable_ints()) else {
                    return self.literal();
                };
                let Some(source) = self.pick(&self.readable_ints()) else {
                    return self.literal();
                };
                format!("(call pair (edit {target}) (view {source}))")
            }
            9 => {
                let points = self.names_of(&[Kind::Point]);
                let (Some(a), Some(b)) = (self.pick(&points), self.pick(&points)) else {
                    return self.literal();
                };
                let (name, feature) = if self.rng.chance(50) {
                    ("both", "reference parameters that may alias")
                } else {
                    ("bothd", "disjoint reference parameters")
                };
                self.features.insert(feature);
                self.features.insert("write through a reference parameter");
                if a == b {
                    self.features.insert("same variable passed twice");
                }
                format!("(call {name} (edit {a}) (edit {b}))")
            }
            10 => {
                // A local moved in one arm of a match, with a reference to it taken before the
                // match and used in the other arm, in either order.
                let points = self.names_of(&[Kind::Point]);
                let ints = self.names_of(&[Kind::Int]);
                let (owner, path, moved) = if !points.is_empty() && self.rng.chance(50) {
                    let x = self.pick(&points).unwrap_or_default();
                    (
                        x.clone(),
                        format!("{x}.x"),
                        format!("(let (bind {{t}} Point) (move {x}) (copy {{t}}.x))"),
                    )
                } else if let Some(x) = self.pick(&ints) {
                    (
                        x.clone(),
                        x.clone(),
                        format!("(let (bind {{t}} Int) (move {x}) (copy {{t}}))"),
                    )
                } else {
                    return self.literal();
                };
                let _ = owner;
                let (r, t) = (self.fresh(), self.fresh());
                let moving = moved.replace("{t}", &t);
                let viewing = format!("(copy {r})");
                self.features
                    .insert("move in one arm, reference to it in another");
                let (a_true, a_false) = if self.rng.chance(50) {
                    (moving, viewing)
                } else {
                    (viewing, moving)
                };
                let join = format!("(match (new False) ((True) {a_true}) ((False) {a_false}))");
                if self.rng.chance(60) {
                    // Reads the reference after the join: dead whenever an arm moved the local.
                    let z = self.fresh();
                    format!(
                        "(let (bind {r} (ref view Int)) (view {path}) (let (bind {z} Int) {join} (copy {r})))"
                    )
                } else {
                    format!("(let (bind {r} (ref view Int)) (view {path}) {join})")
                }
            }
            11 => {
                // A callee writes to a place while a view of it is live.
                let points = self.names_of(&[Kind::Point]);
                let Some(x) = self.pick(&points) else {
                    return self.literal();
                };
                let r = self.fresh();
                let t = self.fresh();
                match self.rng.below(3) {
                    0 => {
                        self.features.insert("callee write under a live view");
                        format!(
                            "(let (bind {r} (ref view Int)) (view {x}.x) (seq (call bump (edit {x})) (copy {r})))"
                        )
                    }
                    1 => {
                        // The owner is moved while a view of it is live.
                        self.features.insert("move under a live reference");
                        format!(
                            "(let (bind {r} (ref view Int)) (view {x}.x) (let (bind {t} Point) (move {x}) (copy {r})))"
                        )
                    }
                    _ => {
                        // A later reference argument overwrites the owner the earlier one views.
                        self.features.insert("write in a later reference argument");
                        format!(
                            "(call viewtwo (view {x}.x) (seq (assign {x} (new P 1 2)) (view {x}.y)))"
                        )
                    }
                }
            }
            12 => {
                // A match whose result is a reference to a local that one arm moves. The other
                // arm's reference dies at the join, so a read of the result after it is rejected.
                let points = self.names_of(&[Kind::Point]);
                let (Some(x), Some(y)) = (self.pick(&points), self.pick(&points)) else {
                    return self.literal();
                };
                if x == y {
                    return self.literal();
                }
                let (r, t) = (self.fresh(), self.fresh());
                self.features
                    .insert("match result refers to a local another arm moves");
                format!(
                    "(let (bind {r} (ref view Int)) (match (new False) ((True) (let (bind {t} Point) (move {x}) (view {y}.x))) ((False) (view {x}.x))) (copy {r}))"
                )
            }
            _ => match self.rng.below(3) {
                0 => match self.pick(&self.names_of(&[Kind::Int])) {
                    Some(name) => format!("(move {name})"),
                    None => self.literal(),
                },
                1 => match self.pick(&self.names_of(&[
                    Kind::Point,
                    Kind::ViewPoint,
                    Kind::EditPoint,
                ])) {
                    Some(point) => format!("(move {point}.x)"),
                    None => self.literal(),
                },
                _ => match self.pick(&self.names_of(&[Kind::ViewInt, Kind::EditInt])) {
                    Some(name) => format!("(copy {name})"),
                    None => self.literal(),
                },
            },
        }
    }

    /// An expression of type `Unit`, for a sequence.
    fn stmt(&mut self, depth: usize) -> String {
        match self.rng.below(4) {
            0 => {
                let Some(target) = self.pick(&self.writable_ints()) else {
                    return "(new Unit)".to_string();
                };
                let value = self.int_expr(depth.min(1));
                format!("(assign {target} {value})")
            }
            1 => {
                let names = self.names_of(&[Kind::Point, Kind::EditPoint]);
                match self.pick(&names) {
                    Some(point) => format!("(call bump (edit {point}))"),
                    None => "(new Unit)".to_string(),
                }
            }
            2 => {
                let names = self.names_of(&[Kind::Opt]);
                match self.pick(&names) {
                    Some(opt) => format!("(call setopt (edit {opt}))"),
                    None => "(new Unit)".to_string(),
                }
            }
            _ => {
                let names = self.names_of(&[Kind::Point]);
                match self.pick(&names) {
                    Some(point) => {
                        let value = self.int_expr(0);
                        format!("(assign {point} (new P {value} 0))")
                    }
                    None => "(new Unit)".to_string(),
                }
            }
        }
    }

    /// A whole program: a fixed prefix of owned locals, then a random body of type `Int`.
    fn program(&mut self) -> String {
        self.features.clear();
        self.scope = vec![
            ("p".to_string(), Kind::Point),
            ("q".to_string(), Kind::Point),
            ("o".to_string(), Kind::Opt),
            ("n".to_string(), Kind::Int),
        ];
        let body = self.int_expr(4);
        format!(
            "{HEADER}(fn main () Int
  (let (bind p Point) (new P 1 2)
    (let (bind q Point) (new P 5 6)
      (let (bind o Opt) (new Some 3)
        (let (bind n Int) 4
          {body})))))
"
        )
    }
}

#[derive(Default, Debug)]
struct Tally {
    /// Programs that contain each shape, and the accepted ones among them.
    offered: BTreeMap<&'static str, usize>,
    features: BTreeMap<&'static str, usize>,
    generated: usize,
    unreadable: usize,
    unreadable_by: std::collections::BTreeMap<String, usize>,
    rejected: usize,
    rejected_by: std::collections::BTreeMap<String, usize>,
    accepted: usize,
    ran_to_value: usize,
    ran_to_stop: usize,
    bugs: Vec<String>,
    /// Programs the interpreter and the VM disagree on, with both outcomes.
    disagreements: Vec<String>,
}

fn check_one(text: &str, features: &BTreeSet<&'static str>, tally: &mut Tally) {
    let mut map = SourceMap::new();
    let file = map
        .add("generated.core".to_string(), text)
        .expect("a generated file");
    let mut read = read(&mut map, &[file]);
    read.diagnostics.extend(check_intrinsics(&read.program));
    if let Some(first) = read
        .diagnostics
        .iter()
        .find(|d| d.severity() == Severity::Error)
    {
        tally.unreadable += 1;
        *tally
            .unreadable_by
            .entry(first.code.name().to_string())
            .or_default() += 1;
        return;
    }
    let owned = iona_check::check(&mut read.program);
    if let Some(first) = owned.iter().find(|d| d.severity() == Severity::Error) {
        tally.rejected += 1;
        *tally
            .rejected_by
            .entry(first.code.name().to_string())
            .or_default() += 1;
        return;
    }
    tally.accepted += 1;
    for feature in features {
        *tally.features.entry(feature).or_default() += 1;
    }
    let interp = interpret(&read.program, Options::default());
    let vm = pipeline::run_main(&read.program, &map, &Limits::default());
    match &vm {
        Ok(Ran::Value { .. }) => tally.ran_to_value += 1,
        Ok(Ran::Stop { .. }) => tally.ran_to_stop += 1,
        Err(Failure::Fault(_)) => {}
        Err(other) => tally.bugs.push(format!("{other:?}\n{text}")),
    }
    if let Some(reason) = disagreement(&interp, &vm) {
        tally.disagreements.push(format!("{reason}\n{text}"));
    }
}

/// Why the interpreter's outcome and the VM's differ, if they do. A stop matches under the
/// surface name the VM reports; a fault in the interpreter (a bug there) matches a VM fault.
fn disagreement(interp: &InterpOutcome, vm: &Result<Ran, Failure>) -> Option<String> {
    match (interp, vm) {
        (InterpOutcome::Value(a), Ok(Ran::Value { text, .. })) if a == text => None,
        (InterpOutcome::Stop(stop), Ok(Ran::Stop { name, .. })) if stop.name() == *name => None,
        (InterpOutcome::Bug(_), Err(Failure::Fault(_))) => None,
        _ => Some(format!(
            "interpreter {interp:?} but VM {}",
            match vm {
                Ok(Ran::Value { text, .. }) => format!("the value {text}"),
                Ok(Ran::Stop { name, .. }) => format!("the stop {name}"),
                Err(failure) => format!("{failure:?}"),
            }
        )),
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
fn every_accepted_program_runs_without_a_bug() {
    let mut tally = Tally::default();
    for seed in 1..=programs() {
        let mut generator = Gen {
            rng: Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1),
            next_name: 0,
            scope: Vec::new(),
            features: BTreeSet::new(),
        };
        let text = generator.program();
        tally.generated += 1;
        for feature in &generator.features {
            *tally.offered.entry(feature).or_default() += 1;
        }
        check_one(&text, &generator.features, &mut tally);
    }
    eprintln!("ownership property: {tally:?}");
    assert!(
        tally.disagreements.is_empty(),
        "the interpreter and the VM disagree on {} programs:\n{}",
        tally.disagreements.len(),
        tally.disagreements.join("\n---\n")
    );
    assert!(
        tally.bugs.is_empty(),
        "accepted programs with a bug:\n{}",
        tally.bugs.join("\n---\n")
    );
    assert!(
        tally.accepted > 0,
        "the generator produced no accepted program"
    );
    // Every shape is offered. The last two are always rejected by a correct checker, so they
    // are only required to be offered; they are the programs a mutated checker must accept.
    for feature in [
        "reference parameters that may alias",
        "disjoint reference parameters",
        "same variable passed twice",
        "write through a reference parameter",
        "move in one arm, reference to it in another",
        "callee write under a live view",
        "move under a live reference",
        "write in a later reference argument",
        "write under a live payload view",
        "match result refers to a local another arm moves",
    ] {
        assert!(
            tally.offered.get(feature).is_some_and(|&n| n > 0),
            "the generator never offers: {feature}"
        );
    }
    for feature in [
        "reference parameters that may alias",
        "disjoint reference parameters",
        "same variable passed twice",
        "write through a reference parameter",
        "move in one arm, reference to it in another",
        "callee write under a live view",
    ] {
        assert!(
            tally.features.get(feature).is_some_and(|&n| n > 0),
            "no accepted program has: {feature}"
        );
    }
}

/// Corpus files on which the two engines are known to differ, with the reason. Each is reported
/// by name, so no other disagreement can hide behind them.
const KNOWN_DIFFERENCES: &[(&str, &str)] = &[(
    "tail_loop_million.core",
    "the interpreter has no tail calls and stops at its frame limit; the VM runs the loop in a \
     constant number of frames, as the corpus expects",
)];

/// The corpus, run on both engines: every program the checker accepts must agree.
#[test]
fn corpus_agrees_between_interpreter_and_vm() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus");
    let mut disagreements = Vec::new();
    let mut paths: Vec<_> = std::fs::read_dir(&dir)
        .expect("the corpus directory exists")
        .map(|e| e.expect("a directory entry").path())
        .filter(|p| p.extension().is_some_and(|ext| ext == "core"))
        .collect();
    paths.sort();
    for path in &paths {
        let text = std::fs::read_to_string(path).expect("a readable corpus file");
        let mut map = SourceMap::new();
        let file = map
            .add(path.display().to_string(), &text)
            .expect("corpus file");
        let mut read = read(&mut map, &[file]);
        read.diagnostics.extend(check_intrinsics(&read.program));
        if read
            .diagnostics
            .iter()
            .any(|d| d.severity() == Severity::Error)
        {
            continue;
        }
        if iona_check::check(&mut read.program)
            .iter()
            .any(|d| d.severity() == Severity::Error)
        {
            continue;
        }
        let name = path
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or_default();
        if KNOWN_DIFFERENCES.iter().any(|(known, _)| *known == name) {
            continue;
        }
        let interp = interpret(&read.program, Options::default());
        let vm = pipeline::run_main(&read.program, &map, &Limits::default());
        if let Some(reason) = disagreement(&interp, &vm) {
            disagreements.push(format!("{}: {reason}", path.display()));
        }
    }
    assert!(
        disagreements.is_empty(),
        "corpus disagreements:\n{}",
        disagreements.join("\n")
    );
}
