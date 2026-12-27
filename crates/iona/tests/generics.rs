//! Generic declarations, applications and calls (roadmap item 14, stage 1): well-typed generic
//! programs are accepted, ill-typed ones get their own diagnostic at the place the rule names, and
//! running generic code is reported once as not supported yet. Stage 2 (monomorphization and
//! running) is not built, so no generic program is run here.

use iona::pipeline::{generic_use, load_program};
use iona_base::{Severity, SourceMap};

/// The errors a program gets, as `code line:column` of each primary label, and the bugs.
fn errors(name: &str, text: &str) -> (Vec<String>, Vec<&'static str>) {
    let dir = std::env::temp_dir().join(format!("iona-generics-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("generic.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let found = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| match &d.primary {
            Some(label) => {
                let at = map.line_col(label.span.file, label.span.start);
                format!("{} {}:{}", d.code.name(), at.line, at.column)
            }
            None => d.code.name().to_string(),
        })
        .collect();
    (found, read.bugs.iter().map(|b| b.check).collect())
}

/// A well-typed program is accepted with no error and no bug.
fn accepted(name: &str, text: &str) {
    let (found, bugs) = errors(name, text);
    assert!(bugs.is_empty(), "{name}: a compiler bug: {bugs:?}");
    assert_eq!(found, Vec::<String>::new(), "{name}: rejected");
}

/// An ill-typed program gets exactly these errors, each at its place.
fn rejected(name: &str, text: &str, want: &[&str]) {
    let (found, bugs) = errors(name, text);
    assert!(bugs.is_empty(), "{name}: a compiler bug: {bugs:?}");
    assert_eq!(found, want, "{name}");
}

const BOX: &str = "type Box[A] {\n  | Full A\n  | Empty\n}\n";
const LIST: &str = "type L[A] {\n  | Nil\n  | Cons A L[A]\n}\n";

// ----- Clean programs -----

#[test]
fn an_identity_function_is_accepted() {
    accepted(
        "identity",
        "fn id[A] (x : A) -> A = x\nfn main () -> Int = id 1\n",
    );
}

#[test]
fn a_generic_type_matched_by_its_constructors_is_accepted() {
    accepted(
        "box_match",
        &format!(
            "{BOX}fn unwrap[A] (b : Box[A]) (d : A) -> A = match b {{\n  | Full x -> x\n  | Empty -> d\n}}\n\
             fn main () -> Int = unwrap (Full 3) 0\n"
        ),
    );
}

#[test]
fn the_prelude_option_and_result_are_accepted() {
    accepted(
        "prelude",
        "fn pick (o : Option[Int]) -> Int = match o {\n  | Some x -> x\n  | None -> 0\n}\n\
         fn ok (r : Result[Int, Int]) -> Int = match r {\n  | Ok x -> x\n  | Err e -> e\n}\n\
         fn main () -> Int = pick (Some 2) + ok (Ok 1)\n",
    );
}

#[test]
fn a_generic_call_infers_its_instantiation_from_its_arguments() {
    accepted(
        "inferred",
        &format!(
            "{LIST}fn len[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}}\n\
             fn main () -> Int = len (Cons 1 (Cons 2 Nil))\n"
        ),
    );
}

#[test]
fn a_recursive_generic_function_may_use_its_own_parameter() {
    accepted(
        "self_use",
        "fn f[A] (x : A) -> Int = f x\nfn main () -> Int = 0\n",
    );
}

#[test]
fn a_nested_application_of_a_generic_type_is_accepted() {
    accepted(
        "rose",
        &format!(
            "{LIST}type Rose[A] {{\n  | Node A L[Rose[A]]\n}}\n\
             fn root[A] (r : Rose[A]) -> A = match r {{\n  | Node a kids -> a\n}}\n\
             fn main () -> Int = root (Node 4 Nil)\n"
        ),
    );
}

#[test]
fn a_plain_program_is_not_generic() {
    let mut map = SourceMap::new();
    let dir = std::env::temp_dir().join(format!("iona-generics-{}-plain", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("plain.iona");
    std::fs::write(&path, "fn main () -> Int = 1\n").expect("the program is written");
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(generic_use(&read.program).is_none());
}

// ----- The run gate -----

#[test]
fn running_generic_code_is_reported_once_as_not_yet_supported() {
    let dir = std::env::temp_dir().join(format!("iona-generics-{}-run", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("run.iona");
    std::fs::write(&path, format!("{BOX}fn main () -> Int = 1\n")).expect("written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty());
    let (span, what) = generic_use(&read.program).expect("a generic declaration is reported");
    assert_eq!(what, "a generic declaration");
    let at = map.line_col(span.file, span.start);
    assert_eq!((at.line, at.column), (1, 1));
}

// ----- Rejected programs, each with its own diagnostic and place -----

#[test]
fn a_rigid_parameter_does_not_unify_with_a_concrete_type() {
    rejected(
        "rigid_int",
        "fn bad[A] (x : A) -> Int = x\n",
        &["type-mismatch 1:28"],
    );
}

#[test]
fn a_concrete_value_does_not_unify_with_a_rigid_parameter() {
    rejected(
        "rigid_lit",
        "fn bad[A] (x : A) -> A = 3\n",
        &["type-mismatch 1:26"],
    );
}

#[test]
fn a_parameter_is_not_copyable() {
    rejected(
        "param_copy",
        "type Pair[A] { a : A, b : A }\nfn dup[A] (x : A) -> Pair[A] = Pair x x\n\
         fn main () -> Int = 0\n",
        &["use-after-move 2:39"],
    );
}

#[test]
fn a_polymorphic_recursive_use_is_rejected() {
    rejected(
        "polymorphic",
        "fn f[A] (x : A) -> Int = f (Some x)\n",
        &["polymorphic-recursion 1:26"],
    );
}

#[test]
fn an_unbounded_type_is_rejected() {
    rejected(
        "unbounded",
        "type T[A] {\n  | Leaf\n  | Node T[T[A]]\n}\n",
        &["unbounded-type 1:6"],
    );
}

#[test]
fn an_instantiation_nothing_fixes_asks_for_an_annotation() {
    rejected(
        "ambiguous",
        "fn main () -> Int = match None {\n  | Some x -> 1\n  | None -> 0\n}\n",
        &["type-annotation-needed 1:27"],
    );
}

#[test]
fn a_type_applied_to_too_few_arguments_is_reported() {
    rejected(
        "arity",
        "type Pair[A] { a : A, b : A }\nfn f (p : Pair) -> Int = 0\n",
        &["wrong-argument-count 2:11"],
    );
}

#[test]
fn a_value_that_contains_itself_is_reported() {
    rejected(
        "infinite",
        "fn g () = Some (g ())\n",
        &["type-mismatch 1:17"],
    );
}

// ----- Robustness: mutated generic programs never reach a compiler bug -----

/// How many mutations the robustness test runs: `IONA_RANDOM_SEEDS` when it is set, else 300.
fn seed_count() -> u64 {
    std::env::var("IONA_RANDOM_SEEDS")
        .ok()
        .and_then(|text| text.parse().ok())
        .unwrap_or(300)
}

/// A small generator with a fixed sequence for each seed, so a failure names a seed to replay.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

const SEEDS_PROGRAMS: &[&str] = &[
    "type Box[A] {\n  | Full A\n  | Empty\n}\nfn unwrap[A] (b : Box[A]) (d : A) -> A = match b {\n  | Full x -> x\n  | Empty -> d\n}\nfn main () -> Int = unwrap (Full 3) 0\n",
    "type L[A] {\n  | Nil\n  | Cons A L[A]\n}\ntype Rose[A] {\n  | Node A L[Rose[A]]\n}\nfn root[A] (r : Rose[A]) -> A = match r {\n  | Node a kids -> a\n}\nfn main () -> Int = root (Node 4 Nil)\n",
    "type Pair[A] { a : A, b : A }\nfn dup[A] (x : A) -> Pair[A] = Pair x x\nfn main () -> Int = 0\n",
    "fn id[A] (x : A) -> A = x\nfn main () -> Int = id (id 1)\n",
];

const TOKENS: &[&str] = &[
    "[", "]", "(", ")", "{", "}", "A", "Int", "|", "->", "=", ",", " ", "type", "fn", "match",
    "Some", "None", "B", "[A]", "[[A]]", ":", "\n", "x",
];

#[test]
fn mutated_generic_programs_never_reach_a_compiler_bug() {
    for seed in 0..seed_count() {
        let mut rng = Lcg(seed.wrapping_add(1));
        let base = SEEDS_PROGRAMS[rng.below(SEEDS_PROGRAMS.len())];
        let mut text = base.to_string();
        for _ in 0..1 + rng.below(3) {
            let at = rng.below(text.len() + 1);
            if rng.below(2) == 0 && at < text.len() {
                let end = (at + 1 + rng.below(4)).min(text.len());
                text.replace_range(at..end, "");
            } else {
                let token = TOKENS[rng.below(TOKENS.len())];
                text.insert_str(at, token);
            }
        }
        let (_, bugs) = errors(&format!("mutant{seed}"), &text);
        assert!(
            bugs.is_empty(),
            "seed {seed}: a compiler bug for:\n{text}\n{bugs:?}"
        );
    }
}
