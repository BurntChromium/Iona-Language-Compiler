//! Running generic programs (roadmap item 14): each generic function is copied per instance by
//! monomorphization, and the copies run to the value the program states, with no object left alive.
//! The trait cases cover a default method, a generic implementation and a bounded function.
//! The cases cover plain and owned instances of one function, binders copied at a plain instance,
//! long tail recursion, nested applications, the prelude's `Option` and `Result`, and a seeded random
//! generator whose expected values are computed alongside the programs.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// Runs a program text: it must check cleanly, run to a value, and leave no object alive. Returns
/// the printed value. Panics with the stage that refused it otherwise.
fn run_value(name: &str, text: &str) -> String {
    match outcome(name, text) {
        Ok(value) => value,
        Err(message) => panic!("{name}: {message}\n{text}"),
    }
}

fn outcome(name: &str, text: &str) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("iona-generic-run-{}-{name}", std::process::id()));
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
    let errors: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    if !errors.is_empty() {
        return Err(format!("rejected: {errors:?}"));
    }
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

const LIST: &str = "type L[A] {\n  | Nil\n  | Cons A L[A]\n}\n";
const BOX: &str = "type Box[A] {\n  | Full A\n  | Empty\n}\n";
const PAIR: &str = "type Pair[A, B] {\n  | Pair A B\n}\n";

#[test]
fn one_function_runs_at_a_plain_and_at_an_owned_type() {
    let text = format!(
        "{LIST}{BOX}fn len[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}}\n\
         fn main () -> Int = len (Cons 1 (Cons 2 Nil)) + len (Cons (Full 3) (Cons Empty Nil))\n"
    );
    assert_eq!(run_value("plain_owned", &text), "4");
}

#[test]
fn a_binder_copied_out_of_a_generic_match_is_leak_free_at_both_instances() {
    let text = format!(
        "{LIST}{BOX}fn head[A] (xs : L[A]) (d : A) -> A = match xs {{\n  | Nil -> d\n  | Cons h t -> h\n}}\n\
         fn len[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}}\n\
         fn unwrap[A] (b : Box[A]) (d : A) -> A = match b {{\n  | Full x -> x\n  | Empty -> d\n}}\n\
         fn main () -> Int = head (Cons 5 Nil) 0 + len (head (Cons (Cons 1 (Cons 2 Nil)) Nil) Nil) \
         + unwrap (head (Cons (Full 4) Nil) Empty) 0\n"
    );
    assert_eq!(run_value("binders", &text), "11");
}

#[test]
fn a_generic_self_tail_call_runs_a_million_iterations_at_two_instances() {
    let text = "partial fn count[A] (n : Int) (acc : Int) (x : A) -> Int = if n == 0 { acc } else { count (n - 1) (acc + 1) x }\n\
                partial fn main () -> Int = count 1000000 0 True + count 1000000 0 (1 + 1)\n";
    assert_eq!(run_value("self_tail", text), "2000000");
}

#[test]
fn a_generic_mutual_tail_call_runs_a_million_iterations() {
    let text = "type Box[A] {\n  | Full A\n  | Empty\n}\n\
                fn ignore[A] (x : A) -> Int = 0\n\
                partial fn ev[A] (n : Int) (d : A) -> Int = if n == 0 { ignore d + 1 } else { od (n - 1) d }\n\
                partial fn od[A] (n : Int) (d : A) -> Int = if n == 0 { 0 } else { ev (n - 1) d }\n\
                partial fn main () -> Int = ev 1000000 True + od 1000001 (Full 2)\n";
    assert_eq!(run_value("mutual_tail", text), "2");
}

#[test]
fn nested_applications_run() {
    let text = format!(
        "{LIST}{PAIR}fn len[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}}\n\
         fn main () -> Int = len (Cons (Pair (Cons 1 Nil) True) (Cons (Pair Nil False) Nil))\n"
    );
    assert_eq!(run_value("nested", &text), "2");
}

#[test]
fn the_prelude_option_and_result_run_at_plain_and_owned_types() {
    let text = format!(
        "{LIST}fn len[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}}\n\
         fn pick[A] (o : Option[A]) (d : A) -> A = match o {{\n  | Some x -> x\n  | None -> d\n}}\n\
         fn ok[A, E] (r : Result[A, E]) (d : A) -> A = match r {{\n  | Ok x -> x\n  | Err e -> d\n}}\n\
         fn main () -> Int = len (pick (Some (Cons 1 Nil)) (Cons 9 Nil)) + pick (Some 2) 0 + ok (Err 3) 4 + ok (mk 5) 0\n\
         fn mk (x : Int) -> Result[Int, Int] = Ok x\n"
    );
    assert_eq!(run_value("prelude", &text), "12");
}

// ----- Random generic programs with their values -----

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// The generic prelude of the random programs, with the functions they call. `size` is a method of
/// the generic list, `get` and `plus` are methods of `Acc`, and a term may call them as methods or
/// pipe into them.
const PRELUDE: &str = "type L[A] {\n  | Nil\n  | Cons A L[A]\n\
    \x20 pub fn size (self : view Self) -> Int = match self {\n    | Nil -> 0\n    | Cons h t -> 1 + t.size\n  }\n}\n\
    type Acc {\n  n : Int\n\
    \x20 pub fn get (self : view Self) -> Int = self.n\n\
    \x20 pub fn plus (self : view Self) (k : Int) -> Int = self.n + k\n}\n\
    type Pair[A, B] {\n  | Pair A B\n}\n\
    type Box[A] {\n  | Full A\n  | Empty\n}\n\
    fn len[A] (xs : L[A]) -> Int = match xs {\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}\n\
    fn first[A, B] (p : Pair[A, B]) -> A = match p {\n  | Pair a b -> a\n}\n\
    fn wrap[A] (x : A) -> Box[A] = Full x\n\
    fn unwrap[A] (b : Box[A]) (d : A) -> A = match b {\n  | Full x -> x\n  | Empty -> d\n}\n\
    fn pick[A] (xs : L[A]) (d : A) -> A = match xs {\n  | Nil -> d\n  | Cons h t -> h\n}\n\
    trait Score {\n  fn score (self : view Self) -> Int\n  fn bonus (self : view Self) -> Int = self.score + 1\n}\n\
    type Lit {\n  n : Int\n}\n\
    impl Score for Lit {\n  fn score (self : view Lit) -> Int = self.n\n}\n\
    type Pack[A] {\n  | Pk A\n  | Nothing\n}\n\
    impl[A] Score for Pack[A] where A : Score {\n  fn score (self : view Pack[A]) -> Int = match self {\n    \
    | Pk x -> x.score\n    | Nothing -> 0\n  }\n}\n\
    fn scored[A] (v : view A) -> Int where A : Score = v.score + v.bonus\n";

/// A random `Int` term of its value, of at most `depth` nested generic calls.
fn int_term(rng: &mut Rng, depth: u32) -> (String, i64) {
    let choice = if depth == 0 { 0 } else { rng.below(15) };
    match choice {
        7 => {
            let (a, av) = int_term(rng, depth - 1);
            (format!("(Acc {{ n = ({a}) }}).get"), av)
        }
        10 => {
            // A qualified read: the method called through its type, with the receiver written first.
            let (a, av) = int_term(rng, depth - 1);
            (format!("Acc.get (Acc {{ n = ({a}) }})"), av)
        }
        11 => {
            // A read of a method of a binder, as an operand.
            let (a, av) = int_term(rng, depth - 1);
            let (b, bv) = int_term(rng, depth - 1);
            (
                format!("{{\n let acc = Acc {{ n = ({a}) }}\n acc.get + ({b})\n}}"),
                av + bv,
            )
        }
        12 => {
            // A read of a method, as the argument of another method call.
            let (a, av) = int_term(rng, depth - 1);
            let (b, bv) = int_term(rng, depth - 1);
            (
                format!("(Acc {{ n = ({a}) }}).plus ((Acc {{ n = ({b}) }}).get)"),
                av + bv,
            )
        }
        8 => {
            let (a, av) = int_term(rng, depth - 1);
            let (b, bv) = int_term(rng, depth - 1);
            (format!("(Acc {{ n = ({a}) }}) |> plus ({b})"), av + bv)
        }
        9 => {
            let (text, items) = list(rng, depth - 1, true);
            (format!("({text}).size"), items.len() as i64)
        }
        1 => {
            let (text, items) = list(rng, depth - 1, true);
            (format!("len ({text})"), items.len() as i64)
        }
        2 => {
            let (a, av) = int_term(rng, depth - 1);
            let (b, _) = bool_term(rng, depth - 1);
            (format!("first (Pair ({a}) ({b}))"), av)
        }
        3 => {
            let (x, v) = int_term(rng, depth - 1);
            (format!("unwrap (wrap ({x})) 0"), v)
        }
        4 => {
            let (text, items) = list(rng, depth - 1, true);
            let head = items.first().copied().unwrap_or(0);
            (format!("pick ({text}) 0"), head)
        }
        5 => {
            let (c, cv) = bool_term(rng, depth - 1);
            let (t, tv) = int_term(rng, depth - 1);
            let (e, ev) = int_term(rng, depth - 1);
            (
                format!("if {c} {{ {t} }} else {{ {e} }}"),
                if cv { tv } else { ev },
            )
        }
        6 => {
            let (a, av) = int_term(rng, depth - 1);
            let (b, bv) = int_term(rng, depth - 1);
            (format!("({a}) + ({b})"), av + bv)
        }
        13 => {
            let (a, av) = int_term(rng, depth - 1);
            (format!("scored (Lit {{ n = ({a}) }})"), 2 * av + 1)
        }
        14 => {
            let (a, av) = int_term(rng, depth - 1);
            (format!("(Pk (Lit {{ n = ({a}) }})).bonus"), av + 1)
        }
        _ => {
            let n = rng.below(10) as i64;
            (format!("{n}"), n)
        }
    }
}

/// A random `Bool` term of its value.
fn bool_term(rng: &mut Rng, depth: u32) -> (String, bool) {
    let choice = if depth == 0 { 0 } else { rng.below(4) };
    match choice {
        1 => {
            let (text, items) = list(rng, depth - 1, false);
            let head = items.first().is_some_and(|&v| v != 0);
            (format!("pick ({text}) False"), head)
        }
        2 => {
            let (b, bv) = bool_term(rng, depth - 1);
            let (i, _) = int_term(rng, depth - 1);
            (format!("first (Pair ({b}) ({i}))"), bv)
        }
        3 => {
            let (x, v) = bool_term(rng, depth - 1);
            (format!("unwrap (wrap ({x})) True"), v)
        }
        _ => {
            let v = rng.below(2) == 0;
            (if v { "True" } else { "False" }.to_string(), v)
        }
    }
}

/// A random non-empty list of `Int`s or of `Bool`s, written as `Cons` ending in `Nil`, with its items.
fn list(rng: &mut Rng, depth: u32, int: bool) -> (String, Vec<i64>) {
    // The items are kept as numbers: a `Bool` item is its truth as 0 or 1 for the head test.
    let count = 1 + rng.below(3) as usize;
    let mut items: Vec<(String, i64)> = Vec::new();
    for _ in 0..count {
        if int {
            items.push(int_term(rng, depth));
        } else {
            let (text, v) = bool_term(rng, depth);
            items.push((text, i64::from(v)));
        }
    }
    let mut text = "Nil".to_string();
    for (item, _) in items.iter().rev() {
        text = format!("(Cons ({item}) ({text}))");
    }
    (text, items.into_iter().map(|(_, v)| v).collect())
}

/// A random program from a seed, and the value `main` must return.
fn program(seed: u64) -> (String, i64) {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut text = String::from(PRELUDE);
    // The generic implementation's receiver is written as `Self` or as its head, by the seed.
    if rng.below(2) == 0 {
        text = text.replace(
            "fn score (self : view Pack[A])",
            "fn score (self : view Self)",
        );
    }
    let count = 1 + rng.below(3);
    let mut total = 0i64;
    let mut parts = Vec::new();
    for _ in 0..count {
        let (term, value) = int_term(&mut rng, 3);
        total += value;
        parts.push(format!("({term})"));
    }
    text.push_str(&format!("fn main () -> Int = {}\n", parts.join(" + ")));
    (text, total)
}

/// How many seeds the random test runs: `IONA_RANDOM_SEEDS` when it is set, else 200.
fn seed_count() -> u64 {
    std::env::var("IONA_RANDOM_SEEDS")
        .ok()
        .and_then(|text| text.parse().ok())
        .unwrap_or(200)
}

#[test]
fn random_generic_programs_run_to_their_values() {
    let mut failures = Vec::new();
    for seed in 1..=seed_count() {
        let (text, expected) = program(seed);
        match outcome(&format!("gen{seed}"), &text) {
            Ok(got) if got == expected.to_string() => {}
            Ok(got) => failures.push(format!(
                "seed {seed}: expected {expected}, got {got}\n{text}"
            )),
            Err(message) => failures.push(format!("seed {seed}: {message}\n{text}")),
        }
    }
    assert!(
        failures.is_empty(),
        "generic programs failed:\n{}",
        failures.join("\n")
    );
}

// ----- The instance limit -----

#[test]
fn passing_the_instance_limit_is_a_user_diagnostic_at_the_generic_function() {
    let dir = std::env::temp_dir().join(format!("iona-generic-limit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("limit.iona");
    let text = format!(
        "{LIST}fn len[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}}\n\
         fn main () -> Int = len (Cons 1 Nil) + len (Cons True Nil) + len (Cons 2 Nil)\n"
    );
    std::fs::write(&path, text).expect("written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.diagnostics.is_empty() && read.bugs.is_empty());
    let (module, origins) = iona_sir::lower_with_defs(&read.program, &map).expect("it lowers");
    // The program makes two instances of `len` (at Int and at Bool) and two of the list type (at Int
    // and at Bool): four instances in all. A limit of four passes, and three stops it.
    let mut program = read.program.clone();
    let within = iona_sir::monomorphize_with_limit(&mut program, &module, &origins, 4).map(|_| ());
    assert!(within.is_ok(), "four instances fit within four");
    let mut program = read.program.clone();
    match iona_sir::monomorphize_with_limit(&mut program, &module, &origins, 3) {
        Err(iona_sir::MonoError::TooMany { function, limit }) => {
            assert_eq!(limit, 3);
            let f = function.expect("the function whose code made the instance is named");
            let def = origins.func[f.ix()];
            // The instance is made by the code that uses it: `main` builds the list types, and `len`
            // is instantiated from `main`, so either can be the one that passes the limit.
            let name = read.program.defs[def.index()].name.as_str();
            assert!(name == "main" || name == "len", "named {name}");
        }
        other => panic!("expected the limit to stop it, got {other:?}"),
    }
}
