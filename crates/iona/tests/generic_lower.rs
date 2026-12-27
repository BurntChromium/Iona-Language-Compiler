//! Lowering of generic programs to SIR (roadmap item 14, stage 2): a checked generic program lowers
//! to SIR with its parameters, its applied types and its type arguments, the SIR verifies, and its
//! textual form reads back to the same text. Nothing is run here: running generic code waits for
//! monomorphization, so the driver still reports it.

use iona::pipeline::load_program;
use iona_base::{Severity, SourceMap};

/// Reads, checks and lowers a program, then verifies the SIR and its textual round trip. Panics
/// with the reason when any stage refuses the program.
fn lowered(name: &str, text: &str) {
    let dir = std::env::temp_dir().join(format!("iona-lower-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("program.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let errors: Vec<String> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect();
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    assert!(errors.is_empty(), "{name}: rejected: {errors:?}");
    let module = match iona_sir::lower(&read.program, &map) {
        Ok(module) => module,
        Err(e) => panic!("{name}: lowering: {e:?}"),
    };
    if let Err(e) = iona_sir::verify(&module) {
        panic!("{name}: verify: {e}\n{}", iona_sir::print(&module));
    }
    let printed = iona_sir::print(&module);
    let again =
        iona_sir::parse(&printed).unwrap_or_else(|e| panic!("{name}: reparse: {e}\n{printed}"));
    assert_eq!(
        iona_sir::print(&again),
        printed,
        "{name}: printing is not stable"
    );
    if let Err(e) = iona_sir::verify(&again) {
        panic!("{name}: verify after reparse: {e}");
    }
}

const BOX: &str = "type Box[A] {\n  | Full A\n  | Empty\n}\n";
const LIST: &str = "type L[A] {\n  | Nil\n  | Cons A L[A]\n}\n";

#[test]
fn an_identity_function_lowers() {
    lowered(
        "identity",
        "fn id[A] (x : A) -> A = x\nfn main () -> Int = id 1\n",
    );
}

#[test]
fn a_generic_match_lowers() {
    lowered(
        "unwrap",
        &format!(
            "{BOX}fn unwrap[A] (b : Box[A]) (d : A) -> A = match b {{\n  | Full x -> x\n  | Empty -> d\n}}\n\
             fn main () -> Int = unwrap (Full 3) 0\n"
        ),
    );
}

#[test]
fn a_recursive_generic_walk_lowers() {
    lowered(
        "len",
        &format!(
            "{LIST}fn len[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}}\n\
             fn main () -> Int = len (Cons 1 (Cons 2 Nil)) + len (Cons True Nil)\n"
        ),
    );
}

#[test]
fn the_prelude_option_and_result_lower() {
    lowered(
        "prelude",
        "fn pick (o : Option[Int]) -> Int = match o {\n  | Some x -> x\n  | None -> 0\n}\n\
         fn ok (r : Result[Int, Int]) -> Int = match r {\n  | Ok x -> x\n  | Err e -> e\n}\n\
         fn main () -> Int = pick (Some 2) + ok (Ok 1)\n",
    );
}

#[test]
fn a_nested_application_lowers() {
    lowered(
        "rose",
        &format!(
            "{LIST}type Rose[A] {{\n  | Node A L[Rose[A]]\n}}\n\
             fn root[A] (r : Rose[A]) -> A = match r {{\n  | Node a kids -> a\n}}\n\
             fn main () -> Int = root (Node 4 Nil)\n"
        ),
    );
}

#[test]
fn mutually_recursive_generic_functions_lower() {
    lowered(
        "mutual",
        &format!(
            "{LIST}fn ev[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 1\n  | Cons h t -> od t\n}}\n\
             fn od[A] (xs : L[A]) -> Int = match xs {{\n  | Nil -> 0\n  | Cons h t -> ev t\n}}\n\
             fn main () -> Int = ev (Cons 1 (Cons 2 Nil)) + od (Cons True Nil)\n"
        ),
    );
}

#[test]
fn a_pair_of_lists_and_two_instances_lower() {
    lowered(
        "pair",
        &format!(
            "{LIST}type Pair[A, B] {{\n  | Pair A B\n}}\n\
             fn first[A, B] (p : Pair[A, B]) -> A = match p {{\n  | Pair a b -> a\n}}\n\
             fn main () -> Int = first (Pair 1 True) + first (Pair 2 (Cons True Nil))\n"
        ),
    );
}

// ----- Random and mutated generic programs -----

/// A xorshift generator: deterministic, with no dependency.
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

/// The generic prelude of the random programs: a generic list, a generic pair, a generic box, and
/// functions over each. Every call site instantiates them at `Int` or `Bool`, or at a type built
/// from those.
const GENERIC_PRELUDE: &str = "type L[A] {\n  | Nil\n  | Cons A L[A]\n}\n\
    type Pair[A, B] {\n  | Pair A B\n}\n\
    type Box[A] {\n  | Full A\n  | Empty\n}\n\
    fn len[A] (xs : L[A]) -> Int = match xs {\n  | Nil -> 0\n  | Cons h t -> 1 + len t\n}\n\
    fn first[A, B] (p : Pair[A, B]) -> A = match p {\n  | Pair a b -> a\n}\n\
    fn wrap[A] (x : A) -> Box[A] = Full x\n\
    fn unwrap[A] (b : Box[A]) (d : A) -> A = match b {\n  | Full x -> x\n  | Empty -> d\n}\n\
    fn pick[A] (xs : L[A]) (d : A) -> A = match xs {\n  | Nil -> d\n  | Cons h t -> h\n}\n";

/// A random `Int` or `Bool` term, of at most `depth` nested generic calls.
fn term(rng: &mut Rng, depth: u32, int: bool) -> String {
    let choice = if depth == 0 {
        rng.below(2)
    } else {
        rng.below(6)
    };
    if int {
        match choice {
            0 => format!("{}", rng.below(10)),
            1 if depth > 0 => format!("len ({})", list(rng, depth - 1, false)),
            2 if depth > 0 => format!(
                "first (Pair ({}) ({}))",
                term(rng, depth - 1, true),
                term(rng, depth - 1, false)
            ),
            3 if depth > 0 => format!("unwrap (wrap ({})) 0", term(rng, depth - 1, true)),
            4 if depth > 0 => format!("pick ({}) 0", list(rng, depth - 1, true)),
            _ if depth > 0 => format!(
                "({}) + ({})",
                term(rng, depth - 1, true),
                term(rng, depth - 1, true)
            ),
            _ => format!("{}", rng.below(10)),
        }
    } else {
        match choice {
            0 => "True".to_string(),
            1 => "False".to_string(),
            2 if depth > 0 => format!("pick ({}) False", list(rng, depth - 1, false)),
            3 if depth > 0 => format!(
                "first (Pair ({}) ({}))",
                term(rng, depth - 1, false),
                term(rng, depth - 1, true)
            ),
            4 if depth > 0 => format!("unwrap (wrap ({})) True", term(rng, depth - 1, false)),
            _ => {
                if rng.below(2) == 0 {
                    "True".to_string()
                } else {
                    "False".to_string()
                }
            }
        }
    }
}

/// A random non-empty list of `Int` or of `Bool`, written as a chain of `Cons` ending in `Nil`.
fn list(rng: &mut Rng, depth: u32, int: bool) -> String {
    let count = 1 + rng.below(3);
    let mut text = "Nil".to_string();
    for _ in 0..count {
        text = format!("(Cons ({}) ({text}))", term(rng, depth, int));
    }
    text
}

/// A random generic program: the prelude and a `main` of random instantiations.
fn generic_program(seed: u64) -> String {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let mut text = String::from(GENERIC_PRELUDE);
    let count = 1 + rng.below(3);
    let mut sum = Vec::new();
    for _ in 0..count {
        sum.push(format!("({})", term(&mut rng, 3, true)));
    }
    text.push_str(&format!("fn main () -> Int = {}\n", sum.join(" + ")));
    text
}

/// Tokens a mutation may swap for one another. Most swaps leave a program ill-typed, which is a
/// rejection, not a defect; the property is that no stage panics, reports a bug or verifies badly.
const SWAPS: &[(&str, &str)] = &[
    ("True", "1"),
    ("False", "Nil"),
    ("len", "first"),
    ("wrap", "pick"),
    ("unwrap", "len"),
    ("Pair", "Full"),
];

/// The program with one occurrence of a swappable token replaced, chosen from the seed.
fn mutate(text: &str, seed: u64) -> String {
    let mut rng = Rng(seed.wrapping_mul(0xD1B5_4A32_D192_ED03) | 1);
    let (from, to) = SWAPS[rng.below(SWAPS.len() as u64) as usize];
    let hits: Vec<usize> = text.match_indices(from).map(|(at, _)| at).collect();
    if hits.is_empty() {
        return text.to_string();
    }
    let at = hits[rng.below(hits.len() as u64) as usize];
    format!("{}{to}{}", &text[..at], &text[at + from.len()..])
}

/// What checking one program found: rejected by a user-facing error, or lowered and verified.
enum Outcome {
    Rejected,
    Lowered,
}

/// Runs a program through every stage that a generic program reaches: it must not panic, report a
/// bug, or fail verification, and a program it lowers must read back to the same text.
fn check(name: &str, text: &str) -> Result<Outcome, String> {
    let dir = std::env::temp_dir().join(format!("iona-lower-random-{}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| format!("{name}: {e}"))?;
    let path = dir.join(format!("{name}.iona"));
    std::fs::write(&path, text).map_err(|e| format!("{name}: {e}"))?;
    let mut map = SourceMap::new();
    let loaded = load_program(&mut map, &path);
    let _ = std::fs::remove_file(&path);
    let read = loaded.map_err(|e| format!("{name}: {e}"))?;
    if !read.bugs.is_empty() {
        return Err(format!("{name}: compiler bug {:?}\n{text}", read.bugs));
    }
    if read
        .diagnostics
        .iter()
        .any(|d| d.severity() == Severity::Error)
    {
        return Ok(Outcome::Rejected);
    }
    let module = iona_sir::lower(&read.program, &map)
        .map_err(|e| format!("{name}: lowering {e:?}\n{text}"))?;
    iona_sir::verify(&module)
        .map_err(|e| format!("{name}: verify {e}\n{}", iona_sir::print(&module)))?;
    let printed = iona_sir::print(&module);
    let again = iona_sir::parse(&printed).map_err(|e| format!("{name}: reparse {e}\n{printed}"))?;
    if iona_sir::print(&again) != printed {
        return Err(format!("{name}: printing is not stable\n{printed}"));
    }
    iona_sir::verify(&again).map_err(|e| format!("{name}: verify after reparse {e}"))?;
    Ok(Outcome::Lowered)
}

/// How many seeds the random tests run: `IONA_RANDOM_SEEDS` when it is set, else 300.
fn seed_count() -> u64 {
    std::env::var("IONA_RANDOM_SEEDS")
        .ok()
        .and_then(|text| text.parse().ok())
        .unwrap_or(300)
}

#[test]
fn random_generic_programs_lower_and_verify() {
    let mut failures = Vec::new();
    for seed in 1..=seed_count() {
        let text = generic_program(seed);
        match check(&format!("gen{seed}"), &text) {
            Ok(Outcome::Lowered) => {}
            // The generator writes only well-typed programs, so a rejection is a defect too.
            Ok(Outcome::Rejected) => failures.push(format!("seed {seed}: rejected\n{text}")),
            Err(message) => failures.push(format!("seed {seed}: {message}")),
        }
    }
    assert!(
        failures.is_empty(),
        "generic programs failed:\n{}",
        failures.join("\n")
    );
}

#[test]
fn mutated_generic_programs_never_break_the_lowering() {
    let mut failures = Vec::new();
    let mut lowered = 0u64;
    for seed in 1..=seed_count() {
        let text = mutate(&generic_program(seed), seed);
        match check(&format!("mut{seed}"), &text) {
            Ok(Outcome::Lowered) => lowered += 1,
            Ok(Outcome::Rejected) => {}
            Err(message) => failures.push(format!("seed {seed}: {message}")),
        }
    }
    assert!(
        failures.is_empty(),
        "mutated generic programs failed:\n{}",
        failures.join("\n")
    );
    assert!(
        lowered > 0,
        "no mutant was accepted, so the mutations test nothing"
    );
}

#[test]
fn traits_with_defaults_and_implementations_round_trip() {
    lowered(
        "trait_defaults",
        "trait Show {\n  fn show (self : view Self) -> Int = 7\n  \
         fn twice (self : view Self) -> Int = self.show + self.show\n}\n\
         type Point {\n  x : Int\n}\n\
         impl Show for Point {\n  fn show (self : view Point) -> Int = self.x\n}\n\
         type Plain {\n  y : Int\n}\n\
         impl Show for Plain {}\n\
         fn main () -> Int = (Point { x = 1 }).twice + (Plain { y = 1 }).twice\n",
    );
}

#[test]
fn supertraits_and_generic_implementations_round_trip() {
    lowered(
        "supertrait_generic",
        "trait Named {\n  fn name (self : view Self) -> Int\n}\n\
         trait Tagged where Self : Named {\n  fn tag (self : view Self) -> Int = self.name + 1\n}\n\
         type Point {\n  x : Int\n}\n\
         impl Named for Point {\n  fn name (self : view Point) -> Int = self.x\n}\n\
         impl Tagged for Point {}\n\
         type Box[A] {\n  | Full A\n  | Empty\n}\n\
         impl[A] Named for Box[A] where A : Named {\n  fn name (self : view Box[A]) -> Int = match self {\n    \
         | Full x -> x.name\n    | Empty -> 0\n  }\n}\n\
         impl[A] Tagged for Box[A] where A : Tagged {}\n\
         fn main () -> Int = (Point { x = 4 }).tag + (Full (Point { x = 2 })).tag\n",
    );
}

#[test]
fn traits_sharing_a_method_name_round_trip() {
    lowered(
        "shared_method_name",
        "trait A {\n  fn show (self : view Self) -> Int\n}\n\
         trait B {\n  fn show (self : view Self) -> Int = 3\n}\n\
         type Point {\n  x : Int\n}\n\
         type Plain {\n  y : Int\n}\n\
         impl A for Point {\n  fn show (self : view Point) -> Int = self.x\n}\n\
         impl B for Plain {}\n\
         fn main () -> Int = (Point { x = 2 }).show + (Plain { y = 1 }).show\n",
    );
}
