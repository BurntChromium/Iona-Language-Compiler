//! Robustness: no input panics, every tree is well formed, deep nesting is a diagnostic, and
//! long chains do not recurse. Inputs come from a fixed pseudo-random sequence, so failures
//! reproduce.

mod common;

use common::{check, well_formed};

/// A small deterministic generator (a 64-bit linear congruential step).
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        self.0 >> 33
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

const PIECES: &[&str] = &[
    "fn",
    "type",
    "session",
    "trait",
    "impl",
    "resource",
    "import",
    "pub",
    "let",
    "match",
    "if",
    "else",
    "speculate",
    "view",
    "edit",
    "once",
    "where",
    "for",
    "derives",
    "with",
    "and",
    "or",
    "not",
    "as",
    "alias",
    "opaque",
    "from",
    "then",
    "end",
    "send",
    "recv",
    "choose",
    "offer",
    "dual",
    "tests",
    "test",
    "lang",
    "x",
    "Foo",
    "_",
    "0",
    "7",
    "9223372036854775808",
    "1.5",
    "\"s\"",
    "\"\\q\"",
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    ",",
    ".",
    ":",
    ":=",
    "=",
    "==",
    "<",
    "->",
    "=>",
    "|",
    "|>",
    "+",
    "-",
    "*",
    "?",
    "!",
    "!!",
    ";",
    "\n",
    "\n",
    "\n",
    " ",
    "//c\n",
    "@",
];

fn soup(rng: &mut Lcg, pieces: usize) -> String {
    let mut text = String::new();
    for _ in 0..pieces {
        text.push_str(PIECES[rng.below(PIECES.len())]);
        text.push(' ');
    }
    text
}

fn assert_robust(text: &str) {
    let checked = check(text);
    assert!(
        well_formed(&checked.parsed.tree),
        "malformed tree for input {text:?}"
    );
    // Every diagnostic points inside the file.
    for diagnostic in &checked.parsed.diagnostics {
        if let Some(label) = &diagnostic.primary {
            assert!(
                label.span.end as usize <= text.len(),
                "span past the end for {text:?}"
            );
        }
    }
}

#[test]
fn random_token_soup_never_breaks_the_tree() {
    let mut rng = Lcg(0x5eed_1234);
    for round in 0..3000 {
        let pieces = 1 + round % 60;
        assert_robust(&soup(&mut rng, pieces));
    }
}

const SEEDS: &[&str] = &[
    include_str!("data/program.iona"),
    "fn f (x : Int) -> Int = match x {\n  | 0 -> 1\n  | _ -> x * (2 + 3)\n}\n",
    "type T[A] derives Eq {\n  | A\n  | B { x : Int, y : A }\n  pub fn g (self : view Self) -> Int = 0\n}\n",
    "session S = choose Ops {\n  | Add -> send Int then recv Int then end\n  | Quit -> end\n}\n",
    "fn g () = xs |> map (fn o -> o.total) |> take 3 |> collect\n",
    "tests {\n  test \"ok\" { let (a, b) = pair\n    a == b }\n}\n",
];

#[test]
fn every_truncation_of_valid_programs_is_robust() {
    for seed in SEEDS {
        for end in 0..=seed.len() {
            if seed.is_char_boundary(end) {
                assert_robust(&seed[..end]);
            }
        }
    }
}

#[test]
fn random_mutations_of_valid_programs_are_robust() {
    let mut rng = Lcg(0xdead_beef);
    for seed in SEEDS {
        let bytes: Vec<char> = seed.chars().collect();
        for _ in 0..400 {
            let mut edited = bytes.clone();
            for _ in 0..1 + rng.below(4) {
                let at = rng.below(edited.len().max(1));
                match rng.below(3) {
                    0 if !edited.is_empty() => {
                        edited.remove(at.min(edited.len() - 1));
                    }
                    1 => {
                        let piece = PIECES[rng.below(PIECES.len())];
                        for (k, c) in piece.chars().enumerate() {
                            edited.insert((at + k).min(edited.len()), c);
                        }
                    }
                    _ => {
                        let c = b"(){}|\n\"-"[rng.below(8)] as char;
                        edited.insert(at.min(edited.len()), c);
                    }
                }
            }
            assert_robust(&edited.iter().collect::<String>());
        }
    }
}

#[test]
fn a_hundred_thousand_nested_parens_are_one_diagnostic() {
    let depth = 100_000;
    let source = format!("fn f () = {}1{}\n", "(".repeat(depth), ")".repeat(depth));
    let checked = check(&source);
    assert_eq!(
        checked.diagnostics().len(),
        1,
        "{:?}",
        checked.diagnostics()
    );
    assert!(checked.diagnostics()[0].starts_with("nesting-too-deep "));
    assert!(well_formed(&checked.parsed.tree));
}

#[test]
fn a_hundred_thousand_nested_blocks_are_one_diagnostic() {
    let depth = 100_000;
    let source = format!("fn f () = {}1{}\n", "{ ".repeat(depth), " }".repeat(depth));
    let checked = check(&source);
    assert_eq!(
        checked.diagnostics().len(),
        1,
        "{:?}",
        checked.diagnostics()
    );
    assert!(checked.diagnostics()[0].starts_with("nesting-too-deep "));
}

/// Each construct at `levels` levels of nesting, with the body's own expression as the first
/// level. Each construct counts once per level, so all of them share one boundary.
fn at_levels(construct: &str, levels: usize) -> String {
    match construct {
        "parentheses" => format!(
            "fn f () -> Int = {}1{}\n",
            "(".repeat(levels - 1),
            ")".repeat(levels - 1)
        ),
        "blocks" => format!(
            "fn f () -> Int = {}1{}\n",
            "{ ".repeat(levels - 1),
            " }".repeat(levels - 1)
        ),
        "unary" => format!("fn f () -> Int = {}1\n", "- ".repeat(levels - 1)),
        "type arguments" => format!(
            "fn f (x : {}Int{}) -> Int = 1\n",
            "List[".repeat(levels - 1),
            "]".repeat(levels - 1)
        ),
        _ => unreachable!("a known construct"),
    }
}

#[test]
fn each_construct_counts_its_nesting_once() {
    for construct in ["parentheses", "blocks", "unary", "type arguments"] {
        let at_limit = check(&at_levels(construct, iona_base::limits::MAX_SYNTAX_NESTING));
        assert_eq!(
            at_limit.diagnostics(),
            Vec::<String>::new(),
            "{construct} at the limit"
        );
        let past = check(&at_levels(
            construct,
            iona_base::limits::MAX_SYNTAX_NESTING + 1,
        ));
        assert_eq!(past.diagnostics().len(), 1, "{construct} past the limit");
        assert!(past.diagnostics()[0].starts_with("nesting-too-deep "));
    }
}

#[test]
fn nesting_just_inside_the_limit_parses() {
    let depth = 60;
    let source = format!("fn f () = {}1{}\n", "(".repeat(depth), ")".repeat(depth));
    assert_eq!(check(&source).diagnostics(), Vec::<String>::new());
}

#[test]
fn deep_unary_and_type_nesting_are_diagnostics() {
    let source = format!("fn f () = {}1\n", "- ".repeat(100_000));
    assert_eq!(check(&source).diagnostics().len(), 1);
    let source = format!(
        "fn f (x : {}Int{}) -> Int = x\n",
        "List[".repeat(100_000),
        "]".repeat(100_000)
    );
    let diagnostics = check(&source).diagnostics();
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert!(diagnostics[0].starts_with("nesting-too-deep "));
}

#[test]
fn long_chains_do_not_recurse() {
    let n = 200_000;
    let sum = format!("fn f () = 0{}\n", " + 1".repeat(n));
    assert_eq!(check(&sum).diagnostics(), Vec::<String>::new());
    let pipes = format!("fn f () = xs{}\n", "\n  |> g 1".repeat(n));
    assert_eq!(check(&pipes).diagnostics(), Vec::<String>::new());
    let args = format!("fn f () = g{}\n", " x".repeat(n));
    assert_eq!(check(&args).diagnostics(), Vec::<String>::new());
    let elses = format!(
        "fn f () = if a {{ 1 }}{}\n",
        " else if b { 2 }".repeat(n / 10) + " else { 3 }"
    );
    assert_eq!(check(&elses).diagnostics(), Vec::<String>::new());
    let stmts = format!("fn f () = {{\n{}1\n}}\n", "let x = 1\n".repeat(n / 10));
    assert_eq!(check(&stmts).diagnostics(), Vec::<String>::new());
    let session = format!("session S = {}end\n", "send Int then ".repeat(n / 10));
    assert_eq!(check(&session).diagnostics(), Vec::<String>::new());
}

#[test]
fn many_errors_each_report_once() {
    // Each line is one bad item. Every item reports its own mistake and nothing else.
    let source = "fn a () = )\n".repeat(500);
    let diagnostics = check(&source).diagnostics();
    assert_eq!(
        diagnostics.len(),
        500,
        "{:?}",
        &diagnostics[..diagnostics.len().min(5)]
    );
}
