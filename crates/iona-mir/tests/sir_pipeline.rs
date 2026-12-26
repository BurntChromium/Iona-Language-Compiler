//! SIR end to end: text to SIR, SIR verified, built to MIR, MIR verified, emitted, encoded,
//! decoded, verified as bytecode, loaded and run on the VM, all in process.
//!
//! Each file under `tests/sir/` states its expectations as comments: `# expect: v...` for the
//! entry's results, `# expect-fault: NAME` or `# expect-stop: NAME` for a run that faults or stops,
//! and `# expect-leaks: N` for the objects live at exit (which must be 0 for every program).

use std::fs;
use std::path::{Path, PathBuf};

use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_mir::build::{Faults, build, build_with};
use iona_mir::{emit, print, verify};
use iona_vm::{Limits, Outcome, load, run};

/// Runs SIR text through every stage. The entry is `main` unless the file names another.
pub fn run_sir(src: &str, entry: &str, args: &[u64]) -> Result<iona_vm::Run, String> {
    run_sir_with(src, entry, args, Faults::default())
}

/// As `run_sir`, building with the given faults. The mutation checks pass faults.
pub fn run_sir_with(
    src: &str,
    entry: &str,
    args: &[u64],
    faults: Faults,
) -> Result<iona_vm::Run, String> {
    let module = iona_sir::parse(src).map_err(|e| format!("sir parse: {e}"))?;
    iona_sir::verify(&module).map_err(|e| format!("sir verify: {e}"))?;
    let mir = build_with(&module, faults).map_err(|e| format!("build: {e}"))?;
    let verified = verify(mir).map_err(|e| format!("mir verify: {e}"))?;
    let unit = emit(verified).map_err(|e| format!("emit: {e}"))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| format!("decode: {e:?}"))?;
    let verified_unit = verify_unit(unit).map_err(|e| format!("bytecode verify: {e}"))?;
    let program = load(verified_unit.unit).map_err(|e| format!("load: {e:?}"))?;
    run(&program, entry, args, &Limits::default()).map_err(|e| format!("run: {e:?}"))
}

#[derive(Default)]
struct Expect {
    entry: Option<String>,
    args: Vec<u64>,
    results: Option<Vec<u64>>,
    fault: Option<String>,
    stop: Option<String>,
    leaks: Option<usize>,
}

fn word(text: &str) -> Result<u64, String> {
    match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).map_err(|e| format!("{text}: {e}")),
        None => text
            .parse::<i64>()
            .map(|v| v as u64)
            .map_err(|e| format!("{text}: {e}")),
    }
}

fn expectations(text: &str) -> Result<Expect, String> {
    let mut expect = Expect::default();
    for line in text.lines() {
        let Some(comment) = line.trim_start().strip_prefix('#') else {
            continue;
        };
        let Some((key, value)) = comment.trim().split_once(':') else {
            continue;
        };
        let value = value.trim();
        match key.trim() {
            "entry" => expect.entry = Some(value.to_owned()),
            "args" => {
                expect.args = value
                    .split_whitespace()
                    .map(word)
                    .collect::<Result<_, _>>()?;
            }
            "expect" => {
                expect.results = Some(
                    value
                        .split_whitespace()
                        .map(word)
                        .collect::<Result<_, _>>()?,
                );
            }
            "expect-fault" => expect.fault = Some(value.to_owned()),
            "expect-stop" => expect.stop = Some(value.to_owned()),
            "expect-leaks" => {
                expect.leaks = Some(value.parse().map_err(|e| format!("leaks: {e}"))?);
            }
            _ => {}
        }
    }
    Ok(expect)
}

/// Checks one file: it must give the stated outcome, and leave no objects behind.
fn check(path: &Path) -> Result<(), String> {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let expect = expectations(&src)?;
    let entry = expect.entry.clone().unwrap_or_else(|| "main".to_owned());
    let run = run_sir(&src, &entry, &expect.args)?;
    match &run.outcome {
        Outcome::Returned(values) => {
            if expect.fault.is_some() || expect.stop.is_some() {
                return Err(format!("expected a fault or a stop, got {values:?}"));
            }
            match &expect.results {
                Some(want) if want == values => {}
                Some(want) => return Err(format!("expected {want:?}, got {values:?}")),
                None => return Err(format!("returned {values:?}, but no expectation is stated")),
            }
        }
        other => return Err(format!("expected a return, got {other:?}")),
    }
    let leaks = run.leaks.len();
    if let Some(want) = expect.leaks {
        if want != leaks {
            return Err(format!("expected {want} leaks, got {:?}", run.leaks));
        }
    } else if leaks != 0 {
        return Err(format!("{leaks} objects are live at exit: {:?}", run.leaks));
    }
    Ok(())
}

fn files(dir: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let mut out: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("the directory exists")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "sir"))
        .collect();
    out.sort();
    out
}

#[test]
fn corpus_runs_end_to_end_without_leaks() {
    let paths = files("tests/sir");
    assert!(!paths.is_empty(), "the corpus is not empty");
    let mut failures = Vec::new();
    for path in &paths {
        if let Err(message) = check(path) {
            failures.push(format!("{}: {message}", path.display()));
        }
    }
    assert!(
        failures.is_empty(),
        "{} failed:\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}

#[test]
fn mir_text_of_a_built_module_round_trips() {
    let src =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/sir/list_sum.sir"))
            .expect("readable");
    let module = iona_sir::parse(&src).expect("parses");
    let mir = build(&module).expect("builds");
    let text = print(&mir);
    let again =
        iona_mir::parse("built.mir", &text).unwrap_or_else(|e| panic!("reparse: {e}\n{text}"));
    assert_eq!(print(&again), text, "MIR printing is stable");
}

/// Builds a list of `n` cells in one local, copies it and drops both. Copy and drop run as loops
/// along the spine, so a long list needs no deep recursion; a fault or a leak fails the test.
fn long_list_source(n: usize) -> String {
    let mut s = String::from(
        "data List = Nil | Cons(head: Int, tail: List)\n\
         fn main() -> Int !{} {\n\
           let acc: List;\n\
           let c: List;\n\
           acc = construct Nil();\n",
    );
    for i in 0..n {
        s.push_str(&format!("  acc = construct Cons({}, move acc);\n", i % 7));
    }
    s.push_str(
        "  c = copy acc;\n  drop acc;\n  drop c;\n  _0 = 1;\n}\n# expect: 1\n# expect-leaks: 0\n",
    );
    s
}

#[test]
fn long_lists_copy_and_drop_without_recursion() {
    for n in [10, 1000, 4000] {
        let src = long_list_source(n);
        let run = run_sir(&src, "main", &[]).unwrap_or_else(|e| panic!("{n} cells: {e}"));
        assert_eq!(run.outcome, Outcome::Returned(vec![1]), "{n} cells");
        assert!(run.leaks.is_empty(), "{n} cells leak: {:?}", run.leaks);
    }
}

/// A small deterministic generator, so the random programs are the same on every run.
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

/// A generated program and the result its generator's model of it predicts. The model is the
/// arithmetic the program computes, not an interpreter of SIR: the program sums each copy of a
/// random list, and drops or releases the rest.
struct Generated {
    source: String,
    expect: u64,
}

/// Generates a well-formed program: a random list of small values is built, copied a random
/// number of times, and each copy is summed by a recursive match and either consumed by the sum
/// or released. The copies that are summed add their total, and the released ones add nothing.
fn generate(seed: u64) -> Generated {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let len = rng.below(9) as usize;
    let values: Vec<u64> = (0..len).map(|_| rng.below(10)).collect();
    let copies = 1 + rng.below(4) as usize;
    let (px, py) = (rng.below(10), rng.below(10));
    let mut s = String::from(
        "data List = Nil | Cons(head: Int, tail: List)\n\
         intrinsic add(a: Int, b: Int) -> Int\n\
         fn sum(l: List) -> Int !{} {\n\
           match l by move {\n\
             Nil => {\n\
               _0 = 0;\n\
             }\n\
             Cons(h, t) => {\n\
               let r: Int;\n\
               r = call sum(move t);\n\
               _0 = call add(move h, move r);\n\
             }\n\
           }\n\
         }\n\
         data Pt = Pt(x: Int, y: Int)\n\
         fn bump(p: ref[edit] Pt) -> Int !{} {\n\
           let old: Int;\n\
           replace *p.x, 0 -> old;\n\
           _0 = move old;\n\
           drop p;\n\
         }\n\
         fn main() -> Int !{} {\n\
           let acc: List;\n\
           let c: List;\n\
           let total: Int;\n\
           let part: Int;\n\
           let p: Pt;\n\
           let q: ref[edit] Pt of p;\n\
           let x: Int;\n\
           acc = construct Nil();\n",
    );
    for &v in values.iter().rev() {
        s.push_str(&format!("  acc = construct Cons({v}, move acc);\n"));
    }
    s.push_str("  total = 0;\n");
    s.push_str(&format!("  p = construct Pt({px}, {py});\n"));
    s.push_str(
        "  q = borrow edit p;\n  x = call bump(move q);\n  total = call add(move total, move x);\n",
    );
    s.push_str("  x = copy p.y;\n  total = call add(move total, move x);\n  drop p;\n");
    let mut expect = px + py;
    for _ in 0..copies {
        s.push_str("  c = copy acc;\n");
        if rng.below(2) == 0 {
            expect += values.iter().sum::<u64>();
            s.push_str("  part = call sum(move c);\n  total = call add(move total, move part);\n");
        } else {
            s.push_str("  release c;\n");
        }
    }
    s.push_str("  drop acc;\n  _0 = move total;\n}\n");
    Generated { source: s, expect }
}

/// Runs a generated program with the given faults, and returns whether it gave the expected
/// result with no leak. A program the pipeline rejects counts as failing.
fn passes(g: &Generated, faults: Faults) -> bool {
    let entry = "main";
    match run_sir_with(&g.source, entry, &[], faults) {
        Ok(run) => run.outcome == Outcome::Returned(vec![g.expect]) && run.leaks.is_empty(),
        Err(_) => false,
    }
}

#[test]
fn random_well_formed_programs_meet_their_model() {
    for seed in 0..200 {
        let g = generate(seed);
        let run = run_sir(&g.source, "main", &[])
            .unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", g.source));
        assert_eq!(
            run.outcome,
            Outcome::Returned(vec![g.expect]),
            "seed {seed}\n{}",
            g.source
        );
        assert!(
            run.leaks.is_empty(),
            "seed {seed} leaks {:?}\n{}",
            run.leaks,
            g.source
        );
    }
}

#[test]
fn each_injected_fault_is_caught_by_a_generated_program() {
    let cases = [
        (
            "lost drop",
            Faults {
                lost_drop: true,
                ..Faults::default()
            },
        ),
        (
            "lost release",
            Faults {
                lost_release: true,
                ..Faults::default()
            },
        ),
        (
            "field offset",
            Faults {
                field_shift: true,
                ..Faults::default()
            },
        ),
        (
            "reference copies",
            Faults {
                borrow_copies: true,
                ..Faults::default()
            },
        ),
    ];
    let programs: Vec<Generated> = (0..200).map(generate).collect();
    for (name, faults) in cases {
        let caught = programs.iter().filter(|g| !passes(g, faults)).count();
        assert!(
            caught > 0,
            "the fault `{name}` is not caught by any program"
        );
    }
}

#[test]
fn the_corpus_catches_each_fault() {
    let mut sources = Vec::new();
    for path in files("tests/sir") {
        sources.push(fs::read_to_string(path).expect("readable"));
    }
    for (name, faults) in [
        (
            "lost drop",
            Faults {
                lost_drop: true,
                ..Faults::default()
            },
        ),
        (
            "lost release",
            Faults {
                lost_release: true,
                ..Faults::default()
            },
        ),
        (
            "field offset",
            Faults {
                field_shift: true,
                ..Faults::default()
            },
        ),
        (
            "reference copies",
            Faults {
                borrow_copies: true,
                ..Faults::default()
            },
        ),
    ] {
        let caught = sources.iter().any(|src| {
            let expect = expectations(src).expect("the expectations parse");
            let entry = expect.entry.clone().unwrap_or_else(|| "main".to_owned());
            match run_sir_with(src, &entry, &expect.args, faults) {
                Ok(run) => {
                    let want = expect.results.clone().map(Outcome::Returned);
                    Some(run.outcome.clone()) != want
                        || run.leaks.len() != expect.leaks.unwrap_or(0)
                }
                Err(_) => true,
            }
        });
        assert!(caught, "the corpus does not catch `{name}`");
    }
}
