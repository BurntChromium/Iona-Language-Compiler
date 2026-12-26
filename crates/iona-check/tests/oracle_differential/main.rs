//! Differential test of the ownership checker (`iona-check`) against the Lean decision procedure
//! (`formalization/Iona/Oracle`, the function `run`, sound for `HasCmd`).
//!
//! A seeded generator (`generate.rs`) makes model programs over every command constructor, with
//! calls whose two reference arguments may or may not alias, and with templates for the shapes the
//! checker's rules turn on. Each program is rendered twice (`model.rs`, `translate.rs`): the oracle's
//! text is printed from the elaborated command, which has every implicit drop explicit; the
//! checker's text is printed from the program as generated, so the checker releases its owners
//! itself, at scope ends and at joins, and that release is what is compared with the oracle's
//! explicit drops. The two verdicts are compared on acceptance. A disagreement is shrunk (`shrink.rs`) and classified, and fails the test unless
//! `allow.rs` explains it.
//!
//! Tiers:
//!
//! * `cargo test -p iona-check` runs the Rust side only: every generated program's translation
//!   must read without a reader fault, and the coverage is printed. It needs no Lean.
//! * The Full tier compares against the oracle. Build the oracle once, then run the test with it:
//!
//!   ```text
//!   cd formalization && lake build oracle && cd ..
//!   IONA_DIFF_PROGRAMS=5000 cargo test -p iona-check --test oracle_differential -- --nocapture
//!   ```
//!
//! Environment: `IONA_ORACLE` names the oracle binary (default
//! `formalization/.lake/build/bin/oracle`); `IONA_DIFF_PROGRAMS` is the number of programs
//! (default 300); `IONA_DIFF_SEED` is the first seed. When the oracle binary is absent, the
//! comparison is skipped with a printed note.

mod allow;
mod checker;
mod generate;
mod model;
mod shrink;
mod translate;

use std::collections::{BTreeMap, BTreeSet};
use std::path::PathBuf;

use checker::{Oracle, OracleVerdict, RustVerdict, class_key, rust_verdict};
use model::{Cmd, elaborate, fill_decls, oracle_text};

/// Every constructor the coverage counts, in the order they are reported.
const CONSTRUCTORS: &[&str] = &[
    "skip", "seq", "lit", "move", "copy", "pair", "inl", "inr", "unpair", "case", "borrow", "read",
    "assign", "drop", "matchRef", "reborrow", "refcopy", "call",
];

/// The shapes of call the coverage counts.
const CALL_SHAPES: &[&str] = &[
    "call: two references",
    "call: same reference twice",
    "call: declared disjoint",
    "call: not declared disjoint",
];

/// The two texts of a program, and the elaborated command the oracle's text is printed from.
pub struct Rendered {
    pub oracle: String,
    pub rust: String,
    pub elaborated: Cmd,
    /// The shapes the program contains beyond its constructors (see `model::walk`).
    pub features: BTreeSet<&'static str>,
}

/// Renders a generated program: its declared rows are filled from the bodies. The oracle's text is
/// printed from the program with its implicit drops made explicit; the checker's text is printed
/// from the program as it is, leaving those drops to the checker.
pub fn render(cmd: &Cmd) -> Rendered {
    let mut filled = cmd.clone();
    let features = fill_decls(&mut filled);
    let mut own = BTreeSet::new();
    let elaborated = elaborate(&filled, &mut own);
    Rendered {
        oracle: oracle_text(&elaborated),
        rust: translate::to_textual(&filled),
        elaborated,
        features,
    }
}

fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

fn oracle_path() -> PathBuf {
    match std::env::var_os("IONA_ORACLE") {
        Some(path) => PathBuf::from(path),
        None => PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../../formalization/.lake/build/bin/oracle"),
    }
}

/// Counts of the generated programs: totals, coverage per constructor and call shape, and the
/// oracle's rejection rules.
#[derive(Default)]
struct Tally {
    programs: usize,
    oracle_accepted: usize,
    oracle_rejected: usize,
    agreed: usize,
    /// For each constructor: the programs containing it, and those the oracle accepts.
    with: BTreeMap<&'static str, (usize, usize)>,
    shapes: BTreeMap<&'static str, (usize, usize)>,
    features: BTreeMap<&'static str, (usize, usize)>,
    rules: BTreeMap<String, usize>,
    faults: Vec<String>,
}

impl Tally {
    fn count(&mut self, r: &Rendered, oracle_accepts: bool) {
        let mut constructors = BTreeSet::new();
        r.elaborated.constructors(&mut constructors);
        for name in constructors {
            let entry = self.with.entry(name).or_default();
            entry.0 += 1;
            entry.1 += usize::from(oracle_accepts);
        }
        let mut shapes = BTreeSet::new();
        r.elaborated.call_shapes(&mut shapes);
        for shape in shapes {
            let entry = self.shapes.entry(shape).or_default();
            entry.0 += 1;
            entry.1 += usize::from(oracle_accepts);
        }
        for feature in &r.features {
            let entry = self.features.entry(feature).or_default();
            entry.0 += 1;
            entry.1 += usize::from(oracle_accepts);
        }
    }

    fn report(&self, classes: &BTreeMap<String, (u64, usize)>, unexplained: usize) {
        println!("programs: {}", self.programs);
        println!(
            "oracle verdicts: accept {}, reject {}; agreements: {}",
            self.oracle_accepted, self.oracle_rejected, self.agreed
        );
        println!("constructor coverage (programs containing it / of those the oracle accepts):");
        for name in CONSTRUCTORS {
            let (with, acc) = self.with.get(name).copied().unwrap_or((0, 0));
            println!("  {name:<10} {with:>6} / {acc:>6}");
        }
        println!("call shape coverage (programs containing it / of those the oracle accepts):");
        for shape in CALL_SHAPES {
            let (with, acc) = self.shapes.get(shape).copied().unwrap_or((0, 0));
            println!("  {shape:<32} {with:>6} / {acc:>6}");
        }
        println!(
            "features of the callee bodies (programs containing it / of those the oracle accepts):"
        );
        for (feature, (with, acc)) in &self.features {
            println!("  {feature:<28} {with:>6} / {acc:>6}");
        }
        if !self.rules.is_empty() {
            println!("oracle rejection rules (rule/premise):");
            for (rule, count) in &self.rules {
                println!("  {rule:<24} {count:>6}");
            }
        }
        if !classes.is_empty() {
            println!("disagreement classes:");
            for (key, (seed, count)) in classes {
                println!("  {count:>5} x (first seed {seed}) {key}");
            }
        }
        println!("unexplained disagreement classes: {unexplained}");
        println!("translation faults: {}", self.faults.len());
    }
}

#[test]
fn ownership_checker_agrees_with_the_oracle() {
    let programs = env_usize("IONA_DIFF_PROGRAMS", 300);
    let first_seed = env_usize("IONA_DIFF_SEED", 1) as u64;
    let oracle_file = oracle_path();
    // `IONA_DIFF_SHOW=<seed>` prints one program's two texts and stops, for debugging.
    if let Some(seed) = std::env::var("IONA_DIFF_SHOW")
        .ok()
        .and_then(|v| v.parse::<u64>().ok())
    {
        let r = render(&generate::Gen::new(seed).program());
        println!("oracle: {}\nrust:\n{}", r.oracle, r.rust);
        return;
    }

    let mut tally = Tally::default();
    let mut generated = Vec::with_capacity(programs);
    for i in 0..programs {
        let seed = first_seed + i as u64;
        let cmd = generate::Gen::new(seed).program();
        let r = render(&cmd);
        let verdict = rust_verdict(&r.rust);
        if let RustVerdict::Fault(message) = &verdict {
            tally.faults.push(format!("seed {seed}: {message}"));
        }
        tally.programs += 1;
        generated.push((seed, cmd, r, verdict));
    }

    let oracle = if oracle_file.exists() {
        match Oracle::spawn(&oracle_file) {
            Ok(oracle) => Some(oracle),
            Err(error) => {
                println!(
                    "note: cannot start the oracle at {}: {error}",
                    oracle_file.display()
                );
                None
            }
        }
    } else {
        println!(
            "note: oracle binary not found at {}; skipping the comparison with the Lean oracle. \
             Build it with `cd formalization && lake build oracle` (see the module docs).",
            oracle_file.display()
        );
        None
    };

    // `IONA_DIFF_DUMP=1` prints every program's oracle text with its verdict, for inspection.
    if std::env::var_os("IONA_DIFF_DUMP").is_some() {
        if let Some(mut oracle) = oracle {
            let lines: Vec<String> = generated
                .iter()
                .map(|(_, _, r, _)| r.oracle.clone())
                .collect();
            let verdicts = oracle.verdicts(&lines).expect("the oracle answers");
            for ((seed, _, r, _), v) in generated.iter().zip(&verdicts) {
                println!("{seed} {} {}", v.label(), r.oracle);
            }
        }
        return;
    }

    let Some(mut oracle) = oracle else {
        tally.report(&BTreeMap::new(), 0);
        assert!(
            tally.faults.is_empty(),
            "translation faults:\n{}",
            tally.faults.join("\n")
        );
        return;
    };

    let lines: Vec<String> = generated
        .iter()
        .map(|(_, _, r, _)| r.oracle.clone())
        .collect();
    let verdicts = oracle
        .verdicts(&lines)
        .expect("the oracle answers every program");
    assert_eq!(verdicts.len(), generated.len(), "one verdict per program");

    // Class key -> (first seed in the class, how many programs are in it).
    let mut classes: BTreeMap<String, (u64, usize)> = BTreeMap::new();
    let mut allowed: BTreeMap<&'static str, (&'static str, usize)> = BTreeMap::new();
    let mut unexplained: BTreeSet<String> = BTreeSet::new();
    for ((seed, cmd, r, rust), oracle_verdict) in generated.iter().zip(&verdicts) {
        if let OracleVerdict::Error(message) = oracle_verdict {
            tally.faults.push(format!(
                "seed {seed}: the oracle could not read it: {message}"
            ));
            continue;
        }
        match oracle_verdict {
            OracleVerdict::Accept => tally.oracle_accepted += 1,
            OracleVerdict::Reject { rule, .. } => {
                tally.oracle_rejected += 1;
                *tally.rules.entry(rule.to_string()).or_default() += 1;
            }
            OracleVerdict::Error(_) => {}
        }
        tally.count(r, matches!(oracle_verdict, OracleVerdict::Accept));
        if matches!(rust, RustVerdict::Fault(_)) {
            continue;
        }
        let oracle_accepts = matches!(oracle_verdict, OracleVerdict::Accept);
        if matches!(rust, RustVerdict::Accept) == oracle_accepts {
            tally.agreed += 1;
            continue;
        }
        let key = class_key(rust, oracle_verdict);
        classes.entry(key.clone()).or_insert((*seed, 0)).1 += 1;
        let d = allow::Disagreement { class: &key };
        match allow::explain(&d) {
            Some(entry) => {
                allowed
                    .entry(entry.name)
                    .or_insert((entry.explanation, 0))
                    .1 += 1
            }
            None => {
                unexplained.insert(key);
                let _ = cmd;
            }
        }
    }

    // Shrink the first program of each unexplained class, so the report shows its smallest form.
    let mut shown: BTreeSet<String> = BTreeSet::new();
    for ((seed, cmd, _, rust), oracle_verdict) in generated.iter().zip(&verdicts) {
        if matches!(oracle_verdict, OracleVerdict::Error(_))
            || matches!(rust, RustVerdict::Fault(_))
        {
            continue;
        }
        let key = class_key(rust, oracle_verdict);
        if !unexplained.contains(&key) || !shown.insert(key.clone()) {
            continue;
        }
        let small = shrink::shrink(cmd, &mut oracle, &key);
        let text = render(&small);
        println!("== unexplained class (first seed {seed}): {key}");
        println!("   shrunk, oracle form:  {}", text.oracle);
        println!("   shrunk, textual core:\n{}", text.rust);
    }

    tally.report(&classes, unexplained.len());
    for (name, (explanation, count)) in &allowed {
        println!("allowed by `{name}`: {count} programs ({explanation})");
    }
    assert!(
        tally.faults.is_empty(),
        "translation faults:\n{}",
        tally.faults.join("\n")
    );
    assert!(
        unexplained.is_empty(),
        "{} disagreement classes not explained by the allow-list:\n{}",
        unexplained.len(),
        unexplained.iter().cloned().collect::<Vec<_>>().join("\n")
    );
}
