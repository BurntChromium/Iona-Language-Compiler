//! Random surface programs from fixed seeds. Each program is built to be well typed, with lists,
//! records, matches, lets, calls and temporaries, and each one runs through the driver. A program
//! must never make the compiler panic or report a compiler bug. A program that gets a user-facing
//! error is allowed: the generator may move a value twice.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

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

struct Gen {
    rng: Rng,
    /// The functions written so far: each takes an Int and a view List and returns an Int.
    functions: usize,
}

impl Gen {
    /// An Int expression. `ints` and `lists` name the variables in scope.
    fn int(&mut self, depth: u32, ints: &[String], lists: &[String]) -> String {
        if depth == 0 || self.rng.below(4) == 0 {
            return if !ints.is_empty() && self.rng.below(2) == 0 {
                ints[self.rng.below(ints.len() as u64) as usize].clone()
            } else {
                self.rng.below(10).to_string()
            };
        }
        match self.rng.below(7) {
            0 => format!(
                "({} + {})",
                self.int(depth - 1, ints, lists),
                self.int(depth - 1, ints, lists)
            ),
            1 if self.functions > 0 => {
                let callee = self.rng.below(self.functions as u64);
                let a = self.int(depth - 1, ints, lists);
                let l = self.list(depth - 1, lists);
                format!("f{callee} ({a}) ({l})")
            }
            2 => {
                let field = if self.rng.below(2) == 0 { "x" } else { "y" };
                format!("(mk ({})).{field}", self.int(depth - 1, ints, lists))
            }
            3 if !lists.is_empty() => {
                let scrut = lists[self.rng.below(lists.len() as u64) as usize].clone();
                let nil = self.int(depth - 1, ints, lists);
                let mut inner_ints = ints.to_vec();
                inner_ints.push("h".to_string());
                let mut inner_lists = lists.to_vec();
                inner_lists.push("t".to_string());
                let cons = self.int(depth - 1, &inner_ints, &inner_lists);
                format!("match {scrut} {{\n | Nil -> {nil}\n | Cons h t -> {cons}\n}}")
            }
            4 => {
                let mut inner = ints.to_vec();
                inner.push("x".to_string());
                let value = self.int(depth - 1, ints, lists);
                let body = self.int(depth - 1, &inner, lists);
                format!("{{\n let x = {value}\n {body}\n}}")
            }
            _ => format!(
                "({} + {})",
                self.int(depth - 1, ints, lists),
                self.int(depth - 1, ints, lists)
            ),
        }
    }

    /// A List expression: a variable in scope, `Nil`, or a fresh cons cell, which is a temporary
    /// wherever a reference is expected.
    fn list(&mut self, depth: u32, lists: &[String]) -> String {
        match self.rng.below(3) {
            0 if !lists.is_empty() => lists[self.rng.below(lists.len() as u64) as usize].clone(),
            1 if depth > 0 => {
                let head = self.int(depth - 1, &[], &[]);
                let tail = self.list(depth - 1, lists);
                format!("(Cons ({head}) ({tail}))")
            }
            _ => "Nil".to_string(),
        }
    }
}

/// The text of one random program. Its last function is `main`.
fn program(seed: u64) -> String {
    let mut generator = Gen {
        rng: Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1),
        functions: 0,
    };
    let mut text = String::from(
        "type List { | Nil | Cons Int List }\n\
         type Point { x : Int, y : Int }\n\
         fn mk (n : Int) = Point { x = n, y = n * 2 }\n",
    );
    let count = 1 + generator.rng.below(4) as usize;
    for index in 0..count {
        let body = generator.int(3, &["a".to_string()], &["l".to_string()]);
        text.push_str(&format!(
            "fn f{index} (a : Int) (l : view List) -> Int = {body}\n"
        ));
        generator.functions = index + 1;
    }
    let call = generator.int(2, &[], &[]);
    let list = generator.list(2, &[]);
    text.push_str(&format!(
        "fn main () -> Int = f{} ({call}) ({list})\n",
        count - 1
    ));
    text
}

fn write(seed: u64, text: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!("iona-random-{}-{seed}.iona", std::process::id()));
    std::fs::write(&path, text).expect("writable temporary directory");
    path
}

#[test]
fn random_surface_programs_never_crash_the_compiler() {
    const SEEDS: u64 = 300;
    let mut ran = 0;
    let mut failures = Vec::new();
    for seed in 1..=SEEDS {
        let text = program(seed);
        let path = write(seed, &text);
        let mut map = SourceMap::new();
        let loaded = load_program(&mut map, &path);
        let _ = std::fs::remove_file(&path);
        let read = match loaded {
            Ok(read) => read,
            Err(message) => {
                failures.push(format!("seed {seed}: {message}"));
                continue;
            }
        };
        if !read.bugs.is_empty() {
            failures.push(format!(
                "seed {seed}: compiler bug: {:?}\n{text}",
                read.bugs
            ));
            continue;
        }
        if read
            .diagnostics
            .iter()
            .any(|d| d.severity() == iona_base::Severity::Error)
        {
            continue;
        }
        match run_main(&read.program, &map, &Limits::default()) {
            Ok(Ran::Value { .. }) => ran += 1,
            Ok(Ran::Stop { .. }) => ran += 1,
            Err(Failure::Bug(message)) => {
                failures.push(format!("seed {seed}: bug: {message}\n{text}"))
            }
            Err(Failure::Fault(message)) => failures.push(format!("seed {seed}: fault: {message}")),
            Err(Failure::Unsupported { what, .. }) => {
                failures.push(format!("seed {seed}: unsupported: {what}"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "random programs failed:\n{}",
        failures.join("\n")
    );
    // The generator must mostly produce programs that run, or the test checks nothing.
    assert!(ran * 2 > SEEDS, "only {ran} of {SEEDS} random programs ran");
}
