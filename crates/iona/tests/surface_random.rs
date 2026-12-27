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

/// Writes a program of one seed to a file named for its family, since the tests run in parallel.
fn write(family: &str, seed: u64, text: &str) -> PathBuf {
    let path = std::env::temp_dir().join(format!(
        "iona-random-{family}-{}-{seed}.iona",
        std::process::id()
    ));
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
        let path = write("plain", seed, &text);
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

/// A value of the generated programs, as the expected result is computed.
#[derive(Clone, Debug)]
enum Val {
    Int(i64),
    List(Vec<i64>),
}

/// An Int expression of the match programs, with the name of each binder fresh, so that no name is
/// shadowed. Its meaning is evaluated alongside the text, so the run's result can be checked.
#[derive(Clone, Debug)]
enum Ex {
    Lit(i64),
    Var(String),
    /// A view use of an Int: `show n`, which passes the binder by reference.
    Show(String),
    /// `show (peek n)`: a reference result, passed on by reference.
    Peek(String),
    Add(Box<Ex>, Box<Ex>),
    /// `{ let x = value; body }`.
    Let(String, Box<Ex>, Box<Ex>),
    /// `g{k} (arg) (list)`, a call of an earlier function.
    Call(usize, Box<Ex>, String),
    /// `match list { | Nil -> nil | Cons head tail -> cons }`.
    Match {
        list: String,
        nil: Box<Ex>,
        head: String,
        tail: String,
        cons: Box<Ex>,
    },
}

/// The generator of the match programs: its functions take an Int and a view list, and its
/// binders are Ints (copyable, used by value and by reference) and lists (used by reference).
struct MatchGen {
    rng: Rng,
    next_name: usize,
    /// The functions written so far.
    functions: usize,
}

impl MatchGen {
    fn fresh(&mut self, stem: &str) -> String {
        self.next_name += 1;
        format!("{stem}{}", self.next_name)
    }

    fn pick(&mut self, names: &[String]) -> String {
        names[self.rng.below(names.len() as u64) as usize].clone()
    }

    fn int(&mut self, depth: u32, ints: &[String], lists: &[String]) -> Ex {
        // Without an Int in scope, only literals and calls-free matches are written.
        if depth == 0 || self.rng.below(4) == 0 {
            return if !ints.is_empty() && self.rng.below(3) != 0 {
                Ex::Var(self.pick(ints))
            } else {
                Ex::Lit(self.rng.below(10) as i64)
            };
        }
        match self.rng.below(7) {
            0 => Ex::Add(
                Box::new(self.int(depth - 1, ints, lists)),
                Box::new(self.int(depth - 1, ints, lists)),
            ),
            1 if !ints.is_empty() => Ex::Show(self.pick(ints)),
            2 if !ints.is_empty() => Ex::Peek(self.pick(ints)),
            3 => {
                let name = self.fresh("x");
                let value = self.int(depth - 1, ints, lists);
                let mut inner = ints.to_vec();
                inner.push(name.clone());
                let body = self.int(depth - 1, &inner, lists);
                Ex::Let(name, Box::new(value), Box::new(body))
            }
            4 if self.functions > 0 && !lists.is_empty() => {
                let callee = self.rng.below(self.functions as u64) as usize;
                let arg = self.int(depth - 1, ints, lists);
                let list = self.pick(lists);
                Ex::Call(callee, Box::new(arg), list)
            }
            5 | 6 if !lists.is_empty() => {
                let list = self.pick(lists);
                let nil = self.int(depth - 1, ints, lists);
                let head = self.fresh("h");
                let tail = self.fresh("t");
                let mut inner = ints.to_vec();
                inner.push(head.clone());
                let mut inner_lists = lists.to_vec();
                inner_lists.push(tail.clone());
                let cons = self.int(depth - 1, &inner, &inner_lists);
                Ex::Match {
                    list,
                    nil: Box::new(nil),
                    head,
                    tail,
                    cons: Box::new(cons),
                }
            }
            _ => Ex::Lit(self.rng.below(10) as i64),
        }
    }

    /// The text of an expression, in the surface syntax.
    fn text(ex: &Ex, out: &mut String) {
        match ex {
            Ex::Lit(n) => out.push_str(&n.to_string()),
            Ex::Var(n) => out.push_str(n),
            Ex::Show(n) => out.push_str(&format!("(show {n})")),
            Ex::Peek(n) => out.push_str(&format!("(show (peek {n}))")),
            Ex::Add(a, b) => {
                out.push('(');
                Self::text(a, out);
                out.push_str(" + ");
                Self::text(b, out);
                out.push(')');
            }
            Ex::Let(name, value, body) => {
                out.push_str(&format!("{{\n let {name} = "));
                Self::text(value, out);
                out.push('\n');
                Self::text(body, out);
                out.push_str("\n}");
            }
            Ex::Call(k, arg, list) => {
                out.push_str(&format!("(g{k} ("));
                Self::text(arg, out);
                out.push_str(&format!(") ({list}))"));
            }
            Ex::Match {
                list,
                nil,
                head,
                tail,
                cons,
            } => {
                out.push_str(&format!("match {list} {{\n | Nil -> "));
                Self::text(nil, out);
                out.push_str(&format!("\n | Cons {head} {tail} -> "));
                Self::text(cons, out);
                out.push_str("\n}");
            }
        }
    }
}

/// The value of an expression, with the same meaning the surface program has. `funcs` holds the
/// bodies of the functions written so far, so that a call runs its callee.
fn eval(ex: &Ex, env: &mut Vec<(String, Val)>, funcs: &[Ex]) -> i64 {
    fn lookup(env: &[(String, Val)], name: &str) -> Val {
        env.iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone())
            .expect("a name in scope")
    }
    fn int_of(env: &[(String, Val)], name: &str) -> i64 {
        match lookup(env, name) {
            Val::Int(n) => n,
            Val::List(_) => panic!("{name} is a list"),
        }
    }
    match ex {
        Ex::Lit(n) => *n,
        Ex::Var(n) | Ex::Show(n) | Ex::Peek(n) => int_of(env, n),
        Ex::Add(a, b) => eval(a, env, funcs).wrapping_add(eval(b, env, funcs)),
        Ex::Let(name, value, body) => {
            let v = eval(value, env, funcs);
            env.push((name.clone(), Val::Int(v)));
            let result = eval(body, env, funcs);
            env.pop();
            result
        }
        Ex::Call(k, arg, list) => {
            let a = eval(arg, env, funcs);
            let l = lookup(env, list);
            // The callee's parameters are its own scope: an Int and a list.
            let mut callee_env = vec![("a".to_string(), Val::Int(a)), ("l".to_string(), l)];
            eval(&funcs[*k], &mut callee_env, funcs)
        }
        Ex::Match {
            list,
            nil,
            head,
            tail,
            cons,
        } => match lookup(env, list) {
            Val::List(items) if items.is_empty() => eval(nil, env, funcs),
            Val::List(items) => {
                env.push((head.clone(), Val::Int(items[0])));
                env.push((tail.clone(), Val::List(items[1..].to_vec())));
                let result = eval(cons, env, funcs);
                env.pop();
                env.pop();
                result
            }
            Val::Int(_) => panic!("{list} is an Int"),
        },
    }
}

/// A random list literal and its value.
fn list_literal(rng: &mut Rng) -> (String, Vec<i64>) {
    let count = rng.below(4) as usize;
    let items: Vec<i64> = (0..count).map(|_| rng.below(10) as i64).collect();
    let mut text = "Nil".to_string();
    for &item in items.iter().rev() {
        text = format!("(Cons {item} ({text}))");
    }
    (text, items)
}

/// One match program from a seed: its text and the value `main` must return.
fn match_program(seed: u64) -> (String, i64) {
    let mut generator = MatchGen {
        rng: Rng(seed.wrapping_mul(0xD1B5_4A32_D192_ED03) | 1),
        next_name: 0,
        functions: 0,
    };
    let mut text = String::from(
        "type List { | Nil | Cons Int List }\n\
         fn show (x : view Int) -> Int = x\n\
         fn peek (x : view Int) -> view Int = x\n",
    );
    let count = 1 + generator.rng.below(3) as usize;
    let mut bodies: Vec<Ex> = Vec::new();
    for index in 0..count {
        let body = generator.int(3, &["a".to_string()], &["l".to_string()]);
        let mut rendered = String::new();
        MatchGen::text(&body, &mut rendered);
        text.push_str(&format!(
            "fn g{index} (a : Int) (l : view List) -> Int = {rendered}\n"
        ));
        bodies.push(body);
        generator.functions = index + 1;
    }
    // The arguments of main are closed, so they are evaluated with an empty environment.
    let arg = generator.int(2, &[], &[]);
    let mut arg_rendered = String::new();
    MatchGen::text(&arg, &mut arg_rendered);
    let arg_value = eval(&arg, &mut Vec::new(), &bodies);
    let (list_text, list_items) = list_literal(&mut generator.rng);
    let last = count - 1;
    text.push_str(&format!(
        "fn main () -> Int = g{last} ({arg_rendered}) ({list_text})\n"
    ));
    let mut callee_env = vec![
        ("a".to_string(), Val::Int(arg_value)),
        ("l".to_string(), Val::List(list_items)),
    ];
    let expected = eval(&bodies[last], &mut callee_env, &bodies);
    (text, expected)
}

#[test]
fn random_matches_by_reference_run_to_their_value() {
    const SEEDS: u64 = 300;
    let mut failures = Vec::new();
    for seed in 1..=SEEDS {
        let (text, expected) = match_program(seed);
        let path = write("match", seed, &text);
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
        // The generator writes only well-typed programs, each moving nothing it uses again, so a
        // diagnostic is a defect of the compiler.
        if !read.diagnostics.is_empty() {
            failures.push(format!(
                "seed {seed}: diagnostics: {:?}\n{text}",
                read.diagnostics
                    .iter()
                    .map(|d| d.code.name())
                    .collect::<Vec<_>>()
            ));
            continue;
        }
        match run_main(&read.program, &map, &Limits::default()) {
            Ok(Ran::Value { text: got, .. }) => {
                if got != expected.to_string() {
                    failures.push(format!(
                        "seed {seed}: expected {expected}, got {got}\n{text}"
                    ));
                }
            }
            Ok(Ran::Stop { name, .. }) => {
                failures.push(format!("seed {seed}: stopped: {name}\n{text}"))
            }
            Err(Failure::Bug(message)) => {
                failures.push(format!("seed {seed}: bug: {message}\n{text}"))
            }
            Err(Failure::Fault(message)) => failures.push(format!("seed {seed}: fault: {message}")),
            Err(Failure::Unsupported { what, .. }) => {
                failures.push(format!("seed {seed}: unsupported: {what}\n{text}"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "match programs failed:\n{}",
        failures.join("\n")
    );
}
