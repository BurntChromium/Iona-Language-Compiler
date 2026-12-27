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
        match self.rng.below(9) {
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
            // A method of the record, called with its receiver written first, and a pipe into a method.
            7 => format!("(mk ({})).sum", self.int(depth - 1, ints, lists)),
            8 => {
                let a = self.int(depth - 1, ints, lists);
                let b = self.int(depth - 1, ints, lists);
                format!("(mk ({a})) |> scale ({b})")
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
         type Point {\n  x : Int\n  y : Int\n\
         \x20 pub fn sum (self : view Self) -> Int = self.x + self.y\n\
         \x20 pub fn scale (self : view Self) (k : Int) -> Int = self.x * k\n}\n\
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
    let seeds = seed_count();
    let mut ran = 0;
    let mut failures = Vec::new();
    for seed in 1..=seeds {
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
    assert!(ran * 2 > seeds, "only {ran} of {seeds} random programs ran");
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
    /// `peek n`: a reference result, used where a value is expected (it is copied).
    Peek(String),
    /// `(show (peek n))`: a reference result, passed on by reference.
    ShowPeek(String),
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
    /// `if cond { then } else { els }`, whose arms may be references.
    If(Box<Cond>, Box<Ex>, Box<Ex>),
    /// `match scrut { | 0 -> zero | name -> rest }`, whose binder is an Int bound by reference or
    /// by copy, as its uses decide.
    IntMatch {
        scrut: Box<Ex>,
        zero: Box<Ex>,
        name: String,
        rest: Box<Ex>,
    },
    /// `store name (src)` or `stores name (src)`: writes the value of `src` to the edit local
    /// `name`, and returns it. `stores` takes its source as a reference result.
    Store {
        name: String,
        src: Box<Ex>,
        via_ref: bool,
    },
    /// `(src |> idv)`: a pipe into a function of one parameter.
    Pipe(Box<Ex>),
}

/// A Bool expression of the match programs.
#[derive(Clone, Debug)]
enum Cond {
    Eq(Ex, Ex),
    And(Box<Cond>, Box<Cond>),
    Or(Box<Cond>, Box<Cond>),
}

/// The generator of the match programs: its functions take an Int and a view list, and its
/// binders are Ints (copyable, used by value and by reference) and lists (used by reference).
/// A name that starts with `x` is a `let` of an Int, which a store may write.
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
        match self.rng.below(12) {
            0 => Ex::Add(
                Box::new(self.int(depth - 1, ints, lists)),
                Box::new(self.int(depth - 1, ints, lists)),
            ),
            1 if !ints.is_empty() => Ex::Show(self.pick(ints)),
            2 if !ints.is_empty() => Ex::Peek(self.pick(ints)),
            3 => {
                let value = self.int(depth - 1, ints, lists);
                // A let of a reference result holds the reference, which is not a local to write:
                // only the other lets, which hold Ints, are named `x` and may be written.
                let name = if matches!(value, Ex::Peek(_)) {
                    self.fresh("r")
                } else {
                    self.fresh("x")
                };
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
            7 => Ex::Pipe(Box::new(self.int(depth - 1, ints, lists))),
            8 => {
                let cond = self.cond(depth - 1, ints, lists);
                let then = self.int(depth - 1, ints, lists);
                let els = self.int(depth - 1, ints, lists);
                Ex::If(Box::new(cond), Box::new(then), Box::new(els))
            }
            9 if !ints.is_empty() => Ex::ShowPeek(self.pick(ints)),
            10 if ints.iter().any(|n| n.starts_with('x')) => {
                let writable: Vec<String> = ints
                    .iter()
                    .filter(|n| n.starts_with('x'))
                    .cloned()
                    .collect();
                let name = self.pick(&writable);
                let others: Vec<String> = ints.iter().filter(|n| **n != name).cloned().collect();
                let src = self.ref_arg(depth - 1, &others, lists);
                let via_ref = self.rng.below(2) == 0;
                Ex::Store {
                    name,
                    src: Box::new(src),
                    via_ref,
                }
            }
            11 => {
                let scrut = self.int(depth - 1, ints, lists);
                let zero = self.int(depth - 1, ints, lists);
                let name = self.fresh("k");
                let mut inner = ints.to_vec();
                inner.push(name.clone());
                let rest = self.int(depth - 1, &inner, lists);
                Ex::IntMatch {
                    scrut: Box::new(scrut),
                    zero: Box::new(zero),
                    name,
                    rest: Box::new(rest),
                }
            }
            _ => Ex::Lit(self.rng.below(10) as i64),
        }
    }

    /// An Int expression passed where a reference is expected. It is a place, a reference result,
    /// a sum or a call, which need a temporary of their own. A branch of a match or an `if` is not
    /// written here: its temporary, passed by reference, is not lowered yet (see the notes on
    /// temporaries in the surface tests), so the generator leaves it out.
    fn ref_arg(&mut self, depth: u32, ints: &[String], lists: &[String]) -> Ex {
        match self.rng.below(4) {
            1 if !ints.is_empty() => Ex::Peek(self.pick(ints)),
            2 if depth > 0 => Ex::Add(
                Box::new(self.ref_arg(depth - 1, ints, lists)),
                Box::new(self.ref_arg(depth - 1, ints, lists)),
            ),
            3 if self.functions > 0 && !lists.is_empty() => {
                let callee = self.rng.below(self.functions as u64) as usize;
                let arg = self.int(depth.saturating_sub(1), ints, lists);
                let list = self.pick(lists);
                Ex::Call(callee, Box::new(arg), list)
            }
            _ if !ints.is_empty() && self.rng.below(2) == 0 => Ex::Var(self.pick(ints)),
            _ => Ex::Lit(self.rng.below(10) as i64),
        }
    }

    /// A Bool expression: comparisons of Ints, joined by `and` and `or`.
    fn cond(&mut self, depth: u32, ints: &[String], lists: &[String]) -> Cond {
        match self.rng.below(4) {
            0 if depth > 0 => Cond::And(
                Box::new(self.cond(depth - 1, ints, lists)),
                Box::new(self.cond(depth - 1, ints, lists)),
            ),
            1 if depth > 0 => Cond::Or(
                Box::new(self.cond(depth - 1, ints, lists)),
                Box::new(self.cond(depth - 1, ints, lists)),
            ),
            _ => Cond::Eq(
                self.int(depth.saturating_sub(1), ints, lists),
                self.int(depth.saturating_sub(1), ints, lists),
            ),
        }
    }

    /// The text of an expression, in the surface syntax.
    fn text(ex: &Ex, out: &mut String) {
        match ex {
            Ex::Lit(n) => out.push_str(&n.to_string()),
            Ex::Var(n) => out.push_str(n),
            Ex::Show(n) => out.push_str(&format!("(show {n})")),
            Ex::Peek(n) => out.push_str(&format!("(peek {n})")),
            Ex::ShowPeek(n) => out.push_str(&format!("(show (peek {n}))")),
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
            Ex::If(cond, then, els) => {
                out.push_str("if ");
                Self::cond_text(cond, out);
                out.push_str(" {\n");
                Self::text(then, out);
                out.push_str("\n} else {\n");
                Self::text(els, out);
                out.push_str("\n}");
            }
            Ex::IntMatch {
                scrut,
                zero,
                name,
                rest,
            } => {
                out.push_str("match (");
                Self::text(scrut, out);
                out.push_str(") {\n | 0 -> ");
                Self::text(zero, out);
                out.push_str(&format!("\n | {name} -> "));
                Self::text(rest, out);
                out.push_str("\n}");
            }
            Ex::Store { name, src, via_ref } => {
                let writer = if *via_ref { "stores" } else { "store" };
                out.push_str(&format!("({writer} {name} ("));
                Self::text(src, out);
                out.push_str("))");
            }
            Ex::Pipe(src) => {
                out.push('(');
                Self::text(src, out);
                out.push_str(" |> idv)");
            }
        }
    }

    /// The text of a Bool expression, in parentheses.
    fn cond_text(cond: &Cond, out: &mut String) {
        match cond {
            Cond::Eq(a, b) => {
                out.push_str("((");
                Self::text(a, out);
                out.push_str(") == (");
                Self::text(b, out);
                out.push_str("))");
            }
            Cond::And(a, b) | Cond::Or(a, b) => {
                let op = if matches!(cond, Cond::And(..)) {
                    " and "
                } else {
                    " or "
                };
                out.push('(');
                Self::cond_text(a, out);
                out.push_str(op);
                Self::cond_text(b, out);
                out.push(')');
            }
        }
    }
}

/// The value of a Bool expression.
fn truth(cond: &Cond, env: &mut Vec<(String, Val)>, funcs: &[Ex]) -> bool {
    match cond {
        Cond::Eq(a, b) => eval(a, env, funcs) == eval(b, env, funcs),
        Cond::And(a, b) => truth(a, env, funcs) && truth(b, env, funcs),
        Cond::Or(a, b) => truth(a, env, funcs) || truth(b, env, funcs),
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
        Ex::Var(n) | Ex::Show(n) | Ex::Peek(n) | Ex::ShowPeek(n) => int_of(env, n),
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
        Ex::If(cond, then, els) => {
            if truth(cond, env, funcs) {
                eval(then, env, funcs)
            } else {
                eval(els, env, funcs)
            }
        }
        Ex::IntMatch {
            scrut,
            zero,
            name,
            rest,
        } => {
            let v = eval(scrut, env, funcs);
            if v == 0 {
                eval(zero, env, funcs)
            } else {
                env.push((name.clone(), Val::Int(v)));
                let result = eval(rest, env, funcs);
                env.pop();
                result
            }
        }
        Ex::Store { name, src, .. } => {
            let v = eval(src, env, funcs);
            let slot = env
                .iter()
                .rposition(|(n, _)| n == name)
                .expect("a stored name in scope");
            env[slot].1 = Val::Int(v);
            v
        }
        Ex::Pipe(src) => eval(src, env, funcs),
    }
}

/// How many seeds the random tests run: `IONA_RANDOM_SEEDS` when it is set, else 300.
fn seed_count() -> u64 {
    std::env::var("IONA_RANDOM_SEEDS")
        .ok()
        .and_then(|text| text.parse().ok())
        .unwrap_or(300)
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
         fn peek (x : view Int) -> view Int = x\n\
         fn idv (x : Int) -> Int = x\n\
         fn store (a : edit Int) (x : view Int) -> Int = {\n  a := x\n  a\n}\n\
         fn stores (a : edit Int) (x : view Int) -> Int = {\n  a := peek x\n  a\n}\n",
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
    let seeds = seed_count();
    let mut failures = Vec::new();
    for seed in 1..=seeds {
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
            let message = format!("{:?}", read.bugs);
            failures.push(format!("seed {seed}: compiler bug: {message}\n{text}"));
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
                failures.push(format!("seed {seed}: bug: {message}\n{text}"));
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

/// A call of a trait-program's `main`, by the function or method it names.
#[derive(Clone, Copy)]
enum TraitCall {
    /// The bounded function of one trait, `g{k}`.
    Bounded(usize),
    /// A function that forwards its parameter to the bounded one, `f{k}`.
    Forward(usize),
    /// The bounded function of two traits, `p`.
    Pair,
    /// The method of one trait, called on the value.
    Method(usize),
}

/// The value of a trait program's method on a value: the implementation's `v * c + d`.
fn method_value(impls: &[Vec<Option<(i64, i64)>>], data: usize, k: usize, n: i64) -> Option<i64> {
    impls[data][k].map(|(c, d)| n * c + d)
}

/// One trait program from a seed: its text and the value `main` must return. Each data type
/// implements some of the traits, each trait's method is on the implementations of its trait, and
/// each call is one that the types it is given satisfy.
fn trait_program(seed: u64) -> (String, i64) {
    let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let types = 1 + rng.below(3) as usize;
    let traits = 1 + rng.below(3) as usize;
    let impls: Vec<Vec<Option<(i64, i64)>>> = (0..types)
        .map(|_| {
            (0..traits)
                .map(|_| (rng.below(3) != 0).then(|| (rng.below(4) as i64, rng.below(5) as i64)))
                .collect()
        })
        .collect();
    let extra: Vec<i64> = (0..traits).map(|_| rng.below(5) as i64).collect();
    let mut text = String::new();
    for j in 0..types {
        text.push_str(&format!("type D{j} {{\n  v : Int\n}}\n"));
    }
    for k in 0..traits {
        text.push_str(&format!(
            "trait T{k} {{\n  fn m{k} (self : view Self) -> Int\n}}\n"
        ));
    }
    for (j, row) in impls.iter().enumerate() {
        for (k, implementation) in row.iter().enumerate() {
            if let Some((c, d)) = implementation {
                text.push_str(&format!(
                    "impl T{k} for D{j} {{\n  fn m{k} (self : view D{j}) -> Int = self.v * {c} + {d}\n}}\n"
                ));
            }
        }
    }
    for (k, extra) in extra.iter().enumerate() {
        text.push_str(&format!(
            "fn g{k}[T] (v : view T) -> Int where T : T{k} = v.m{k} + {extra}\n"
        ));
        text.push_str(&format!(
            "fn f{k}[U] (v : view U) -> Int where U : T{k} = g{k} v\n"
        ));
    }
    let pair = traits >= 2;
    if pair {
        text.push_str("fn p[T] (v : view T) -> Int where T : T0 + T1 = v.m0 + v.m1\n");
    }
    // The value each call gives on a data type's value, when the type satisfies the call.
    let value = |call: TraitCall, data: usize, n: i64| -> Option<i64> {
        match call {
            TraitCall::Bounded(k) => Some(method_value(&impls, data, k, n)? + extra[k]),
            TraitCall::Forward(k) => Some(method_value(&impls, data, k, n)? + extra[k]),
            TraitCall::Method(k) => method_value(&impls, data, k, n),
            TraitCall::Pair => {
                Some(method_value(&impls, data, 0, n)? + method_value(&impls, data, 1, n)?)
            }
        }
    };
    let mut main = String::from("fn main () -> Int = {\n  let s0 = 0\n");
    let steps = 1 + rng.below(4) as usize;
    let mut total = 0;
    for step in 0..steps {
        let data = rng.below(types as u64) as usize;
        let n = rng.below(5) as i64;
        let mut calls = Vec::new();
        for k in 0..traits {
            for call in [
                TraitCall::Bounded(k),
                TraitCall::Forward(k),
                TraitCall::Method(k),
            ] {
                if value(call, data, n).is_some() {
                    calls.push(call);
                }
            }
        }
        if pair && value(TraitCall::Pair, data, n).is_some() {
            calls.push(TraitCall::Pair);
        }
        let shown = format!("(D{data} {{ v = {n} }})");
        let (call_text, added) = if calls.is_empty() {
            ("0".to_string(), 0)
        } else {
            let call = calls[rng.below(calls.len() as u64) as usize];
            let added = value(call, data, n).expect("the call is one the type satisfies");
            let text = match call {
                TraitCall::Bounded(k) => format!("(g{k} {shown})"),
                TraitCall::Forward(k) => format!("(f{k} {shown})"),
                TraitCall::Pair => format!("(p {shown})"),
                TraitCall::Method(k) => format!("{shown}.m{k}"),
            };
            (text, added)
        };
        total += added;
        main.push_str(&format!(
            "  let s{next} = s{step} + {call_text}\n",
            next = step + 1
        ));
    }
    main.push_str(&format!("  s{steps}\n}}\n"));
    text.push_str(&main);
    (text, total)
}

#[test]
fn random_trait_programs_run_to_their_value() {
    let seeds = seed_count();
    let mut failures = Vec::new();
    for seed in 1..=seeds {
        let (text, expected) = trait_program(seed);
        let path = write("trait", seed, &text);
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
        // The generator writes only programs whose calls the types satisfy, so a diagnostic is a
        // defect of the compiler.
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
        "trait programs failed:\n{}",
        failures.join("\n")
    );
}
