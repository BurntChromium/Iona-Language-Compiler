//! Random expressions, generated from types, each with the value it must have.
//!
//! An expression of a type may stand in any position that takes that type: an operand, an argument
//! by value or by view, a method receiver, a let value, a match scrutinee, a constructor field, a
//! pipe, a branch, a result. The generator writes each program from the types alone, so it is well
//! typed by construction, and it computes the value of the program as it writes it. A program must
//! check with no error and no compiler bug, run to that value, and leave no object alive.
//!
//! The types are `Int`, `Bool`, records `P` and `Q` (copyable), an option `M`, a box of each of two
//! types, and owned types `L` (a list) and `R` (a record holding a list). In `main`, an expression
//! may be a postfix `?` on a result, whose `Err` leaves `run` early: the expected value is then the
//! `Err`'s code, negated, and the owned values pending at the exit must each be dropped once. Some integer forms take
//! containers whose element type nothing fixes (`GNil`, an empty generic list, and the `Ok` of a
//! result whose error type nothing fixes), so those types are `Never` in the checked program. An owned value is moved
//! when it is a value, so a variable of an owned type is only read where a reference is expected.
//! The generated functions take value and view parameters, and one returns a reference.
//!
//! `run` returns the error union `EA | EB`, of a type with a field and a type of tags only. Each
//! `?` in `run` fails with a member of one of them, which widens to the union at the exit, and
//! `main` names the members in its match. `code_all` takes the union as a `view` parameter, and
//! Unions are built under `if`, `let`, `match`, parentheses, and calls and pipes of `same`, and passed
//! to `code` (a `view` parameter), `code_edit` (an `edit` parameter) and `same` (owned). `main` passes
//! the error of `lvl2` to `code_all`. `lvl1` and `lvl2` chain `?`s whose union widens to each superset
//! (`EA | EB | EC`, then `EA | EB | EC | ED`), and `main` passes the error to `code_all`.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, TestRun, Verdict, load_program, run_main_and_tests};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// A xorshift generator: deterministic, with no dependency.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// True once in `n` draws.
    fn chance(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }
}

/// The types of the generated programs. `BI` and `BP` are `Box[Int]` and `Box[P]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ty {
    Int,
    Bool,
    P,
    Q,
    M,
    BI,
    BP,
    L,
    R,
}

const TYPES: [Ty; 9] = [
    Ty::Int,
    Ty::Bool,
    Ty::P,
    Ty::Q,
    Ty::M,
    Ty::BI,
    Ty::BP,
    Ty::L,
    Ty::R,
];

impl Ty {
    fn name(self) -> &'static str {
        match self {
            Ty::Int => "Int",
            Ty::Bool => "Bool",
            Ty::P => "P",
            Ty::Q => "Q",
            Ty::M => "M",
            Ty::BI => "Box[Int]",
            Ty::BP => "Box[P]",
            Ty::L => "L",
            Ty::R => "R",
        }
    }

    /// Whether a value of the type is owned: moved, not copied.
    fn owned(self) -> bool {
        matches!(self, Ty::L | Ty::R)
    }
}

/// A value of a generated program, as the program's result is computed.
#[derive(Clone, Debug, PartialEq)]
enum V {
    Int(i64),
    Bool(bool),
    /// A `P`, which holds its `n`.
    P(i64),
    /// A `Q`, which holds the `n` of its `P`.
    Q(i64),
    M(Option<i64>),
    /// A box that is full.
    Full(Box<V>),
    L(Vec<i64>),
    /// An `R`: its list and its `n`.
    R(Vec<i64>, i64),
    /// A `G` of any element type, which holds only its length: its elements are never read.
    G(i64),
    /// The `Ok` of a result whose error type nothing fixes.
    Ok(Box<V>),
    /// The `Err` of a result of `Int` errors.
    Err(i64),
}

/// The unwinding payload of a `?` whose result is an `Err`: it leaves `run` with the code. A
/// program is pure, so the first exit in evaluation order is the one the program takes.
struct Exited(i64);

/// An expression of a generated program.
#[derive(Clone, Debug)]
enum E {
    Int(i64),
    Bool(bool),
    Var(String),
    /// A field of a record: `(base).name`. A path of two fields is two of these.
    Field(Box<E>, &'static str),
    /// A call of a builtin or a generated function, with its arguments in order.
    Call(String, Vec<E>),
    /// A method, with its receiver first: `(recv).name (args)`.
    Method(Box<E>, &'static str, Vec<E>),
    /// A pipe: `(value) |> name (args)`.
    Pipe(Box<E>, &'static str, Vec<E>),
    Add(Box<E>, Box<E>),
    Eq(Box<E>, Box<E>),
    And(Box<E>, Box<E>),
    Or(Box<E>, Box<E>),
    If(Box<E>, Box<E>, Box<E>),
    /// `{ let name = value; body }`.
    Let(String, Box<E>, Box<E>),
    /// `match scrut { | Nothing -> nothing | Just binder -> just }`.
    MatchM(Box<E>, Box<E>, String, Box<E>),
    /// `match scrut { | 0 -> zero | binder -> rest }`.
    MatchI(Box<E>, Box<E>, String, Box<E>),
    /// A record construction with its fields in order: `P { n = (k) }`.
    Record(&'static str, Vec<(&'static str, E)>),
    /// A constructor with its arguments: `Just (k)`, `Nothing`, `Cons (h) (t)`, `Nil`.
    Ctor(&'static str, Vec<E>),
    /// A postfix `?` on a result: `(value)?`.
    Try(Box<E>),
    /// Parentheses around a value: `(value)`.
    Paren(Box<E>),
}

fn boxed(e: E) -> Box<E> {
    Box::new(e)
}

fn render_args(args: &[E], out: &mut String) {
    for arg in args {
        out.push_str(" (");
        render(arg, out);
        out.push(')');
    }
}

fn render(e: &E, out: &mut String) {
    match e {
        E::Int(n) => out.push_str(&n.to_string()),
        E::Bool(b) => out.push_str(if *b { "True" } else { "False" }),
        E::Var(name) => out.push_str(name),
        E::Field(base, name) => {
            out.push('(');
            render(base, out);
            out.push_str(").");
            out.push_str(name);
        }
        E::Call(name, args) => {
            out.push_str(name);
            render_args(args, out);
        }
        E::Method(recv, name, args) => {
            out.push('(');
            render(recv, out);
            out.push_str(").");
            out.push_str(name);
            render_args(args, out);
        }
        E::Pipe(value, name, args) => {
            out.push('(');
            render(value, out);
            out.push_str(") |> ");
            out.push_str(name);
            render_args(args, out);
        }
        E::Add(a, b) => render_binary(a, "+", b, out),
        E::Eq(a, b) => render_binary(a, "==", b, out),
        E::And(a, b) => render_binary(a, "and", b, out),
        E::Or(a, b) => render_binary(a, "or", b, out),
        E::If(c, t, f) => {
            out.push_str("(if (");
            render(c, out);
            out.push_str(") { ");
            render(t, out);
            out.push_str(" } else { ");
            render(f, out);
            out.push_str(" })");
        }
        E::Let(name, value, body) => {
            out.push_str("{\n let ");
            out.push_str(name);
            out.push_str(" = (");
            render(value, out);
            out.push_str(")\n ");
            render(body, out);
            out.push_str("\n}");
        }
        E::MatchM(scrut, nothing, binder, just) => {
            out.push_str("(match (");
            render(scrut, out);
            out.push_str(") {\n | Nothing -> (");
            render(nothing, out);
            out.push_str(")\n | Just ");
            out.push_str(binder);
            out.push_str(" -> (");
            render(just, out);
            out.push_str(")\n})");
        }
        E::MatchI(scrut, zero, binder, rest) => {
            out.push_str("(match (");
            render(scrut, out);
            out.push_str(") {\n | 0 -> (");
            render(zero, out);
            out.push_str(")\n | ");
            out.push_str(binder);
            out.push_str(" -> (");
            render(rest, out);
            out.push_str(")\n})");
        }
        E::Record(name, fields) => {
            out.push_str(name);
            out.push_str(" { ");
            for (i, (field, value)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(field);
                out.push_str(" = (");
                render(value, out);
                out.push(')');
            }
            out.push_str(" }");
        }
        E::Ctor(name, args) => {
            out.push_str(name);
            render_args(args, out);
        }
        E::Try(inner) => {
            out.push('(');
            render(inner, out);
            out.push_str(")?");
        }
        E::Paren(inner) => {
            out.push('(');
            render(inner, out);
            out.push(')');
        }
    }
}

/// The result of a comparison operator over two integers.
fn compare(op: &str, a: i64, b: i64) -> bool {
    match op {
        "==" => a == b,
        "!=" => a != b,
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        ">=" => a >= b,
        _ => unreachable!("the generator writes only the six comparison operators"),
    }
}

fn render_binary(a: &E, op: &str, b: &E, out: &mut String) {
    out.push_str("((");
    render(a, out);
    out.push_str(") ");
    out.push_str(op);
    out.push_str(" (");
    render(b, out);
    out.push_str("))");
}

/// A generated function: its parameter names and its body.
struct Func {
    name: String,
    params: Vec<String>,
    body: E,
}

/// The builtins the programs call. Each is part of the prelude, which is rendered before the
/// generated functions.
const PRELUDE: &str = "type P {\n  n : Int\n\
  \x20 pub fn sum (self : view Self) -> Int = self.n\n\
  \x20 pub fn scale (self : view Self) (k : Int) -> Int = self.n * k\n\
  \x20 pub fn bump (self : edit Self) -> Int = {\n    self.n := self.n + 1\n    self.n\n  }\n}\n\
type Q {\n  p : P\n}\n\
type M {\n  | Nothing\n  | Just Int\n}\n\
type L {\n  | Nil\n  | Cons Int L\n\
  \x20 pub fn total (self : view Self) -> Int = match self {\n    | Nil -> 0\n    | Cons h t -> h + t.total\n  }\n}\n\
type R {\n  l : L\n  n : Int\n}\n\
type Box[A] {\n  | Full A\n  | Empty\n}\n\
type EA {\n  | Nf\n  | Dn Int\n}\ntype EB {\n  | Bad\n  | Gone\n}\n\
type EC {\n  | Lost\n  | Stale Int\n}\ntype ED {\n  | Ghost\n}\n\
fn same (e : EA | EB) -> EA | EB = e\n\
fn lift (r : Result[Int, EA | EB]) -> Result[Int, EA | EB] = r\n\
fn code (e : view (EA | EB)) -> Int = match e {\n  | Nf -> 0 - 3000\n  | Dn k -> 0 - k\n  | Bad -> 0 - 1000\n  | Gone -> 0 - 2000\n}\n\
fn code_edit (e : edit (EA | EB)) -> Int = match e {\n  | Nf -> 0 - 3000\n  | Dn k -> 0 - k\n  | Bad -> 0 - 1000\n  | Gone -> 0 - 2000\n}\n\
fn code_all (e : view (EA | EB | EC | ED)) -> Int = match e {\n  | Nf -> 0 - 3000\n  | Dn k -> 0 - k\n  | Bad -> 0 - 1000\n  | Gone -> 0 - 2000\n  | Lost -> 0 - 4000\n  | Stale k -> 0 - 5000 - k\n  | Ghost -> 0 - 6000\n}\n\
fn rd (p : view P) -> Int = p.n\n\
fn sel (q : view Q) -> Int = q.p.n\n\
fn first (q : view Q) -> view P = q.p\n\
fn idp (p : P) -> P = p\n\
fn mk (k : Int) -> P = P { n = k }\n\
fn mkq (k : Int) -> Q = Q { p = P { n = k } }\n\
fn mkm (k : Int) -> M = Just k\n\
fn mkr (k : Int) -> R = R { l = Cons k Nil, n = k }\n\
fn wrap[A] (x : A) -> Box[A] = Full x\n\
fn unwrap[A] (b : Box[A]) (d : A) -> A = match b {\n  | Full x -> x\n  | Empty -> d\n}\n\
fn setn (p : edit P) (k : Int) -> Int = {\n  p.n := k\n  p.n\n}\n\
fn sh (k : view Int) -> Int = k\n\
fn getm (m : view M) (d : Int) -> Int = match m {\n  | Nothing -> d\n  | Just k -> k\n}\n\
type G[A] {\n  | GNil\n  | GCons A G[A]\n}\n\
fn glen[A] (xs : view G[A]) -> Int = match xs {\n  | GNil -> 0\n  | GCons h t -> 1 + glen t\n}\n\
fn res_or[A, E] (r : Result[A, E]) (d : A) -> A = match r {\n  | Ok x -> x\n  | Err e -> d\n}\n";

/// The value of a builtin or a method, from its receiver or first argument and the rest.
fn builtin(name: &str, args: &[V]) -> V {
    match (name, args) {
        // The union functions of the prelude: `same` passes its union on, and each `code` reads a
        // member's code back as the value `main` gives it.
        ("same", [v]) | ("lift", [v]) => v.clone(),
        ("code", [V::Int(k)]) | ("code_edit", [V::Int(k)]) => V::Int(-*k),
        ("rd", [V::P(n)]) => V::Int(*n),
        ("sel", [V::Q(n)]) => V::Int(*n),
        ("first", [V::Q(n)]) => V::P(*n),
        ("idp", [p]) => p.clone(),
        ("mk", [V::Int(k)]) => V::P(*k),
        ("mkq", [V::Int(k)]) => V::Q(*k),
        ("mkm", [V::Int(k)]) => V::M(Some(*k)),
        ("mkr", [V::Int(k)]) => V::R(vec![*k], *k),
        ("wrap", [x]) => V::Full(Box::new(x.clone())),
        ("unwrap", [V::Full(x), _]) => (**x).clone(),
        ("setn", [_, V::Int(k)]) => V::Int(*k),
        ("sh", [V::Int(k)]) => V::Int(*k),
        ("getm", [V::M(m), V::Int(d)]) => V::Int(m.unwrap_or(*d)),
        ("glen", [V::G(n)]) => V::Int(*n),
        ("res_or", [V::Ok(x), _]) => (**x).clone(),
        _ => panic!("generator: no builtin {name} for {args:?}"),
    }
}

/// The value of a method, from its receiver and arguments.
fn method(name: &str, recv: &V, args: &[V]) -> V {
    match (name, recv, args) {
        ("sum", V::P(n), []) => V::Int(*n),
        ("scale", V::P(n), [V::Int(k)]) => V::Int(n.wrapping_mul(*k)),
        ("bump", V::P(n), []) => V::Int(n.wrapping_add(1)),
        ("total", V::L(items), []) => V::Int(items.iter().fold(0i64, |a, b| a.wrapping_add(*b))),
        _ => panic!("generator: no method {name} on {recv:?}"),
    }
}

fn int_of(v: &V) -> i64 {
    match v {
        V::Int(n) => *n,
        _ => panic!("generator: expected an Int, got {v:?}"),
    }
}

fn bool_of(v: &V) -> bool {
    match v {
        V::Bool(b) => *b,
        _ => panic!("generator: expected a Bool, got {v:?}"),
    }
}

/// The value of an expression. `env` holds the bound names, the last binding of a name last, and
/// `funcs` the generated functions.
fn eval(e: &E, env: &mut Vec<(String, V)>, funcs: &[Func]) -> V {
    match e {
        E::Paren(inner) => eval(inner, env, funcs),
        E::Try(inner) => match eval(inner, env, funcs) {
            V::Ok(value) => *value,
            // An unwinding that carries no message: the exit is the program's outcome.
            V::Err(code) => std::panic::resume_unwind(Box::new(Exited(code))),
            v => panic!("generator: a `?` of {v:?}"),
        },
        E::Int(n) => V::Int(*n),
        E::Bool(b) => V::Bool(*b),
        E::Var(name) => env
            .iter()
            .rev()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone())
            .unwrap_or_else(|| panic!("generator: no variable {name}")),
        E::Field(base, name) => match (eval(base, env, funcs), *name) {
            (V::Q(n), "p") => V::P(n),
            (V::P(n), "n") => V::Int(n),
            (V::R(_, n), "n") => V::Int(n),
            (V::R(items, _), "l") => V::L(items),
            (v, _) => panic!("generator: no field {name} of {v:?}"),
        },
        E::Call(name, args) => {
            let values: Vec<V> = args.iter().map(|a| eval(a, env, funcs)).collect();
            match funcs.iter().find(|f| f.name == *name) {
                Some(func) => {
                    let mut frame: Vec<(String, V)> =
                        func.params.iter().cloned().zip(values).collect();
                    eval(&func.body, &mut frame, funcs)
                }
                None => builtin(name, &values),
            }
        }
        E::Method(recv, name, args) => {
            let recv = eval(recv, env, funcs);
            let args: Vec<V> = args.iter().map(|a| eval(a, env, funcs)).collect();
            method(name, &recv, &args)
        }
        E::Pipe(value, name, args) => {
            let value = eval(value, env, funcs);
            let args: Vec<V> = args.iter().map(|a| eval(a, env, funcs)).collect();
            if *name == "scale" {
                method(name, &value, &args)
            } else {
                let mut all = vec![value];
                all.extend(args);
                builtin(name, &all)
            }
        }
        E::Add(a, b) => {
            let (a, b) = (eval(a, env, funcs), eval(b, env, funcs));
            V::Int(int_of(&a).wrapping_add(int_of(&b)))
        }
        E::Eq(a, b) => {
            let (a, b) = (eval(a, env, funcs), eval(b, env, funcs));
            V::Bool(int_of(&a) == int_of(&b))
        }
        // `and` and `or` are `if`s, so the right operand runs only when the left one does not decide.
        E::And(a, b) => {
            if bool_of(&eval(a, env, funcs)) {
                V::Bool(bool_of(&eval(b, env, funcs)))
            } else {
                V::Bool(false)
            }
        }
        E::Or(a, b) => {
            if bool_of(&eval(a, env, funcs)) {
                V::Bool(true)
            } else {
                V::Bool(bool_of(&eval(b, env, funcs)))
            }
        }
        E::If(c, t, f) => {
            if bool_of(&eval(c, env, funcs)) {
                eval(t, env, funcs)
            } else {
                eval(f, env, funcs)
            }
        }
        E::Let(name, value, body) => {
            let value = eval(value, env, funcs);
            let mark = env.len();
            env.push((name.clone(), value));
            let out = eval(body, env, funcs);
            env.truncate(mark);
            out
        }
        E::MatchM(scrut, nothing, binder, just) => match eval(scrut, env, funcs) {
            V::M(None) => eval(nothing, env, funcs),
            V::M(Some(k)) => {
                let mark = env.len();
                env.push((binder.clone(), V::Int(k)));
                let out = eval(just, env, funcs);
                env.truncate(mark);
                out
            }
            v => panic!("generator: a match of {v:?}"),
        },
        E::MatchI(scrut, zero, binder, rest) => {
            let k = int_of(&eval(scrut, env, funcs));
            if k == 0 {
                eval(zero, env, funcs)
            } else {
                let mark = env.len();
                env.push((binder.clone(), V::Int(k)));
                let out = eval(rest, env, funcs);
                env.truncate(mark);
                out
            }
        }
        E::Record(name, fields) => {
            let values: Vec<(&str, V)> = fields
                .iter()
                .map(|(f, value)| (*f, eval(value, env, funcs)))
                .collect();
            let get = |field: &str| {
                values
                    .iter()
                    .find(|(f, _)| *f == field)
                    .map(|(_, v)| v.clone())
                    .expect("every field is given")
            };
            match *name {
                "P" => V::P(int_of(&get("n"))),
                "Q" => match get("p") {
                    V::P(n) => V::Q(n),
                    v => panic!("generator: a Q of {v:?}"),
                },
                "R" => match get("l") {
                    V::L(items) => V::R(items, int_of(&get("n"))),
                    v => panic!("generator: an R of {v:?}"),
                },
                other => panic!("generator: no record {other}"),
            }
        }
        E::Ctor(name, args) => {
            let values: Vec<V> = args.iter().map(|a| eval(a, env, funcs)).collect();
            match (*name, values.as_slice()) {
                ("Nothing", []) => V::M(None),
                ("Just", [V::Int(k)]) => V::M(Some(*k)),
                ("Nil", []) => V::L(Vec::new()),
                ("GNil", []) => V::G(0),
                ("GCons", [_, V::G(n)]) => V::G(*n + 1),
                ("Ok", [v]) => V::Ok(Box::new(v.clone())),
                ("Err", [V::Int(k)]) => V::Err(*k),
                // The members of the error union `EA | EB`: a code each, as an exit's value.
                ("Nf", []) => V::Int(3000),
                ("Dn", [V::Int(k)]) => V::Int(*k),
                ("Bad", []) => V::Int(1000),
                ("Gone", []) => V::Int(2000),
                ("Cons", [V::Int(h), V::L(t)]) => {
                    let mut items = vec![*h];
                    items.extend(t.iter().copied());
                    V::L(items)
                }
                _ => panic!("generator: constructor {name} of {values:?}"),
            }
        }
    }
}

/// A function the generator may call: its name, the type and mode of each parameter, and its result.
#[derive(Clone)]
struct Sig {
    name: String,
    params: Vec<(Ty, bool)>,
    ret: Ty,
    /// Whether the result is a reference (`-> view P`).
    view_ret: bool,
}

/// A variable in scope: its name and type.
#[derive(Clone)]
struct Var {
    name: String,
    ty: Ty,
}

/// The generator of one program: its names are fresh, and it knows the functions written so far.
struct Gen {
    rng: Rng,
    names: usize,
    sigs: Vec<Sig>,
    /// Whether the expression being written is in `main`, where a `?` may leave `run`.
    in_main: bool,
}

impl Gen {
    fn fresh(&mut self, stem: &str) -> String {
        self.names += 1;
        format!("{stem}{}", self.names)
    }

    fn any_ty(&mut self) -> Ty {
        TYPES[self.rng.below(TYPES.len() as u64) as usize]
    }

    /// An expression of type `ty` with `depth` levels of nesting. `view` says whether a reference
    /// is expected: an owned variable is read only then. A copyable value may be read either way.
    fn expr(&mut self, ty: Ty, view: bool, depth: u32, vars: &[Var]) -> E {
        if depth == 0 || self.rng.chance(4) {
            return self.leaf(ty, view, vars);
        }
        // A `?` is a value of the type, so it is not a reference: it is not written where a
        // reference of an owned type is expected.
        if self.in_main && !(view && ty.owned()) && self.rng.chance(5) {
            return self.try_expr(ty, depth - 1, vars);
        }
        if self.rng.chance(4)
            && let Some(call) = self.helper(ty, view, depth - 1, vars)
        {
            return call;
        }
        let d = depth - 1;
        match ty {
            Ty::Int => self.int(d, vars),
            Ty::Bool => self.bool_expr(d, vars),
            Ty::P => self.p_expr(view, d, vars),
            Ty::Q => self.q_expr(d, vars),
            Ty::M => self.m_expr(d, vars),
            Ty::BI => self.box_expr(Ty::BI, d, vars),
            Ty::BP => self.box_expr(Ty::BP, d, vars),
            Ty::L => self.l_expr(view, d, vars),
            Ty::R => self.r_expr(view, d, vars),
        }
    }

    /// `(if (c) { Ok (value) } else { Err (code) })?`: a value of `ty`, or an exit of `run` with the
    /// code. Either branch may be taken, and the value is written with the branch that gives it.
    fn try_expr(&mut self, ty: Ty, d: u32, vars: &[Var]) -> E {
        let cond = self.bool_expr(d, vars);
        let value = self.expr(ty, false, d, vars);
        // The error is a member of `EA | EB`: `Dn` of `EA` with a code, or a tag of `EB`. Its
        // result has that member's type, and `run` widens it to the union at the exit.
        let member = match self.rng.below(3) {
            0 => E::Ctor("Dn", vec![E::Int(self.rng.below(50) as i64 + 1)]),
            1 => E::Ctor("Bad", Vec::new()),
            _ => E::Ctor("Gone", Vec::new()),
        };
        // An `Int` operand is a union position: its error may be any union expression, and the
        // operand goes through `lift`, whose parameter gives the operand its expected `Result`.
        // Other operands keep to one member, since nothing else fixes their error's type.
        if ty == Ty::Int {
            let error = if self.rng.chance(2) {
                self.union_expr(d, vars)
            } else {
                member
            };
            let branches = E::If(
                boxed(cond),
                boxed(E::Ctor("Ok", vec![value])),
                boxed(E::Ctor("Err", vec![error])),
            );
            E::Try(boxed(E::Call("lift".into(), vec![branches])))
        } else {
            E::Try(boxed(E::If(
                boxed(cond),
                boxed(E::Ctor("Ok", vec![value])),
                boxed(E::Ctor("Err", vec![member])),
            )))
        }
    }

    /// A variable of the type that may be read here, or a constant of the type.
    fn leaf(&mut self, ty: Ty, view: bool, vars: &[Var]) -> E {
        let candidates: Vec<&Var> = vars
            .iter()
            .filter(|v| v.ty == ty && (!ty.owned() || view))
            .collect();
        if !candidates.is_empty() && self.rng.chance(2) {
            let pick = self.rng.below(candidates.len() as u64) as usize;
            return E::Var(candidates[pick].name.clone());
        }
        self.constant(ty)
    }

    fn constant(&mut self, ty: Ty) -> E {
        let k = self.rng.below(10) as i64;
        match ty {
            Ty::Int => E::Int(k),
            Ty::Bool => E::Bool(self.rng.chance(2)),
            Ty::P => E::Record("P", vec![("n", E::Int(k))]),
            Ty::Q => E::Record("Q", vec![("p", self.constant(Ty::P))]),
            Ty::M => {
                if self.rng.chance(2) {
                    E::Ctor("Nothing", Vec::new())
                } else {
                    E::Ctor("Just", vec![E::Int(k)])
                }
            }
            Ty::BI => E::Call("wrap".into(), vec![E::Int(k)]),
            Ty::BP => E::Call("wrap".into(), vec![self.constant(Ty::P)]),
            Ty::L => E::Ctor("Nil", Vec::new()),
            Ty::R => E::Call("mkr".into(), vec![E::Int(k)]),
        }
    }

    /// A call of an earlier generated function whose result has the type, with arguments of each
    /// parameter's type, in a view or by value as the parameter takes them. A call whose result is a
    /// reference is copied when a value is expected: a reference to a temporary of the call does not
    /// outlive the value it is copied into.
    fn helper(&mut self, ty: Ty, view: bool, depth: u32, vars: &[Var]) -> Option<E> {
        let options: Vec<usize> = (0..self.sigs.len())
            .filter(|&i| self.sigs[i].ret == ty)
            .collect();
        if options.is_empty() {
            return None;
        }
        let index = options[self.rng.below(options.len() as u64) as usize];
        let sig = self.sigs[index].clone();
        let args = sig
            .params
            .iter()
            .map(|&(pty, view)| self.expr(pty, view, depth, vars))
            .collect();
        let call = E::Call(sig.name, args);
        Some(if sig.view_ret && !view {
            E::Call("idp".into(), vec![call])
        } else {
            call
        })
    }

    /// A let of a value of a random type, whose body has the variable in scope. The body is a
    /// value, so no reference to the let's variable escapes the let.
    fn let_of(&mut self, ty: Ty, depth: u32, vars: &[Var]) -> E {
        let bound_ty = self.any_ty();
        let value = self.expr(bound_ty, false, depth, vars);
        let name = self.fresh("b");
        let mut inner = vars.to_vec();
        inner.push(Var {
            name: name.clone(),
            ty: bound_ty,
        });
        let body = self.expr(ty, false, depth, &inner);
        E::Let(name, boxed(value), boxed(body))
    }

    /// An expression of the union `EA | EB`, built in each position that forwards an expected union:
    /// a member's constructor under an `if`, a `let`, a match, parentheses, a call of `same` and a
    /// pipe into `same`.
    fn union_expr(&mut self, d: u32, vars: &[Var]) -> E {
        if d == 0 || self.rng.chance(3) {
            return match self.rng.below(4) {
                0 => E::Ctor("Dn", vec![E::Int(self.rng.below(50) as i64 + 1)]),
                1 => E::Ctor("Bad", Vec::new()),
                2 => E::Ctor("Gone", Vec::new()),
                _ => E::Ctor("Nf", Vec::new()),
            };
        }
        match self.rng.below(6) {
            0 => E::If(
                boxed(self.bool_expr(d - 1, vars)),
                boxed(self.union_expr(d - 1, vars)),
                boxed(self.union_expr(d - 1, vars)),
            ),
            1 => {
                let name = self.fresh("u");
                E::Let(
                    name,
                    boxed(self.expr(Ty::Int, false, d - 1, vars)),
                    boxed(self.union_expr(d - 1, vars)),
                )
            }
            2 => {
                let scrut = self.expr(Ty::Int, false, d - 1, vars);
                let zero = self.union_expr(d - 1, vars);
                let binder = self.fresh("b");
                let rest = self.union_expr(d - 1, vars);
                E::MatchI(boxed(scrut), boxed(zero), binder, boxed(rest))
            }
            3 => E::Paren(boxed(self.union_expr(d - 1, vars))),
            4 => E::Call("same".into(), vec![self.union_expr(d - 1, vars)]),
            _ => E::Pipe(boxed(self.union_expr(d - 1, vars)), "same", Vec::new()),
        }
    }

    fn int(&mut self, d: u32, vars: &[Var]) -> E {
        match self.rng.below(25) {
            0 => E::Add(
                boxed(self.expr(Ty::Int, false, d, vars)),
                boxed(self.expr(Ty::Int, false, d, vars)),
            ),
            1 => E::Field(boxed(self.expr(Ty::P, true, d, vars)), "n"),
            2 => E::Field(
                boxed(E::Field(boxed(self.expr(Ty::Q, true, d, vars)), "p")),
                "n",
            ),
            3 => E::Field(boxed(self.expr(Ty::R, true, d, vars)), "n"),
            4 => E::Call("rd".into(), vec![self.expr(Ty::P, true, d, vars)]),
            5 => E::Call("sel".into(), vec![self.expr(Ty::Q, true, d, vars)]),
            6 => E::Method(boxed(self.expr(Ty::P, true, d, vars)), "sum", Vec::new()),
            7 => E::Method(
                boxed(self.expr(Ty::P, true, d, vars)),
                "scale",
                vec![self.expr(Ty::Int, false, d, vars)],
            ),
            8 => E::Method(
                boxed(E::Call(
                    "idp".into(),
                    vec![self.expr(Ty::P, false, d, vars)],
                )),
                "bump",
                Vec::new(),
            ),
            9 => E::Call(
                "setn".into(),
                vec![
                    E::Call("idp".into(), vec![self.expr(Ty::P, false, d, vars)]),
                    self.expr(Ty::Int, false, d, vars),
                ],
            ),
            10 => E::Pipe(
                boxed(self.expr(Ty::P, false, d, vars)),
                "scale",
                vec![self.expr(Ty::Int, false, d, vars)],
            ),
            11 => E::Pipe(boxed(self.expr(Ty::P, false, d, vars)), "rd", Vec::new()),
            12 => E::Call("sh".into(), vec![self.expr(Ty::Int, true, d, vars)]),
            13 => E::Call(
                "getm".into(),
                vec![
                    self.expr(Ty::M, true, d, vars),
                    self.expr(Ty::Int, false, d, vars),
                ],
            ),
            14 => E::Method(boxed(self.expr(Ty::L, true, d, vars)), "total", Vec::new()),
            15 => E::Call(
                "unwrap".into(),
                vec![
                    self.expr(Ty::BI, false, d, vars),
                    self.expr(Ty::Int, false, d, vars),
                ],
            ),
            16 => E::If(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::Int, false, d, vars)),
                boxed(self.expr(Ty::Int, false, d, vars)),
            ),
            17 => self.let_of(Ty::Int, d, vars),
            18 => {
                let scrut = self.expr(Ty::M, false, d, vars);
                let nothing = self.expr(Ty::Int, false, d, vars);
                let binder = self.fresh("b");
                let mut inner = vars.to_vec();
                inner.push(Var {
                    name: binder.clone(),
                    ty: Ty::Int,
                });
                let just = self.expr(Ty::Int, false, d, &inner);
                E::MatchM(boxed(scrut), boxed(nothing), binder, boxed(just))
            }
            19 => E::Call("glen".into(), vec![self.empty_list(d)]),
            20 => E::Call(
                "res_or".into(),
                vec![
                    E::Ctor("Ok", vec![self.expr(Ty::Int, false, d, vars)]),
                    self.expr(Ty::Int, false, d, vars),
                ],
            ),
            22 => E::Call("code".into(), vec![self.union_expr(d, vars)]),
            23 => E::Call("code_edit".into(), vec![self.union_expr(d, vars)]),
            24 => E::Pipe(boxed(self.union_expr(d, vars)), "code", Vec::new()),
            _ => {
                let scrut = self.expr(Ty::Int, false, d, vars);
                let zero = self.expr(Ty::Int, false, d, vars);
                let binder = self.fresh("b");
                let mut inner = vars.to_vec();
                inner.push(Var {
                    name: binder.clone(),
                    ty: Ty::Int,
                });
                let rest = self.expr(Ty::Int, false, d, &inner);
                E::MatchI(boxed(scrut), boxed(zero), binder, boxed(rest))
            }
        }
    }

    /// A generic list whose element type nothing fixes. Its heads are either all integers, or all
    /// empty lists, so every tail has the type its `GCons` needs. Its elements are never read, so the
    /// length is all it holds.
    fn empty_list(&mut self, d: u32) -> E {
        let nested = self.rng.chance(2);
        self.list_of(d, nested)
    }

    fn list_of(&mut self, d: u32, nested: bool) -> E {
        if d == 0 || self.rng.chance(2) {
            return E::Ctor("GNil", Vec::new());
        }
        let head = if nested {
            E::Ctor("GNil", Vec::new())
        } else {
            E::Int(self.rng.below(100) as i64)
        };
        E::Ctor("GCons", vec![head, self.list_of(d - 1, nested)])
    }

    fn bool_expr(&mut self, d: u32, vars: &[Var]) -> E {
        match self.rng.below(6) {
            0 => E::Eq(
                boxed(self.expr(Ty::Int, false, d, vars)),
                boxed(self.expr(Ty::Int, false, d, vars)),
            ),
            1 => E::And(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::Bool, false, d, vars)),
            ),
            2 => E::Or(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::Bool, false, d, vars)),
            ),
            3 => E::If(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::Bool, false, d, vars)),
            ),
            4 => self.let_of(Ty::Bool, d, vars),
            _ => {
                let scrut = self.expr(Ty::M, false, d, vars);
                let nothing = self.expr(Ty::Bool, false, d, vars);
                let binder = self.fresh("b");
                let mut inner = vars.to_vec();
                inner.push(Var {
                    name: binder.clone(),
                    ty: Ty::Int,
                });
                let just = self.expr(Ty::Bool, false, d, &inner);
                E::MatchM(boxed(scrut), boxed(nothing), binder, boxed(just))
            }
        }
    }

    fn p_expr(&mut self, view: bool, d: u32, vars: &[Var]) -> E {
        match self.rng.below(10) {
            0 => E::Record("P", vec![("n", self.expr(Ty::Int, false, d, vars))]),
            1 => E::Call("mk".into(), vec![self.expr(Ty::Int, false, d, vars)]),
            2 => E::Call("idp".into(), vec![self.expr(Ty::P, false, d, vars)]),
            3 => E::Field(boxed(self.expr(Ty::Q, true, d, vars)), "p"),
            4 => E::Field(boxed(self.expr(Ty::Q, false, d, vars)), "p"),
            5 => {
                // `first` returns a reference: copied, unless a reference is expected.
                let call = E::Call("first".into(), vec![self.expr(Ty::Q, true, d, vars)]);
                if view {
                    call
                } else {
                    E::Call("idp".into(), vec![call])
                }
            }
            6 => E::If(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::P, false, d, vars)),
                boxed(self.expr(Ty::P, false, d, vars)),
            ),
            7 => self.let_of(Ty::P, d, vars),
            8 => {
                let scrut = self.expr(Ty::M, false, d, vars);
                let nothing = self.expr(Ty::P, false, d, vars);
                let binder = self.fresh("b");
                let mut inner = vars.to_vec();
                inner.push(Var {
                    name: binder.clone(),
                    ty: Ty::Int,
                });
                let just = self.expr(Ty::P, false, d, &inner);
                E::MatchM(boxed(scrut), boxed(nothing), binder, boxed(just))
            }
            _ => E::Pipe(boxed(self.expr(Ty::P, false, d, vars)), "idp", Vec::new()),
        }
    }

    fn q_expr(&mut self, d: u32, vars: &[Var]) -> E {
        match self.rng.below(4) {
            0 => E::Record("Q", vec![("p", self.expr(Ty::P, false, d, vars))]),
            1 => E::Call("mkq".into(), vec![self.expr(Ty::Int, false, d, vars)]),
            2 => E::If(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::Q, false, d, vars)),
                boxed(self.expr(Ty::Q, false, d, vars)),
            ),
            _ => self.let_of(Ty::Q, d, vars),
        }
    }

    fn m_expr(&mut self, d: u32, vars: &[Var]) -> E {
        match self.rng.below(5) {
            0 => E::Ctor("Just", vec![self.expr(Ty::Int, false, d, vars)]),
            1 => E::Ctor("Nothing", Vec::new()),
            2 => E::Call("mkm".into(), vec![self.expr(Ty::Int, false, d, vars)]),
            3 => E::If(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::M, false, d, vars)),
                boxed(self.expr(Ty::M, false, d, vars)),
            ),
            _ => self.let_of(Ty::M, d, vars),
        }
    }

    /// `Box[Int]` or `Box[P]`: a box is made by `wrap`, from a value of its element type.
    fn box_expr(&mut self, ty: Ty, d: u32, vars: &[Var]) -> E {
        let element = if ty == Ty::BI { Ty::Int } else { Ty::P };
        match self.rng.below(3) {
            0 => E::Call("wrap".into(), vec![self.expr(element, false, d, vars)]),
            1 => E::If(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.box_expr(ty, d, vars)),
                boxed(self.box_expr(ty, d, vars)),
            ),
            _ => self.let_of(ty, d, vars),
        }
    }

    /// A list. Its arms are values, so a list read through a reference is never an arm's result.
    fn l_expr(&mut self, view: bool, d: u32, vars: &[Var]) -> E {
        // A list read out of a record is a view only: moving one field out of a value is a partial
        // move, which the spec rejects.
        let mut pick = self.rng.below(5);
        if pick == 2 && !view {
            pick = 4;
        }
        match pick {
            0 => E::Ctor("Nil", Vec::new()),
            1 => E::Ctor(
                "Cons",
                vec![
                    self.expr(Ty::Int, false, d, vars),
                    self.expr(Ty::L, false, d, vars),
                ],
            ),
            2 => E::Field(boxed(self.expr(Ty::R, true, d, vars)), "l"),
            3 => E::If(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::L, false, d, vars)),
                boxed(self.expr(Ty::L, false, d, vars)),
            ),
            _ => self.let_of(Ty::L, d, vars),
        }
    }

    /// A record holding a list.
    fn r_expr(&mut self, _view: bool, d: u32, vars: &[Var]) -> E {
        match self.rng.below(4) {
            0 => E::Record(
                "R",
                vec![
                    ("l", self.expr(Ty::L, false, d, vars)),
                    ("n", self.expr(Ty::Int, false, d, vars)),
                ],
            ),
            1 => E::Call("mkr".into(), vec![self.expr(Ty::Int, false, d, vars)]),
            2 => E::If(
                boxed(self.expr(Ty::Bool, false, d, vars)),
                boxed(self.expr(Ty::R, false, d, vars)),
                boxed(self.expr(Ty::R, false, d, vars)),
            ),
            _ => self.let_of(Ty::R, d, vars),
        }
    }

    /// A generated function, written from its parameters: a value of its result type.
    fn function(&mut self, index: usize) -> (Sig, Func) {
        let count = 1 + self.rng.below(3) as usize;
        let mut params = Vec::with_capacity(count);
        let mut names = Vec::with_capacity(count);
        let mut vars = Vec::with_capacity(count);
        for _ in 0..count {
            let ty = self.any_ty();
            // An owned parameter is a view: the caller's value is not moved into the call.
            let view = ty.owned() || self.rng.chance(2);
            let name = self.fresh("a");
            params.push((ty, view));
            names.push(name.clone());
            vars.push(Var { name, ty });
        }
        let ret = self.any_ty();
        let body = self.expr(ret, false, 2, &vars);
        let name = format!("f{index}");
        let sig = Sig {
            name: name.clone(),
            params,
            ret,
            view_ret: false,
        };
        (
            sig,
            Func {
                name,
                params: names,
                body,
            },
        )
    }

    /// The function that returns one of its reference parameters, or a field of its view parameter.
    fn reference_function(&mut self) -> (Sig, Func) {
        let a = self.fresh("a");
        let b = self.fresh("a");
        let q = self.fresh("a");
        let var = |name: &str| E::Var(name.to_string());
        let field = E::Field(boxed(var(&q)), "p");
        let body = match self.rng.below(4) {
            0 => var(&a),
            1 => var(&b),
            2 => field,
            _ => E::If(
                boxed(E::Eq(boxed(E::Int(1)), boxed(E::Int(1)))),
                boxed(var(&a)),
                boxed(field),
            ),
        };
        let sig = Sig {
            name: "g".into(),
            params: vec![(Ty::P, true), (Ty::P, true), (Ty::Q, true)],
            ret: Ty::P,
            view_ret: true,
        };
        let func = Func {
            name: "g".into(),
            params: vec![a, b, q],
            body,
        };
        (sig, func)
    }
}

/// A generated program: its text and the value `main` must return.
struct Program {
    text: String,
    expected: i64,
    /// The generated tests, in the order they are written, with the verdict each must get.
    tests: Vec<(String, Expect)>,
}

/// The verdict a generated test must get: `Pass`, or `Fail` with the two operands it shows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expect {
    Pass,
    Fail(i64, i64),
}

const COMPARISONS: [&str; 6] = ["==", "!=", "<", "<=", ">", ">="];

/// The `test` blocks of a program: a few random `let`s, then a comparison of two random `Int`s
/// over them. Each test's verdict and operands are computed by evaluating the same expressions,
/// in the order the test runs them, so the runner's verdict is checked against the evaluator's.
/// The blocks are `?`-free, and their lets may hold owned values, which must be freed at the end of
/// the block.
fn test_blocks(generator: &mut Gen, funcs: &[Func]) -> (String, Vec<(String, Expect)>) {
    let mut text = String::from("tests {\n");
    let mut expected = Vec::new();
    let count = 1 + generator.rng.below(3) as usize;
    for _ in 0..count {
        let mut vars: Vec<Var> = Vec::new();
        let mut bindings: Vec<(String, E)> = Vec::new();
        let lets = generator.rng.below(4) as usize;
        for _ in 0..lets {
            let ty = generator.any_ty();
            let value = generator.expr(ty, false, 2, &vars);
            let name = generator.fresh("t");
            vars.push(Var {
                name: name.clone(),
                ty,
            });
            bindings.push((name, value));
        }
        let op = COMPARISONS[generator.rng.below(COMPARISONS.len() as u64) as usize];
        let left = generator.expr(Ty::Int, false, 3, &vars);
        let right = generator.expr(Ty::Int, false, 2, &vars);

        let mut env = Vec::new();
        for (name, value) in &bindings {
            let value = eval(value, &mut env, funcs);
            env.push((name.clone(), value));
        }
        let (l, r) = (
            int_of(&eval(&left, &mut env, funcs)),
            int_of(&eval(&right, &mut env, funcs)),
        );
        let name = format!("rand{}", expected.len());
        let verdict = if compare(op, l, r) {
            Expect::Pass
        } else {
            Expect::Fail(l, r)
        };
        text.push_str(&format!("  test \"{name}\" {{\n"));
        for (bound, value) in &bindings {
            text.push_str(&format!("    let {bound} = "));
            render(value, &mut text);
            text.push('\n');
        }
        text.push_str("    ");
        render_binary(&left, op, &right, &mut text);
        text.push_str("\n  }\n");
        expected.push((name, verdict));
    }
    text.push_str("}\n");
    (text, expected)
}

/// The program of a seed. Its functions take parameters of every type, one returns a reference,
/// and `main` binds a few variables and returns an `Int` built from them.
fn program(seed: u64) -> Program {
    let mut generator = Gen {
        rng: Rng::new(seed),
        names: 0,
        sigs: Vec::new(),
        in_main: false,
    };
    let mut funcs = Vec::new();
    let mut text = String::from(PRELUDE);
    let (sig, func) = generator.reference_function();
    text.push_str(&signature_text(&sig, &func));
    generator.sigs.push(sig);
    funcs.push(func);
    let helpers = 1 + generator.rng.below(3) as usize;
    for index in 0..helpers {
        let (sig, func) = generator.function(index);
        text.push_str(&signature_text(&sig, &func));
        generator.sigs.push(sig);
        funcs.push(func);
    }
    // `main` binds some variables, and then computes an Int from them. Its expression may hold a `?`,
    // so it is the value of `run`, which returns a result.
    generator.in_main = true;
    let lets = generator.rng.below(3) as usize;
    let mut vars: Vec<Var> = Vec::new();
    let mut bindings: Vec<(String, E)> = Vec::new();
    for _ in 0..lets {
        let ty = generator.any_ty();
        let value = generator.expr(ty, false, 2, &vars);
        let name = generator.fresh("v");
        vars.push(Var {
            name: name.clone(),
            ty,
        });
        bindings.push((name, value));
    }
    let result = generator.expr(Ty::Int, false, 3, &vars);
    let mut main = result;
    for (name, value) in bindings.into_iter().rev() {
        main = E::Let(name, boxed(value), boxed(main));
    }
    let mut env = Vec::new();
    let expected = match catch_unwind(AssertUnwindSafe(|| int_of(&eval(&main, &mut env, &funcs)))) {
        Ok(value) => value,
        Err(payload) => match payload.downcast::<Exited>() {
            Ok(exit) => -exit.0,
            Err(other) => std::panic::resume_unwind(other),
        },
    };
    let mut rendered = String::new();
    render(&main, &mut rendered);
    text.push_str(&format!(
        "fn run () -> Result[Int, EA | EB] = Ok ({rendered})\n"
    ));
    // `lvl1` widens the error of `run` to a superset, and `lvl2` widens again. Each passes the error
    // on unchanged, so `main` gets the same value whichever level it reads.
    text.push_str(
        "fn lvl1 () -> Result[Int, EA | EB | EC] = {\n  let v = run ()?\n  Ok v\n}\n\
         fn lvl2 () -> Result[Int, EA | EB | EC | ED] = {\n  let v = lvl1 ()?\n  Ok v\n}\n\
         fn main () -> Int = match lvl2 () {\n | Ok v -> v\n | Err e -> code_all e\n}\n",
    );
    generator.in_main = false;
    let (tests_text, tests) = test_blocks(&mut generator, &funcs);
    text.push_str(&tests_text);
    Program {
        text,
        expected,
        tests,
    }
}

/// The text of a generated function's signature and body.
fn signature_text(sig: &Sig, func: &Func) -> String {
    let mut out = format!("fn {}", sig.name);
    for (name, &(ty, view)) in func.params.iter().zip(&sig.params) {
        let mode = if view { "view " } else { "" };
        out.push_str(&format!(" ({name} : {mode}{})", ty.name()));
    }
    let mode = if sig.view_ret { "view " } else { "" };
    out.push_str(&format!(" -> {mode}{} = ", sig.ret.name()));
    render(&func.body, &mut out);
    out.push('\n');
    out
}

/// How many seeds the random tests run: `IONA_RANDOM_SEEDS` when it is set, else 300.
fn seed_count() -> u64 {
    std::env::var("IONA_RANDOM_SEEDS")
        .ok()
        .and_then(|value| value.parse().ok())
        .unwrap_or(300)
}

/// Checks one program: it must check with no error and no bug, run to its value, and leave no object
/// alive. The message says what failed.
fn check(seed: u64, program: &Program) -> Result<(), String> {
    let path: PathBuf = std::env::temp_dir().join(format!(
        "iona-expr-random-{}-{seed}.iona",
        std::process::id()
    ));
    std::fs::write(&path, &program.text).map_err(|e| e.to_string())?;
    let mut map = SourceMap::new();
    let loaded = load_program(&mut map, &path);
    let _ = std::fs::remove_file(&path);
    let read = loaded.map_err(|e| e.to_string())?;
    if !read.bugs.is_empty() {
        return Err(format!("compiler bug: {:?}", read.bugs));
    }
    let errors: Vec<String> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect();
    if !errors.is_empty() {
        return Err(format!("false error: {errors:?}"));
    }
    // One compilation runs both: `main` must give the value, and the tests the verdicts.
    let both = run_main_and_tests(&read.program, &map, &Limits::default(), true)
        .map_err(|failure| format!("the program did not compile: {failure:?}"))?;
    check_main(both.main, program)?;
    check_tests(&program.tests, both.tests)
}

/// `main` must run to the program's value, and leave no object alive.
fn check_main(main: Result<Ran, Failure>, program: &Program) -> Result<(), String> {
    match main {
        Ok(Ran::Value { text, run }) => {
            if !run.leaks.is_empty() {
                Err(format!("{} objects left alive", run.leaks.len()))
            } else if text == program.expected.to_string() {
                Ok(())
            } else {
                Err(format!("returned {text}, expected {}", program.expected))
            }
        }
        Ok(Ran::Stop { name, .. }) => Err(format!("stopped: {name}")),
        Err(Failure::Bug(message)) => Err(format!("bug: {message}")),
        Err(Failure::Fault(message)) => Err(format!("fault: {message}")),
        Err(Failure::Unsupported { what, .. }) => Err(format!("unsupported: {what}")),
    }
}

/// Every generated test must get the verdict the evaluator computed, in the order written, with the
/// two operands it shows. Each test runs on its own, so a failure of one does not hide another.
fn check_tests(
    expected: &[(String, Expect)],
    runs: Result<Vec<TestRun>, Failure>,
) -> Result<(), String> {
    let runs = runs.map_err(|failure| format!("the tests did not run: {failure:?}"))?;
    if runs.len() != expected.len() {
        return Err(format!(
            "{} tests ran, expected {}",
            runs.len(),
            expected.len()
        ));
    }
    for (run, (name, expect)) in runs.iter().zip(expected) {
        let want = match *expect {
            Expect::Pass => Verdict::Passed,
            Expect::Fail(left, right) => {
                Verdict::Failed(Some((left.to_string(), right.to_string())))
            }
        };
        if run.name != *name || run.verdict != want {
            return Err(format!(
                "test {name}: the runner gave {:?} for `{}`, expected {want:?}",
                run.verdict, run.name
            ));
        }
    }
    Ok(())
}

#[test]
fn random_expressions_run_to_their_value() {
    let seeds = seed_count();
    let mut failures: Vec<String> = Vec::new();
    let mut failed = 0;
    for seed in 1..=seeds {
        let generated = program(seed);
        let outcome = catch_unwind(AssertUnwindSafe(|| check(seed, &generated)));
        let message = match outcome {
            Ok(Ok(())) => continue,
            Ok(Err(message)) => message,
            Err(_) => "the compiler panicked".to_string(),
        };
        failed += 1;
        if failures.len() < 4 {
            failures.push(format!("seed {seed}: {message}\n{}", generated.text));
        }
    }
    assert!(
        failed == 0,
        "{failed} of {seeds} random expression programs failed:\n{}",
        failures.join("\n")
    );
}
