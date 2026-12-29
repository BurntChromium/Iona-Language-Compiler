//! Seeded random programs for tail calls with droppable locals. Each program has one function
//! with 2..120 owned lets, whose match has 2..120 arms. An arm mixes a self tail call, a mutual
//! tail call that passes one owned list to another function of the same recursive group, a
//! non-tail value, a call outside the group, and nesting: a block with lets of both kinds, a
//! nested match, or an `if`. Tail arguments and values use lets of any depth in scope, owned and
//! Int. The result is computed here in Rust, from the same generated tree, and compared with the
//! program's. The peak of live objects must stay within a bound set by the lets in scope, not grow
//! with the number of iterations.
//!
//! `TAIL_RANDOM_SEEDS` sets the number of seeds (64 by default), for a longer run.

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

/// A small deterministic generator, so that a seed always makes the same program.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 33
    }

    /// A number in `lo..hi`.
    fn range(&mut self, lo: usize, hi: usize) -> usize {
        lo + (self.next() as usize) % (hi - lo)
    }

    fn coin(&mut self) -> bool {
        self.next().is_multiple_of(2)
    }
}

/// A local in scope: an owned list `Cons value Nil` (`list`), or an Int of that value.
#[derive(Clone)]
struct Var {
    name: String,
    list: bool,
    value: i64,
}

#[derive(Clone)]
enum Arm {
    /// `f (n - 1) (k + d + var)`, the variable optional.
    SelfTail { d: i64, var: Option<usize> },
    /// `g (n - 1) var`, moving an owned list in scope.
    Mutual { var: usize },
    /// `k + c + var`.
    Value { c: i64, var: Option<usize> },
    /// `len var j k`, a call outside the group.
    Len { var: usize, j: i64 },
    /// `{ let ...; then }`: lets of this block, then the arm they scope over.
    Block { lets: Vec<Var>, then: Box<Arm> },
    /// `{ match k % m { ... } }`, the arms selected by `k` as the function's own match.
    Nested { arms: Vec<Arm> },
    /// `if k % 2 == 0 { then } else { other }`.
    If { then: Box<Arm>, other: Box<Arm> },
}

/// How an arm ends: a call of `f` with `n` and `k`, or the function's result.
enum Out {
    Call { n: i64, k: i64 },
    Ret(i64),
}

/// A generator for one program: its scope, the unique names, and the Iona text of each arm.
struct Gen<'a> {
    rng: &'a mut Rng,
    scope: Vec<Var>,
    uid: usize,
}

impl Gen<'_> {
    /// An arm at a nesting depth, with its text. The scope is the same after it as before.
    fn arm(&mut self, depth: usize) -> (Arm, String) {
        let kinds = if depth < 2 { 7 } else { 5 };
        match self.rng.range(0, kinds) {
            0 => {
                let d = self.rng.range(1, 4) as i64;
                let var = self.maybe_var();
                let text = match var {
                    Some(p) => format!("f (n - 1) (k + {d} + {})", self.use_text(p)),
                    None => format!("f (n - 1) (k + {d})"),
                };
                (Arm::SelfTail { d, var }, text)
            }
            1 => {
                let var = self.list_var();
                let name = self.scope[var].name.clone();
                (Arm::Mutual { var }, format!("g (n - 1) {name}"))
            }
            2 => {
                let c = self.rng.range(0, 10) as i64;
                let var = self.maybe_var();
                let text = match var {
                    Some(p) => format!("k + {c} + {}", self.use_text(p)),
                    None => format!("k + {c}"),
                };
                (Arm::Value { c, var }, text)
            }
            3 => {
                let var = self.list_var();
                let j = self.rng.range(0, 10) as i64;
                let name = self.scope[var].name.clone();
                (Arm::Len { var, j }, format!("len {name} {j} k"))
            }
            4 => {
                let count = self.rng.range(1, 4);
                let mut lets = Vec::new();
                let mut text = String::from("{ ");
                for _ in 0..count {
                    let c = self.rng.range(0, 10) as i64;
                    let list = self.rng.coin();
                    self.uid += 1;
                    let name = format!("b{}", self.uid);
                    if list {
                        text.push_str(&format!("let {name} = Cons {c} Nil; "));
                    } else {
                        text.push_str(&format!("let {name} = {c}; "));
                    }
                    let var = Var {
                        name,
                        list,
                        value: c,
                    };
                    self.scope.push(var.clone());
                    lets.push(var);
                }
                let (then, then_text) = self.arm(depth + 1);
                for _ in 0..count {
                    self.scope.pop();
                }
                text.push_str(&then_text);
                text.push_str(" }");
                (
                    Arm::Block {
                        lets,
                        then: Box::new(then),
                    },
                    text,
                )
            }
            5 => {
                let count = self.rng.range(2, 5);
                let mut arms = Vec::new();
                let mut text = format!("{{ match k % {count} {{ ");
                for a in 0..count {
                    let (arm, arm_text) = self.arm(depth + 1);
                    let pattern = if a + 1 == count {
                        "_".to_owned()
                    } else {
                        a.to_string()
                    };
                    text.push_str(&format!("| {pattern} -> {arm_text} "));
                    arms.push(arm);
                }
                text.push_str("} }");
                (Arm::Nested { arms }, text)
            }
            _ => {
                let (then, then_text) = self.arm(depth + 1);
                let (other, other_text) = self.arm(depth + 1);
                let text = format!("if k % 2 == 0 {{ {then_text} }} else {{ {other_text} }}");
                (
                    Arm::If {
                        then: Box::new(then),
                        other: Box::new(other),
                    },
                    text,
                )
            }
        }
    }

    /// A variable in scope, half of the time.
    fn maybe_var(&mut self) -> Option<usize> {
        if self.rng.coin() {
            Some(self.rng.range(0, self.scope.len()))
        } else {
            None
        }
    }

    /// A list in scope. The lets of the function are lists, so there is always one.
    fn list_var(&mut self) -> usize {
        loop {
            let p = self.rng.range(0, self.scope.len());
            if self.scope[p].list {
                return p;
            }
        }
    }

    /// The text of a variable's value in an argument: an Int is itself, a list its sum.
    fn use_text(&self, p: usize) -> String {
        let var = &self.scope[p];
        if var.list {
            format!("len {} 0 0", var.name)
        } else {
            var.name.clone()
        }
    }
}

struct Program {
    lets: usize,
    arms: Vec<Arm>,
    text: String,
}

/// Generates a program for a seed.
fn generate(rng: &mut Rng) -> Program {
    let lets = rng.range(2, 121);
    let count = rng.range(2, 121);
    let mut generator = Gen {
        rng,
        scope: (0..lets)
            .map(|i| Var {
                name: format!("v{i}"),
                list: true,
                value: i as i64,
            })
            .collect(),
        uid: 0,
    };
    let mut arms = Vec::new();
    let mut arm_texts: Vec<String> = Vec::new();
    for a in 0..count {
        let (arm, text) = generator.arm(0);
        let pattern = if a + 1 == count {
            "_".to_owned()
        } else {
            a.to_string()
        };
        arm_texts.push(format!("    | {pattern} -> {text}\n"));
        arms.push(arm);
    }
    let mut text = String::from(
        "type L { | Nil | Cons Int L }\n\
         fn sum (l : view L) -> Int = match l { | Nil -> 0 | Cons h t -> h + sum t }\n\
         fn len (l : view L) (j : Int) (acc : Int) -> Int = match l { | Nil -> acc + j | Cons h t -> len t j (acc + h) }\n\
         partial fn g (m : Int) (v : L) -> Int = if m == 0 { sum v } else { f (m - 1) (sum v) }\n\
         partial fn f (n : Int) (k : Int) -> Int = if n == 0 { k } else {\n",
    );
    for i in 0..lets {
        text.push_str(&format!("  let v{i} = Cons {i} Nil\n"));
    }
    text.push_str(&format!("  match k % {count} {{\n"));
    for line in arm_texts {
        text.push_str(&line);
    }
    text.push_str("  }\n}\n");
    Program { lets, arms, text }
}

/// The deepest path of block lets, which with the lets of the function bounds the live objects.
fn deepest_block_lets(arm: &Arm) -> usize {
    match arm {
        Arm::Block { lets, then } => lets.len() + deepest_block_lets(then),
        Arm::Nested { arms } => arms.iter().map(deepest_block_lets).max().unwrap_or(0),
        Arm::If { then, other } => deepest_block_lets(then).max(deepest_block_lets(other)),
        _ => 0,
    }
}

/// Evaluates one arm with the scope of the locals in it.
fn step(arm: &Arm, scope: &mut Vec<Var>, n: i64, k: i64) -> Out {
    let value = |var: Option<usize>, scope: &Vec<Var>| var.map_or(0, |p| scope[p].value);
    match arm {
        Arm::SelfTail { d, var } => Out::Call {
            n: n - 1,
            k: k + d + value(*var, scope),
        },
        // `g (n - 1) v` returns `v` when `n - 1` is 0, and otherwise calls `f (n - 2)` with `v`.
        Arm::Mutual { var } => {
            let v = scope[*var].value;
            if n - 1 == 0 {
                Out::Ret(v)
            } else {
                Out::Call { n: n - 2, k: v }
            }
        }
        Arm::Value { c, var } => Out::Ret(k + c + value(*var, scope)),
        Arm::Len { var, j } => Out::Ret(k + scope[*var].value + j),
        Arm::Block { lets, then } => {
            let mark = scope.len();
            scope.extend(lets.iter().cloned());
            let out = step(then, scope, n, k);
            scope.truncate(mark);
            out
        }
        Arm::Nested { arms } => step(&arms[k.rem_euclid(arms.len() as i64) as usize], scope, n, k),
        Arm::If { then, other } => {
            if k.rem_euclid(2) == 0 {
                step(then, scope, n, k)
            } else {
                step(other, scope, n, k)
            }
        }
    }
}

impl Program {
    /// The result, computed in Rust. The calls of `f` run in a loop, as the program's tail calls do.
    fn expected(&self, n: i64) -> i64 {
        let top = Arm::Nested {
            arms: self.arms.clone(),
        };
        let mut scope: Vec<Var> = (0..self.lets)
            .map(|i| Var {
                name: String::new(),
                list: true,
                value: i as i64,
            })
            .collect();
        let (mut n, mut k) = (n, 0i64);
        loop {
            if n == 0 {
                return k;
            }
            match step(&top, &mut scope, n, k) {
                Out::Call {
                    n: next_n,
                    k: next_k,
                } => {
                    n = next_n;
                    k = next_k;
                }
                Out::Ret(v) => return v,
            }
        }
    }
}

/// Runs a program with a frame limit well below its iteration count, so that a call which is not
/// a tail call overflows the stack.
fn run(name: &str, text: &str) -> (String, iona_vm::HeapStats) {
    let dir = std::env::temp_dir().join(format!("iona-tail-random-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("random.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.diagnostics.is_empty() && read.bugs.is_empty());
    let limits = Limits {
        frames: 500,
        ..Limits::default()
    };
    match run_main(&read.program, &map, &limits) {
        Ok(Ran::Value { text, run }) => (text, run.heap),
        Ok(Ran::Stop { name, .. }) => panic!("the program stopped: {name}"),
        Err(e) => panic!("the program does not run to a value: {e:?}\n{text}"),
    }
}

const ITERATIONS: i64 = 1200;

#[test]
fn random_tail_programs_agree_with_rust_and_stay_bounded() {
    let seeds: u64 = std::env::var("TAIL_RANDOM_SEEDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(64);
    for seed in 0..seeds {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32);
        let program = generate(&mut rng);
        let text = format!(
            "{}partial fn main () -> Int = f {ITERATIONS} 0\n",
            program.text
        );
        let (got, heap) = run(&format!("seed{seed}"), &text);
        let want = program.expected(ITERATIONS);
        assert_eq!(got, want.to_string(), "seed {seed}: wrong result\n{text}");
        // Two objects per owned let in scope: the function's lets, and the lets of the deepest
        // path of blocks.
        let bound = 2 * (program.lets + deepest_block_lets_of(&program)) + 8;
        assert!(
            heap.peak_objects <= bound,
            "seed {seed}: peak live objects {} exceeds {bound}",
            heap.peak_objects
        );
    }
}

fn deepest_block_lets_of(program: &Program) -> usize {
    program
        .arms
        .iter()
        .map(deepest_block_lets)
        .max()
        .unwrap_or(0)
}
