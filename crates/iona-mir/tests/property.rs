//! Property test: random structured MIR programs, checked against a test-only evaluator.
//!
//! A generator builds a program as an AST: several functions that call only lower-numbered
//! functions, tail calls, nested loops with bounded trip counts, two-way branches and switches,
//! stack slots, heap records with loads and stores, and release with a drop function. Some
//! functions carry more than 256 values that are live at once, which forces the allocator to
//! spill across calls and loop back edges.
//!
//! The AST is printed as MIR text, and the same AST is evaluated directly by the test's
//! evaluator, which keeps its own heap. The result and the number of objects live at exit must
//! both match what the compiled program does. The coverage counts of the evaluated runs are
//! printed, and the test checks that each feature was exercised.
//!
//! Calls are not made inside loops, so the work of a program stays small. The generator is a
//! small xorshift, so no dependency is needed and every failure reproduces from its seed.

mod common;

use iona_vm::Outcome;

/// The number of random programs. Each runs with two argument vectors.
const CASES: u64 = 150;

/// The operators of the generator, all total.
const BINARY: &[&str] = &[
    "add", "sub", "mul", "div", "rem", "and", "or", "xor", "shl", "shr", "sar", "eq", "ne", "lt",
    "le", "ltu", "leu",
];

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn pick(rng: &mut Rng, list: &[usize]) -> usize {
    list[rng.below(list.len())]
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    I,
    P,
}

/// A variable of a function. Variables 0 to 3 are the parameters: the pointer `h`, which the
/// caller owns, and three integers. Owned pointers come next, then integers, then the pressure
/// values. Counters of loops are integers that the body may read but not write.
#[derive(Clone, Copy, Debug)]
struct VarInfo {
    ty: Ty,
    owned: bool,
    writable: bool,
}

/// A statement. Integer and pointer operands are variable indices.
#[derive(Clone, Debug)]
enum Stmt {
    Const(usize, i64),
    Bin(usize, &'static str, usize, usize),
    /// Releases an owned pointer and allocates a new object in its place.
    Recycle(usize),
    /// `ptr + offset` gets the integer.
    Store(usize, usize, usize),
    Load(usize, usize, usize),
    SlotStore(usize, usize),
    SlotLoad(usize, usize),
    Call(usize, usize, usize, [usize; 3]),
    IndirectCall(usize, usize, usize, [usize; 3]),
    If(usize, Vec<Stmt>, Vec<Stmt>),
    /// A counter, a constant trip count, and the body.
    Loop(usize, u64, Vec<Stmt>),
    /// A selector, the arms (for keys 0, 1, ...), and the default.
    Switch(usize, Vec<Vec<Stmt>>, Vec<Stmt>),
}

#[derive(Clone, Debug)]
enum End {
    Return(usize),
    /// A tail call with the pointer `h` and three integers.
    Tail(usize, [usize; 3]),
}

#[derive(Clone, Debug)]
struct Func {
    body: Vec<Stmt>,
    vars: Vec<VarInfo>,
    /// The pressure variables, in order. Each starts at `1000 + position`, and the function
    /// returns the sum of them.
    pressure: Vec<usize>,
    /// The owned pointer that is not released at exit, if any.
    leak: Option<usize>,
    end: End,
}

#[derive(Clone, Debug)]
struct Program {
    funcs: Vec<Func>,
}

fn ints(vars: &[VarInfo]) -> Vec<usize> {
    (0..vars.len()).filter(|&i| vars[i].ty == Ty::I).collect()
}

fn writable(vars: &[VarInfo]) -> Vec<usize> {
    (0..vars.len())
        .filter(|&i| vars[i].ty == Ty::I && vars[i].writable)
        .collect()
}

fn ptrs(vars: &[VarInfo]) -> Vec<usize> {
    (0..vars.len()).filter(|&i| vars[i].ty == Ty::P).collect()
}

fn owned(vars: &[VarInfo]) -> Vec<usize> {
    (0..vars.len()).filter(|&i| vars[i].owned).collect()
}

/// Adds to `out` every variable the statements write, including loop counters.
fn written(stmts: &[Stmt], out: &mut Vec<usize>) {
    for s in stmts {
        match s {
            Stmt::Const(v, _)
            | Stmt::Bin(v, _, _, _)
            | Stmt::Recycle(v)
            | Stmt::Load(v, _, _)
            | Stmt::SlotLoad(v, _)
            | Stmt::Call(v, _, _, _)
            | Stmt::IndirectCall(v, _, _, _) => out.push(*v),
            Stmt::Store(..) | Stmt::SlotStore(..) => {}
            Stmt::If(_, then, els) => {
                written(then, out);
                written(els, out);
            }
            Stmt::Loop(counter, _, body) => {
                out.push(*counter);
                written(body, out);
            }
            Stmt::Switch(_, arms, default) => {
                for arm in arms {
                    written(arm, out);
                }
                written(default, out);
            }
        }
    }
}

fn generate(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let count = 3 + rng.below(3);
    // One run in four has enough pressure values to exceed the 256 registers.
    let pressure = if rng.below(4) == 0 {
        256 + rng.below(40)
    } else {
        rng.below(5)
    };
    let funcs = (0..count)
        .map(|k| gen_func(&mut rng, k, pressure))
        .collect();
    Program { funcs }
}

fn gen_func(rng: &mut Rng, k: usize, pressure_count: usize) -> Func {
    let mut vars = vec![
        VarInfo {
            ty: Ty::P,
            owned: false,
            writable: false,
        },
        VarInfo {
            ty: Ty::I,
            owned: false,
            writable: true,
        },
        VarInfo {
            ty: Ty::I,
            owned: false,
            writable: true,
        },
        VarInfo {
            ty: Ty::I,
            owned: false,
            writable: true,
        },
    ];
    for _ in 0..1 + rng.below(3) {
        vars.push(VarInfo {
            ty: Ty::P,
            owned: true,
            writable: true,
        });
    }
    for _ in 0..2 + rng.below(4) {
        vars.push(VarInfo {
            ty: Ty::I,
            owned: false,
            writable: true,
        });
    }
    let mut pressure = Vec::new();
    for _ in 0..pressure_count {
        pressure.push(vars.len());
        vars.push(VarInfo {
            ty: Ty::I,
            owned: false,
            writable: false,
        });
    }
    let body = {
        let count = 4 + rng.below(8);
        gen_stmts(rng, &mut vars, k, false, 0, count)
    };
    let all_ints = ints(&vars);
    let end = if k > 0 && rng.below(4) == 0 {
        End::Tail(
            rng.below(k),
            [
                pick(rng, &all_ints),
                pick(rng, &all_ints),
                pick(rng, &all_ints),
            ],
        )
    } else {
        End::Return(pick(rng, &all_ints))
    };
    let leak = if rng.below(3) == 0 { Some(4) } else { None };
    Func {
        body,
        vars,
        pressure,
        leak,
        end,
    }
}

fn gen_stmts(
    rng: &mut Rng,
    vars: &mut Vec<VarInfo>,
    k: usize,
    in_loop: bool,
    depth: u32,
    count: usize,
) -> Vec<Stmt> {
    (0..count)
        .map(|_| gen_stmt(rng, vars, k, in_loop, depth))
        .collect()
}

fn gen_stmt(rng: &mut Rng, vars: &mut Vec<VarInfo>, k: usize, in_loop: bool, depth: u32) -> Stmt {
    let all_ints = ints(vars);
    let dests = writable(vars);
    let all_ptrs = ptrs(vars);
    let owners = owned(vars);
    let off = |rng: &mut Rng| if rng.below(2) == 0 { 0 } else { 8 };
    let roll = rng.below(100);
    let made = match roll {
        0..=17 => Some(Stmt::Const(
            pick(rng, &dests),
            rng.below(2000) as i64 - 1000,
        )),
        18..=37 => Some(Stmt::Bin(
            pick(rng, &dests),
            BINARY[rng.below(BINARY.len())],
            pick(rng, &all_ints),
            pick(rng, &all_ints),
        )),
        38..=45 if !owners.is_empty() => Some(Stmt::Recycle(pick(rng, &owners))),
        46..=53 => Some(Stmt::Store(
            pick(rng, &all_ptrs),
            off(rng),
            pick(rng, &all_ints),
        )),
        54..=61 => Some(Stmt::Load(
            pick(rng, &dests),
            pick(rng, &all_ptrs),
            off(rng),
        )),
        62..=65 => Some(Stmt::SlotStore(off(rng), pick(rng, &all_ints))),
        66..=69 => Some(Stmt::SlotLoad(pick(rng, &dests), off(rng))),
        70..=76 if !in_loop && k > 0 => Some(Stmt::Call(
            pick(rng, &dests),
            rng.below(k),
            pick(rng, &all_ptrs),
            [
                pick(rng, &all_ints),
                pick(rng, &all_ints),
                pick(rng, &all_ints),
            ],
        )),
        77..=80 if !in_loop && k > 0 => Some(Stmt::IndirectCall(
            pick(rng, &dests),
            rng.below(k),
            pick(rng, &all_ptrs),
            [
                pick(rng, &all_ints),
                pick(rng, &all_ints),
                pick(rng, &all_ints),
            ],
        )),
        81..=88 if depth < 2 => {
            let cond = pick(rng, &all_ints);
            let then = {
                let count = 1 + rng.below(3);
                gen_stmts(rng, vars, k, in_loop, depth + 1, count)
            };
            let els = {
                let count = 1 + rng.below(3);
                gen_stmts(rng, vars, k, in_loop, depth + 1, count)
            };
            Some(Stmt::If(cond, then, els))
        }
        89..=94 if depth < 3 => {
            let counter = vars.len();
            vars.push(VarInfo {
                ty: Ty::I,
                owned: false,
                writable: false,
            });
            let trip = 1 + rng.below(3) as u64;
            let body = {
                let count = 1 + rng.below(4);
                gen_stmts(rng, vars, k, true, depth + 1, count)
            };
            Some(Stmt::Loop(counter, trip, body))
        }
        95..=99 if depth < 2 => {
            let sel = pick(rng, &all_ints);
            let arms = (0..2 + rng.below(2))
                .map(|_| {
                    let count = 1 + rng.below(3);
                    gen_stmts(rng, vars, k, in_loop, depth + 1, count)
                })
                .collect();
            let default = {
                let count = 1 + rng.below(3);
                gen_stmts(rng, vars, k, in_loop, depth + 1, count)
            };
            Some(Stmt::Switch(sel, arms, default))
        }
        _ => None,
    };
    made.unwrap_or_else(|| Stmt::Const(pick(rng, &dests), rng.below(100) as i64))
}

/// The value a pressure variable starts with.
fn pressure_value(func: &Func, var: usize) -> u64 {
    let position = func
        .pressure
        .iter()
        .position(|&p| p == var)
        .expect("a pressure variable");
    1000 + position as u64
}

// ---------------------------------------------------------------------------------------------
// The text of a program.
// ---------------------------------------------------------------------------------------------

/// Emits one function's blocks. Every block takes every variable as a parameter, so a value is
/// always defined where it is used: at the block where it was last assigned.
struct Fb<'a> {
    func: &'a Func,
    next: usize,
    blocks: Vec<String>,
    name: String,
    params: String,
    lines: Vec<String>,
    env: Vec<String>,
}

fn ty_name(ty: Ty) -> &'static str {
    match ty {
        Ty::I => "i64",
        Ty::P => "ptr",
    }
}

impl<'a> Fb<'a> {
    fn fresh(&mut self) -> String {
        self.next += 1;
        format!("%t{}", self.next)
    }

    fn label(&mut self) -> String {
        self.next += 1;
        format!("b{}", self.next)
    }

    fn args(&self) -> String {
        self.env.join(", ")
    }

    fn line(&mut self, text: String) {
        self.lines.push(text);
    }

    /// Starts a block whose parameters are every variable.
    fn begin(&mut self, name: String) {
        let mut params = Vec::new();
        let mut env = Vec::new();
        for (i, v) in self.func.vars.iter().enumerate() {
            let n = format!("%{name}v{i}");
            params.push(format!("{n}: {}", ty_name(v.ty)));
            env.push(n);
        }
        self.name = name;
        self.params = params.join(", ");
        self.lines = Vec::new();
        self.env = env;
    }

    /// The entry block: the header's parameters, then every other variable defined.
    fn begin_entry(&mut self) {
        self.name = "entry".to_owned();
        self.params = String::new();
        self.lines = Vec::new();
        self.env = vec![
            "%h".to_owned(),
            "%a0".to_owned(),
            "%a1".to_owned(),
            "%a2".to_owned(),
        ];
        for i in 4..self.func.vars.len() {
            let v = self.func.vars[i];
            let n = format!("%e{i}");
            let text = if v.owned {
                format!("{n} = alloc Cell;")
            } else if self.func.pressure.contains(&i) {
                format!("{n} = const i64 {};", pressure_value(self.func, i))
            } else {
                format!("{n} = const i64 0;")
            };
            self.lines.push(text);
            self.env.push(n);
        }
    }

    fn finish(&mut self, term: String) {
        let mut text = format!("  ^{}({}):\n", self.name, self.params);
        for line in &self.lines {
            text.push_str("    ");
            text.push_str(line);
            text.push('\n');
        }
        text.push_str("    ");
        text.push_str(&term);
        text.push('\n');
        self.blocks.push(text);
    }

    fn stmts(&mut self, stmts: &[Stmt]) {
        for s in stmts {
            self.stmt(s);
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match s {
            Stmt::Const(v, c) => {
                let t = self.fresh();
                self.line(format!("{t} = const i64 {c};"));
                self.env[*v] = t;
            }
            Stmt::Bin(v, op, a, b) => {
                let t = self.fresh();
                let (ea, eb) = (self.env[*a].clone(), self.env[*b].clone());
                self.line(format!("{t} = {op} {ea}, {eb};"));
                self.env[*v] = t;
            }
            Stmt::Recycle(v) => {
                let old = self.env[*v].clone();
                self.line(format!("release {old}, drop0;"));
                let t = self.fresh();
                self.line(format!("{t} = alloc Cell;"));
                self.env[*v] = t;
            }
            Stmt::Store(p, off, v) => {
                let (ep, ev) = (self.env[*p].clone(), self.env[*v].clone());
                self.line(format!("store 64 {ep}+{off}, {ev};"));
            }
            Stmt::Load(v, p, off) => {
                let t = self.fresh();
                let ep = self.env[*p].clone();
                self.line(format!("{t} = load 64 {ep}+{off};"));
                self.env[*v] = t;
            }
            Stmt::SlotStore(off, v) => {
                let s = self.fresh();
                let ev = self.env[*v].clone();
                self.line(format!("{s} = slot $buf;"));
                self.line(format!("store 64 {s}+{off}, {ev};"));
            }
            Stmt::SlotLoad(v, off) => {
                let s = self.fresh();
                self.line(format!("{s} = slot $buf;"));
                let t = self.fresh();
                self.line(format!("{t} = load 64 {s}+{off};"));
                self.env[*v] = t;
            }
            Stmt::Call(v, callee, p, args) => {
                let t = self.fresh();
                let ep = self.env[*p].clone();
                let [a, b, c] = args.map(|x| self.env[x].clone());
                self.line(format!("{t} = call f{callee}({ep}, {a}, {b}, {c});"));
                self.env[*v] = t;
            }
            Stmt::IndirectCall(v, callee, p, args) => {
                let fv = self.fresh();
                self.line(format!("{fv} = func f{callee};"));
                let t = self.fresh();
                let ep = self.env[*p].clone();
                let [a, b, c] = args.map(|x| self.env[x].clone());
                self.line(format!(
                    "{t} = call {fv}({ep}, {a}, {b}, {c}) : (ptr, i64, i64, i64) -> (i64);"
                ));
                self.env[*v] = t;
            }
            Stmt::If(cond, then, els) => {
                let (tn, en, jn) = (self.label(), self.label(), self.label());
                let args = self.args();
                let c = self.env[*cond].clone();
                self.finish(format!("branch {c}, ^{tn}({args}), ^{en}({args})"));
                self.begin(tn);
                self.stmts(then);
                let after = self.args();
                self.finish(format!("jump ^{jn}({after})"));
                self.begin(en);
                self.stmts(els);
                let after = self.args();
                self.finish(format!("jump ^{jn}({after})"));
                self.begin(jn);
            }
            Stmt::Loop(counter, trip, body) => {
                let zero = self.fresh();
                self.line(format!("{zero} = const i64 0;"));
                self.env[*counter] = zero;
                // Only the variables the loop writes are block parameters. Every other variable
                // is read by name from the preheader, which dominates the loop, so a value
                // defined before the loop is live inside it.
                let mut carried = Vec::new();
                written(body, &mut carried);
                carried.push(*counter);
                carried.sort_unstable();
                carried.dedup();
                let base = self.env.clone();
                let (h, b, x) = (self.label(), self.label(), self.label());
                let pre = self.carried_args(&carried);
                self.finish(format!("jump ^{h}({pre})"));
                self.begin_partial(h.clone(), &carried, &base);
                let header_env = self.env.clone();
                let k = self.fresh();
                self.line(format!("{k} = const i64 {trip};"));
                let lt = self.fresh();
                let ec = self.env[*counter].clone();
                self.line(format!("{lt} = lt {ec}, {k};"));
                let hargs = self.carried_args(&carried);
                self.finish(format!("branch {lt}, ^{b}({hargs}), ^{x}({hargs})"));
                self.begin_partial(b.clone(), &carried, &header_env);
                self.stmts(body);
                let one = self.fresh();
                self.line(format!("{one} = const i64 1;"));
                let next = self.fresh();
                let ec = self.env[*counter].clone();
                self.line(format!("{next} = add {ec}, {one};"));
                self.env[*counter] = next;
                let bargs = self.carried_args(&carried);
                self.finish(format!("jump ^{h}({bargs})"));
                self.begin_partial(x.clone(), &carried, &base);
            }
            Stmt::Switch(sel, arms, default) => {
                let args = self.args();
                let labels: Vec<String> = (0..arms.len()).map(|_| self.label()).collect();
                let (dn, jn) = (self.label(), self.label());
                let cases: Vec<String> = labels
                    .iter()
                    .enumerate()
                    .map(|(i, l)| format!("{i}: ^{l}({args})"))
                    .collect();
                let e = self.env[*sel].clone();
                self.finish(format!(
                    "switch {e} [{}] default ^{dn}({args})",
                    cases.join(", ")
                ));
                for (label, arm) in labels.iter().zip(arms) {
                    self.begin(label.clone());
                    self.stmts(arm);
                    let after = self.args();
                    self.finish(format!("jump ^{jn}({after})"));
                }
                self.begin(dn);
                self.stmts(default);
                let after = self.args();
                self.finish(format!("jump ^{jn}({after})"));
                self.begin(jn);
            }
        }
    }

    /// The current names of the carried variables, in order: the arguments of a jump to a loop.
    fn carried_args(&self, carried: &[usize]) -> String {
        carried
            .iter()
            .map(|&c| self.env[c].clone())
            .collect::<Vec<_>>()
            .join(", ")
    }

    /// Starts a block whose parameters are the carried variables. Every other variable is read
    /// by the name it has in `base`.
    fn begin_partial(&mut self, name: String, carried: &[usize], base: &[String]) {
        let mut params = Vec::new();
        let mut env = base.to_vec();
        for &c in carried {
            let n = format!("%{name}v{c}");
            params.push(format!("{n}: {}", ty_name(self.func.vars[c].ty)));
            env[c] = n;
        }
        self.name = name;
        self.params = params.join(", ");
        self.lines = Vec::new();
        self.env = env;
    }

    /// The pressure sum, then the releases, then the exit: a return or a tail call.
    fn end(&mut self, end: &End) {
        let func = self.func;
        let acc = if func.pressure.is_empty() {
            None
        } else {
            let mut acc = self.env[func.pressure[0]].clone();
            for &p in &func.pressure[1..] {
                let t = self.fresh();
                let ep = self.env[p].clone();
                self.line(format!("{t} = add {acc}, {ep};"));
                acc = t;
            }
            Some(acc)
        };
        for (i, v) in func.vars.iter().enumerate() {
            if v.owned && Some(i) != func.leak {
                let e = self.env[i].clone();
                self.line(format!("release {e}, drop0;"));
            }
        }
        match *end {
            End::Return(v) => {
                let mut result = self.env[v].clone();
                if let Some(acc) = acc {
                    let t = self.fresh();
                    self.line(format!("{t} = add {result}, {acc};"));
                    result = t;
                }
                self.finish(format!("return {result}"));
            }
            End::Tail(callee, args) => {
                let mut first = self.env[args[0]].clone();
                if let Some(acc) = acc {
                    let t = self.fresh();
                    self.line(format!("{t} = add {first}, {acc};"));
                    first = t;
                }
                let h = self.env[0].clone();
                let (b, c) = (self.env[args[1]].clone(), self.env[args[2]].clone());
                self.finish(format!("tail f{callee}({h}, {first}, {b}, {c})"));
            }
        }
    }
}

fn emit_function(func: &Func, k: usize) -> String {
    let mut fb = Fb {
        func,
        next: 0,
        blocks: Vec::new(),
        name: String::new(),
        params: String::new(),
        lines: Vec::new(),
        env: Vec::new(),
    };
    fb.begin_entry();
    fb.stmts(&func.body);
    fb.end(&func.end);
    let mut text =
        format!("fn f{k}(%h: ptr, %a0: i64, %a1: i64, %a2: i64) -> (i64) {{\n  $buf: 16, 8;\n");
    for block in &fb.blocks {
        text.push_str(block);
    }
    text.push_str("}\n");
    text
}

fn text(prog: &Program) -> String {
    let top = prog.funcs.len() - 1;
    let mut out = String::from(
        "module prop\nlayout Cell 16 8\nentry main main\n\
         fn drop0(%p: ptr) -> () {\n  ^entry():\n    %v = load 64 %p+0;\n    return\n}\n",
    );
    for (k, func) in prog.funcs.iter().enumerate() {
        out.push_str(&emit_function(func, k));
    }
    out.push_str(&format!(
        "fn main(%a0: i64, %a1: i64, %a2: i64) -> (i64) {{\n  ^entry():\n    %h = alloc Cell;\n    \
         %r = call f{top}(%h, %a0, %a1, %a2);\n    release %h, drop0;\n    return %r\n}}\n"
    ));
    out
}

// ---------------------------------------------------------------------------------------------
// The evaluator. It works on the AST, with its own heap, and counts what it executes.
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug)]
enum Val {
    I(u64),
    P(usize),
}

/// What the evaluated runs exercised.
#[derive(Clone, Debug, Default)]
struct Coverage {
    programs: u64,
    pressure_programs: u64,
    max_vars: usize,
    functions: u64,
    direct_calls: u64,
    indirect_calls: u64,
    tail_calls: u64,
    loop_iterations: u64,
    switch_arms: u64,
    switch_defaults: u64,
    allocs: u64,
    releases: u64,
    recycles: u64,
    slot_ops: u64,
    leaks: u64,
}

// Deliberately independent of iona-bc's operator definitions: this oracle computes them itself.
fn bin(op: &str, x: u64, y: u64) -> u64 {
    let (sx, sy) = (x as i64, y as i64);
    match op {
        "add" => x.wrapping_add(y),
        "sub" => x.wrapping_sub(y),
        "mul" => x.wrapping_mul(y),
        "div" => {
            if sy == 0 {
                0
            } else {
                sx.wrapping_div(sy) as u64
            }
        }
        "rem" => {
            if sy == 0 {
                x
            } else {
                sx.wrapping_rem(sy) as u64
            }
        }
        "and" => x & y,
        "or" => x | y,
        "xor" => x ^ y,
        "shl" => x << (y & 63),
        "shr" => x >> (y & 63),
        "sar" => (sx >> (y & 63)) as u64,
        "eq" => u64::from(x == y),
        "ne" => u64::from(x != y),
        "lt" => u64::from(sx < sy),
        "le" => u64::from(sx <= sy),
        "ltu" => u64::from(x < y),
        "leu" => u64::from(x <= y),
        other => panic!("no operator `{other}`"),
    }
}

fn int(v: Val) -> u64 {
    match v {
        Val::I(x) => x,
        Val::P(_) => panic!("an integer was expected"),
    }
}

fn ptr(v: Val) -> usize {
    match v {
        Val::P(p) => p,
        Val::I(_) => panic!("a pointer was expected"),
    }
}

struct Machine {
    /// `None` for a freed object. Each object is two words.
    heap: Vec<Option<[u64; 2]>>,
    cov: Coverage,
}

impl Machine {
    fn alloc(&mut self) -> usize {
        self.cov.allocs += 1;
        self.heap.push(Some([0; 2]));
        self.heap.len() - 1
    }

    fn release(&mut self, p: usize) {
        self.cov.releases += 1;
        assert!(
            self.heap[p].take().is_some(),
            "an object was released twice"
        );
    }

    fn call(&mut self, prog: &Program, f: usize, args: [Val; 4]) -> u64 {
        let func = &prog.funcs[f];
        self.cov.functions += 1;
        let mut vars: Vec<Val> = args.to_vec();
        for i in 4..func.vars.len() {
            let v = func.vars[i];
            vars.push(if v.owned {
                Val::P(self.alloc())
            } else if func.pressure.contains(&i) {
                Val::I(pressure_value(func, i))
            } else {
                Val::I(0)
            });
        }
        let mut slot = [0u64; 2];
        self.exec(prog, &func.body, &mut vars, &mut slot);
        let acc = if func.pressure.is_empty() {
            0
        } else {
            func.pressure
                .iter()
                .fold(0u64, |a, &p| a.wrapping_add(int(vars[p])))
        };
        for (i, v) in func.vars.iter().enumerate() {
            if v.owned && Some(i) != func.leak {
                let p = ptr(vars[i]);
                self.release(p);
            }
        }
        match func.end {
            End::Return(v) => int(vars[v]).wrapping_add(acc),
            End::Tail(callee, a) => {
                self.cov.tail_calls += 1;
                let first = int(vars[a[0]]).wrapping_add(acc);
                let (b, c) = (int(vars[a[1]]), int(vars[a[2]]));
                let h = vars[0];
                self.call(prog, callee, [h, Val::I(first), Val::I(b), Val::I(c)])
            }
        }
    }

    fn exec(&mut self, prog: &Program, stmts: &[Stmt], vars: &mut Vec<Val>, slot: &mut [u64; 2]) {
        for s in stmts {
            match s {
                Stmt::Const(v, c) => vars[*v] = Val::I(*c as u64),
                Stmt::Bin(v, op, a, b) => {
                    let x = bin(op, int(vars[*a]), int(vars[*b]));
                    vars[*v] = Val::I(x);
                }
                Stmt::Recycle(v) => {
                    self.cov.recycles += 1;
                    let old = ptr(vars[*v]);
                    self.release(old);
                    vars[*v] = Val::P(self.alloc());
                }
                Stmt::Store(p, off, v) => {
                    let o = ptr(vars[*p]);
                    let x = int(vars[*v]);
                    self.heap[o].as_mut().expect("a live object")[off / 8] = x;
                }
                Stmt::Load(v, p, off) => {
                    let o = ptr(vars[*p]);
                    let x = self.heap[o].expect("a live object")[off / 8];
                    vars[*v] = Val::I(x);
                }
                Stmt::SlotStore(off, v) => {
                    self.cov.slot_ops += 1;
                    slot[off / 8] = int(vars[*v]);
                }
                Stmt::SlotLoad(v, off) => {
                    self.cov.slot_ops += 1;
                    vars[*v] = Val::I(slot[off / 8]);
                }
                Stmt::Call(v, callee, p, a) => {
                    self.cov.direct_calls += 1;
                    let args = [
                        vars[*p],
                        Val::I(int(vars[a[0]])),
                        Val::I(int(vars[a[1]])),
                        Val::I(int(vars[a[2]])),
                    ];
                    let r = self.call(prog, *callee, args);
                    vars[*v] = Val::I(r);
                }
                Stmt::IndirectCall(v, callee, p, a) => {
                    self.cov.indirect_calls += 1;
                    let args = [
                        vars[*p],
                        Val::I(int(vars[a[0]])),
                        Val::I(int(vars[a[1]])),
                        Val::I(int(vars[a[2]])),
                    ];
                    let r = self.call(prog, *callee, args);
                    vars[*v] = Val::I(r);
                }
                Stmt::If(c, then, els) => {
                    if int(vars[*c]) != 0 {
                        self.exec(prog, then, vars, slot);
                    } else {
                        self.exec(prog, els, vars, slot);
                    }
                }
                Stmt::Loop(counter, trip, body) => {
                    vars[*counter] = Val::I(0);
                    while (int(vars[*counter]) as i64) < *trip as i64 {
                        self.exec(prog, body, vars, slot);
                        self.cov.loop_iterations += 1;
                        vars[*counter] = Val::I(int(vars[*counter]).wrapping_add(1));
                    }
                }
                Stmt::Switch(sel, arms, default) => {
                    let key = int(vars[*sel]) as i64;
                    if key >= 0 && (key as usize) < arms.len() {
                        self.cov.switch_arms += 1;
                        self.exec(prog, &arms[key as usize], vars, slot);
                    } else {
                        self.cov.switch_defaults += 1;
                        self.exec(prog, default, vars, slot);
                    }
                }
            }
        }
    }
}

/// The result of `main` and the number of objects live at exit.
fn evaluate(prog: &Program, args: [u64; 3], cov: &mut Coverage) -> (u64, usize) {
    let mut m = Machine {
        heap: Vec::new(),
        cov: Coverage::default(),
    };
    let h = m.alloc();
    let top = prog.funcs.len() - 1;
    let r = m.call(
        prog,
        top,
        [Val::P(h), Val::I(args[0]), Val::I(args[1]), Val::I(args[2])],
    );
    m.release(h);
    let leaks = m.heap.iter().filter(|o| o.is_some()).count();
    let c = m.cov;
    cov.functions += c.functions;
    cov.direct_calls += c.direct_calls;
    cov.indirect_calls += c.indirect_calls;
    cov.tail_calls += c.tail_calls;
    cov.loop_iterations += c.loop_iterations;
    cov.switch_arms += c.switch_arms;
    cov.switch_defaults += c.switch_defaults;
    cov.allocs += c.allocs;
    cov.releases += c.releases;
    cov.recycles += c.recycles;
    cov.slot_ops += c.slot_ops;
    cov.leaks += leaks as u64;
    (r, leaks)
}

#[test]
fn random_structured_programs_agree_with_the_evaluator() {
    let mut cov = Coverage::default();
    for seed in 1..=CASES {
        let prog = generate(seed);
        let src = text(&prog);
        let vars = prog.funcs.iter().map(|f| f.vars.len()).max().unwrap_or(0);
        cov.programs += 1;
        cov.max_vars = cov.max_vars.max(vars);
        if prog.funcs.iter().any(|f| f.vars.len() > 256) {
            cov.pressure_programs += 1;
        }
        let mut rng = Rng(seed ^ 0x5555_5555);
        for _ in 0..2 {
            let args = [rng.next(), rng.next(), rng.next()];
            let (expected, leaks) = evaluate(&prog, args, &mut cov);
            let run = common::run_source("prop.mir", &src, "main", &args)
                .unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
            match &run.outcome {
                Outcome::Returned(values) => assert_eq!(
                    values,
                    &vec![expected],
                    "seed {seed}, args {args:?}:\n{src}"
                ),
                other => panic!("seed {seed}: {other:?}\n{src}"),
            }
            assert_eq!(
                run.leaks.len(),
                leaks,
                "seed {seed}: the leak report differs\n{src}"
            );
        }
    }
    println!("coverage over {CASES} programs, two runs each: {cov:?}");
    assert!(cov.pressure_programs > 0, "some programs exceed 256 values");
    assert!(cov.tail_calls > 0, "tail calls run");
    assert!(cov.indirect_calls > 0, "indirect calls run");
    assert!(cov.direct_calls > 0, "direct calls run");
    assert!(cov.loop_iterations > 0, "loops iterate");
    assert!(
        cov.switch_arms > 0 && cov.switch_defaults > 0,
        "switches take both paths"
    );
    assert!(cov.recycles > 0 && cov.releases > 0, "objects are released");
    assert!(cov.slot_ops > 0, "slots are used");
    assert!(cov.leaks > 0, "some runs leak objects");
}
