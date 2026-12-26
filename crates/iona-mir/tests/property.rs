//! Property test: random well-formed MIR, checked against a test-only evaluator.
//!
//! A generator builds a small diamond: an entry block, a then block and an else block, and a
//! join block that takes the merged value as a block parameter. Each block computes a few
//! values from the operators, using only values its dominators define. The same description is
//! printed as MIR text and evaluated directly, so the program's result comes from the evaluator
//! and not from the compiler. Each program goes through the whole pipeline.
//!
//! The random generator is a small xorshift, so the test needs no dependency and every failure
//! reproduces from its seed.

mod common;

use iona_vm::Outcome;

/// The number of random programs. Each runs with two argument vectors.
const CASES: u64 = 300;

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

const BINARY: &[&str] = &[
    "add", "sub", "mul", "div", "rem", "and", "or", "xor", "shl", "shr", "sar", "eq", "ne", "lt",
    "le", "ltu", "leu",
];
const UNARY: &[&str] = &["neg", "not"];

/// The operation that defines a value.
#[derive(Clone, Copy)]
enum Op {
    Const(i64),
    Bin(&'static str, usize, usize),
    Un(&'static str, usize),
}

/// A value: its name in the text, its operation, and the block that defines it.
struct Def {
    name: String,
    op: Op,
    block: Block,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Block {
    Entry,
    Then,
    Else,
    Join,
}

/// Values a block may use: the entry's and its own, and for the join block also its parameter.
struct Program {
    params: usize,
    defs: Vec<Def>,
    /// The index in `defs` of the value the join block returns.
    result: usize,
    /// The index in `defs` of the entry value whose low bit selects the branch.
    cond: usize,
    /// The defs of each block, in definition order.
    entry: Vec<usize>,
    then: Vec<usize>,
    els: Vec<usize>,
    join: Vec<usize>,
    /// The join block's parameter.
    join_param: &'static str,
    /// Which value each branch passes to the join.
    then_out: usize,
    else_out: usize,
}

fn pick(rng: &mut Rng, visible: &[usize]) -> usize {
    visible[rng.below(visible.len())]
}

fn constant(rng: &mut Rng) -> i64 {
    match rng.below(4) {
        0 => rng.next() as i64,
        1 => (rng.below(64) as i64) - 32,
        _ => (rng.below(2000) as i64) - 1000,
    }
}

/// Adds `count` values to a block, each using earlier values visible to the block.
fn block_values(
    rng: &mut Rng,
    defs: &mut Vec<Def>,
    prefix: char,
    block: Block,
    visible: &mut Vec<usize>,
    count: usize,
) -> Vec<usize> {
    let mut own = Vec::new();
    for i in 0..count {
        let op = match rng.below(6) {
            0 => Op::Const(constant(rng)),
            1 => Op::Un(UNARY[rng.below(UNARY.len())], pick(rng, visible)),
            _ => Op::Bin(
                BINARY[rng.below(BINARY.len())],
                pick(rng, visible),
                pick(rng, visible),
            ),
        };
        let index = defs.len();
        defs.push(Def {
            name: format!("{prefix}{i}"),
            op,
            block,
        });
        visible.push(index);
        own.push(index);
    }
    own
}

fn generate(seed: u64) -> Program {
    let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
    let params = 1 + rng.below(3);
    let mut defs: Vec<Def> = Vec::new();
    // The function parameters are visible from the entry block on. They are not defs, so each
    // is represented by a constant placeholder whose value the evaluator fills in.
    let mut entry_visible: Vec<usize> = Vec::new();
    for k in 0..params {
        let index = defs.len();
        defs.push(Def {
            name: format!("a{k}"),
            op: Op::Const(0),
            block: Block::Entry,
        });
        entry_visible.push(index);
    }
    let entry_count = 3 + rng.below(6);
    let entry = block_values(
        &mut rng,
        &mut defs,
        'e',
        Block::Entry,
        &mut entry_visible,
        entry_count,
    );
    let cond = *entry.last().expect("the entry block has a value");

    let mut then_visible = entry_visible.clone();
    let then_count = 2 + rng.below(6);
    let then = block_values(
        &mut rng,
        &mut defs,
        't',
        Block::Then,
        &mut then_visible,
        then_count,
    );
    let mut else_visible = entry_visible.clone();
    let else_count = 2 + rng.below(6);
    let els = block_values(
        &mut rng,
        &mut defs,
        'f',
        Block::Else,
        &mut else_visible,
        else_count,
    );

    // The join block sees the entry values and its parameter, which is a placeholder def.
    let join_param = "r";
    let join_index = defs.len();
    defs.push(Def {
        name: join_param.to_owned(),
        op: Op::Const(0),
        block: Block::Join,
    });
    let mut join_visible = entry_visible.clone();
    join_visible.push(join_index);
    let join_count = 2 + rng.below(6);
    let join = block_values(
        &mut rng,
        &mut defs,
        'j',
        Block::Join,
        &mut join_visible,
        join_count,
    );
    let result = *join.last().expect("the join block has a value");

    Program {
        params,
        defs,
        result,
        cond,
        entry,
        then_out: *then.last().expect("the then block has a value"),
        else_out: *els.last().expect("the else block has a value"),
        then,
        els,
        join,
        join_param,
    }
}

/// The text of a program.
fn text(p: &Program) -> String {
    let name = |i: usize| p.defs[i].name.as_str();
    let mut out = String::from("module prop\nentry main main\nfn main(");
    for k in 0..p.params {
        if k > 0 {
            out.push_str(", ");
        }
        out.push_str(&format!("%a{k}: i64"));
    }
    out.push_str(") -> (i64) {\n  ^entry():\n");
    let line = |out: &mut String, i: usize| {
        let d = &p.defs[i];
        let body = match d.op {
            Op::Const(v) => format!("const i64 {v}"),
            Op::Bin(op, a, b) => format!("{op} %{}, %{}", name(a), name(b)),
            Op::Un(op, a) => format!("{op} %{}", name(a)),
        };
        // The function parameters are named `%a{k}` and are not defined by a statement.
        if d.name.starts_with('a') && d.block == Block::Entry && matches!(d.op, Op::Const(0)) {
            return;
        }
        if d.name == p.join_param {
            return;
        }
        out.push_str(&format!("    %{} = {body};\n", d.name));
    };
    for &i in &p.entry {
        line(&mut out, i);
    }
    out.push_str(&format!(
        "    branch %{}, ^then(), ^else()\n  ^then():\n",
        name(p.cond)
    ));
    for &i in &p.then {
        line(&mut out, i);
    }
    out.push_str(&format!(
        "    jump ^join(%{})\n  ^else():\n",
        name(p.then_out)
    ));
    for &i in &p.els {
        line(&mut out, i);
    }
    out.push_str(&format!("    jump ^join(%{})\n", name(p.else_out)));
    out.push_str(&format!("  ^join(%{}: i64):\n", p.join_param));
    for &i in &p.join {
        line(&mut out, i);
    }
    out.push_str(&format!("    return %{}\n}}\n", name(p.result)));
    out
}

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
        other => panic!("no binary operator `{other}`"),
    }
}

/// Evaluates the program on arguments, in block order, as the semantics define it.
fn evaluate(p: &Program, args: &[u64]) -> u64 {
    let mut value = vec![0u64; p.defs.len()];
    value[..p.params].copy_from_slice(&args[..p.params]);
    let eval_block = |value: &mut Vec<u64>, ids: &[usize]| {
        for &i in ids {
            value[i] = match p.defs[i].op {
                Op::Const(v) => v as u64,
                Op::Bin(op, a, b) => bin(op, value[a], value[b]),
                Op::Un("neg", a) => value[a].wrapping_neg(),
                Op::Un("not", a) => !value[a],
                Op::Un(op, _) => panic!("no unary operator `{op}`"),
            };
        }
    };
    eval_block(&mut value, &p.entry);
    // A branch takes its first target when the condition is nonzero.
    let taken_then = value[p.cond] != 0;
    if taken_then {
        eval_block(&mut value, &p.then);
    } else {
        eval_block(&mut value, &p.els);
    }
    let r = if taken_then {
        value[p.then_out]
    } else {
        value[p.else_out]
    };
    let join_index = p
        .defs
        .iter()
        .position(|d| d.block == Block::Join && d.name == p.join_param)
        .expect("the join parameter");
    value[join_index] = r;
    eval_block(&mut value, &p.join);
    value[p.result]
}

#[test]
fn random_programs_agree_with_the_evaluator() {
    for seed in 1..=CASES {
        let program = generate(seed);
        let src = text(&program);
        let mut rng = Rng(seed ^ 0x5555_5555);
        for _ in 0..2 {
            let args: Vec<u64> = (0..program.params).map(|_| rng.next()).collect();
            let expected = evaluate(&program, &args);
            let run = common::run_source("prop.mir", &src, "main", &args)
                .unwrap_or_else(|e| panic!("seed {seed}: {e}\n{src}"));
            match run.outcome {
                Outcome::Returned(values) => {
                    assert_eq!(values, vec![expected], "seed {seed}, args {args:?}:\n{src}")
                }
                other => panic!("seed {seed}: {other:?}\n{src}"),
            }
        }
    }
}
