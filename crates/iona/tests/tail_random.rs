//! Seeded random programs for tail calls with droppable locals. Each program has one function
//! with 2..120 owned lets and 2..120 match arms. The arms mix a self tail call, a mutual tail call
//! that passes one owned list to another function of the same recursive group, a non-tail value,
//! a call of a function outside the group, and a block with a let followed by a tail call. The
//! result is computed here in Rust and compared with the program's. The peak of live objects must
//! stay within a bound set by the lets, not grow with the number of iterations.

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
}

#[derive(Clone, Copy)]
enum Arm {
    /// `f (n - 1) (k + d)`.
    SelfTail { d: i64 },
    /// `g (n - 1) v`, where `v` is the let at index `v`.
    Mutual { v: usize },
    /// `k + c`.
    Value { c: i64 },
    /// `len v j k`, a call outside the group.
    Len { v: usize, j: i64 },
    /// `{ let w = Cons c Nil; f (n - 1) (k + d + len w 0 0) }`.
    Block { c: i64, d: i64 },
}

struct Spec {
    lets: usize,
    arms: Vec<Arm>,
}

impl Spec {
    fn random(rng: &mut Rng) -> Spec {
        let lets = rng.range(2, 121);
        let count = rng.range(2, 121);
        let arms = (0..count)
            .map(|_| match rng.range(0, 5) {
                0 => Arm::SelfTail {
                    d: rng.range(1, 4) as i64,
                },
                1 => Arm::Mutual {
                    v: rng.range(0, lets),
                },
                2 => Arm::Value {
                    c: rng.range(0, 10) as i64,
                },
                3 => Arm::Len {
                    v: rng.range(0, lets),
                    j: rng.range(0, 10) as i64,
                },
                _ => Arm::Block {
                    c: rng.range(0, 10) as i64,
                    d: rng.range(1, 4) as i64,
                },
            })
            .collect();
        Spec { lets, arms }
    }

    /// The program text, with `f` called `n` times from `main`.
    fn text(&self, n: i64) -> String {
        let count = self.arms.len();
        let mut out = String::from(
            "type L { | Nil | Cons Int L }\n\
             fn sum (l : view L) -> Int = match l { | Nil -> 0 | Cons h t -> h + sum t }\n\
             fn len (l : view L) (j : Int) (acc : Int) -> Int = match l { | Nil -> acc + j | Cons h t -> len t j (acc + h) }\n\
             fn g (m : Int) (v : L) -> Int = if m == 0 { sum v } else { f (m - 1) (sum v) }\n",
        );
        out.push_str("fn f (n : Int) (k : Int) -> Int = if n == 0 { k } else {\n");
        for i in 0..self.lets {
            out.push_str(&format!("  let v{i} = Cons {i} Nil\n"));
        }
        out.push_str(&format!("  match k % {count} {{\n"));
        for (a, arm) in self.arms.iter().enumerate() {
            let pattern = if a + 1 == count {
                "_".to_owned()
            } else {
                a.to_string()
            };
            let body = match *arm {
                Arm::SelfTail { d } => format!("f (n - 1) (k + {d})"),
                Arm::Mutual { v } => format!("g (n - 1) v{v}"),
                Arm::Value { c } => format!("k + {c}"),
                Arm::Len { v, j } => format!("len v{v} {j} k"),
                Arm::Block { c, d } => {
                    format!("{{ let w = Cons {c} Nil; f (n - 1) (k + {d} + len w 0 0) }}")
                }
            };
            out.push_str(&format!("    | {pattern} -> {body}\n"));
        }
        out.push_str("  }\n}\n");
        out.push_str(&format!("fn main () -> Int = f {n} 0\n"));
        out
    }

    /// The result, computed in Rust. The iterations run in a loop, as the program's tail calls do.
    fn expected(&self, n: i64) -> i64 {
        let (mut n, mut k) = (n, 0i64);
        loop {
            if n == 0 {
                return k;
            }
            let arm = self.arms[k.rem_euclid(self.arms.len() as i64) as usize];
            match arm {
                Arm::SelfTail { d } => {
                    n -= 1;
                    k += d;
                }
                // `g (n - 1) v` returns `v` when `n - 1` is 0, and otherwise calls `f (n - 2)`
                // with `v` as the accumulator.
                Arm::Mutual { v } => {
                    if n - 1 == 0 {
                        return v as i64;
                    }
                    n -= 2;
                    k = v as i64;
                }
                Arm::Value { c } => return k + c,
                Arm::Len { v, j } => return k + v as i64 + j,
                Arm::Block { c, d } => {
                    n -= 1;
                    k += d + c;
                }
            }
        }
    }
}

/// Runs a program with a frame limit well below its iteration count, so that a call which is not
/// a tail call overflows the stack.
fn run(text: &str) -> (String, iona_vm::HeapStats) {
    let dir = std::env::temp_dir().join(format!(
        "iona-tail-random-{}-{:x}",
        std::process::id(),
        text.len()
    ));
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
        Err(_) => panic!("the program does not run to a value"),
    }
}

const ITERATIONS: i64 = 1200;
const SEEDS: u64 = 64;

#[test]
fn random_tail_programs_agree_with_rust_and_stay_bounded() {
    for seed in 0..SEEDS {
        let mut rng = Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xD1B5_4A32);
        let spec = Spec::random(&mut rng);
        let text = spec.text(ITERATIONS);
        let (got, heap) = run(&text);
        let want = spec.expected(ITERATIONS);
        assert_eq!(got, want.to_string(), "seed {seed}: wrong result\n{text}");
        // Two objects per let, and the block's own let: the peak is set by the lets alone.
        let bound = 2 * spec.lets + 8;
        assert!(
            heap.peak_objects <= bound,
            "seed {seed}: peak live objects {} exceeds {bound}",
            heap.peak_objects
        );
    }
}
