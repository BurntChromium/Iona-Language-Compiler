//! Random tree shapes through the whole pipeline. A shape is a random binary tree, grown by
//! attaching each new node at a random free slot, so a shape can be any binary tree of its size.
//! Each one is built as SIR, copied, and both copies are summed by walks that consume them. The
//! result is twice the sum of the values, and no object is left behind. A xorshift generator with
//! a fixed seed gives the same shapes on every run, so every failure reproduces.

mod sir_support;

use iona_vm::Outcome;
use sir_support::run_sir;

/// The random generator: the same seed gives the same shapes on every run.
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

/// A binary tree by node: its value, and its left and right children. Node 0 is the root, and
/// the parent of each other node is numbered before it.
struct Shape {
    values: Vec<u64>,
    kids: Vec<[Option<usize>; 2]>,
}

fn random_shape(rng: &mut Rng, n: usize) -> Shape {
    let mut values = vec![rng.below(100)];
    let mut kids = vec![[None, None]];
    // The free slots: a node and the side of its child that is still empty.
    let mut free = vec![(0usize, 0usize), (0, 1)];
    for i in 1..n {
        let pick = rng.below(free.len() as u64) as usize;
        let (parent, side) = free.swap_remove(pick);
        kids[parent][side] = Some(i);
        values.push(rng.below(100));
        kids.push([None, None]);
        free.push((i, 0));
        free.push((i, 1));
    }
    Shape { values, kids }
}

/// The SIR program for a shape: it builds the tree bottom up, copies it, sums both copies, and
/// returns twice the sum of the values.
fn program(shape: &Shape) -> String {
    let n = shape.values.len();
    // The nodes in post order, so that each node's children are built before it.
    let mut order = Vec::with_capacity(n);
    let mut stack = vec![(0usize, false)];
    while let Some((i, expanded)) = stack.pop() {
        if expanded {
            order.push(i);
            continue;
        }
        stack.push((i, true));
        for side in [1, 0] {
            if let Some(k) = shape.kids[i][side] {
                stack.push((k, false));
            }
        }
    }
    let mut decls = String::new();
    let mut body = String::new();
    let mut leaves = 0usize;
    for &i in &order {
        let mut args = Vec::new();
        for kid in shape.kids[i] {
            match kid {
                Some(k) => args.push(format!("move t{k}")),
                None => {
                    leaves += 1;
                    decls.push_str(&format!("  let l{leaves}: Tree;\n"));
                    body.push_str(&format!("  l{leaves} = construct Leaf();\n"));
                    args.push(format!("move l{leaves}"));
                }
            }
        }
        decls.push_str(&format!("  let t{i}: Tree;\n"));
        body.push_str(&format!(
            "  t{i} = construct Node({}, {}, {});\n",
            shape.values[i], args[0], args[1]
        ));
    }
    let total: u64 = shape.values.iter().sum();
    format!(
        "data Tree = Leaf | Node(value: Int, left: Tree, right: Tree)\n\
         intrinsic add(a: Int, b: Int) -> Int\n\
         \n\
         fn sum(t: Tree) -> Int !{{}} {{\n\
         \x20 let a: Int;\n\
         \x20 let b: Int;\n\
         \x20 let c: Int;\n\
         \x20 match t by move {{\n\
         \x20   Leaf => {{\n\
         \x20     _0 = 0;\n\
         \x20   }}\n\
         \x20   Node(v, l, r) => {{\n\
         \x20     a = call sum(move l);\n\
         \x20     b = call sum(move r);\n\
         \x20     c = call add(move a, move b);\n\
         \x20     _0 = call add(move c, move v);\n\
         \x20   }}\n\
         \x20 }}\n\
         }}\n\
         \n\
         fn main() -> Int !{{}} {{\n\
         {decls}  let c: Tree;\n\
         \x20 let a: Int;\n\
         \x20 let b: Int;\n\
         {body}  c = copy t0;\n\
         \x20 a = call sum(move t0);\n\
         \x20 b = call sum(move c);\n\
         \x20 _0 = call add(move a, move b);\n\
         }}\n\
         # expect: {}\n\
         # expect-leaks: 0\n",
        2 * total
    )
}

#[test]
fn random_shapes_copy_and_drop_without_leaks() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    for case in 0..60u64 {
        let n = 1 + (case as usize * 37) % 300;
        let shape = random_shape(&mut rng, n);
        let src = program(&shape);
        let run = run_sir(&src, "main", &[])
            .unwrap_or_else(|e| panic!("case {case} ({n} nodes): {e}\n{src}"));
        let want = iona_bc::eval::tag_i63(2 * shape.values.iter().sum::<u64>() as i64)
            .expect("random shape sum fits in i63");
        match &run.outcome {
            Outcome::Returned(values) => assert_eq!(values, &vec![want], "case {case}"),
            other => panic!("case {case}: expected a return, got {other:?}\n{src}"),
        }
        assert!(
            run.leaks.is_empty(),
            "case {case}: {} objects are live at exit",
            run.leaks.len()
        );
    }
}
