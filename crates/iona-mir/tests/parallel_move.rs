//! Parallel moves: the block arguments of a loop that permutes or copies its values.
//!
//! Each program keeps `k` values in the parameters of a loop block, which jumps back to itself
//! with the values permuted or copied. The jump is a parallel move: swaps, rotations, fan-out into
//! a cycle, disjoint cycles, and, when `k` is large, cycles through spilled locations. The result
//! is a weighted checksum of the values after `n` iterations. The expected value comes from a
//! plain simulation of the same map, not from the compiler.

mod common;

use iona_vm::Outcome;

/// A xorshift generator, so that every failure reproduces from its seed.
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

    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }
}

/// The program: `k` values start at `1..=k`, and the loop block runs `n` times. Each iteration
/// is a jump back to the loop block with the value at index `map[i]` as argument `i`, so the
/// parameters are both the sources and the destinations of the jump: a permutation of them is a
/// parallel move with cycles. The result is the weighted sum of the values after the loop, with
/// the value at index `i` weighted by `i + 1`.
fn shuffle_program(map: &[usize]) -> String {
    let k = map.len();
    let list = |prefix: &str| -> String {
        (0..k)
            .map(|i| format!("%{prefix}{i}"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let typed = |prefix: &str| -> String {
        (0..k)
            .map(|i| format!("%{prefix}{i}: i64"))
            .collect::<Vec<_>>()
            .join(", ")
    };
    let mut src = String::from("module shuffle\nentry main main\nfn main(%n: i64) -> (i64) {\n");
    src.push_str("  ^entry():\n    %zero = const i64 0;\n    %one = const i64 1;\n");
    for i in 0..k {
        src.push_str(&format!("    %v{i} = const i64 {};\n", i + 1));
    }
    src.push_str(&format!("    jump ^loop(%n, {})\n", list("v")));
    src.push_str(&format!(
        "  ^loop(%k: i64, {}):\n    %done = eq %k, %zero;\n    %j = sub %k, %one;\n",
        typed("x")
    ));
    let moved: Vec<String> = map.iter().map(|&j| format!("%x{j}")).collect();
    src.push_str(&format!(
        "    branch %done, ^out({}), ^loop(%j, {})\n",
        list("x"),
        moved.join(", ")
    ));
    src.push_str(&format!("  ^out({}):\n", typed("y")));
    src.push_str("    %acc0 = const i64 0;\n");
    for i in 0..k {
        src.push_str(&format!("    %w{i} = const i64 {};\n", i + 1));
        src.push_str(&format!("    %t{i} = mul %y{i}, %w{i};\n"));
        let previous = if i == 0 {
            "acc0".to_string()
        } else {
            format!("a{}", i - 1)
        };
        src.push_str(&format!("    %a{i} = add %{previous}, %t{i};\n"));
    }
    src.push_str(&format!("    return %a{}\n}}\n", k - 1));
    src
}

/// The result the program must produce: the same map applied `n` times, then the weighted sum.
fn simulate(map: &[usize], n: u64) -> u64 {
    let mut values: Vec<u64> = (1..=map.len() as u64).collect();
    for _ in 0..n {
        values = map.iter().map(|&j| values[j]).collect();
    }
    values.iter().enumerate().fold(0u64, |acc, (i, &v)| {
        acc.wrapping_add(v.wrapping_mul(i as u64 + 1))
    })
}

/// Runs the shuffle program for each count of iterations, and checks each result.
fn check_map(map: &[usize], counts: &[u64]) {
    let src = shuffle_program(map);
    for &n in counts {
        let run = common::run_source("shuffle.mir", &src, "main", &[n])
            .unwrap_or_else(|e| panic!("map {map:?}, n = {n}: {e}"));
        let expected = simulate(map, n);
        match run.outcome {
            Outcome::Returned(values) => {
                assert_eq!(values, vec![expected], "map {map:?}, n = {n}");
            }
            other => panic!("map {map:?}, n = {n}: expected a return, got {other:?}"),
        }
    }
}

#[test]
fn a_swap_exchanges_two_values() {
    check_map(&[1, 0], &[0, 1, 2, 3, 10]);
}

#[test]
fn rotations_of_three_four_and_five_values() {
    check_map(&[1, 2, 0], &[0, 1, 2, 3, 4, 5, 6, 7]);
    check_map(&[3, 0, 1, 2], &[0, 1, 2, 5, 6]);
    check_map(&[1, 2, 3, 4, 0], &[0, 1, 2, 7]);
}

#[test]
fn disjoint_cycles_move_together() {
    // Two swaps and a three-cycle, in one parallel move.
    check_map(&[1, 0, 3, 2, 6, 4, 5], &[0, 1, 2, 3, 9]);
    // Two two-cycles and a fixed point.
    check_map(&[2, 3, 0, 1, 4], &[0, 1, 2, 3]);
}

#[test]
fn fan_out_into_a_cycle_copies_before_it_breaks() {
    // Index 0 is read by two moves, and the others form a three-cycle with it.
    check_map(&[1, 2, 0, 0], &[0, 1, 2, 3, 6]);
    check_map(&[2, 2, 0, 1], &[0, 1, 2, 4]);
    // A value copied twice and dropped: no cycle back to it.
    check_map(&[0, 0, 0], &[0, 1, 5]);
}

#[test]
fn identity_and_constant_maps() {
    check_map(&[0, 1, 2, 3], &[0, 3]);
    check_map(&[1, 1, 1], &[0, 2, 9]);
}

#[test]
fn random_maps_match_the_simulation() {
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    for case in 0..120 {
        let k = 2 + rng.below(11);
        // A random map: a permutation for some cases, and general fan-out for the rest.
        let map: Vec<usize> = if case % 2 == 0 {
            let mut perm: Vec<usize> = (0..k).collect();
            for i in (1..k).rev() {
                perm.swap(i, rng.below(i + 1));
            }
            perm
        } else {
            (0..k).map(|_| rng.below(k)).collect()
        };
        check_map(&map, &[1, 2, 3, 5]);
    }
}

#[test]
fn cycles_through_spilled_locations_match_the_simulation() {
    // More values than registers: the loop's parameters are spilled, so the moves between them
    // read and write stack slots as well as registers.
    const K: usize = 300;
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut perm: Vec<usize> = (0..K).collect();
    for i in (1..K).rev() {
        perm.swap(i, rng.below(i + 1));
    }
    check_map(&perm, &[1, 2]);
    let fan: Vec<usize> = (0..K).map(|_| rng.below(K)).collect();
    check_map(&fan, &[1, 3]);
}
