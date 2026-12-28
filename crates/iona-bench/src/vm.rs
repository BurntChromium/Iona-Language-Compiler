//! Bytecode generators for the VM's scaling checks and benchmarks.
//!
//! Each generator returns assembly text whose size grows with `n`, and the helpers assemble,
//! encode, decode, verify and run it. The scaling checks and the Criterion benches use the same
//! helpers, so they measure the same work.

use std::fmt::Write;

use iona_bc::asm::assemble;
use iona_bc::codec::{decode, encode};
use iona_bc::verify::{Verified, verify};
use iona_vm::{Limits, Outcome, load, run};

/// A tail-recursive loop that sums `n` numbers, with a `main` that starts it. Each iteration
/// is a handful of instructions and one tail call, so the run time is linear in `n`.
pub fn tail_loop(n: usize) -> String {
    format!(
        "entry main main\n\
         const count {n}\n\
         fn sumto(n, acc) -> 1 regs 5\n\
         \x20 loadi r2, 0\n\
         \x20 eq r3, n, r2\n\
         \x20 jf r3, step\n\
         \x20 ret acc, 1\n\
         step:\n\
         \x20 add r2, acc, n\n\
         \x20 addi r3, n, -1\n\
         \x20 mov r0, r3\n\
         \x20 mov r1, r2\n\
         \x20 tail r0, sumto\n\
         end\n\
         fn main() -> 1 regs 3\n\
         \x20 loadk r0, count\n\
         \x20 loadi r1, 0\n\
         \x20 call r0, sumto\n\
         \x20 ret r0, 1\n\
         end\n"
    )
}

/// The expected result of [`tail_loop`]: the sum of `1..=n`.
pub fn tail_loop_result(n: usize) -> u64 {
    let n = n as u64;
    n * (n + 1) / 2
}

/// A tail-recursive loop that allocates a 16-byte object, writes and reads a word, and frees it
/// `n` times. Measures heap allocation, handle lookup, payload access, and free throughput.
pub fn alloc_free_loop(n: usize) -> String {
    format!(
        "layout cell 16 8\n\
         const count {n}\n\
         entry main main\n\
         fn churn(n, acc) -> 1 regs 5\n\
         \x20 loadi r2, 0\n\
         \x20 eq r3, n, r2\n\
         \x20 jf r3, step\n\
         \x20 ret acc, 1\n\
         step:\n\
         \x20 alloc r3, cell\n\
         \x20 st64 r3[0], n\n\
         \x20 ld64 r4, r3[0]\n\
         \x20 free r3\n\
         \x20 add r1, acc, r4\n\
         \x20 addi r0, n, -1\n\
         \x20 tail r0, churn\n\
         end\n\
         fn main() -> 1 regs 3\n\
         \x20 loadk r0, count\n\
         \x20 loadi r1, 0\n\
         \x20 call r0, churn\n\
         \x20 ret r0, 1\n\
         end\n"
    )
}

/// `n` functions, each with a branch, a call to the next one and a return. The text grows
/// linearly with `n`, and it exercises label resolution, calls and the verifier's checks.
pub fn many_functions(n: usize) -> String {
    let mut out = String::from("entry main f0\n");
    for i in 0..n {
        let next = if i + 1 < n {
            format!("  call r1, f{}\n", i + 1)
        } else {
            "  loadi r1, 0\n".to_owned()
        };
        write!(
            out,
            "fn f{i}(x) -> 1 regs 4\n\
             \x20 loadi r2, 1\n\
             \x20 add r3, x, r2\n\
             \x20 jt r3, skip{i}\n\
             \x20 mov r3, x\n\
             skip{i}:\n\
             {next}\
             \x20 add r0, r3, r1\n\
             \x20 ret r0, 1\n\
             end\n"
        )
        .unwrap();
    }
    out.push_str("fn main() -> 1 regs 2\n  loadi r0, 0\n  ret r0, 1\nend\n");
    out
}

/// Assembles, encodes, and returns the bytes of a generated program.
pub fn encoded(text: &str) -> Vec<u8> {
    encode(&assemble(text).expect("the generator writes valid assembly"))
}

/// Decodes and verifies the bytes of a program: the work of loading step 1.
pub fn decode_and_verify(bytes: &[u8]) -> Verified {
    let unit = decode(bytes).expect("the bytes decode");
    verify(unit).expect("the program verifies")
}

/// Loads the bytes of a program and runs its `main` under the default limits, returning the
/// value of its single result.
pub fn load_and_run(bytes: &[u8]) -> u64 {
    let unit = decode(bytes).expect("the bytes decode");
    let program = load(unit).expect("the program loads");
    match run(&program, "main", &[], &Limits::default())
        .expect("main runs")
        .outcome
    {
        Outcome::Returned(values) => values[0],
        other => panic!("main did not return: {other:?}"),
    }
}
