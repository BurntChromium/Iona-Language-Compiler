//! Generated programs for the cases that a fixed corpus reaches only by size: register pressure
//! beyond the 256 registers (spilling), a three-way parallel move, a jump longer than its
//! 16-bit field, deep non-tail recursion, and the edge operations (overflow, narrow access,
//! floats, wide constants).
//!
//! Each test states the expected result from the program's meaning, not from the emitter's
//! output.

mod common;

use iona_mir::{Code, parse, verify};

use iona_vm::Outcome;

fn result(run: &iona_vm::Run) -> Vec<u64> {
    match &run.outcome {
        Outcome::Returned(values) => values.clone(),
        other => panic!("expected a return, got {other:?}"),
    }
}

/// Many values live at once: they are all defined, then summed in reverse. The allocator has
/// 252 registers for them, so the rest are spilled.
#[test]
fn register_pressure_spills_and_sums() {
    const N: usize = 300;
    let mut src =
        String::from("module pressure\nentry main main\nfn main() -> (i64) {\n  ^entry():\n");
    for i in 0..N {
        src.push_str(&format!("    %v{i} = const i64 {};\n", i + 1));
    }
    src.push_str(&format!(
        "    %s{} = add %v{}, %v{};\n",
        N - 2,
        N - 2,
        N - 1
    ));
    for i in (0..N - 2).rev() {
        src.push_str(&format!("    %s{i} = add %s{}, %v{i};\n", i + 1));
    }
    src.push_str("    return %s0\n}\n");
    let run = common::run_source("pressure.mir", &src, "main", &[]).expect("runs");
    assert_eq!(result(&run), vec![(1..=N as u64).sum::<u64>()]);
}

/// A rotation of three block arguments: each iteration is a three-cycle parallel move.
#[test]
fn three_cycle_parallel_move() {
    let src = "module rotate
entry main main
fn main(%n: i64) -> (i64) {
  ^entry():
    %zero = const i64 0;
    %one = const i64 1;
    %a0 = const i64 1;
    %b0 = const i64 2;
    %c0 = const i64 3;
    jump ^loop(%n, %a0, %b0, %c0)
  ^loop(%k: i64, %a: i64, %b: i64, %c: i64):
    %done = eq %k, %zero;
    branch %done, ^out(%a), ^body(%k, %a, %b, %c)
  ^body(%j: i64, %p: i64, %q: i64, %r: i64):
    %k2 = sub %j, %one;
    jump ^loop(%k2, %q, %r, %p)
  ^out(%x: i64):
    return %x
}
";
    for n in 0..9u64 {
        let run = common::run_source("rotate.mir", src, "main", &[n]).expect("runs");
        // After n rotations, the first value is the one that started at index n mod 3.
        assert_eq!(result(&run), vec![[1, 2, 3][(n % 3) as usize]], "n = {n}");
    }
}

/// A branch to a block more than 32767 words away. The 16-bit jump field cannot reach it, so the
/// jump is widened.
#[test]
fn branch_over_a_long_block() {
    const N: usize = 40_000;
    let mut src = String::from(
        "module long_jump
entry main main
fn main(%c: i64) -> (i64) {
  ^entry():
    %one = const i64 1;
    %seven = const i64 7;
    branch %c, ^small(), ^big()
  ^big():
    %v0 = const i64 0;
",
    );
    for i in 1..=N {
        src.push_str(&format!("    %v{i} = add %v{}, %one;\n", i - 1));
    }
    src.push_str(&format!("    jump ^out(%v{N})\n"));
    src.push_str(
        "  ^small():
    jump ^out(%seven)
  ^out(%r: i64):
    return %r
}
",
    );
    let big = common::run_source("long_jump.mir", &src, "main", &[0]).expect("runs");
    assert_eq!(result(&big), vec![N as u64]);
    let small = common::run_source("long_jump.mir", &src, "main", &[1]).expect("runs");
    assert_eq!(result(&small), vec![7]);
}

/// Deep non-tail recursion: each frame returns one more than the next.
#[test]
fn deep_recursion() {
    let src = "module deep
entry main main
fn down(%n: i64) -> (i64) {
  ^entry():
    %zero = const i64 0;
    %one = const i64 1;
    %done = eq %n, %zero;
    branch %done, ^base(), ^rec(%n)
  ^base():
    return %zero
  ^rec(%m: i64):
    %m1 = sub %m, %one;
    %r = call down(%m1) !pure;
    %s = add %r, %one;
    return %s
}
fn main(%n: i64) -> (i64) {
  ^entry():
    %r = call down(%n) !pure;
    return %r
}
";
    let run = common::run_source("deep.mir", src, "main", &[20_000]).expect("runs");
    assert_eq!(result(&run), vec![20_000]);
}

/// Overflow reports a flag next to the wrapped value.
#[test]
fn overflow_flag() {
    let src = "module ovf
entry main main
fn main(%a: i64, %b: i64) -> (i64) {
  ^entry():
    %v, %f = ovf add %a, %b;
    return %f
}
";
    let max = i64::MAX as u64;
    let flag = |a: u64, b: u64| {
        let run = common::run_source("ovf.mir", src, "main", &[a, b]).expect("runs");
        result(&run)[0]
    };
    assert_eq!(flag(max, 1), 1);
    assert_eq!(flag(1, 2), 0);
}

/// Narrow stores truncate, and a signed narrow load sign-extends.
#[test]
fn narrow_access() {
    let src = "module narrow
entry main main
fn main() -> (i64) {
  $buf: 8, 8;
  ^entry():
    %p = slot $buf;
    %v = const i64 511;
    store u8 %p+1, %v;
    %r = load i8 %p+1;
    return %r
}
";
    // 511 is 0x1ff; the stored byte is 0xff, which is -1 as a signed byte.
    let run = common::run_source("narrow.mir", src, "main", &[]).expect("runs");
    assert_eq!(result(&run), vec![(-1i64) as u64]);
}

/// Floats: 1.5 + 2.5 is 4.0, whose bits are 0x4010000000000000.
#[test]
fn float_addition_bits() {
    let src = "module floats
entry main main
fn main() -> (i64) {
  ^entry():
    %a = const f64 1.5;
    %b = const f64 2.5;
    %c = fadd %a, %b;
    %r = fbits %c;
    return %r
}
";
    let run = common::run_source("floats.mir", src, "main", &[]).expect("runs");
    assert_eq!(result(&run), vec![0x4010_0000_0000_0000]);
}

/// A constant beyond the immediate range is loaded from the constant pool.
#[test]
fn wide_constant() {
    let src = "module wide
entry main main
fn main() -> (i64) {
  ^entry():
    %k = const i64 1234567890123;
    return %k
}
";
    let run = common::run_source("wide.mir", src, "main", &[]).expect("runs");
    assert_eq!(result(&run), vec![1_234_567_890_123]);
}

/// A function with `params` parameters and nothing else. Its frame needs the parameters, four
/// scratch registers, and a window as wide as the parameters.
fn wide_frame(params: usize) -> String {
    let mut src = String::from("module frame\nfn main(");
    for k in 0..params {
        if k > 0 {
            src.push_str(", ");
        }
        src.push_str(&format!("%a{k}: i64"));
    }
    src.push_str(") -> (i64) {\n  ^entry():\n    %z = const i64 0;\n    return %z\n}\n");
    src
}

/// The frame must hold the parameters, four scratch registers and a window: `2 * params + 4`
/// registers, within 256. A function with 120 parameters (244 registers) verifies; with 130
/// (264 registers) it is rejected as a frame error.
#[test]
fn frame_size_is_checked() {
    let fits = verify(parse("frame.mir", &wide_frame(120)).expect("parses"));
    assert!(fits.is_ok(), "{:?}", fits.err());
    let error = verify(parse("frame.mir", &wide_frame(130)).expect("parses"))
        .expect_err("the frame is too large");
    assert_eq!(error.code, Code::Frame, "{error}");
}
