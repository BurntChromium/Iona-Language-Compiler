//! Differential tests for the MIR optimizer: `O0` and `O1` (with post-pass verification) must
//! agree on observable VM outcomes.

use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_mir::opt::{self, OptLevel, OptSettings};
use iona_mir::{emit, parse, verify};
use iona_vm::{Limits, Outcome, load, run};

fn run_with_level(src: &str, entry: &str, args: &[u64], level: OptLevel) -> Outcome {
    let module = parse("opt_test.mir", src).expect("parse");
    let verified = verify(module).expect("verify before opt");
    let settings = OptSettings {
        level,
        verify: true,
        only: None,
    };
    let optimized = opt::run(verified.module, &settings).expect("opt + verify");
    let verified_after = verify(optimized).expect("verify after opt");
    let unit = emit(verified_after).expect("emit");
    let bytes = encode(&unit);
    let unit = decode(&bytes).expect("decode");
    let verified_unit = verify_unit(unit).expect("bytecode verify");
    let program = load(verified_unit.unit).expect("load");
    run(&program, entry, args, &Limits::default())
        .expect("run")
        .outcome
}

fn assert_same(src: &str, entry: &str, args: &[u64], expected: Vec<u64>) {
    let o0 = run_with_level(src, entry, args, OptLevel::O0);
    let o1 = run_with_level(src, entry, args, OptLevel::O1);
    assert_eq!(o0, Outcome::Returned(expected.clone()), "O0 mismatch");
    assert_eq!(o1, Outcome::Returned(expected), "O1 mismatch");
}

#[test]
fn constant_fold_and_dead_pure_ops_agree() {
    let src = "\
module fold
entry main main
fn main() -> (i64) {
  ^entry():
    %a = const i64 20;
    %b = const i64 22;
    %dead = mul %a, %b;
    %c = add %a, %b;
    %neg = neg %c;
    %d = neg %neg;
    return %d
}
";
    assert_same(src, "main", &[], vec![42]);
}

#[test]
fn self_tail_call_loop_agrees() {
    let src = "\
module sum
entry sum sum
fn sum(%n: i64, %acc: i64) -> (i64) {
  ^entry():
    %zero = const i64 0;
    %done = eq %n, %zero;
    branch %done, ^base(%acc), ^step(%n, %acc)
  ^base(%r: i64):
    return %r
  ^step(%m: i64, %a: i64):
    %one = const i64 1;
    %n2 = sub %m, %one;
    %acc2 = add %a, %m;
    tail sum(%n2, %acc2)
}
";
    assert_same(src, "sum", &[100, 0], vec![5050]);
}

#[test]
fn branch_fold_agrees() {
    let src = "\
module brfold
entry main main
fn main() -> (i64) {
  ^entry():
    %t = const i64 1;
    branch %t, ^yes(), ^no()
  ^yes():
    %x = const i64 7;
    return %x
  ^no():
    %y = const i64 9;
    return %y
}
";
    assert_same(src, "main", &[], vec![7]);
}

#[test]
fn slot_promote_agrees() {
    let src = "\
module slotp
entry main main
fn main() -> (i64) {
  $s: 8, 8;
  ^entry():
    %p = slot $s;
    %a = const i64 19;
    store 64 %p+0, %a;
    %b: i64 = load 64 %p+0;
    %c = const i64 23;
    %d = add %b, %c;
    store 64 %p+0, %d;
    %e: i64 = load 64 %p+0;
    return %e
}
";
    assert_same(src, "main", &[], vec![42]);
}
