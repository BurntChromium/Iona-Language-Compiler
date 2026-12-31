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
fn switch_fold_agrees() {
    let src = "\
module swfold
entry main main
fn main() -> (i64) {
  ^entry():
    %s = const i64 2;
    switch %s [0: ^z(), 2: ^two()] default ^def()
  ^z():
    %a = const i64 1;
    return %a
  ^two():
    %b = const i64 42;
    return %b
  ^def():
    %c = const i64 9;
    return %c
}
";
    assert_same(src, "main", &[], vec![42]);
}

#[test]
fn cse_commutative_and_duplicate_agree() {
    let src = "\
module cse_t
entry main main
fn main(%x: i64, %y: i64) -> (i64) {
  ^entry():
    %a = add %x, %y;
    %b = add %y, %x;
    %c = mul %a, %b;
    %d = mul %b, %a;
    %e = add %c, %d;
    return %e
}
";
    assert_same(src, "main", &[3, 4], vec![98]);
}

#[test]
fn rc_cancel_pair_agrees() {
    let src = "\
module rcc
layout Box 8 8
entry main main
fn drop_box(%p: ptr) -> () {
  ^entry():
    return
}
fn main(%x: i64) -> (i64) {
  ^entry():
    %p = alloc Box;
    store 64 %p+0, %x;
    retain %p;
    %v: i64 = load 64 %p+0;
    release %p, drop_box;
    release %p, drop_box;
    return %v
}
";
    assert_same(src, "main", &[42], vec![42]);
}

#[test]
fn drop_reuse_same_block_agrees() {
    let src = "\
module drp
layout Box 8 8
entry main main
fn main(%x: i64, %y: i64) -> (i64) {
  ^entry():
    %p = alloc Box;
    store 64 %p+0, %x;
    %a: i64 = load 64 %p+0;
    free %p;
    %q = alloc Box;
    store 64 %q+0, %y;
    %b: i64 = load 64 %q+0;
    free %q;
    %r = add %a, %b;
    return %r
}
";
    assert_same(src, "main", &[19, 23], vec![42]);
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

fn run_stats_with_level(
    src: &str,
    entry: &str,
    args: &[u64],
    level: OptLevel,
) -> (Outcome, iona_vm::HeapStats) {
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
    let ran = run(&program, entry, args, &Limits::default()).expect("run");
    (ran.outcome, ran.heap)
}

#[test]
fn alloc_elide_removes_single_block_box() {
    let src = "\
module unbox1
layout Box 16 8
entry main main
fn main() -> (i64) {
  ^entry():
    %p = alloc Box;
    %tag = const i64 0;
    %val = const i64 42;
    store 64 %p+0, %tag;
    store 64 %p+8, %val;
    %out: i64 = load 64 %p+8;
    free %p;
    return %out
}
";
    let (o0, s0) = run_stats_with_level(src, "main", &[], OptLevel::O0);
    let (o1, s1) = run_stats_with_level(src, "main", &[], OptLevel::O1);
    assert_eq!(o0, Outcome::Returned(vec![42]));
    assert_eq!(o1, Outcome::Returned(vec![42]));
    assert_eq!(s0.allocations, 1);
    assert_eq!(s1.allocations, 0);
}

#[test]
fn alloc_elide_removes_multi_block_immutable_box_with_trivial_release() {
    let src = "\
module unbox_mb
layout Opt 16 8
entry main main
fn free_opt(%x: ptr) -> () {
  ^entry():
    return
}
fn main(%x: i64) -> (i64) {
  ^entry():
    %p = alloc Opt;
    %tag = const i64 0;
    store 64 %p+0, %tag;
    store 64 %p+8, %x;
    %t: i64 = load 64 %p+0;
    %zero = const i64 0;
    %is_some = eq %t, %zero;
    branch %is_some, ^some(), ^none()
  ^some():
    %v: i64 = load 64 %p+8;
    release %p, free_opt;
    return %v
  ^none():
    release %p, free_opt;
    %z = const i64 0;
    return %z
}
";
    let (o0, s0) = run_stats_with_level(src, "main", &[99], OptLevel::O0);
    let (o1, s1) = run_stats_with_level(src, "main", &[99], OptLevel::O1);
    assert_eq!(o0, Outcome::Returned(vec![99]));
    assert_eq!(o1, Outcome::Returned(vec![99]));
    assert_eq!(s0.allocations, 1);
    assert_eq!(s1.allocations, 0);
}

#[test]
fn alloc_elide_preserves_escaping_box() {
    let src = "\
module esc
layout Box 16 8
entry main main
fn main() -> (ptr) {
  ^entry():
    %p = alloc Box;
    %v = const i64 7;
    store 64 %p+0, %v;
    return %p
}
";
    let (o0, s0) = run_stats_with_level(src, "main", &[], OptLevel::O0);
    let (o1, s1) = run_stats_with_level(src, "main", &[], OptLevel::O1);
    assert!(matches!(o0, Outcome::Returned(_)));
    assert!(matches!(o1, Outcome::Returned(_)));
    assert_eq!(s0.allocations, 1);
    assert_eq!(s1.allocations, 1);
}

#[test]
fn join_unbox_removes_option_merge_box() {
    let src = "\
module jbox
layout Opt 16 8
entry main main
fn drop_opt(%x: ptr) -> () {
  ^entry():
    return
}
fn main(%flag: i64, %x: i64) -> (i64) {
  ^entry():
    branch %flag, ^some(), ^none()
  ^some():
    %p1 = alloc Opt;
    %t1 = const i64 0;
    store 64 %p1+0, %t1;
    store 64 %p1+8, %x;
    jump ^join(%p1)
  ^none():
    %p2 = alloc Opt;
    %t2 = const i64 1;
    store 64 %p2+0, %t2;
    jump ^join(%p2)
  ^join(%p: ptr):
    %tag: i64 = load 64 %p+0;
    %z = const i64 0;
    %is_some = eq %tag, %z;
    branch %is_some, ^use_some(), ^use_none()
  ^use_some():
    %v: i64 = load 64 %p+8;
    release %p, drop_opt;
    return %v
  ^use_none():
    release %p, drop_opt;
    %fallback = const i64 77;
    return %fallback
}
";
    let (o0_some, s0_some) = run_stats_with_level(src, "main", &[1, 42], OptLevel::O0);
    let (o1_some, s1_some) = run_stats_with_level(src, "main", &[1, 42], OptLevel::O1);
    assert_eq!(o0_some, Outcome::Returned(vec![42]));
    assert_eq!(o1_some, Outcome::Returned(vec![42]));
    assert_eq!(s0_some.allocations, 1);
    assert_eq!(s1_some.allocations, 0);

    let (o0_none, s0_none) = run_stats_with_level(src, "main", &[0, 42], OptLevel::O0);
    let (o1_none, s1_none) = run_stats_with_level(src, "main", &[0, 42], OptLevel::O1);
    assert_eq!(o0_none, Outcome::Returned(vec![77]));
    assert_eq!(o1_none, Outcome::Returned(vec![77]));
    assert_eq!(s0_none.allocations, 1);
    assert_eq!(s1_none.allocations, 0);
}

#[test]
fn inline_single_block_and_fold() {
    let src = "\
module inl1
entry main main
fn add_one(%x: i64) -> (i64) {
  ^entry():
    %one = const i64 1;
    %r = add %x, %one;
    return %r
}
fn main() -> (i64) {
  ^entry():
    %k = const i64 41;
    %out = call add_one(%k);
    return %out
}
";
    assert_same(src, "main", &[], vec![42]);
}

#[test]
fn inline_multi_block_enables_join_unbox() {
    let src = "\
module inl_mb
layout Opt 16 8
entry main main
fn drop_opt(%x: ptr) -> () {
  ^entry():
    return
}
fn maybe(%flag: i64, %x: i64) -> (ptr) {
  ^entry():
    branch %flag, ^some(), ^none()
  ^some():
    %p1 = alloc Opt;
    %t1 = const i64 0;
    store 64 %p1+0, %t1;
    store 64 %p1+8, %x;
    return %p1
  ^none():
    %p2 = alloc Opt;
    %t2 = const i64 1;
    store 64 %p2+0, %t2;
    return %p2
}
fn main(%flag: i64, %x: i64) -> (i64) {
  ^entry():
    %p = call maybe(%flag, %x);
    %tag: i64 = load 64 %p+0;
    %z = const i64 0;
    %ok = eq %tag, %z;
    branch %ok, ^use_some(), ^use_none()
  ^use_some():
    %v: i64 = load 64 %p+8;
    release %p, drop_opt;
    return %v
  ^use_none():
    release %p, drop_opt;
    %fb = const i64 77;
    return %fb
}
";
    let (o0_s, s0_s) = run_stats_with_level(src, "main", &[1, 42], OptLevel::O0);
    let (o1_s, s1_s) = run_stats_with_level(src, "main", &[1, 42], OptLevel::O1);
    assert_eq!(o0_s, Outcome::Returned(vec![42]));
    assert_eq!(o1_s, Outcome::Returned(vec![42]));
    assert_eq!(s0_s.allocations, 1);
    assert_eq!(s1_s.allocations, 0);

    let (o0_n, s0_n) = run_stats_with_level(src, "main", &[0, 42], OptLevel::O0);
    let (o1_n, s1_n) = run_stats_with_level(src, "main", &[0, 42], OptLevel::O1);
    assert_eq!(o0_n, Outcome::Returned(vec![77]));
    assert_eq!(o1_n, Outcome::Returned(vec![77]));
    assert_eq!(s0_n.allocations, 1);
    assert_eq!(s1_n.allocations, 0);
}

#[test]
fn slot_promote_multi_block_entry_immutable() {
    let src = "\
module mbslot
entry main main
fn main(%flag: i64, %x: i64) -> (i64) {
  $s: 8, 8;
  ^entry():
    %p = slot $s;
    store 64 %p+0, %x;
    branch %flag, ^a(), ^b()
  ^a():
    %va: i64 = load 64 %p+0;
    %one = const i64 1;
    %ra = add %va, %one;
    return %ra
  ^b():
    %vb: i64 = load 64 %p+0;
    %two = const i64 2;
    %rb = add %vb, %two;
    return %rb
}
";
    assert_same(src, "main", &[1, 41], vec![42]);
    assert_same(src, "main", &[0, 40], vec![42]);
}

#[test]
fn simplify_identity_copy_prop() {
    let src = "\
module idprop
entry main main
fn main(%x: i64) -> (i64) {
  ^entry():
    %z = const i64 0;
    %one = const i64 1;
    %a = add %x, %z;
    %b = mul %a, %one;
    %c = xor %b, %z;
    %d = sub %c, %c;
    %e = or %b, %d;
    return %e
}
";
    assert_same(src, "main", &[42], vec![42]);
}
