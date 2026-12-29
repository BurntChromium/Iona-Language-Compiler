use std::collections::HashSet;

use iona_bc::insn::Insn;
use iona_bc::op::Op;
use iona_bc::unit::{Entry, Function, Intrinsic, Layout, Unit};
use iona_vm::{
    HOT_PATHS, HotPathConfig, HotPathId, Limits, Outcome, load, run, run_with_hot_paths,
};

#[test]
fn registry_round_trips_and_has_unique_names() {
    let mut names = HashSet::new();
    for info in HOT_PATHS {
        assert!(names.insert(info.name), "duplicate hot path {}", info.name);
        assert_eq!(HotPathId::from_name(info.name), Some(info.id));
        assert_eq!(HotPathId::from_runtime(info.runtime), Some(info.id));
        assert_eq!(info.id.info().name, info.name);
    }

    let only = HotPathConfig::only(&[HotPathId::U64FoldMul, HotPathId::BufPush]);
    assert!(only.is_enabled(HotPathId::U64FoldMul));
    assert!(only.is_enabled(HotPathId::BufPush));
    assert!(!only.is_enabled(HotPathId::BufAt));
    assert!(!only.is_enabled(HotPathId::IntAdd));

    let toggled = only.with_enabled(HotPathId::BufPush, false);
    assert!(!toggled.is_enabled(HotPathId::BufPush));
    assert!(toggled.is_enabled(HotPathId::U64FoldMul));

    let disabled = HotPathConfig::all_disabled();
    for info in HOT_PATHS {
        assert!(!disabled.is_enabled(info.id));
        assert!(HotPathConfig::all_enabled().is_enabled(info.id));
    }
}

#[test]
fn fold_mul_and_buffer_hot_paths_match_slow_path() {
    let mut unit = Unit {
        module: "hotpath_test".into(),
        ..Unit::default()
    };
    unit.layouts.push(Layout {
        size: 24,
        align: 8,
        name: "buf".into(),
        pointers: Vec::new(),
    });
    // Intrinsics: 0=u64_fold_mul, 1=buf_new, 2=buf_push, 3=buf_at
    unit.intrinsics
        .push(Intrinsic::new("u64_fold_mul".into(), 0));
    unit.intrinsics.push(Intrinsic::new("buf_new".into(), 0));
    unit.intrinsics.push(Intrinsic::new("buf_push".into(), 0));
    unit.intrinsics.push(Intrinsic::new("buf_at".into(), 0));

    // params: r0=x, r1=y, r2=cap(1), r3=width(8), r4=idx0(0), r5=idx1(1)
    let code = vec![
        // r6 = x, r7 = y; r6 = u64_fold_mul(r6, r7)
        Insn::new(Op::Mov, 6, 0, 0),
        Insn::new(Op::Mov, 7, 1, 0),
        Insn::new(Op::Intr, 6, 0, 0),
        // r8 = buf_new(cap=r2, width=r3)
        Insn::new(Op::Mov, 8, 2, 0),
        Insn::new(Op::Mov, 9, 3, 0),
        Insn::new(Op::Intr, 8, 0, 1),
        // buf_push(r8, r6) -> r10 (ok=1)
        Insn::new(Op::Mov, 10, 8, 0),
        Insn::new(Op::Mov, 11, 6, 0),
        Insn::new(Op::Intr, 10, 0, 2),
        // buf_push(r8, r6) again when full -> r12 (ok=0)
        Insn::new(Op::Mov, 12, 8, 0),
        Insn::new(Op::Mov, 13, 6, 0),
        Insn::new(Op::Intr, 12, 0, 2),
        // buf_at(r8, 0) -> r14 (ok=1)
        Insn::new(Op::Mov, 14, 8, 0),
        Insn::new(Op::Mov, 15, 4, 0),
        Insn::new(Op::Intr, 14, 0, 3),
        // buf_at(r8, 1) -> r16 (ok=0)
        Insn::new(Op::Mov, 16, 8, 0),
        Insn::new(Op::Mov, 17, 5, 0),
        Insn::new(Op::Intr, 16, 0, 3),
        // free buffer
        Insn::new(Op::Free, 8, 0, 0),
        // return (fold_mul, push1_ok, push2_ok, at0_ok, at1_ok)
        Insn::new(Op::Mov, 0, 6, 0),
        Insn::new(Op::Mov, 1, 10, 0),
        Insn::new(Op::Mov, 2, 12, 0),
        Insn::new(Op::Mov, 3, 14, 0),
        Insn::new(Op::Mov, 4, 16, 0),
        Insn::new(Op::Ret, 0, 5, 0),
    ];
    let mut encoded_code = Vec::new();
    for insn in &code {
        iona_bc::insn::encode_insn(insn, &mut encoded_code).expect("encode");
    }
    unit.functions.push(Function {
        name: "main".into(),
        params: 6,
        results: 5,
        regs: 18,
        slots: Vec::new(),
        code: encoded_code,
    });
    unit.entries.push(Entry {
        name: "main".into(),
        function: 0,
        result: None,
        atoms: Vec::new(),
    });

    let program = load(unit).expect("load");
    let limits = Limits::default();
    let args = [
        0x9e37_79b9_7f4a_7c15u64,
        0xbf58_476d_1ce4_e5b9u64,
        1,
        8,
        0,
        1,
    ];

    let fast = run(&program, "main", &args, &limits).expect("run fast");
    let slow = run_with_hot_paths(
        &program,
        "main",
        &args,
        &limits,
        HotPathConfig::all_disabled(),
    )
    .expect("run slow");
    let partial = run_with_hot_paths(
        &program,
        "main",
        &args,
        &limits,
        HotPathConfig::only(&[HotPathId::BufPush, HotPathId::U64FoldMul]),
    )
    .expect("run partial");

    assert_eq!(fast.outcome, slow.outcome);
    assert_eq!(fast.outcome, partial.outcome);
    assert!(fast.leaks.is_empty());
    assert!(slow.leaks.is_empty());

    let expected_fold = {
        let p = u128::from(args[0]) * u128::from(args[1]);
        (p as u64) ^ ((p >> 64) as u64)
    };
    assert!(
        matches!(fast.outcome, Outcome::Returned(ref v) if v == &[expected_fold, 1, 0, 1, 0]),
        "unexpected outcome: {:?}",
        fast.outcome
    );
}
