//! Tests for MIR parallel subterm discovery (`par_analyze`).

use iona_mir::opt::par_analyze::{ParPolicy, find_pairs, find_pairs_with_policy};
use iona_mir::{parse, verify};

fn parse_fn(src: &str, name: &str) -> (iona_mir::model::Module, usize) {
    let module = parse("par_test.mir", src).expect("parse");
    let verified = verify(module).expect("verify");
    let idx = verified
        .module
        .functions
        .iter()
        .position(|f| verified.module.name(f.name) == name)
        .expect("function exists");
    (verified.module, idx)
}

#[test]
fn finds_independent_pure_calls() {
    let src = "\
module par_ok
entry main main
fn work(%n: i64) -> (i64) {
  ^entry():
    return %n
}
fn main(%a: i64, %b: i64) -> (i64) {
  ^entry():
    %l = call work(%a) !pure;
    %r = call work(%b) !pure;
    %s = add %l, %r;
    return %s
}
";
    let (m, idx) = parse_fn(src, "main");
    let pairs = find_pairs(&m.functions[idx]);
    assert_eq!(pairs.len(), 1);
}

#[test]
fn rejects_data_dependent_calls() {
    let src = "\
module par_dep
entry main main
fn work(%n: i64) -> (i64) {
  ^entry():
    return %n
}
fn main(%a: i64) -> (i64) {
  ^entry():
    %l = call work(%a) !pure;
    %t = const i64 1;
    %u = add %l, %t;
    %r = call work(%u) !pure;
    return %r
}
";
    let (m, idx) = parse_fn(src, "main");
    let pairs = find_pairs(&m.functions[idx]);
    assert!(pairs.is_empty());
}

#[test]
fn rejects_host_effect_and_barriers() {
    let src = "\
module par_host
entry main main
fn work(%n: i64) -> (i64) {
  ^entry():
    return %n
}
fn main(%a: i64, %b: i64) -> (i64) {
  ^entry():
    %l = call work(%a) !host;
    %r = call work(%b) !pure;
    %s = add %l, %r;
    return %s
}
";
    let (m, idx) = parse_fn(src, "main");
    let pairs = find_pairs(&m.functions[idx]);
    assert!(pairs.is_empty());
}

#[test]
fn respects_policy_opt_outs() {
    let src = "\
module par_pol
entry main main
fn work(%n: i64) -> (i64) {
  ^entry():
    return %n
}
fn main(%a: i64, %b: i64) -> (i64) {
  ^entry():
    %l = call work(%a) !pure;
    %r = call work(%b) !pure;
    %s = add %l, %r;
    return %s
}
";
    let (m, idx) = parse_fn(src, "main");
    let f = &m.functions[idx];

    for policy in [
        ParPolicy {
            fn_forbids_parallel: true,
            ..ParPolicy::default()
        },
        ParPolicy {
            callee_is_opaque: true,
            ..ParPolicy::default()
        },
        ParPolicy {
            touches_secret: true,
            ..ParPolicy::default()
        },
        ParPolicy {
            meets_cost_threshold: false,
            ..ParPolicy::default()
        },
    ] {
        assert!(find_pairs_with_policy(f, |_, _, _| policy).is_empty());
    }
}
