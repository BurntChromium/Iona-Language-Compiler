//! Effect rows of bodies: each function's row is inferred per strongly connected component, and a
//! function that declares its row is checked against it.
//!
//! Labels come from body-less definitions, which only the standard library may declare, so these
//! tests give a leaf definition its row through the program, and read the rest as textual core.
//! Each error is checked by its code and by the line of its call.

use iona_base::{Diagnostic, SourceMap};
use iona_core::{Atom, AtomId, Declared, DefKind, EffectRow, Effects, Program};
use iona_infer::infer;

/// Reads a textual program, lets `setup` change it, and infers it. Returns the errors as each
/// code and the line of its primary label.
fn errors(text: &str, setup: impl FnOnce(&mut Program)) -> Vec<(&'static str, u32)> {
    let mut map = SourceMap::new();
    let file = map.add("effects.core", text).unwrap();
    let mut read = iona_core::read(&mut map, &[file]);
    assert!(read.diagnostics.is_empty(), "{:?}", read.diagnostics);
    setup(&mut read.program);
    let diagnostics: Vec<Diagnostic> = infer(&mut read.program);
    diagnostics
        .iter()
        .map(|d| {
            let label = d
                .primary
                .as_ref()
                .expect("an effect error has a primary label");
            let line = map.line_col(label.span.file, label.span.start).line;
            (d.code.name(), line)
        })
        .collect()
}

fn def(program: &Program, name: &str) -> usize {
    program
        .defs
        .iter()
        .position(|d| d.name == name)
        .unwrap_or_else(|| panic!("no definition named {name}"))
}

/// Interns a label `resource.op`, or `resource.*` for `*`.
fn label(program: &mut Program, resource: &str, op: &str) -> AtomId {
    let resource = program.symbol(resource);
    let op = (op != "*").then(|| program.symbol(op));
    program.intern_atom(Atom {
        resource,
        op,
        index: None,
    })
}

/// Makes `name` a body-less definition that performs the given labels.
fn leaf(program: &mut Program, name: &str, labels: &[(&str, &str)]) {
    let ids: Vec<AtomId> = labels
        .iter()
        .map(|&(resource, op)| label(program, resource, op))
        .collect();
    let row = EffectRow::from_atoms(ids);
    let at = def(program, name);
    if let DefKind::Fn { body, .. } = &mut program.defs[at].kind {
        *body = None;
    }
    program.defs[at].effects = Effects {
        declared: Declared::Written(row.clone()),
        row,
    };
}

fn declare(program: &mut Program, name: &str, declared: Declared) {
    let at = def(program, name);
    program.defs[at].effects.declared = declared;
}

fn written(program: &mut Program, labels: &[(&str, &str)]) -> Declared {
    let ids: Vec<AtomId> = labels
        .iter()
        .map(|&(resource, op)| label(program, resource, op))
        .collect();
    Declared::Written(EffectRow::from_atoms(ids))
}

const CHAIN: &str = "(fn leaf () Int 0)\n\
     (fn mid () Int (call leaf))\n\
     (fn top () Int (call mid))\n\
     (fn main () Int (call top))";

#[test]
fn a_call_that_brings_an_effect_is_reported_in_each_function_that_does_not_declare_it() {
    // Nothing declares a row, so each of the three callers reports its call.
    let found = errors(CHAIN, |p| leaf(p, "leaf", &[("fs", "read")]));
    assert_eq!(
        found,
        [
            ("undeclared-effect", 2),
            ("undeclared-effect", 3),
            ("undeclared-effect", 4),
        ]
    );
}

#[test]
fn a_declared_row_that_allows_the_label_accepts_the_call() {
    let found = errors(CHAIN, |p| {
        leaf(p, "leaf", &[("fs", "read")]);
        let row = written(p, &[("fs", "*")]);
        declare(p, "mid", row);
    });
    // `mid` allows `fs.*`; `top` and `main` declare nothing and so report their calls.
    assert_eq!(found, [("undeclared-effect", 3), ("undeclared-effect", 4)]);
}

#[test]
fn an_inferred_row_is_never_checked_and_passes_its_effects_on() {
    let found = errors(CHAIN, |p| {
        leaf(p, "leaf", &[("fs", "read")]);
        declare(p, "mid", Declared::Inferred);
        declare(p, "top", Declared::Inferred);
    });
    // `mid` and `top` infer `fs.read`, so only `main`, which declares nothing, reports.
    assert_eq!(found, [("undeclared-effect", 4)]);
}

#[test]
fn a_declared_label_with_an_index_does_not_allow_the_label_without_one() {
    // `fs.read` without an index allows every index, so it covers `fs.read["x"]`; the reverse
    // does not hold. Here the leaf performs the unrestricted label and `mid` declares an indexed
    // one, which does not allow it.
    let found = errors(CHAIN, |p| {
        leaf(p, "leaf", &[("fs", "read")]);
        let ids = [label_indexed(p, "fs", "read", "/tmp")];
        let row = EffectRow::from_atoms(ids.to_vec());
        declare(p, "mid", Declared::Written(row));
        declare(p, "top", Declared::Inferred);
    });
    assert_eq!(found, [("undeclared-effect", 2), ("undeclared-effect", 4)]);
}

fn label_indexed(program: &mut Program, resource: &str, op: &str, index: &str) -> AtomId {
    let resource = program.symbol(resource);
    let op = Some(program.symbol(op));
    program.intern_atom(Atom {
        resource,
        op,
        index: Some(index.to_string()),
    })
}

#[test]
fn a_component_shares_one_row_and_each_member_reports_the_call_that_brings_it() {
    // `a` and `b` call each other; `b` also calls the leaf, through `pick`, which takes the leaf's
    // result first. Both members perform `fs.read`, `b` through its own call and `a` through `b`.
    let text = "(fn leaf () Int 0)\n\
         (fn pick ((x Int) (y Int)) Int (move x))\n\
         (fn b () Int (call pick (call leaf) (call a)))\n\
         (fn a () Int (call b))\n\
         (fn main () Int (call a))";
    let found = errors(text, |p| leaf(p, "leaf", &[("fs", "read")]));
    // `b` reports at the call of `leaf` (line 3), the first call that brings the label; `a`
    // reports at its call of `b` (line 4); `main` reports at its call of `a` (line 5).
    assert_eq!(
        found,
        [
            ("undeclared-effect", 3),
            ("undeclared-effect", 4),
            ("undeclared-effect", 5),
        ]
    );
}

/// A chain of `n` functions, each calling the next, with the last calling a leaf that performs
/// `fs.read`, and `main` calling the first: every caller declares nothing, so each reports its call once.
#[test]
fn a_long_call_chain_is_inferred_and_each_caller_reports_once() {
    let n = 3000;
    let mut text = String::from("(fn leaf () Int 0)\n");
    for i in 0..n {
        let callee = if i + 1 == n {
            "leaf".to_string()
        } else {
            format!("f{}", i + 1)
        };
        text.push_str(&format!("(fn f{i} () Int (call {callee}))\n"));
    }
    text.push_str(&format!("(fn main () Int (call f0))\n"));
    let found = errors(&text, |p| leaf(p, "leaf", &[("fs", "read")]));
    // One report per caller, and `main`'s is the last.
    assert_eq!(found.len(), n + 1);
    assert!(found.iter().all(|&(code, _)| code == "undeclared-effect"));
}

/// A recursive group of `n` functions, each calling the next and the first calling `leaf`, all
/// declaring nothing. The group is one component, so it reports once per member: the one that
/// calls `leaf` at that call, and each other at its call of the next member.
#[test]
fn a_large_recursive_group_is_one_component_with_one_row() {
    let n = 3000;
    let mut text = String::from("(fn leaf () Int 0)\n(fn pick ((x Int) (y Int)) Int (move x))\n");
    for i in 0..n {
        let next = format!("g{}", (i + 1) % n);
        let body = if i == 0 {
            format!("(call pick (call leaf) (call {next}))")
        } else {
            format!("(call {next})")
        };
        text.push_str(&format!("(fn g{i} () Int {body})\n"));
    }
    text.push_str("(fn main () Int (call g0))\n");
    let found = errors(&text, |p| leaf(p, "leaf", &[("fs", "read")]));
    // One report per member of the group, and `main`'s call of the group.
    assert_eq!(found.len(), n + 1);
}
