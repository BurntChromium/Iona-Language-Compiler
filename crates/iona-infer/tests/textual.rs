//! Tests of what inference says about a textual program: its types, its reference and mode rules,
//! its exhaustiveness and its `main`. Each program is read by the textual reader and typed by
//! inference, through the one function every caller uses for `.core`.

use iona_base::{Diagnostic, SourceMap};
use iona_core::Read;
use iona_infer::read_textual;

fn read_text(text: &str) -> Read {
    let mut map = SourceMap::new();
    let file = map.add("test.core", text).unwrap();
    read_textual(&mut map, &[file])
}

fn codes(out: &Read) -> Vec<&'static str> {
    out.diagnostics.iter().map(|d| d.code.name()).collect()
}

fn first(out: &Read) -> &Diagnostic {
    &out.diagnostics[0]
}

fn assert_clean(text: &str) -> Read {
    let out = read_text(text);
    assert!(out.diagnostics.is_empty(), "{:?}", codes(&out));
    assert!(out.program.main.is_some());
    out
}

#[test]
fn main_with_parameters_is_a_wrong_argument_count() {
    let out = read_text("(fn main ((x Int)) Int (move x))");
    assert_eq!(codes(&out), ["wrong-argument-count"]);
}

#[test]
fn a_result_of_the_wrong_type_is_a_mismatch() {
    let out = read_text("(fn main () Int (new True))");
    assert_eq!(codes(&out), ["type-mismatch"]);
}

#[test]
fn an_argument_of_the_wrong_type_points_at_the_parameter() {
    // The parameter is declared in this file, so its label is shown.
    let out = read_text(
        "(data Pair (P (a Int) (b Int)))\n\
         (fn take ((n Int)) Int 0)\n\
         (fn main () Int (call take (new P 1 2)))",
    );
    assert_eq!(codes(&out), ["type-mismatch"]);
    assert_eq!(first(&out).secondary.len(), 1);
}

#[test]
fn a_reference_argument_must_be_a_reference() {
    let out = read_text(
        "(data Box (B (v Int)))\n\
         (fn get ((r (ref view Box))) Int 0)\n\
         (fn main () Int (let (bind b Box) (new B 1) (call get (copy b))))",
    );
    assert_eq!(codes(&out), ["type-mismatch"]);
}

#[test]
fn a_view_of_an_owned_value_is_a_reference_argument() {
    assert_clean(
        "(data Box (B (v Int)))\n\
         (fn get ((r (ref view Box))) Int 0)\n\
         (fn main () Int (let (bind b Box) (new B 1) (call get (view b))))",
    );
}

#[test]
fn a_move_out_of_a_reference_field_is_left_to_ownership() {
    // The reader types the move as the field; the ownership checker rejects it.
    assert_clean(
        "(data Box (B (v Int)))\n\
         (fn f ((r (ref view Box))) Int (move r.v))\n\
         (fn main () Int 0)",
    );
}

#[test]
fn a_copy_through_a_reference_field_is_accepted() {
    assert_clean(
        "(data Box (B (v Int)))\n\
         (fn f ((r (ref view Box))) Int (copy r.v))\n\
         (fn main () Int 0)",
    );
}

#[test]
fn a_match_arm_type_disagreement_is_reported() {
    let out = read_text(
        "(data Pick (A) (B))\n\
         (fn main () Int (let (bind p Pick) (new A) (match (move p) ((A) 1) ((B) (new A)))))",
    );
    assert_eq!(codes(&out), ["type-mismatch"]);
}

#[test]
fn an_error_in_one_function_does_not_stop_the_others() {
    let out = read_text(
        "(fn bad () Int (new True))\n\
         (fn also () Int (move nothing))\n\
         (fn main () Int 0)",
    );
    let mut got = codes(&out);
    got.sort_unstable();
    assert_eq!(got, ["type-mismatch", "unknown-name"]);
}

#[test]
fn a_nested_match_that_covers_every_value_is_accepted() {
    let out = read_text(
        "(data Opt (None) (Some (v Opt)))\n\
         (fn main () Int 0)\n\
         (fn f ((o Opt)) Int (match (move o) ((Some (None)) 1) ((Some (Some (bind x Opt))) 2) ((None) 0)))",
    );
    assert!(out.diagnostics.is_empty(), "{:?}", codes(&out));
}

#[test]
fn a_nested_gap_is_reported_as_a_non_exhaustive_match() {
    let out = read_text(
        "(data Opt (None) (Some (v Opt)))\n\
         (fn main () Int 0)\n\
         (fn f ((o Opt)) Int (match (move o) ((Some (None)) 1) ((None) 0)))",
    );
    assert_eq!(codes(&out), ["non-exhaustive-match"]);
}

#[test]
fn a_let_with_a_refutable_pattern_is_reported() {
    let out = read_text(
        "(data Opt (None) (Some (v Int)))\n\
         (fn main () Int 0)\n\
         (fn f () Int (let (Some (bind x Int)) (new Some 1) (copy x)))",
    );
    assert_eq!(codes(&out), ["refutable-let"]);
}
