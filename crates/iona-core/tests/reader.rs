//! Tests of the reader: which diagnostics each program gets, and that deep inputs are read
//! without recursion.

use iona_base::{Diagnostic, SourceMap};
use iona_core::{Lang, Read, read};

fn read_text(text: &str) -> Read {
    let mut map = SourceMap::new();
    let file = map.add("test.core", text).unwrap();
    read(&mut map, &[file])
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
fn a_program_with_main_reads_cleanly() {
    assert_clean("(fn main () Int (call add 1 (call mul 2 3)))");
}

#[test]
fn a_missing_main_is_reported_without_a_location() {
    let out = read_text("(fn f () Int 1)");
    assert_eq!(codes(&out), ["unknown-name"]);
    assert!(first(&out).primary.is_none());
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
fn an_unknown_local_is_reported() {
    let out = read_text("(fn main () Int (move x))");
    assert_eq!(codes(&out), ["unknown-name"]);
}

#[test]
fn an_unknown_function_is_reported() {
    let out = read_text("(fn main () Int (call nope 1))");
    assert_eq!(codes(&out), ["unknown-name"]);
}

#[test]
fn a_duplicate_function_is_reported_once() {
    let out = read_text("(fn f () Int 1)\n(fn f () Int 2)\n(fn main () Int (call f))");
    assert_eq!(codes(&out), ["duplicate-name"]);
}

#[test]
fn a_duplicate_declaration_of_a_built_in_type_is_reported() {
    let out = read_text("(data Int (A))\n(fn main () Int 1)");
    assert_eq!(codes(&out), ["duplicate-name"]);
}

#[test]
fn a_wrong_argument_count_is_one_diagnostic() {
    let out = read_text("(fn main () Int (call add 1))");
    assert_eq!(codes(&out), ["wrong-argument-count"]);
}

#[test]
fn an_argument_of_the_wrong_type_points_at_the_parameter() {
    let out =
        read_text("(data Pair (P (a Int) (b Int)))\n(fn main () Int (call add (new P 1 2) 3))");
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
fn a_pattern_binder_bound_twice_is_reported() {
    let out = read_text(
        "(data Pair (P (a Int) (b Int)))\n\
         (fn main () Int (let (bind p Pair) (new P 1 2) (let (P (bind x Int) (bind x Int)) (move p) (move x))))",
    );
    assert_eq!(codes(&out), ["duplicate-name"]);
}

#[test]
fn a_syntax_error_stops_the_file_and_only_that_error_is_reported() {
    let out = read_text("(fn f () Int (add 1 2)\n(fn main () Int (move zz))");
    assert_eq!(codes(&out), ["syntax-error"]);
}

#[test]
fn an_error_in_one_function_does_not_stop_the_others() {
    let out = read_text(
        "(fn bad () Int (new True))\n\
         (fn also () Int (move nothing))\n\
         (fn main () Int 0)",
    );
    assert_eq!(codes(&out), ["type-mismatch", "unknown-name"]);
}

#[test]
fn a_deeply_nested_expression_is_read_without_recursion() {
    let depth = 100_000;
    let mut text = String::from("(fn main () Int ");
    for _ in 0..depth {
        text.push_str("(call neg ");
    }
    text.push('1');
    for _ in 0..depth {
        text.push(')');
    }
    text.push(')');
    let out = assert_clean(&text);
    let body = match &out
        .program
        .defs
        .iter()
        .find(|d| d.name == "main")
        .unwrap()
        .kind
    {
        iona_core::DefKind::Fn {
            body: Some(body), ..
        } => body,
        _ => panic!("main has a body"),
    };
    // The body was read: the nested form is one value of the function, and it runs to its result.
    assert!(body.len() > depth as usize);
}

#[test]
fn a_deeply_nested_type_is_read_without_recursion() {
    let depth = 100_000;
    let mut text = String::from("(fn f ((r ");
    for _ in 0..depth {
        text.push_str("(ref view ");
    }
    text.push_str("Int");
    for _ in 0..depth {
        text.push(')');
    }
    text.push_str(")) Int 0)\n(fn main () Int 0)");
    let out = read_text(&text);
    assert!(out.diagnostics.is_empty(), "{:?}", codes(&out));
}

#[test]
fn a_deeply_nested_pattern_is_rejected_even_with_a_catch_all_arm() {
    let depth = 100_000;
    let mut pat = String::new();
    for _ in 0..depth {
        pat.push_str("(Some ");
    }
    pat.push('_');
    for _ in 0..depth {
        pat.push(')');
    }
    let text = format!(
        "(data Option (None) (Some (value Option)))\n\
         (fn main () Int 0)\n\
         (fn f ((o Option)) Int (match (move o) ({pat} 1) ((None) 0) (_ 2)))"
    );
    let out = read_text(&text);
    assert_eq!(codes(&out), ["match-too-complex"]);
}

#[test]
fn an_unknown_constructor_is_reported_once_and_does_not_cascade() {
    let out = read_text("(fn main () Int (call add (new Nope 1) 2))");
    assert_eq!(codes(&out), ["unknown-name"]);
}

#[test]
fn an_unknown_function_with_arguments_is_reported_once() {
    let out = read_text("(fn main () Int (call nope (new True) 2))");
    assert_eq!(codes(&out), ["unknown-name"]);
}

#[test]
fn a_disjoint_clause_between_reference_parameters_is_read() {
    let out = assert_clean(
        "(data Box (B (v Int)))\n\
         (fn both ((a (ref edit Box)) (b (ref edit Box))) Int (disjoint a b) 0)\n\
         (fn main () Int 0)",
    );
    let def = out.program.defs.iter().find(|d| d.name == "both").unwrap();
    match &def.kind {
        iona_core::DefKind::Fn { disjoint, body, .. } => {
            assert_eq!(disjoint.len(), 1);
            assert_eq!((disjoint[0].first, disjoint[0].second), (0, 1));
            assert!(body.is_some(), "the body is read after the clause");
        }
        _ => panic!("both is a function"),
    }
}

#[test]
fn a_disjoint_clause_naming_a_value_parameter_is_reported() {
    let out = read_text(
        "(fn both ((a (ref edit Int)) (n Int)) Int (disjoint a n) 0)\n\
         (fn main () Int 0)",
    );
    assert_eq!(codes(&out), ["type-mismatch"]);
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
fn a_pattern_nested_too_deep_to_check_asks_for_a_catch_all() {
    let depth = 1000;
    let mut pat = String::new();
    for _ in 0..depth {
        pat.push_str("(Some ");
    }
    pat.push('_');
    for _ in 0..depth {
        pat.push(')');
    }
    let text = format!(
        "(data Option (None) (Some (value Option)))\n\
         (fn main () Int 0)\n\
         (fn f ((o Option)) Int (match (move o) ({pat} 1) ((None) 0)))"
    );
    let out = read_text(&text);
    assert_eq!(codes(&out), ["match-too-complex"]);
}

/// The prelude declares every intrinsic of the table, so a declaration of one of them is a
/// redeclaration, which is reported with the signature check. Each of these is wrong in one way.
#[test]
fn an_intrinsic_declaration_is_checked_against_the_table() {
    let heap = read_text(
        "(data Opt (N) (S (v Int)))\n\
         (intrinsic eq ((a Opt) (b Opt)) Bool)\n\
         (fn main () Int 0)",
    );
    assert!(
        codes(&heap).contains(&"type-mismatch"),
        "{:?}",
        codes(&heap)
    );
    let arity = read_text("(intrinsic eq ((a Int)) Bool)\n(fn main () Int 0)");
    assert!(
        codes(&arity).contains(&"wrong-argument-count"),
        "{:?}",
        codes(&arity)
    );
    let result = read_text("(intrinsic eq ((a Int) (b Int)) Int)\n(fn main () Int 0)");
    assert!(
        codes(&result).contains(&"type-mismatch"),
        "{:?}",
        codes(&result)
    );
}

/// A match whose first arm nests `levels` constructors, with a catch-all second arm.
fn nested_some_match(levels: usize) -> String {
    let mut pat = String::new();
    for _ in 0..levels {
        pat.push_str("(Some ");
    }
    pat.push('_');
    for _ in 0..levels {
        pat.push(')');
    }
    format!(
        "(data Option (None) (Some (value Option)))\n\
         (fn main () Int 0)\n\
         (fn f ((o Option)) Int (match (move o) ({pat} 1) (_ 2)))"
    )
}

#[test]
fn a_pattern_nests_to_the_depth_limit_but_not_past_it() {
    use iona_base::limits::MAX_PATTERN_DEPTH;
    let at_limit = read_text(&nested_some_match(MAX_PATTERN_DEPTH));
    assert!(at_limit.diagnostics.is_empty(), "{:?}", codes(&at_limit));
    let past = read_text(&nested_some_match(MAX_PATTERN_DEPTH + 1));
    assert_eq!(codes(&past), ["match-too-complex"]);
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

#[test]
fn a_program_own_data_types_do_not_disturb_the_lang_items() {
    let out = assert_clean("(data Verdict (No) (Yes)) (fn main () Bool (new True))");
    assert_eq!(
        out.program.defs[out.program.lang.get(Lang::Bool).unwrap().index()].name,
        "Bool"
    );
    assert_eq!(
        out.program.defs[out.program.lang.get(Lang::Unit).unwrap().index()].name,
        "Unit"
    );
}

#[test]
fn a_lang_marker_in_a_program_is_a_diagnostic() {
    let out = read_text("(lang unit (data Mine (Mine))) (fn main () Int 1)");
    assert_eq!(codes(&out), ["lang-item"]);
}
