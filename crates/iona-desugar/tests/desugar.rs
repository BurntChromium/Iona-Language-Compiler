//! Desugaring of resolved programs. Each test gives one program in memory, desugars it, and checks
//! the observable result: the printed body of a function (each rule, and the order in which the
//! operands are evaluated), or the diagnostics with their code and position.

use std::io;
use std::path::Path;

use iona_base::SourceMap;
use iona_desugar::{Desugared, desugar, render_body};
use iona_resolve::resolve_entry;

/// A desugared program with the map that gives its positions.
struct Run {
    map: SourceMap,
    out: Desugared,
    resolve_errors: Vec<String>,
}

fn run(text: &str) -> Run {
    let mut map = SourceMap::new();
    let mut read = |path: &Path| -> io::Result<String> {
        if path.ends_with("main.iona") {
            Ok(text.to_string())
        } else {
            Err(io::Error::new(io::ErrorKind::NotFound, "no such file"))
        }
    };
    let res = resolve_entry(&mut map, Path::new("/src/main.iona"), &mut read);
    let resolve_errors = res
        .diagnostics
        .iter()
        .map(|d| format!("{} {}", d.code.name(), d.message))
        .collect();
    let out = desugar(&map, &res);
    Run {
        map,
        out,
        resolve_errors,
    }
}

/// The body of a function of a program that resolves and desugars cleanly, printed.
fn body(text: &str, name: &str) -> String {
    let r = run(text);
    assert!(
        r.resolve_errors.is_empty(),
        "resolve: {:?}",
        r.resolve_errors
    );
    assert_clean(&r);
    let body = r.out.body(name).expect("the function has a body");
    render_body(&r.out.program, body)
}

fn assert_clean(r: &Run) {
    assert!(r.out.bugs.is_empty(), "bugs: {:?}", r.out.bugs);
    assert!(r.out.diagnostics.is_empty(), "diagnostics: {:?}", codes(r));
}

/// Each diagnostic as `code line:column`, in the order reported.
fn codes(r: &Run) -> Vec<String> {
    r.out
        .diagnostics
        .iter()
        .map(|d| {
            let at = match &d.primary {
                Some(label) => {
                    let lc = r.map.line_col(label.span.file, label.span.start);
                    format!("{}:{}", lc.line, lc.column)
                }
                None => "-".to_string(),
            };
            format!("{} {at}", d.code.name())
        })
        .collect()
}

/// The diagnostics of a program that resolves, as `code line:column`.
fn diagnostics(text: &str) -> Vec<String> {
    let r = run(text);
    assert!(
        r.resolve_errors.is_empty(),
        "resolve: {:?}",
        r.resolve_errors
    );
    assert!(r.out.bugs.is_empty(), "bugs: {:?}", r.out.bugs);
    codes(&r)
}

const ADD: &str = "fn add (a : Int) (b : Int) -> Int = a + b\n";
const SHAPES: &str = "type Shape { | Circle Int | Rect { w : Int, h : Int } }\n";

// ----- Blocks, let, and if -----

#[test]
fn a_block_of_lets_nests_each_let_over_the_rest() {
    let text = "fn blk (a : Int) -> Int = {\n  let x = a\n  x + 1\n}\n";
    assert_eq!(
        body(text, "blk"),
        "(let [x#1] (let-intro) (local a#0) (pvar x#1) (call add (local x#1) (lit 1)))"
    );
}

#[test]
fn an_expression_before_another_item_is_a_sequence() {
    let text = "fn seq2 (a : Int) -> Int = {\n  a\n  2\n}\n";
    assert_eq!(body(text, "seq2"), "(seq (local a#0) (lit 2))");
}

#[test]
fn if_is_a_match_on_bool_with_true_then_false() {
    let text = "fn pick (b : Bool) -> Int = if b { 1 } else { 2 }\n";
    assert_eq!(
        body(text, "pick"),
        "(match 2 (local b#0) (arm [] (arm-intro) (pctor True) (lit 1)) \
         (arm [] (arm-intro) (pctor False) (lit 2)))"
    );
}

#[test]
fn if_without_else_is_unit_on_false() {
    let text = "fn one (b : Bool) -> () = if b { 1 }\n";
    assert_eq!(
        body(text, "one"),
        "(match 2 (local b#0) (arm [] (arm-intro) (pctor True) (lit 1)) \
         (arm [] (arm-intro) (pctor False) (construct Unit)))"
    );
}

#[test]
fn else_if_is_a_nested_match_in_the_false_arm() {
    let text = "fn tri (b : Bool) (c : Bool) -> Int = if b { 1 } else if c { 2 } else { 3 }\n";
    assert_eq!(
        body(text, "tri"),
        "(match 2 (local b#0) (arm [] (arm-intro) (pctor True) (lit 1)) \
         (arm [] (arm-intro) (pctor False) \
         (match 2 (local c#1) (arm [] (arm-intro) (pctor True) (lit 2)) \
         (arm [] (arm-intro) (pctor False) (lit 3)))))"
    );
}

// ----- Boolean operators and comparisons -----

#[test]
fn and_or_not_are_matches_and_bind_tighter_in_the_written_order() {
    let text = "fn both (a : Bool) (b : Bool) -> Bool = a and not b or b\n";
    assert_eq!(
        body(text, "both"),
        "(match 2 (match 2 (local a#0) \
         (arm [] (arm-intro) (pctor True) (match 2 (local b#1) \
         (arm [] (arm-intro) (pctor True) (construct False)) \
         (arm [] (arm-intro) (pctor False) (construct True)))) \
         (arm [] (arm-intro) (pctor False) (construct False))) \
         (arm [] (arm-intro) (pctor True) (construct True)) \
         (arm [] (arm-intro) (pctor False) (local b#1)))"
    );
}

#[test]
fn greater_than_is_not_less_or_equal_with_operands_in_order() {
    let text = "fn cmp (a : Int) (b : Int) -> Bool = a > b\n";
    assert_eq!(
        body(text, "cmp"),
        "(match 2 (call le (local a#0) (local b#1)) \
         (arm [] (arm-intro) (pctor True) (construct False)) \
         (arm [] (arm-intro) (pctor False) (construct True)))"
    );
}

#[test]
fn greater_or_equal_and_not_equal_negate_their_opposite_without_swapping() {
    let text = "fn ge (a : Int) (b : Int) -> Bool = a >= b\n\
                fn ne (a : Int) (b : Int) -> Bool = a != b\n";
    assert_eq!(
        body(text, "ge"),
        "(match 2 (call lt (local a#0) (local b#1)) \
         (arm [] (arm-intro) (pctor True) (construct False)) \
         (arm [] (arm-intro) (pctor False) (construct True)))"
    );
    assert_eq!(
        body(text, "ne"),
        "(match 2 (call eq (local a#0) (local b#1)) \
         (arm [] (arm-intro) (pctor True) (construct False)) \
         (arm [] (arm-intro) (pctor False) (construct True)))"
    );
}

#[test]
fn comparison_evaluates_its_left_operand_before_its_right() {
    let text = "fn id (x : Int) -> Int = x\n\
                fn cmp (a : Int) (b : Int) -> Bool = id(a) <= id(b)\n";
    assert_eq!(
        body(text, "cmp"),
        "(call le (call id (local a#0)) (call id (local b#1)))"
    );
}

#[test]
fn arithmetic_is_a_call_of_the_intrinsic() {
    let text = "fn f (a : Int) (b : Int) -> Int = a * b - a % b / 2\n";
    assert_eq!(
        body(text, "f"),
        "(call sub (call mul (local a#0) (local b#1)) \
         (call div (call rem (local a#0) (local b#1)) (lit 2)))"
    );
}

#[test]
fn a_negative_integer_literal_folds_and_negating_a_name_calls_neg() {
    let text = "fn n () -> Int = -3\nfn m (a : Int) -> Int = -a\n";
    assert_eq!(body(text, "n"), "(lit -3)");
    assert_eq!(body(text, "m"), "(call neg (local a#0))");
}

// ----- Pipes, calls and members -----

#[test]
fn a_pipe_puts_the_piped_value_first() {
    let text = format!("{ADD}fn twice (a : Int) -> Int = a |> add(a)\n");
    assert_eq!(body(&text, "twice"), "(call add (local a#0) (local a#0))");
}

#[test]
fn a_pipe_through_several_stages_is_nested_in_order() {
    let text = format!(
        "{ADD}fn mul (a : Int) (b : Int) -> Int = a * b\n\
         fn chain (a : Int) -> Int = a |> add(1) |> mul(2)\n"
    );
    assert_eq!(
        body(&text, "chain"),
        "(call mul (call add (local a#0) (lit 1)) (lit 2))"
    );
}

#[test]
fn a_method_call_is_a_method_node_over_its_receiver_and_arguments() {
    let text = "fn m (a : Int) -> Int = a.foo(1)\n";
    assert_eq!(body(text, "m"), "(method foo (local a#0) (lit 1))");
}

#[test]
fn a_field_read_is_a_member_node() {
    let text = format!("{SHAPES}fn w (s : Shape) -> Int = s.w\n");
    assert_eq!(body(&text, "w"), "(member w (local s#0))");
}

// ----- Records and constructors -----

#[test]
fn a_constructor_application_is_a_construct_node() {
    let text = format!("{SHAPES}fn c (a : Int) -> Shape = Circle a\n");
    assert_eq!(body(&text, "c"), "(construct Circle (local a#0))");
}

#[test]
fn a_record_literal_in_declared_order_needs_no_temporaries() {
    let text = format!("{SHAPES}fn mk (a : Int) -> Shape = Rect {{ w = a, h = 1 }}\n");
    assert_eq!(body(&text, "mk"), "(construct Rect (local a#0) (lit 1))");
}

#[test]
fn a_record_literal_out_of_order_binds_each_value_in_written_order() {
    let text = format!("{SHAPES}fn mk (a : Int) -> Shape = Rect {{ h = a, w = -3 }}\n");
    assert_eq!(
        body(&text, "mk"),
        "(let [#1] (let-intro) (local a#0) (pvar #1) \
         (let [#2] (let-intro) (lit -3) (pvar #2) \
         (construct Rect (local #2) (local #1))))"
    );
}

#[test]
fn a_record_pattern_matches_fields_by_name_in_declared_order() {
    let text = format!(
        "{SHAPES}fn decl (s : Shape) -> Int = match s {{ \
         | Circle r -> r \
         | Rect {{ h = hh, w = ww }} -> ww }}\n"
    );
    assert_eq!(
        body(&text, "decl"),
        "(match 2 (local s#0) \
         (arm [r#1] (arm-intro) (pctor Circle (pvar r#1)) (local r#1)) \
         (arm [ww#2 hh#3] (arm-intro) (pctor Rect (pvar ww#2) (pvar hh#3)) (local ww#2)))"
    );
}

#[test]
fn a_distinct_type_is_one_constructor_with_one_value_field() {
    let text = "type Meters = Int\nfn mk (a : Int) -> Meters = Meters { value = a }\n";
    assert_eq!(body(text, "mk"), "(construct Meters (local a#0))");
}

// ----- Match -----

#[test]
fn a_match_has_one_arm_per_case_and_binds_its_names() {
    let text = format!(
        "{SHAPES}fn r (s : Shape) -> Int = match s {{ | Circle r -> r | Rect {{ w = a, h = b }} -> a }}\n"
    );
    let printed = body(&text, "r");
    assert!(printed.starts_with("(match 2 (local s#0)"), "{printed}");
    assert!(printed.contains("(arm [r#1] "), "{printed}");
}

// ----- Negative tests: each reports its code at its position -----

#[test]
fn a_record_literal_missing_a_field_is_reported_at_the_literal() {
    let text = format!("{SHAPES}fn mk (a : Int) -> Shape = Rect {{ w = a }}\n");
    assert_eq!(diagnostics(&text), vec!["missing-field 2:28"]);
}

#[test]
fn a_record_literal_with_an_unknown_field_is_reported_at_the_name() {
    let text = format!("{SHAPES}fn mk (a : Int) -> Shape = Rect {{ w = a, h = 1, z = 2 }}\n");
    assert_eq!(diagnostics(&text), vec!["unknown-name 2:49"]);
}

#[test]
fn a_record_literal_with_a_field_twice_is_reported_at_the_second() {
    let text = format!("{SHAPES}fn mk (a : Int) -> Shape = Rect {{ w = a, w = 1, h = 2 }}\n");
    assert_eq!(diagnostics(&text), vec!["duplicate-name 2:42"]);
}

#[test]
fn a_call_with_the_wrong_number_of_arguments_is_reported_at_the_call() {
    let text = format!("{ADD}fn f (a : Int) -> Int = add(a)\n");
    assert_eq!(diagnostics(&text), vec!["wrong-argument-count 2:25"]);
}

#[test]
fn a_lambda_is_not_supported_yet() {
    let text = "fn f (a : Int) -> Int = (fn x -> x) a\n";
    let found = diagnostics(text);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].starts_with("not-supported-yet "), "{found:?}");
}

#[test]
fn a_string_is_not_supported_yet() {
    let text = "fn f () -> Int = {\n  \"hi\"\n  1\n}\n";
    let found = diagnostics(text);
    assert!(found[0].starts_with("not-supported-yet "), "{found:?}");
}

#[test]
fn a_pipe_to_a_name_that_is_nothing_is_reported_at_the_name() {
    let text = "fn f (a : Int) -> Int = a |> nothing\n";
    assert_eq!(diagnostics(text), vec!["unknown-name 1:30"]);
}

// ----- The whole pipeline -----

#[test]
fn the_standard_library_desugars_without_diagnostics_and_main_is_marked() {
    let r = run("fn main () -> Int = 1\n");
    assert!(r.resolve_errors.is_empty(), "{:?}", r.resolve_errors);
    assert_clean(&r);
    assert!(r.out.program.main.is_some(), "main is marked");
}

// ----- Pipes whose name may be a method, and let annotations -----

#[test]
fn a_bare_pipe_stage_that_may_be_a_method_is_a_pipe_name_node() {
    let text = "type Box { | Box Int\n  fn get (b : Box) -> Int = 1 }\n\
                fn g (b : Box) -> Int = b |> get\n";
    assert_eq!(body(text, "g"), "(pipe-name get (local b#0))");
}

#[test]
fn a_let_annotation_on_a_name_sets_its_type_and_the_value_is_unchanged() {
    let text = "fn ann (a : Int) -> Int = {\n  let x : Int = a\n  x\n}\n";
    assert_eq!(
        body(text, "ann"),
        "(let [x#1] (let-intro) (local a#0) (pvar x#1) (local x#1))"
    );
}

#[test]
fn a_pipe_name_that_is_also_a_function_keeps_the_function_as_its_candidate() {
    let text = "type Box { | Box Int\n  fn get (b : Box) -> Int = 1 }\n\
                fn get (a : Int) -> Int = a\n\
                fn g (a : Int) -> Int = a |> get\n";
    assert_eq!(body(text, "g"), "(pipe-name get or get (local a#0))");
}

#[test]
fn a_generic_function_declared_by_the_user_is_not_supported_yet() {
    let text = "fn id [A] (x : A) -> A = x\n";
    let found = diagnostics(text);
    assert!(found[0].starts_with("not-supported-yet "), "{found:?}");
}

// ----- More patterns, assignment, and the constructs not supported yet -----

#[test]
fn literal_negative_literal_and_wildcard_patterns_match_their_values() {
    let text = "fn f (n : Int) -> Int = match n { | 0 -> 1 | -1 -> 2 | _ -> 3 }\n";
    assert_eq!(
        body(text, "f"),
        "(match 3 (local n#0) \
         (arm [] (arm-intro) (plit 0) (lit 1)) \
         (arm [] (arm-intro) (plit -1) (lit 2)) \
         (arm [_#1] (arm-intro) (pvar _#1) (lit 3)))"
    );
}

#[test]
fn a_write_is_an_assign_of_its_target_and_value() {
    let text = "type Box { | Box Int }\nfn set (s : Box) -> () = s := 1\n";
    assert_eq!(body(text, "set"), "(assign (local s#0) (lit 1))");
}

#[test]
fn a_block_that_ends_with_let_has_the_value_unit() {
    let text = "fn q () -> Int = { let x = 1 }\n";
    assert_eq!(diagnostics(text), Vec::<String>::new());
    assert_eq!(
        body(text, "q"),
        "(let [x#0] (let-intro) (lit 1) (pvar x#0) (construct Unit))"
    );
}

#[test]
fn a_trait_is_not_supported_yet() {
    let text = "trait Show {\n  fn show (x : Int) -> Int\n}\nfn main () -> Int = 1\n";
    assert_eq!(diagnostics(text), vec!["not-supported-yet 1:1"]);
}

#[test]
fn a_tests_block_is_skipped_and_not_desugared() {
    let text = "fn main () -> Int = 1\ntests {\n  fn t () -> Int = (1, 2)\n}\n";
    let r = run(text);
    assert!(r.resolve_errors.is_empty(), "{:?}", r.resolve_errors);
    assert_clean(&r);
}

/// `big` takes `n` parameters and calls `small`, which takes `args` parameters, with `args`
/// arguments: a call from a caller whose frame holds `n` parameters.
fn caller_with_params(n: usize, args: usize) -> String {
    let params: Vec<String> = (0..n).map(|i| format!("(p{i} : Int)")).collect();
    let small: Vec<String> = (0..args).map(|i| format!("(a{i} : Int)")).collect();
    let call: Vec<String> = (0..args).map(|_| "1".to_string()).collect();
    format!(
        "fn small {} -> Int = 0\nfn big {} -> Int = (small {})\nfn main () -> Int = 0\n",
        small.join(" "),
        params.join(" "),
        call.join(" ")
    )
}

#[test]
fn a_call_past_the_frame_is_reported_as_the_reader_reports_it() {
    // 250 parameters leave room for one argument: a call with three does not fit the frame.
    let text = caller_with_params(250, 3);
    let found = diagnostics(&text);
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].starts_with("frame "), "{found:?}");
}

#[test]
fn a_call_that_fits_the_frame_is_clean() {
    let text = caller_with_params(250, 1);
    assert_eq!(diagnostics(&text), Vec::<String>::new());
}

#[test]
fn an_arity_mismatch_has_the_shared_message() {
    let text = "fn two (a : Int) (b : Int) -> Int = a\nfn main () -> Int = (two 1)\n";
    let r = run(text);
    assert_eq!(
        r.out.diagnostics[0].message,
        "`two` takes 2 arguments, but 1 was given"
    );
}

// ----- Shared constructor names -----

const SHARED: &str = "type A {\n  | Other\n}\ntype B {\n  | Other Int\n}\n";

#[test]
fn a_shared_constructor_in_an_expression_is_a_choice_of_its_candidates() {
    let text = format!("{SHARED}fn f () -> B = Other 1\n");
    assert_eq!(diagnostics(&text), Vec::<String>::new());
    assert_eq!(
        body(&text, "f"),
        "(construct-choice A.Other|B.Other (lit 1))"
    );
}

#[test]
fn a_shared_constructor_in_a_pattern_is_a_choice_of_its_candidates() {
    let text = format!("{SHARED}fn g (b : B) -> Int =\n  match b {{\n    | Other n -> n\n  }}\n");
    assert_eq!(diagnostics(&text), Vec::<String>::new());
}

#[test]
fn a_record_literal_of_a_shared_constructor_is_not_supported_yet() {
    let text = "type A {\n  | Other { x : Int }\n}\ntype B {\n  | Other { y : Int }\n}\nfn f () -> B = Other { y = 1 }\n";
    assert_eq!(diagnostics(text), vec!["not-supported-yet 7:16"]);
}

#[test]
fn a_zero_parameter_function_given_a_value_is_reported_at_the_call() {
    let text = "fn one () -> Int = 1\nfn main () -> Int = one (1)\n";
    assert_eq!(diagnostics(text), vec!["wrong-argument-count 2:21"]);
}

#[test]
fn a_zero_parameter_function_given_unit_and_a_value_is_reported_at_the_call() {
    let text = "fn two () -> Int = 1\nfn main () -> Int = two ((), 1)\n";
    assert_eq!(
        diagnostics(text),
        vec!["wrong-argument-count 2:21", "not-supported-yet 2:25"]
    );
}
