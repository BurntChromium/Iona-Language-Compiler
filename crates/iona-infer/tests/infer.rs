//! Type inference of resolved and desugared programs. Each test gives a program in memory, runs
//! resolution, desugaring and inference on it, and checks the observable result: the diagnostics
//! with their code and position, or, for a clean program, the result type each function has
//! after inference.

use std::io;
use std::path::Path;

use iona_base::{SourceMap, Span};
use iona_core::{DefKind, Program, Ty};
use iona_desugar::desugar;
use iona_resolve::resolve_entry;

/// The result of checking a program: the diagnostics, and the program with its types written.
struct Checked {
    map: SourceMap,
    program: Program,
    diagnostics: Vec<iona_base::Diagnostic>,
}

fn check(text: &str) -> Checked {
    let mut map = SourceMap::new();
    let mut read = |path: &Path| -> io::Result<String> {
        if path.ends_with("main.iona") {
            Ok(text.to_string())
        } else {
            Err(io::Error::new(io::ErrorKind::NotFound, "no such file"))
        }
    };
    let res = resolve_entry(&mut map, Path::new("/src/main.iona"), &mut read);
    assert!(
        res.diagnostics.is_empty(),
        "resolve: {:?}",
        res.diagnostics
            .iter()
            .map(|d| d.code.name())
            .collect::<Vec<_>>()
    );
    let mut out = desugar(&map, &res);
    assert!(out.bugs.is_empty(), "bugs: {:?}", out.bugs);
    assert!(
        out.diagnostics.is_empty(),
        "desugar: {:?}",
        out.diagnostics
            .iter()
            .map(|d| d.code.name())
            .collect::<Vec<_>>()
    );
    let diagnostics = iona_infer::infer(&mut out.program);
    Checked {
        map,
        program: out.program,
        diagnostics,
    }
}

/// Each diagnostic as `code line:column` of its primary span, in the order reported.
fn codes(c: &Checked) -> Vec<String> {
    c.diagnostics
        .iter()
        .map(|d| match &d.primary {
            Some(label) => {
                let at = c.map.line_col(label.span.file, label.span.start);
                format!("{} {}:{}", d.code.name(), at.line, at.column)
            }
            None => format!("{} -", d.code.name()),
        })
        .collect()
}

/// The result type of a function, printed: `Int`, `Bool`, `Shape`, or `ref view Int`.
fn ret_of(c: &Checked, name: &str) -> String {
    let def = c
        .program
        .defs
        .iter()
        .find(|d| d.name == name && matches!(d.kind, DefKind::Fn { .. }))
        .unwrap_or_else(|| panic!("no function `{name}`"));
    let DefKind::Fn { ret, .. } = &def.kind else {
        unreachable!()
    };
    let Some(ty) = ret else {
        return "none".to_string();
    };
    show(c, c.program.types.get(*ty))
}

fn show_id(c: &Checked, ty: iona_core::TypeId) -> String {
    show(c, c.program.types.get(ty))
}

fn show(c: &Checked, ty: Ty) -> String {
    match ty {
        Ty::Int => "Int".to_string(),
        Ty::Param { name, .. } => c.program.symbols[name.index()].clone(),
        Ty::Apply(head, arg) => format!("{}[{}]", show_id(c, head), show_id(c, arg)),
        Ty::Unknown => "unknown".to_string(),
        Ty::Data(def) => c.program.defs[def.index()].name.clone(),
        Ty::Union(index) => c
            .program
            .types
            .union_members(index)
            .iter()
            .map(|m| c.program.defs[m.index()].name.clone())
            .collect::<Vec<_>>()
            .join(" | "),
        Ty::Ref(mode, inner) => {
            let word = match mode {
                iona_core::RefMode::View => "view",
                iona_core::RefMode::Mut => "mut",
            };
            format!("ref {word} {}", show(c, c.program.types.get(inner)))
        }
        Ty::Proj { name, of, .. } => {
            format!("{}.{}", show_id(c, of), c.program.symbols[name.index()])
        }
        Ty::Fn(sig_id) => {
            let id = c.program.types.lookup(&Ty::Fn(sig_id)).unwrap();
            c.program.types.show_with_atoms(
                id,
                &c.program.defs,
                &c.program.symbols,
                &c.program.atoms,
            )
        }
        Ty::Session(sid) => {
            let id = c.program.types.lookup(&Ty::Session(sid)).unwrap();
            c.program.types.show_with_atoms(
                id,
                &c.program.defs,
                &c.program.symbols,
                &c.program.atoms,
            )
        }
    }
}

fn span_of(c: &Checked, span: Span) -> String {
    let at = c.map.line_col(span.file, span.start);
    format!("{}:{}", at.line, at.column)
}

// ----- Clean programs: the inferred result types -----

#[test]
fn an_omitted_result_is_inferred_from_the_body() {
    let c = check("fn dbl (n : Int) = n + n\nfn main () -> Int = dbl(1)\n");
    assert_eq!(codes(&c), Vec::<String>::new());
    assert_eq!(ret_of(&c, "dbl"), "Int");
}

#[test]
fn a_result_is_inferred_through_a_chain_of_private_functions() {
    let text = "fn a (n : Int) = b(n)\nfn b (n : Int) = c(n)\nfn c (n : Int) = n + 1\n\
                fn main () -> Int = a(1)\n";
    let c = check(text);
    assert_eq!(codes(&c), Vec::<String>::new());
    assert_eq!(ret_of(&c, "a"), "Int");
}

#[test]
fn mutually_recursive_functions_settle_their_results_together() {
    let text = "fn even (n : Int) = if n == 0 { True } else { odd(n - 1) }\n\
                fn odd (n : Int) = if n == 0 { False } else { even(n - 1) }\n\
                fn main () -> Int = if even(4) { 1 } else { 0 }\n";
    let c = check(text);
    assert_eq!(codes(&c), Vec::<String>::new());
    assert_eq!(ret_of(&c, "even"), "Bool");
    assert_eq!(ret_of(&c, "odd"), "Bool");
}

#[test]
fn a_field_read_waits_until_its_base_type_is_known() {
    // `first` is checked after `late`, whose field read needs `Pair`. The read waits on the
    // parameter's type, which the parameter's annotation supplies, so the result is `Int`.
    let text = "type Pair { | Pair Int Int }\n\
                fn late (p : Pair) = first(p)\n\
                fn first (p : Pair) -> Int = match p { | Pair x y -> x }\n\
                fn main () -> Int = late(Pair 1 2)\n";
    let c = check(text);
    assert_eq!(codes(&c), Vec::<String>::new());
    assert_eq!(ret_of(&c, "late"), "Int");
}

#[test]
fn a_shared_constructor_is_chosen_by_the_expected_type() {
    let text = "type A { | Other Int }\ntype B { | Other Bool }\n\
                fn take_b (b : B) -> Bool = match b { | Other x -> x }\n\
                fn use_b () -> Bool = take_b(Other True)\n\
                fn make_a (n : Int) -> A = Other n\n\
                fn a_val (a : A) -> Int = match a { | Other n -> n }\n\
                fn main () -> Int = a_val(make_a(1))\n";
    let c = check(text);
    assert_eq!(codes(&c), Vec::<String>::new());
    assert_eq!(ret_of(&c, "use_b"), "Bool");
}

#[test]
fn a_view_parameter_takes_a_value_and_a_reference_reads_the_fields() {
    let text = "type Shape { | Circle Int | Rect { w : Int, h : Int } }\n\
                fn width (r : view Shape) -> Int = match r { | Circle r -> r | Rect { w = a, h = b } -> a }\n\
                fn mk (a : Int) -> Shape = Rect { w = a, h = a }\n\
                fn main () -> Int = width(mk(3))\n";
    let c = check(text);
    assert_eq!(codes(&c), Vec::<String>::new());
}

// ----- Errors: the code and position of each -----

#[test]
fn a_condition_that_is_not_a_bool_is_a_mismatch_at_the_condition() {
    let c = check("fn f (n : Int) -> Int = if n { 1 } else { 2 }\nfn main () -> Int = f(1)\n");
    assert_eq!(codes(&c), vec!["type-mismatch 1:25".to_string()]);
}

#[test]
fn a_mistake_that_several_arms_reach_is_reported_once() {
    // Both arms of the `if` test the same condition, and the mismatch is the condition's, so it
    // is one diagnostic rather than one per arm.
    let c = check("fn f (n : Int) -> Int = if n { 1 } else { 2 }\nfn main () -> Int = f(1)\n");
    assert_eq!(codes(&c).len(), 1, "{:?}", codes(&c));
}

#[test]
fn each_written_arm_pattern_of_the_wrong_type_is_its_own_mistake() {
    let c = check(
        "fn f (n : Int) -> Int = match n { | True -> 1 | False -> 2 }\nfn main () -> Int = f(1)\n",
    );
    assert_eq!(codes(&c).len(), 2, "{:?}", codes(&c));
}

#[test]
fn a_shared_constructor_with_no_expected_type_is_ambiguous() {
    let c = check(
        "type A { | Other Int }\ntype B { | Other Bool }\nfn f () = Other 1\nfn main () -> Int = 1\n",
    );
    assert_eq!(codes(&c), vec!["ambiguous-constructor 3:11".to_string()]);
    let help = &c.diagnostics[0].helps[0];
    assert!(
        help.contains("A.Other") && help.contains("B.Other"),
        "{help}"
    );
}

#[test]
fn a_shared_constructor_whose_expected_type_has_none_of_the_candidates_is_ambiguous() {
    let c = check(
        "type A { | Other Int }\ntype B { | Other Bool }\ntype C { | Thing Int }\n\
         fn f (c : C) -> Int = match c { | Thing n -> n }\n\
         fn g () -> Int = f(Other 1)\nfn main () -> Int = 1\n",
    );
    assert_eq!(codes(&c), vec!["ambiguous-constructor 5:20".to_string()]);
}

#[test]
fn a_recursive_result_with_nothing_to_settle_it_needs_an_annotation() {
    let c = check("fn loopy (n : Int) = loopy(n)\nfn main () -> Int = 1\n");
    assert_eq!(codes(&c), vec!["type-annotation-needed 1:4".to_string()]);
}

#[test]
fn a_field_read_on_a_sum_with_two_constructors_is_refused() {
    let c = check(
        "type Shape { | Circle Int | Rect { w : Int, h : Int } }\n\
         fn f (s : Shape) -> Int = s.w\nfn main () -> Int = 1\n",
    );
    assert_eq!(codes(&c), vec!["type-mismatch 2:29".to_string()]);
}

#[test]
fn a_field_that_the_type_does_not_have_is_an_unknown_name() {
    let c = check(
        "type Box { | Box { v : Int } }\nfn f (b : Box) -> Int = b.nope\nfn main () -> Int = 1\n",
    );
    assert_eq!(codes(&c), vec!["unknown-name 2:27".to_string()]);
}

#[test]
fn an_argument_of_the_wrong_type_points_at_the_argument_and_the_parameter() {
    let c = check(
        "fn inc (n : Int) -> Int = n + 1\nfn f (b : Bool) -> Int = inc(b)\nfn main () -> Int = 1\n",
    );
    assert_eq!(codes(&c), vec!["type-mismatch 2:30".to_string()]);
    let secondary = &c.diagnostics[0].secondary;
    assert_eq!(secondary.len(), 1);
    assert_eq!(span_of(&c, secondary[0].span), "1:13");
}

#[test]
fn an_operator_on_a_type_without_its_trait_is_refused_at_the_operand() {
    let c = check("fn f (b : Bool) -> Bool = b == True\nfn main () -> Int = 1\n");
    assert_eq!(codes(&c), vec!["trait-not-implemented 1:29".to_string()]);
}

#[test]
fn main_with_parameters_is_refused() {
    let c = check("fn main (x : Int) -> Int = x\n");
    assert_eq!(codes(&c), vec!["wrong-argument-count 1:4".to_string()]);
}

#[test]
fn a_pattern_of_the_wrong_sum_is_a_mismatch() {
    let c = check(
        "type A { | Other Int }\ntype B { | Other Bool }\n\
         fn f (a : A) -> Int = match a { | Other n -> n }\n\
         fn g () -> Int = f(Other True)\nfn main () -> Int = 1\n",
    );
    assert_eq!(codes(&c), vec!["type-mismatch 4:26".to_string()]);
}

#[test]
fn a_refutable_let_is_reported_at_its_pattern() {
    let text = "type Shape { | Circle Int | Rect { w : Int, h : Int } }\n\
                fn f (s : Shape) -> Int = {\n  let Circle r = s\n  r\n}\n\
                fn main () -> Int = 1\n";
    assert_eq!(codes(&check(text)), vec!["refutable-let 3:7".to_string()]);
}

// ----- The rule for `()`: a zero-parameter callee given the one argument `()` is called with none -----

#[test]
fn a_zero_parameter_function_is_called_with_unit() {
    let c = check("fn one () -> Int = 1\nfn main () -> Int = one ()\n");
    assert_eq!(codes(&c), Vec::<String>::new());
}

#[test]
fn a_zero_parameter_constructor_is_applied_to_unit() {
    let c = check(
        "type Box { | Empty | Full Int }\nfn f () -> Box = Empty ()\nfn main () -> Int = 1\n",
    );
    assert_eq!(codes(&c), Vec::<String>::new());
}

#[test]
fn a_shared_zero_parameter_constructor_is_applied_to_unit() {
    let text = "type A { | Other }\ntype B { | Other }\n\
                fn f () -> A = Other ()\nfn main () -> Int = 1\n";
    let c = check(text);
    assert_eq!(codes(&c), Vec::<String>::new());
}

#[test]
fn unit_piped_into_a_zero_parameter_function_is_no_argument() {
    let c = check("fn one () -> Int = 1\nfn main () -> Int = () |> one\n");
    assert_eq!(codes(&c), Vec::<String>::new());
}

#[test]
fn unit_is_an_ordinary_argument_to_a_one_parameter_function() {
    let c = check("fn take (u : ()) -> Int = 1\nfn main () -> Int = take ()\n");
    assert_eq!(codes(&c), Vec::<String>::new());
}
