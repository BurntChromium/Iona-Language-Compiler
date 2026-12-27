//! Desugaring of resolved programs, as the diagnostics it reports: each test gives one program in
//! memory, desugars it, and checks the diagnostics with their code and position, or that a clean
//! program desugars without any. What the rules compute is tested by running programs, in
//! `crates/iona/tests/desugar_run.rs`.

use std::io;
use std::path::Path;

use iona_base::SourceMap;
use iona_desugar::{Desugared, desugar};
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

// ----- Programs that desugar cleanly -----

#[test]
fn the_rules_of_the_surface_desugar_without_diagnostics() {
    let text = format!(
        "{SHAPES}{ADD}type Box {{ | Box Int }}\n\
         fn blk (a : Int) -> Int = {{\n  let x = a\n  x + 1\n}}\n\
         fn pick (b : Bool) -> Int = if b {{ 1 }} else {{ 2 }}\n\
         fn one (b : Bool) -> () = if b {{ 1 }}\n\
         fn both (a : Bool) (b : Bool) -> Bool = a and not b or b\n\
         fn cmp (a : Int) (b : Int) -> Bool = a > b\n\
         fn twice (a : Int) -> Int = a |> add(a)\n\
         fn m (a : Int) -> Int = a.foo(1)\n\
         fn w (s : Shape) -> Int = match s {{ | Circle r -> r | Rect {{ h = hh, w = ww }} -> ww }}\n\
         fn mk (a : Int) -> Shape = Rect {{ h = a, w = -3 }}\n\
         fn set (s : Box) -> () = s := 1\n\
         fn q () -> Int = {{ let x = 1 }}\n\
         fn lit (n : Int) -> Int = match n {{ | 0 -> 1 | -1 -> 2 | _ -> 3 }}\n\
         fn main () -> Int = 1\n"
    );
    let r = run(&text);
    assert!(r.resolve_errors.is_empty(), "{:?}", r.resolve_errors);
    assert_clean(&r);
}

#[test]
fn a_tests_block_is_desugared_with_its_items_and_tests() {
    let text =
        "fn main () -> Int = 1\ntests {\n  fn t () -> Int = 2\n  test \"one\" { 1 == 1 }\n}\n";
    let r = run(text);
    assert!(r.resolve_errors.is_empty(), "{:?}", r.resolve_errors);
    assert_clean(&r);
}

#[test]
fn a_shared_constructor_in_an_expression_and_a_pattern_is_clean() {
    let shared = "type A {\n  | Other\n}\ntype B {\n  | Other Int\n}\n";
    let text = format!(
        "{shared}fn f () -> B = Other 1\n\
         fn g (b : B) -> Int =\n  match b {{\n    | Other n -> n\n  }}\n"
    );
    assert_eq!(diagnostics(&text), Vec::<String>::new());
}

#[test]
fn a_distinct_type_is_one_constructor_with_one_value_field() {
    let text = "type Meters = Int\nfn mk (a : Int) -> Meters = Meters { value = a }\n";
    assert_eq!(diagnostics(text), Vec::<String>::new());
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

#[test]
fn a_generic_function_declared_by_the_user_desugars() {
    let text = "fn id [A] (x : A) -> A = x\n";
    assert_eq!(diagnostics(text), Vec::<String>::new());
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
fn a_trait_function_without_self_is_not_supported_yet() {
    let text = "trait Show {\n  fn show (x : Int) -> Int\n}\nfn main () -> Int = 1\n";
    assert_eq!(diagnostics(text), vec!["not-supported-yet 2:6"]);
}

#[test]
fn a_trait_method_and_its_implementation_are_clean() {
    let text = "type Point { x : Int }\ntrait Show {\n  fn show (self : view Self) -> Int\n}\nimpl Show for Point {\n  fn show (self : view Point) -> Int = self.x\n}\nfn main () -> Int = 1\n";
    assert_eq!(diagnostics(text), Vec::<String>::new());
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
