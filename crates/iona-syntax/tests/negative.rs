//! A negative corpus: each source gives exactly the diagnostics listed, by code and line:column.
//! One mistake gives one diagnostic, with no cascade.

mod common;

use common::check;

fn expect(source: &str, diagnostics: &[&str]) {
    let checked = check(source);
    assert_eq!(
        checked.diagnostics(),
        diagnostics
            .iter()
            .map(|s| s.to_string())
            .collect::<Vec<_>>(),
        "source:\n{source}"
    );
}

#[test]
fn lexical_errors() {
    expect("fn f () = \"abc\n", &["unterminated-string 1:11"]);
    expect("fn f () = \"\\q\"\n", &["bad-escape 1:12"]);
    expect(
        "fn f () = \"\\u{D800}\"\n",
        &["invalid-unicode-scalar 1:12"],
    );
    expect("fn f () = 1_\n", &["bad-number 1:11"]);
    expect(
        "fn f () = 9223372036854775809\n",
        &["number-too-large 1:11"],
    );
    expect(
        "fn f () = 9223372036854775808\n",
        &["number-too-large 1:11"],
    );
    expect("fn f () = a @ b\n", &["unexpected-character 1:13"]);
}

#[test]
fn an_expression_is_missing() {
    expect("fn f () = (1 + 2\n", &["syntax-error 1:17"]);
    expect("fn f () = 1 +\n", &["syntax-error 1:14"]);
    expect("fn f () = (a, )\n", &["syntax-error 1:15"]);
    expect("fn f () = x.\n", &["syntax-error 1:13"]);
    expect("fn f () = |> g\n", &["syntax-error 1:11"]);
    expect("fn f () = fn -> 1\n", &["syntax-error 1:14"]);
    expect("fn f () = if x { }\n", &["syntax-error 1:18"]);
    expect("fn f () = match x { }\n", &["syntax-error 1:21"]);
}

#[test]
fn a_record_literal_in_a_condition_needs_parentheses() {
    expect(
        "fn f () = if V { x = 1 } == v { 1 } else { 2 }\n",
        &["syntax-error 1:14"],
    );
    expect(
        "fn f () = match V { x = 1 } { | _ -> 1 }\n",
        &["syntax-error 1:17"],
    );
}

#[test]
fn a_binding_is_malformed() {
    expect(
        "fn f () = {\n  let mut x = 1\n  x\n}\n",
        &["syntax-error 2:11"],
    );
    expect("fn f () = { let x 1 }\n", &["syntax-error 1:19"]);
    expect("fn f = 1\n", &["syntax-error 1:6"]);
}

#[test]
fn return_is_not_a_statement_keyword() {
    expect("fn f () = {\n  return 1\n}\n", &["syntax-error 2:3"]);
}

#[test]
fn a_separator_is_missing_between_items() {
    expect("fn f () = 1 fn g () = 2\n", &["syntax-error 1:13"]);
    expect("type A {} type B {}\n", &["syntax-error 1:11"]);
}

#[test]
fn arrows_and_commas_in_the_wrong_place() {
    expect("fn f (x : Int) -> Int => x\n", &["syntax-error 1:23"]);
    expect(
        "fn f (x : Int, y : Int) -> Int = x\n",
        &["syntax-error 1:14"],
    );
    expect("fn f (a: Int, b: Int) -> Int = a\n", &["syntax-error 1:13"]);
}

#[test]
fn arms_and_their_separators() {
    expect(
        "fn f () = match x {\n  | 0 -> 1\n  0 -> 2\n}\n",
        &["syntax-error 3:3"],
    );
    expect("fn f () = match x { 0 -> 1 }\n", &["syntax-error 1:21"]);
}

#[test]
fn comparisons_and_writes_do_not_chain() {
    expect("fn f () = 1 < 2 < 3\n", &["syntax-error 1:17"]);
    expect("fn f () = a := b := c\n", &["syntax-error 1:18"]);
}

#[test]
fn sessions_need_then() {
    expect("session S = send Int end\n", &["syntax-error 1:22"]);
}

#[test]
fn type_bodies_hold_one_kind_of_entry() {
    expect("type T {\n  x : Int\n  | A\n}\n", &["syntax-error 3:3"]);
    expect("type T { | A\n  x : Int }\n", &["syntax-error 2:3"]);
    expect("type T { x Int }\n", &["syntax-error 1:10"]);
}

#[test]
fn imports_come_first() {
    expect("import a.b\nfn f () = 1\nimport c\n", &["syntax-error 3:1"]);
}

#[test]
fn a_trait_member_is_not_public() {
    expect(
        "trait T {\n  fn f (x : Int) -> Int\n  pub fn g () -> Int\n}\n",
        &["syntax-error 3:3"],
    );
}

#[test]
fn a_resource_operation_needs_its_arrow() {
    expect(
        "resource r {\n  fn read (p : Path) Bytes\n}\n",
        &["syntax-error 2:22"],
    );
}

#[test]
fn an_unclosed_block_ends_at_the_end_of_the_file() {
    expect("fn f () = {\n let x = 1\n", &["syntax-error 3:1"]);
}

#[test]
fn an_extra_closing_paren_is_one_error() {
    expect("fn f () = (1 + 2))\n", &["syntax-error 1:18"]);
}

#[test]
fn an_unclosed_paren_at_the_end_of_the_file() {
    expect("fn f () = 1\nfn g () = (\n", &["syntax-error 2:12"]);
}

#[test]
fn a_separate_error_in_each_item_is_reported_once_each() {
    expect(
        "fn a () = )\nfn b () = ]\n",
        &["syntax-error 1:11", "syntax-error 2:11"],
    );
}

#[test]
fn a_bad_item_does_not_hide_the_good_ones_after_it() {
    // The second item is parsed as a declaration, so its own errors would show; it has none.
    expect("fn a () = 1 )\nfn b () = 2\n", &["syntax-error 1:13"]);
}

#[test]
fn a_choice_needs_an_arm() {
    expect("session S = choose Ops { }\n", &["syntax-error 1:26"]);
    expect("session S = offer Ops {\n}\n", &["syntax-error 2:1"]);
}

#[test]
fn import_renames_and_public_imports() {
    expect("import a.b with x as Y\n", &["syntax-error 1:22"]);
    expect("import a.b with X as y\n", &["syntax-error 1:22"]);
    expect(
        "pub import a.b\nfn f () = 1\npub import c\n",
        &["syntax-error 3:1"],
    );
    expect("import a.b with\n", &["syntax-error 1:16"]);
}
