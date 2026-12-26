//! The structure of parsed expressions, printed with explicit grouping, so that precedence,
//! associativity, application, pipes, prefix and binary minus, and the braces rules can be
//! checked as text.

mod common;

use common::{Checked, check};
use iona_syntax::NodeKind as N;

/// The text of the token a node is anchored at.
fn tok(c: &Checked, i: usize) -> &str {
    let token = c.parsed.tree.tokens[i] as usize;
    c.token_text(c.parsed.tokens[token].span)
}

/// Prints the expression at node `i` with explicit grouping.
fn show(c: &Checked, i: usize) -> String {
    let tree = &c.parsed.tree;
    let kids = tree.children(i);
    let all =
        |c: &Checked, kids: &[usize]| -> Vec<String> { kids.iter().map(|&k| show(c, k)).collect() };
    match tree.kinds[i] {
        N::Name | N::Bind | N::Int | N::Float | N::Str | N::Wild | N::Kw => tok(c, i).to_string(),
        N::Unit => "()".to_string(),
        N::Binary | N::Write => {
            format!("({} {} {})", show(c, kids[0]), tok(c, i), show(c, kids[1]))
        }
        N::Neg if matches!(tree.kinds[kids[0]], N::Int | N::Float) => {
            format!("-{}", show(c, kids[0]))
        }
        N::Neg => format!("(-{})", show(c, kids[0])),
        N::PatTuple => format!("({})", all(c, &kids).join(", ")),
        N::Ann => show(c, kids[0]),
        N::Not => format!("(not {})", show(c, kids[0])),
        N::Try => format!("({})?", show(c, kids[0])),
        N::App => format!("({})", all(c, &kids).join(" ")),
        N::Stage => {
            let parts = all(c, &kids);
            format!("<{}>", parts.join(" "))
        }
        N::Pipe => {
            let mut text = show(c, kids[0]);
            for &stage in &kids[1..] {
                text = format!("({} |> {})", text, show(c, stage));
            }
            text
        }
        N::Access => format!("{}.{}", show(c, kids[0]), tok(c, kids[1])),
        N::Path => {
            let mut text = String::new();
            for &k in &kids {
                match tree.kinds[k] {
                    N::Name => {
                        if !text.is_empty() {
                            text.push('.');
                        }
                        text.push_str(tok(c, k));
                    }
                    N::TypeArgs => {
                        text.push_str(&format!("[{}]", all(c, &tree.children(k)).join(", ")))
                    }
                    _ => {}
                }
            }
            text
        }
        N::Tuple => format!("({})", all(c, &kids).join(", ")),
        N::Block => format!("{{{}}}", all(c, &kids).join("; ")),
        N::Let => format!(
            "let {} = {}",
            show(c, kids[1]),
            show(c, kids[kids.len() - 1])
        ),
        N::Lambda => {
            let params = &kids[1..kids.len() - 1];
            format!(
                "(fn {} -> {})",
                all(c, params).join(" "),
                show(c, kids[kids.len() - 1])
            )
        }
        N::LParam => all(c, &kids).join(":"),
        N::If => {
            let mut text = format!("(if {} {}", show(c, kids[1]), show(c, kids[2]));
            if kids.len() > 3 {
                text.push_str(&format!(" else {}", show(c, kids[3])));
            }
            text.push(')');
            text
        }
        N::Match => {
            let arms: Vec<String> = kids[2..].iter().map(|&a| show(c, a)).collect();
            format!("(match {} {})", show(c, kids[1]), arms.join(" "))
        }
        N::Arm => format!("[{} => {}]", show(c, kids[1]), show(c, kids[2])),
        N::Speculate => format!("(speculate {})", show(c, kids[1])),
        N::Record => {
            let fields: Vec<String> = kids[1..].iter().map(|&f| show(c, f)).collect();
            format!("{}{{{}}}", show(c, kids[0]), fields.join(", "))
        }
        N::FieldInit => format!("{}={}", tok(c, kids[0]), show(c, kids[1])),
        N::PatCtor => {
            if kids.len() == 1 {
                show(c, kids[0])
            } else {
                format!("({} {})", show(c, kids[0]), all(c, &kids[1..]).join(" "))
            }
        }
        other => format!("<{other:?}>"),
    }
}

/// The expression of `fn t () = EXPR`, printed.
fn expr(source: &str) -> String {
    let c = check(&format!("fn t () = {source}\n"));
    assert_eq!(c.diagnostics(), Vec::<String>::new(), "source: {source}");
    let tree = &c.parsed.tree;
    let root = tree.root().unwrap();
    let item = tree
        .children(root)
        .into_iter()
        .find(|&i| tree.kinds[i] == N::Item)
        .unwrap();
    let fun = tree.children(item)[0];
    let body = *tree.children(fun).last().unwrap();
    assert_eq!(tree.kinds[body], N::Body);
    show(&c, tree.children(body)[0])
}

#[test]
fn arithmetic_precedence_and_associativity() {
    assert_eq!(expr("a + b * c"), "(a + (b * c))");
    assert_eq!(expr("a * b + c"), "((a * b) + c)");
    assert_eq!(expr("a - b - c"), "((a - b) - c)");
    assert_eq!(expr("a / b * c % d"), "(((a / b) * c) % d)");
    assert_eq!(
        expr("a == b and c < d or e"),
        "(((a == b) and (c < d)) or e)"
    );
    assert_eq!(expr("not a == b"), "(not (a == b))");
    assert_eq!(expr("a and b or c and d"), "((a and b) or (c and d))");
}

#[test]
fn comparisons_do_not_chain() {
    assert_eq!(expr("a < b"), "(a < b)");
    let c = check("fn t () = a < b < c\n");
    assert_eq!(c.diagnostics(), ["syntax-error 1:17"]);
}

#[test]
fn prefix_and_binary_minus() {
    assert_eq!(expr("a - b"), "(a - b)");
    assert_eq!(expr("a -b"), "(a - b)");
    assert_eq!(expr("f (-x)"), "(f (-x))");
    assert_eq!(expr("f x - 1"), "((f x) - 1)");
    assert_eq!(expr("-a * b"), "((-a) * b)");
    assert_eq!(expr("- -a"), "(-(-a))");
    assert_eq!(expr("-x?"), "(-(x)?)");
}

#[test]
fn application_binds_looser_than_dot_and_tighter_than_operators() {
    assert_eq!(expr("f x y + 1"), "((f x y) + 1)");
    assert_eq!(expr("f x.y"), "(f x.y)");
    assert_eq!(expr("f x.y.z"), "(f x.y.z)");
    assert_eq!(expr("f (g x) y"), "(f (g x) y)");
    assert_eq!(expr("a.len + 1"), "(a.len + 1)");
    assert_eq!(expr("(f x).y"), "(f x).y");
}

#[test]
fn question_mark_applies_to_the_call() {
    assert_eq!(expr("file.read p?"), "((file.read p))?");
    assert_eq!(expr("a? + b"), "((a)? + b)");
}

#[test]
fn pipes_take_a_stage_on_each_line() {
    assert_eq!(
        expr("xs |> filter (fn o -> o.paid) |> take 3"),
        "((xs |> <filter (fn o -> o.paid)>) |> <take 3>)"
    );
    // After a stage, the expression ends: `+` cannot follow a pipe's stage.
    let c = check("fn t () = x |> f a + 1\n");
    assert_eq!(c.diagnostics(), ["syntax-error 1:20"]);
}

#[test]
fn pipes_continue_on_lines_that_begin_with_them() {
    let c = check("fn t () =\n  xs\n    |> take 3\n    |> collect\n");
    assert_eq!(c.diagnostics(), Vec::<String>::new());
}

#[test]
fn a_pipe_is_looser_than_the_operators_on_its_left() {
    assert_eq!(expr("a + b |> f"), "((a + b) |> <f>)");
}

#[test]
fn writes_are_not_chained() {
    assert_eq!(
        expr("self.balance := self.balance + amount"),
        "(self.balance := (self.balance + amount))"
    );
    let c = check("fn t () = a := b := c\n");
    assert_eq!(c.diagnostics(), ["syntax-error 1:18"]);
}

#[test]
fn if_and_else_if_chains() {
    assert_eq!(expr("if a { 1 } else { 2 }"), "(if a {1} else {2})");
    assert_eq!(
        expr("if a { 1 } else if b { 2 } else { 3 }"),
        "(if a {1} else (if b {2} else {3}))"
    );
}

#[test]
fn match_arms_and_patterns() {
    assert_eq!(
        expr("match self {\n | Nil -> 0\n | Cons _ rest -> 1 + rest.len\n }"),
        "(match self [Nil => 0] [(Cons _ rest) => (1 + rest.len)])"
    );
    assert_eq!(
        expr("match x { | 0 -> 1 | -1 -> 2 | _ -> 3 }"),
        "(match x [0 => 1] [-1 => 2] [_ => 3])"
    );
}

#[test]
fn braces_after_a_scrutinee_open_the_arms() {
    assert_eq!(expr("match Foo { | Foo -> 1 }"), "(match Foo [Foo => 1])");
    assert_eq!(
        expr("if x == Nil { 1 } else { 2 }"),
        "(if (x == Nil) {1} else {2})"
    );
    assert_eq!(
        expr("match (Foo { x = 1 }) { | _ -> 1 }"),
        "(match Foo{x=1} [_ => 1])"
    );
}

#[test]
fn records_and_blocks_are_told_apart() {
    assert_eq!(expr("Point { x = 1, y = 2 }"), "Point{x=1, y=2}");
    assert_eq!(expr("Empty {}"), "Empty{}");
    assert_eq!(expr("mod.Point { x = 1 }"), "mod.Point{x=1}");
    assert_eq!(expr("f x {\n y\n}"), "(f x {y})");
    assert_eq!(expr("{ let x = 1\n x + 1 }"), "{let x = 1; (x + 1)}");
}

#[test]
fn lambdas_and_speculate() {
    assert_eq!(expr("fn x -> x + 1"), "(fn x -> (x + 1))");
    assert_eq!(expr("fn (_) (a : Int) -> a"), "(fn _ a:Int -> a)");
    assert_eq!(expr("speculate { 1 }"), "(speculate {1})");
}

#[test]
fn tuples_and_unit() {
    assert_eq!(expr("(1, 2, 3)"), "(1, 2, 3)");
    assert_eq!(expr("()"), "()");
    assert_eq!(expr("(a + b)"), "(a + b)");
}

#[test]
fn a_line_break_inside_parentheses_does_not_end_the_expression() {
    assert_eq!(expr("(a +\n  b)"), "(a + b)");
    assert_eq!(expr("f (a\n  b)"), "(f (a b))");
}

#[test]
fn a_block_has_lets_and_a_value() {
    assert_eq!(
        expr("{\n  let x = 1\n  let (a, b) = pair\n  x\n}"),
        "{let x = 1; let (a, b) = pair; x}"
    );
}

#[test]
fn a_string_and_numbers() {
    assert_eq!(expr("\"hi\""), "\"hi\"");
    assert_eq!(expr("-9223372036854775808"), "-9223372036854775808");
    assert_eq!(expr("1.5e3 + 0xff"), "(1.5e3 + 0xff)");
}
