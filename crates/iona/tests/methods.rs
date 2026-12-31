//! Methods and method pipes (roadmap item 14): a function in a type body whose first parameter is
//! `self` is called as `x.f a` with `x` as `self`, and a pipe `x |> f a` prefers a method of `x`'s
//! type over a function of that name. Each program here is run to its value, or checked for the
//! diagnostic it gets at its place.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// Checks a program and returns its errors, as `code line:column` of each primary label, and the
/// compiler bugs it shows.
fn errors(name: &str, text: &str) -> (Vec<String>, Vec<&'static str>) {
    let dir = std::env::temp_dir().join(format!("iona-methods-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("methods.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let found = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| match &d.primary {
            Some(label) => {
                let at = map.line_col(label.span.file, label.span.start);
                format!("{} {}:{}", d.code.name(), at.line, at.column)
            }
            None => d.code.name().to_string(),
        })
        .collect();
    (found, read.bugs.iter().map(|b| b.check).collect())
}

/// Runs a program: it must check cleanly, run to a value, and leave no object alive. Returns the
/// printed value, or the stage that refused it.
fn run(name: &str, text: &str) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("iona-methods-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).map_err(|e| e.to_string())?;
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).map_err(|e| e.to_string())?;
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).map_err(|e| e.to_string());
    let _ = std::fs::remove_dir_all(&dir);
    let read = read?;
    if !read.bugs.is_empty() {
        return Err(format!("a compiler bug while checking: {:?}", read.bugs));
    }
    let errors: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    if !errors.is_empty() {
        return Err(format!("rejected: {errors:?}"));
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            if run.leaks.is_empty() {
                Ok(text)
            } else {
                Err(format!("{} objects left alive", run.leaks.len()))
            }
        }
        Ok(Ran::Stop { name, .. }) => Err(format!("stopped: {name}")),
        Err(Failure::Bug(message)) => Err(format!("bug: {message}")),
        Err(Failure::Fault(message)) => Err(format!("fault: {message}")),
        Err(Failure::Unsupported { what, .. }) => Err(format!("unsupported: {what}")),
    }
}

/// A program whose value is `want`.
fn value(name: &str, text: &str, want: &str) {
    match run(name, text) {
        Ok(got) => assert_eq!(got, want, "{name}"),
        Err(message) => panic!("{name}: {message}\n{text}"),
    }
}

/// A program with exactly these errors, each at its place.
fn rejected(name: &str, text: &str, want: &[&str]) {
    let (found, bugs) = errors(name, text);
    assert!(bugs.is_empty(), "{name}: a compiler bug: {bugs:?}");
    assert_eq!(found, want, "{name}");
}

const COUNTER: &str = "type Counter {\n  n : Int\n\
     \x20 pub fn get (self : view Self) -> Int = self.n\n\
     \x20 pub fn add (self : view Self) (k : Int) -> Int = self.n + k\n\
     \x20 pub fn bump (self : mut Self) -> () = self.n := self.n + 1\n\
     \x20 pub fn make (k : Int) -> Counter = Counter { n = k }\n}\n";

// ----- Calls and their values -----

#[test]
fn a_method_is_called_with_its_receiver_as_self() {
    value(
        "receiver",
        &format!(
            "{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 4 }}\n  c.add 3 + c.get\n}}\n"
        ),
        "11",
    );
}

#[test]
fn a_method_with_no_arguments_is_read_with_unit_removed() {
    value(
        "unit_call",
        &format!("{COUNTER}fn main () -> Int = (Counter.make 6).get\n"),
        "6",
    );
}

#[test]
fn a_type_qualified_name_calls_a_method_with_self_as_its_first_argument() {
    value(
        "qualified",
        &format!("{COUNTER}fn main () -> Int = Counter.add (Counter {{ n = 2 }}) 5\n"),
        "7",
    );
}

#[test]
fn edit_self_writes_through_to_a_local_a_field_and_a_nested_field() {
    value(
        "edit_through",
        "type Counter {\n  n : Int\n  pub fn bump (self : mut Self) -> () = self.n := self.n + 1\n}\n\
         type Pair {\n  left : Counter\n  right : Counter\n}\n\
         fn main () -> Int = {\n  let c = Counter { n = 1 }\n  c.bump\n  let p = Pair { left = Counter { n = 10 }, right = Counter { n = 20 } }\n  p.left.bump\n  p.right.bump\n  p.right.bump\n  c.n + p.left.n + p.right.n\n}\n",
        "35",
    );
}

#[test]
fn methods_call_one_another_and_read_their_receiver() {
    value(
        "calls_between_methods",
        "type Node {\n  v : Int\n\
         \x20 pub partial fn total (self : view Self) (n : Int) -> Int = if n == 0 { self.v } else { self.step n }\n\
         \x20 partial fn step (self : view Self) (n : Int) = self.total (n - 1) + self.v\n}\n\
         partial fn main () -> Int = (Node { v = 5 }).total 3\n",
        "20",
    );
}

#[test]
fn a_method_that_tail_calls_itself_runs_a_million_iterations_in_constant_stack() {
    value(
        "method_tail_loop",
        "type Loop {\n  step : Int\n\
         \x20 pub partial fn count (self : view Self) (n : Int) (acc : Int) -> Int = if n == 0 { acc } else { self.count (n - 1) (acc + self.step) }\n}\n\
         partial fn main () -> Int = (Loop { step = 2 }).count 1000000 0\n",
        "2000000",
    );
}

#[test]
fn mutually_recursive_methods_run_to_their_value() {
    value(
        "mutual_methods",
        "type Parity {\n  seed : Int\n\
         \x20 pub partial fn even (self : view Self) (n : Int) -> Int = if n == 0 { 1 } else { self.odd (n - 1) }\n\
         \x20 pub partial fn odd (self : view Self) (n : Int) -> Int = if n == 0 { 0 } else { self.even (n - 1) }\n}\n\
         partial fn main () -> Int = (Parity { seed = 0 }).even 1000001 + (Parity { seed = 0 }).odd 7\n",
        "1",
    );
}

#[test]
fn a_method_of_a_generic_type_has_its_own_parameters() {
    value(
        "generic_method",
        "type Box[A] {\n  v : A\n\
         \x20 pub fn tag[B] (self : view Self) (x : B) -> B = x\n\
         \x20 pub fn put[B] (self : Self) (other : Box[B]) -> Box[B] = other\n}\n\
         fn main () -> Int = {\n  let b = Box { v = 3 }\n  let q = b.put (Box { v = True })\n  if q.tag False { 1 } else { b.tag 41 }\n}\n",
        "41",
    );
}

#[test]
fn a_method_of_a_recursive_generic_type_refers_to_itself_as_self() {
    value(
        "generic_recursive",
        "type L[A] {\n  | Nil\n  | Cons A L[A]\n\
         \x20 pub fn size (self : view Self) -> Int = match self {\n    | Nil -> 0\n    | Cons h t -> 1 + t.size\n  }\n}\n\
         fn main () -> Int = (Cons 1 (Cons 2 Nil)).size + (Cons (Cons 2 Nil) Nil).size\n",
        "3",
    );
}

#[test]
fn a_shared_constructor_name_is_an_argument_of_a_method() {
    value(
        "shared_ctor_argument",
        "type Flag {\n  | Nil\n  | Set Int\n}\n\
         type List {\n  | Nil\n  | Cons Int List\n}\n\
         type Holder {\n  n : Int\n\
         \x20 pub fn size (self : view Self) (xs : List) -> Int = match xs {\n    | Nil -> self.n\n    | Cons h t -> h + self.size t\n  }\n\
         \x20 pub fn pick (self : view Self) (f : Flag) -> Int = match f {\n    | Nil -> 100\n    | Set k -> k\n  }\n}\n\
         fn main () -> Int = {\n  let h = Holder { n = 1 }\n  h.size (Cons 2 (Cons 3 Nil)) + h.pick Nil + h.pick (Set 5)\n}\n",
        "111",
    );
}

// ----- Pipes -----

#[test]
fn a_pipe_into_a_name_calls_the_function_before_a_method() {
    value(
        "pipe_function_first",
        "type Pair {\n  a : Int\n  b : Bool\n  pub fn first (self : view Self) -> Int = self.a\n}\n\
         fn first (p : Pair) -> Int = 100\n\
         fn main () -> Int = {\n  let p = Pair { a = 1, b = True }\n  p |> first\n}\n",
        "100",
    );
}

#[test]
fn a_pipe_into_a_name_that_is_no_method_of_the_value_calls_the_function() {
    value(
        "pipe_function",
        "type Counter {\n  n : Int\n  pub fn add (self : view Self) (k : Int) -> Int = self.n + k\n}\n\
         fn combine (x : Int) (y : Int) -> Int = x * y\n\
         fn main () -> Int = {\n  let m = 6 |> combine 7\n  m + ((Counter { n = 4 }) |> add 1)\n}\n",
        "47",
    );
}

#[test]
fn pipes_pass_the_value_to_a_method_and_chain() {
    value(
        "pipe_chain",
        &format!(
            "{COUNTER}fn id (x : Int) -> Int = x\n\
             fn main () -> Int = {{\n  let c = Counter {{ n = 4 }}\n  let a = c |> get\n  let b = c |> add 3\n  let d = Counter.make 10 |> get\n  a + b + d + (2 |> id)\n}}\n"
        ),
        "23",
    );
}

#[test]
fn a_pipe_into_a_method_with_an_argument() {
    value(
        "pipe_argument",
        &format!("{COUNTER}fn main () -> Int = (Counter.make 2) |> add 5\n"),
        "7",
    );
}

#[test]
fn a_unit_piped_into_a_function_with_no_parameters_runs_when_a_method_has_its_name() {
    value(
        "pipe_unit_collision",
        "type Other {\n  k : Int\n  pub fn seven (self : view Self) -> Int = self.k\n}\n\
         fn seven () -> Int = 7\n\
         fn main () -> Int = (Other { k = 1 }).seven + (() |> seven)\n",
        "8",
    );
}

#[test]
fn a_value_piped_into_a_function_with_no_parameters_is_rejected_when_a_method_has_its_name() {
    rejected(
        "pipe_value_collision",
        "type Other {\n  k : Int\n  pub fn seven (self : view Self) -> Int = self.k\n}\n\
         fn seven () -> Int = 7\n\
         fn main () -> Int = 1 |> seven\n",
        &["wrong-argument-count 6:21"],
    );
}

// ----- Diagnostics -----

#[test]
fn an_unknown_method_is_reported_at_its_name() {
    rejected(
        "unknown",
        &format!(
            "{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 1 }}\n  c.gett ()\n}}\n"
        ),
        &["unknown-name 10:5"],
    );
}

#[test]
fn an_unknown_method_gets_the_closest_method_name() {
    let dir = std::env::temp_dir().join(format!("iona-methods-suggest-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("suggest.iona");
    let text =
        format!("{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 1 }}\n  c.gel ()\n}}\n");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    let found: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .flat_map(|d| d.helps.iter().map(String::as_str))
        .collect();
    assert_eq!(found, vec!["did you mean `get`?"]);
}

#[test]
fn a_field_called_as_a_method_is_reported() {
    rejected(
        "field_called",
        &format!("{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 1 }}\n  c.n ()\n}}\n"),
        &["unknown-name 10:5"],
    );
}

#[test]
fn a_method_read_without_parentheses_is_a_call_wherever_a_value_is() {
    value(
        "read_operand",
        &format!(
            "{COUNTER}fn twice (x : Int) -> Int = x * 2\n\
             fn main () -> Int = (Counter.make 4).get + 1 + twice (Counter.make 3).get\n"
        ),
        "11",
    );
    value(
        "read_qualified",
        &format!("{COUNTER}fn main () -> Int = Counter.get (Counter.make 3)\n"),
        "3",
    );
    value(
        "read_nested_field",
        &format!(
            "{COUNTER}type Pair {{\n  c : Counter\n}}\n\
             fn main () -> Int = {{\n  let p = Pair {{ c = Counter {{ n = 3 }} }}\n  p.c.get\n}}\n"
        ),
        "3",
    );
    value(
        "read_edit_then_read",
        &format!(
            "{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 1 }}\n  c.bump\n  c.bump\n  c.get\n}}\n"
        ),
        "3",
    );
}

#[test]
fn a_method_read_on_a_generic_receiver_and_through_a_pipe_is_a_call() {
    value(
        "read_generic",
        "type L[A] {\n  | Nil\n  | Cons A L[A]\n\
         \x20 pub fn len (self : view Self) -> Int = match self {\n    | Nil -> 0\n    | Cons h t -> 1 + t.len\n  }\n\
         \x20 pub fn push (self : Self) (x : A) -> L[A] = Cons x self\n}\n\
         fn main () -> Int = (Nil |> push 1).len + (Cons 2 (Cons 3 Nil)).len\n",
        "3",
    );
    value(
        "read_pipe",
        &format!("{COUNTER}fn main () -> Int = Counter.make 5 |> get\n"),
        "5",
    );
}

#[test]
fn a_read_of_a_method_inside_a_recursive_method_is_a_call() {
    value(
        "read_recursive_private",
        "type L[A] {\n  | Nil\n  | Cons A L[A]\n\
         \x20 fn len (self : view Self) = match self {\n    | Nil -> 0\n    | Cons h t -> 1 + t.len\n  }\n}\n\
         fn main () -> Int = (Cons 1 (Cons 2 Nil)).len\n",
        "2",
    );
}

#[test]
fn a_method_with_no_parameters_is_read_without_parentheses() {
    value(
        "no_parameters_read",
        &format!("{COUNTER}fn main () -> Int = (Counter.make 6).get\n"),
        "6",
    );
}

#[test]
fn a_method_read_that_needs_arguments_is_reported_with_its_arity() {
    rejected(
        "needs_arguments",
        &format!("{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 1 }}\n  c.add\n}}\n"),
        &["unknown-name 10:5"],
    );
}

#[test]
fn a_method_with_no_parameters_called_with_parentheses_is_an_arity_error() {
    rejected(
        "with_parentheses",
        &format!(
            "{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 1 }}\n  c.get ()\n}}\n"
        ),
        &["wrong-argument-count 10:5"],
    );
}

#[test]
fn a_method_whose_result_is_recursive_without_annotation_runs() {
    value(
        "recursive_group_resolves",
        "type Tree {\n  | Leaf\n  | Node (Box[Int]) Tree\n\
         \x20 pub fn size (self : view Self) -> Int = match self {\n    | Leaf -> 0\n    | Node b t -> b.size + t.size\n  }\n}\n\
         type Leaf2 {\n  k : Int\n  pub fn size (self : view Self) -> Int = self.k\n}\n\
         type Box[A] {\n  v : Leaf2\n  w : A\n  fn size (self : view Self) = self.v.size\n}\n\
         fn main () -> Int = (Tree.Node (Box { v = Leaf2 { k = 3 }, w = 1 }) Tree.Leaf).size\n",
        "3",
    );
}

#[test]
fn a_recursive_result_that_nothing_determines_is_reported_at_its_name() {
    rejected(
        "undetermined_result",
        "fn g (x : Int) = g x\nfn main () -> Int = 0\n",
        &["type-annotation-needed 1:4"],
    );
}

#[test]
fn a_unit_value_that_is_not_a_literal_is_sequenced_before_a_function_with_no_parameters() {
    value(
        "pipe_unit_expression",
        "type Other {\n  k : Int\n  pub fn seven (self : view Self) -> Int = self.k\n}\n\
         fn seven () -> Int = 7\n\
         fn g () -> () = ()\n\
         fn main () -> Int = (g ()) |> seven\n",
        "7",
    );
}

#[test]
fn a_pipe_into_a_function_with_no_parameters_is_not_hijacked_by_a_method() {
    rejected(
        "pipe_function_not_hijacked",
        "type Other {\n  k : Int\n  pub fn seven (self : view Self) -> Int = self.k\n}\n\
         fn seven () -> Int = 7\n\
         fn main () -> Int = (Other { k = 2 }) |> seven\n",
        &["wrong-argument-count 6:22"],
    );
}

#[test]
fn a_method_called_without_a_receiver_is_reported() {
    rejected(
        "no_receiver",
        &format!("{COUNTER}fn main () -> Int = get 3\n"),
        &["unknown-name 8:21"],
    );
}

#[test]
fn a_wrong_number_of_arguments_does_not_count_self() {
    rejected(
        "arity",
        &format!(
            "{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 1 }}\n  c.add ()\n}}\n"
        ),
        &["type-mismatch 10:9"],
    );
    rejected(
        "arity_too_many",
        &format!("{COUNTER}fn main () -> Int = {{\n  let c = Counter {{ n = 1 }}\n  c.get 3\n}}\n"),
        &["wrong-argument-count 10:5"],
    );
}

#[test]
fn a_method_and_a_field_with_one_name_are_reported() {
    rejected(
        "clash",
        "type Node {\n  v : Int\n  pub fn v (self : view Self) -> Int = 1\n}\nfn main () -> Int = 0\n",
        &["duplicate-name 3:10"],
    );
}

#[test]
fn a_method_called_on_an_int_is_reported() {
    rejected(
        "on_int",
        "fn main () -> Int = {\n  let k = 3\n  k.get ()\n}\n",
        &["unknown-name 3:5"],
    );
}

#[test]
fn a_method_result_is_checked_against_its_declared_type() {
    rejected(
        "result",
        &format!("{COUNTER}fn main () -> Bool = (Counter {{ n = 1 }}).get\n"),
        &["type-mismatch 8:42"],
    );
}
