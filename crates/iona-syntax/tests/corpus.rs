//! A positive corpus: programs that use every production of the grammar. Each must parse with
//! no diagnostics, and its tree must be well formed.

mod common;

use common::{check, well_formed};

fn assert_clean(source: &str) {
    let checked = check(source);
    assert_eq!(
        checked.diagnostics(),
        Vec::<String>::new(),
        "source:\n{source}"
    );
    assert!(
        well_formed(&checked.parsed.tree),
        "malformed tree for:\n{source}"
    );
}

#[test]
fn imports() {
    assert_clean(
        "import std.io\nimport std.io as io\nimport std.list with List, map, Nil\nimport a.b.c with x as y\n",
    );
    assert_clean("pub import a.b with x, T as U, Some\n");
    assert_clean("pub import a.b as q with x\n");
    assert_clean("import a.b with x as y, T as Z\nfn f () -> Int = 1\n");
}

#[test]
fn functions_with_every_clause() {
    assert_clean("fn f () -> Int = 1\n");
    assert_clean("pub fn f (x : Int) (y : view Money) -> Int !{io.read, net.*} = x\n");
    assert_clean("fn first[A] (xs : view List[A]) -> A from xs where A: Eq = xs.head\n");
    assert_clean(
        "fn g[A: Type -> Type, B: (Type -> Type) -> Type] (x : A) -> B[A] where A == A, B: Show + Eq = x\n",
    );
    assert_clean("fn h (f : fn (view A) -> B !!) -> () = ()\n");
    assert_clean("fn k (f : once edit fn () -> Int) -> Int = f ()\n");
    assert_clean("fn disjoint_pair (a : edit Box) (b : edit Box) -> () where disjoint a b = ()\n");
    assert_clean("fn intrinsic (x : Int) -> Int\n");
    assert_clean("fn eff () -> Int !! = 1\n");
    assert_clean("fn rows (x : Int) -> Int ! Caps = 1\n");
    assert_clean("fn ret (x : Int) -> Int !{file.read} = 1\n");
    assert_clean("fn wrap (x : Int) -> Result[Int, IoError | ParseError] !! = Ok x\n");
    assert_clean("fn unit_params () = ()\n");
}

#[test]
fn records_sums_and_distinct_types() {
    assert_clean("type Point {\n  x : Int\n  y : Int\n}\n");
    assert_clean("type Point { x : Int, y : Int }\n");
    assert_clean(
        "type List[A] {\n  | Nil\n  | Cons A List[A]\n\n  pub fn len (self : view Self) -> Int = 0\n}\n",
    );
    assert_clean("type Shape {\n  | Circle { radius : Int }\n  | Square Int\n}\n");
    assert_clean("type Money = Int derives Eq, Ord, Add, Sub\n");
    assert_clean("type Money = Int derives Eq {\n  pub fn zero () -> Money = Money 0\n}\n");
    assert_clean("type Empty {}\n");
    assert_clean(
        "type Account {\n  owner : String\n  balance : Money\n\n  pub fn deposit (self : edit Self) (amount : Money) -> () =\n    self.balance := self.balance + amount\n}\n",
    );
    assert_clean("pub opaque type Handle { id : Int }\n");
    assert_clean("type Pair[A, B] derives Eq { first : A, second : B }\n");
}

#[test]
fn aliases_and_lang_items() {
    assert_clean("alias Caps = {file.read, net.*}\n");
    assert_clean("alias Name = String\n");
    assert_clean("alias Stream[A] = fn (view A) -> ()\n");
    assert_clean("lang \"bool\" type Bool { | False | True }\n");
}

#[test]
fn sessions() {
    assert_clean("session Ping = send Int then recv Int then end\n");
    assert_clean("session Loop = send Int then Loop\n");
    assert_clean(
        "session Choice = choose Ops {\n  | Add -> send Int then end\n  | Quit -> end\n}\n",
    );
    assert_clean("session Peer = offer Ops { | Add -> recv Int then end | Quit -> end }\n");
    assert_clean("session Flip = dual Ping\n");
    assert_clean("session Pair[A] = send (A, Int) then (recv A then end)\n");
}

#[test]
fn traits_and_impls() {
    assert_clean(
        "trait Eq {\n  fn eq (a : view Self) (b : view Self) -> Bool\n  fn ne (a : view Self) (b : view Self) -> Bool = not (a.eq b)\n}\n",
    );
    assert_clean(
        "trait Container[A] where A: Eq {\n  type Item : Type\n  fn first (self : view Self) -> Item\n}\n",
    );
    assert_clean("impl Eq for Int {\n  fn eq (a : view Int) (b : view Int) -> Bool = a == b\n}\n");
    assert_clean(
        "impl[A] Show for List[A] where A: Show {\n  type Output = String\n  fn show (self : view Self) -> String = \"list\"\n}\n",
    );
}

#[test]
fn resources() {
    assert_clean(
        "resource file {\n  fn read [path: Path] (p : Path) -> Bytes\n  fn now -> Int\n  commute read, write\n}\n",
    );
}

#[test]
fn tests_blocks() {
    assert_clean(
        "tests {\n  fn helper () -> Int = 1\n  test \"helper is one\" { helper () == 1 }\n}\n",
    );
}

#[test]
fn expressions_of_every_form() {
    assert_clean(
        "fn e () = {\n  let x : Int = 1\n  let Cons a rest = xs\n  let (p, q) = pair\n  let Point { x = a, y = _ } = pt\n  if x == 1 { 2 } else if x == 2 { 3 } else { 4 }\n  match x {\n    | 0 -> 1\n    | -1 -> 2\n    | Foo.Bar a b -> 3\n    | _ -> 4\n  }\n  speculate { x }\n  xs |> map (fn o -> o.total) |> take 3 |> collect\n  file.read p?\n  pair.first\n  (a, b)\n  Point { x = 1, y = 2 }\n  f[Int, {file.read}] x\n  not a and b or c\n  -x * 2 % 3\n}\n",
    );
}

#[test]
fn a_program_with_several_items() {
    assert_clean(
        "// Doc for the module.\n\n// A list.\ntype List[A] { | Nil | Cons A List[A] }\n\nfn main () -> Int = 0\n",
    );
}

#[test]
fn semicolons_separate_items_on_one_line() {
    assert_clean("fn a () = 1; fn b () = 2\n");
}

#[test]
fn empty_file_and_comments_only() {
    assert_clean("");
    assert_clean("// nothing here\n");
}

#[test]
fn a_match_inside_parentheses_across_lines() {
    assert_clean("fn m (x : Int) -> Int = (match x {\n  | 0 -> 1\n  | _ -> 2\n})\n");
}

#[test]
fn indexes_and_type_arguments_after_values() {
    assert_clean("fn f () -> Int = v[0] + w.items[i + 1] + g[Int, {file.read}] 2\n");
    assert_clean("fn f () -> Int = match v[(a)] {\n  | Some x -> x\n  | None -> 0\n}\n");
    assert_clean("fn f () -> Int = m[a][b].x\n");
}
