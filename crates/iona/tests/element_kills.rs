//! The adversarial matrix of element references (roadmap item 15a): every write that can kill a
//! reference, by every kind of reference to an element, in every context that can reach it. A cell
//! is rejected with the kill it makes, or, when the write leaves the reference valid, it runs with
//! no fault.
//!
//! Each cell is one program, built from three choices:
//! - the container that holds the elements: a raw `Buf[E]`, a user generic record `W[E]` with its
//!   own accessors, or `Vec[E]`;
//! - the nesting of the element: `E` holds a `Buf[Int]` (one level), or a `Vec[Vec[Int]]` (two
//!   levels), so a reference can name the element, its payload, or an element of the payload;
//! - the context, the write and the reference.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

const IMPORT: &str = "import std.internals.buffers with Buf, buf_new, buf_push, buf_at, \
buf_at_edit, buf_pop, buf_grow, buf_len, buf_slice, slice_len, slice_at, Slice\n\
import std.vec with Vec\nimport std.option with Option, Some, None\n";

/// The user generic record used as the container of the `W` kind, with its own accessors.
const WRAP: &str = "type W[T] {
  b : Buf[T]
  pub fn at (self : view Self) (i : Int) -> Option[view T] = buf_at self.b i
  pub fn at_edit (self : edit Self) (i : Int) -> Option[edit T] = buf_at_edit self.b i
}
";

/// The container kinds: the type of a container of `E`, and the code that reads, writes and
/// builds one.
#[derive(Clone, Copy)]
enum Kind {
    Buf,
    Wrap,
    Vec,
}

const KINDS: [Kind; 3] = [Kind::Buf, Kind::Wrap, Kind::Vec];

impl Kind {
    fn name(self) -> &'static str {
        match self {
            Kind::Buf => "buf",
            Kind::Wrap => "wrap",
            Kind::Vec => "vec",
        }
    }

    /// The type of the container, with `E` as its element type.
    fn ty(self) -> &'static str {
        match self {
            Kind::Buf => "Buf[E]",
            Kind::Wrap => "W[E]",
            Kind::Vec => "Vec[E]",
        }
    }

    /// A view of the element at 0 of the container `src`.
    fn view_at(self, src: &str) -> String {
        match self {
            Kind::Buf => format!("buf_at {src} 0"),
            Kind::Wrap => format!("{src}.at 0"),
            Kind::Vec => format!("{src}.get 0"),
        }
    }

    /// A slice of the whole buffer of the container `src`.
    fn slice_of(self, src: &str) -> String {
        match self {
            Kind::Buf => format!("buf_slice {src}"),
            Kind::Wrap => format!("buf_slice {src}.b"),
            Kind::Vec => format!("buf_slice {src}.buf"),
        }
    }

    /// An edit of the element at 0 of the container `n`.
    fn edit_at(self, n: &str) -> String {
        match self {
            Kind::Buf => format!("buf_at_edit {n} 0"),
            Kind::Wrap => format!("{n}.at_edit 0"),
            Kind::Vec => format!("{n}.get_mut 0"),
        }
    }

    /// The write of a cell, on the container `n`. `push` is a value of the element type.
    fn write(self, kind: &str, n: &str, push: &str) -> String {
        match (kind, self) {
            ("element", _) => format!(
                "match {} {{\n | Some w -> {{ w := Nil }}\n | None -> ()\n }}",
                self.edit_at(n)
            ),
            ("pop", Kind::Buf) => format!("let q = buf_pop {n}"),
            ("pop", Kind::Wrap) => format!("let q = buf_pop {n}.b"),
            ("pop", Kind::Vec) => format!("let q = {n}.pop"),
            ("grow", Kind::Buf) => format!("buf_grow {n} 5"),
            ("grow", Kind::Wrap) => format!("buf_grow {n}.b 5"),
            ("grow", Kind::Vec) => format!("{n}.push ({push})"),
            ("overwrite", Kind::Buf) => format!("{n} := buf_new 4"),
            ("overwrite", Kind::Wrap) => format!("{n}.b := buf_new 4"),
            ("overwrite", Kind::Vec) => format!("{n} := Vec.new ()"),
            ("move", _) => format!("let m = {n}"),
            _ => unreachable!("a write of the matrix"),
        }
    }

    /// The function that builds a container holding one element, `mk`.
    fn make(self, push: &str) -> String {
        match self {
            Kind::Buf => format!(
                "fn mk () -> Buf[E] = {{\n  let b = buf_new 2\n  let r = buf_push b ({push})\n  b\n}}\n"
            ),
            Kind::Wrap => format!(
                "fn mk () -> W[E] = {{\n  let b = W {{ b = buf_new 2 }}\n  let s = buf_push b.b ({push})\n  b\n}}\n"
            ),
            Kind::Vec => format!(
                "fn mk () -> Vec[E] = {{\n  let b = Vec.new ()\n  b.push ({push})\n  b\n}}\n"
            ),
        }
    }
}

/// How deep the payload of an element goes.
#[derive(Clone, Copy)]
enum Nesting {
    /// `E` holds a `Buf[Int]`.
    One,
    /// `E` holds a `Vec[Vec[Int]]`.
    Two,
}

const NESTINGS: [Nesting; 2] = [Nesting::One, Nesting::Two];

impl Nesting {
    fn name(self) -> &'static str {
        match self {
            Nesting::One => "one",
            Nesting::Two => "two",
        }
    }

    /// The type declaration of `E`, and the functions that build its payload.
    fn head(self) -> &'static str {
        match self {
            Nesting::One => {
                "type E { | Full Buf[Int] | Nil }
fn mkin () -> Buf[Int] = {
  let c = buf_new 2
  let r = buf_push c 5
  c
}
"
            }
            Nesting::Two => {
                "type E { | Full Vec[Vec[Int]] | Nil }
fn mkin () -> Vec[Vec[Int]] = {
  let c = Vec.new ()
  let x = Vec.new ()
  let r = x.push 5
  let s = c.push x
  c
}
"
            }
        }
    }

    /// The expression of an element holding a payload.
    fn full(self) -> &'static str {
        "Full (mkin ())"
    }

    /// The length of a payload.
    fn len(self, inner: &str) -> String {
        match self {
            Nesting::One => format!("buf_len {inner}"),
            Nesting::Two => format!("{inner}.len"),
        }
    }

    /// A view of the first element of a payload.
    fn first(self, inner: &str) -> String {
        match self {
            Nesting::One => format!("buf_at {inner} 0"),
            Nesting::Two => format!("{inner}.get 0"),
        }
    }

    /// The value of a view of the first element of a payload, plus one.
    fn plus_one(self, x: &str) -> String {
        match self {
            Nesting::One => format!("{x} + 1"),
            Nesting::Two => format!("{x}.len + 1"),
        }
    }
}

/// The arms that take a reference of `reference` from `source`, write, and use the reference.
fn arms(nesting: Nesting, source: &str, write: &str, reference: &str) -> String {
    match reference {
        "element" => format!(
            "match {source} {{\n | Some v -> {{\n {write}\n match v {{ | Full i -> 1 | Nil -> 2 }}\n }}\n | None -> 0\n }}"
        ),
        "payload" => format!(
            "match {source} {{\n | Some v -> match v {{\n | Full inner -> {{\n {write}\n {} }}\n | Nil -> 1\n }}\n | None -> 0\n }}",
            nesting.len("inner")
        ),
        "nested" => format!(
            "match {source} {{\n | Some v -> match v {{\n | Full inner -> match {} {{\n | Some x -> {{\n {write}\n {} }}\n | None -> 3\n }}\n | Nil -> 1\n }}\n | None -> 0\n }}",
            nesting.first("inner"),
            nesting.plus_one("x")
        ),
        _ => unreachable!("a reference of the matrix"),
    }
}

/// The program of a cell: the context that reaches the reference and performs the write.
///
/// A reference is either an element, a payload or a nested element, taken from the container (the
/// `reference` names one of these), or the same taken through a slice of the container: the name is
/// `slice:` and one of them. The reference `slice` is the slice itself, read after the write.
fn program(
    kind: Kind,
    nesting: Nesting,
    context: &str,
    write_kind: &str,
    reference: &str,
) -> String {
    let push = nesting.full();
    let ty = kind.ty();
    if context == "param" {
        return param_program(kind, nesting, write_kind, reference);
    }
    if let Some(base) = reference.strip_prefix("slice:") {
        return slice_element_program(kind, nesting, context, write_kind, base);
    }
    if reference == "slice" {
        return slice_program(kind, nesting, context, write_kind);
    }
    let body = match context {
        "same" => format!(
            "fn main () -> Int = {{\n let b = mk ()\n {}\n}}\n",
            arms(
                nesting,
                &kind.view_at("b"),
                &kind.write(write_kind, "b", push),
                reference
            )
        ),
        "alias" => format!(
            "fn go (a : edit {ty}) (r : view {ty}) -> Int = {{\n {}\n}}\nfn main () -> Int = {{\n let b = mk ()\n go b b\n}}\n",
            arms(
                nesting,
                &kind.view_at("r"),
                &kind.write(write_kind, "a", push),
                reference
            )
        ),
        "accessor" => format!(
            "fn acc (b : view {ty}) -> Option[view E] = {}\nfn acc2 (b : view {ty}) -> Option[view E] = acc b\nfn main () -> Int = {{\n let b = mk ()\n {}\n}}\n",
            kind.view_at("b"),
            arms(
                nesting,
                "acc2 b",
                &kind.write(write_kind, "b", push),
                reference
            )
        ),
        "callee" => format!(
            "fn clob (c : edit {ty}) -> Int = {{\n {}\n 0\n}}\nfn main () -> Int = {{\n let b = mk ()\n {}\n}}\n",
            kind.write(write_kind, "c", push),
            arms(nesting, &kind.view_at("b"), "let z = clob b", reference)
        ),
        _ => unreachable!("a context of the matrix"),
    };
    format!("{IMPORT}{WRAP}{}{}{body}", nesting.head(), kind.make(push))
}

/// A cell whose reference is an element, a payload or a nested element read through a slice.
fn slice_element_program(
    kind: Kind,
    nesting: Nesting,
    context: &str,
    write_kind: &str,
    base: &str,
) -> String {
    let push = nesting.full();
    let ty = kind.ty();
    let body = match context {
        "same" => format!(
            "fn main () -> Int = {{\n let b = mk ()\n let s = {}\n {}\n}}\n",
            kind.slice_of("b"),
            arms(
                nesting,
                "slice_at s 0",
                &kind.write(write_kind, "b", push),
                base
            )
        ),
        "alias" => format!(
            "fn go (a : edit {ty}) (r : view {ty}) -> Int = {{\n let s = {}\n {}\n}}\nfn main () -> Int = {{\n let b = mk ()\n go b b\n}}\n",
            kind.slice_of("r"),
            arms(
                nesting,
                "slice_at s 0",
                &kind.write(write_kind, "a", push),
                base
            )
        ),
        "accessor" => format!(
            "fn acc (s : view Slice[E]) -> Option[view E] = slice_at s 0\nfn main () -> Int = {{\n let b = mk ()\n let s = {}\n {}\n}}\n",
            kind.slice_of("b"),
            arms(nesting, "acc s", &kind.write(write_kind, "b", push), base)
        ),
        "callee" => format!(
            "fn clob (c : edit {ty}) -> Int = {{\n {}\n 0\n}}\nfn main () -> Int = {{\n let b = mk ()\n let s = {}\n {}\n}}\n",
            kind.write(write_kind, "c", push),
            kind.slice_of("b"),
            arms(nesting, "slice_at s 0", "let z = clob b", base)
        ),
        _ => unreachable!("a context of the matrix"),
    };
    format!("{IMPORT}{WRAP}{}{}{body}", nesting.head(), kind.make(push))
}

/// A cell whose reference is the slice itself, read after the write. A slice of a container reaches
/// its whole buffer, so the slice is killed by every write that kills an element's container, and
/// by no element write.
fn slice_program(kind: Kind, nesting: Nesting, context: &str, write_kind: &str) -> String {
    let push = nesting.full();
    let ty = kind.ty();
    let body = match context {
        "same" => format!(
            "fn main () -> Int = {{\n let b = mk ()\n let s = {}\n {}\n slice_len s\n}}\n",
            kind.slice_of("b"),
            kind.write(write_kind, "b", push)
        ),
        "alias" => format!(
            "fn go (a : edit {ty}) (r : view {ty}) -> Int = {{\n let s = {}\n {}\n slice_len s\n}}\nfn main () -> Int = {{\n let b = mk ()\n go b b\n}}\n",
            kind.slice_of("r"),
            kind.write(write_kind, "a", push)
        ),
        "callee" => format!(
            "fn clob (c : edit {ty}) -> Int = {{\n {}\n 0\n}}\nfn main () -> Int = {{\n let b = mk ()\n let s = {}\n let z = clob b\n slice_len s\n}}\n",
            kind.write(write_kind, "c", push),
            kind.slice_of("b")
        ),
        // A function cannot return a slice, so the slice is taken by a generic accessor only as a
        // parameter, and the accessor is not a context of the slice itself.
        _ => unreachable!("a context of the slice matrix"),
    };
    format!("{IMPORT}{WRAP}{}{}{body}", nesting.head(), kind.make(push))
}

/// A cell whose reference arrives as a parameter of the callee: the caller takes the reference from
/// the container and passes it, with the container as the edit parameter that performs the write.
/// The callee then uses its reference parameter after the write.
fn param_program(kind: Kind, nesting: Nesting, write_kind: &str, reference: &str) -> String {
    let push = nesting.full();
    let ty = kind.ty();
    let payload = match nesting {
        Nesting::One => "Buf[Int]",
        Nesting::Two => "Vec[Vec[Int]]",
    };
    let nested = match nesting {
        Nesting::One => "Int",
        Nesting::Two => "Vec[Int]",
    };
    let elem_use = "match x { | Full i -> 1 | Nil -> 2 }";
    let (param, use_x, produce) = match reference {
        "element" => (
            "E".to_string(),
            elem_use.to_string(),
            format!(
                "match {} {{\n | Some v -> rd v b\n | None -> 0\n }}",
                kind.view_at("b")
            ),
        ),
        "payload" => (
            payload.to_string(),
            nesting.len("x"),
            format!(
                "match {} {{\n | Some v -> match v {{\n | Full inner -> rd inner b\n | Nil -> 1\n }}\n | None -> 0\n }}",
                kind.view_at("b")
            ),
        ),
        "nested" => (
            nested.to_string(),
            nesting.plus_one("x"),
            format!(
                "match {} {{\n | Some v -> match v {{\n | Full inner -> match {} {{\n | Some x -> rd x b\n | None -> 3\n }}\n | Nil -> 1\n }}\n | None -> 0\n }}",
                kind.view_at("b"),
                nesting.first("inner")
            ),
        ),
        "slice" => (
            "Slice[E]".to_string(),
            "slice_len x".to_string(),
            format!("let s = {}\n rd s b", kind.slice_of("b")),
        ),
        "slice:element" => (
            "E".to_string(),
            elem_use.to_string(),
            format!(
                "let s = {}\n match slice_at s 0 {{\n | Some v -> rd v b\n | None -> 0\n }}",
                kind.slice_of("b")
            ),
        ),
        "slice:payload" => (
            payload.to_string(),
            nesting.len("x"),
            format!(
                "let s = {}\n match slice_at s 0 {{\n | Some v -> match v {{\n | Full inner -> rd inner b\n | Nil -> 1\n }}\n | None -> 0\n }}",
                kind.slice_of("b")
            ),
        ),
        "slice:nested" => (
            nested.to_string(),
            nesting.plus_one("x"),
            format!(
                "let s = {}\n match slice_at s 0 {{\n | Some v -> match v {{\n | Full inner -> match {} {{\n | Some x -> rd x b\n | None -> 3\n }}\n | Nil -> 1\n }}\n | None -> 0\n }}",
                kind.slice_of("b"),
                nesting.first("inner")
            ),
        ),
        _ => unreachable!("a reference of the parameter matrix"),
    };
    let callee = format!(
        "fn rd (x : view {param}) (c : edit {ty}) -> Int = {{\n {}\n {use_x}\n}}\n",
        kind.write(write_kind, "c", push)
    );
    let body = format!("fn main () -> Int = {{\n let b = mk ()\n {produce}\n}}\n");
    format!(
        "{IMPORT}{WRAP}{}{}{callee}{body}",
        nesting.head(),
        kind.make(push)
    )
}

/// The outcome of a cell: the error codes it is rejected with, or that it runs.
enum Outcome {
    Rejected(Vec<String>),
    Ran,
    /// Accepted by the checker, and then faulted at run time: the worst outcome.
    Faulted(String),
}

fn outcome(name: &str, text: &str) -> Outcome {
    let dir = std::env::temp_dir().join(format!("iona-kill-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path: PathBuf = dir.join("input.iona");
    std::fs::write(&path, text).unwrap();
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    std::fs::remove_dir_all(&dir).ok();
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    let codes: Vec<String> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name().to_string())
        .collect();
    if !codes.is_empty() {
        return Outcome::Rejected(codes);
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { run, .. }) => {
            assert!(run.leaks.is_empty(), "{name} leaves objects alive");
            Outcome::Ran
        }
        Ok(_) => Outcome::Faulted("did not run to a value".to_string()),
        Err(fault) => Outcome::Faulted(format!("{fault:?}")),
    }
}

/// The expected outcome of a cell. A whole-element write leaves a view of the element itself valid:
/// the element keeps its place. A move through a parameter is a move out of a reference.
fn expected(context: &str, write_kind: &str, reference: &str) -> &'static str {
    // An element write leaves every reference to the element, and the slice of the buffer, valid.
    if write_kind == "element" && matches!(reference, "element" | "slice" | "slice:element") {
        return "ran";
    }
    if write_kind == "move" && matches!(context, "alias" | "callee" | "param") {
        return "move-out-of-reference";
    }
    "use-after-kill"
}

/// Runs every cell, and returns the cells whose outcome differs from the expected one.
fn failing_cells() -> Vec<String> {
    let mut failures = Vec::new();
    for kind in KINDS {
        for nesting in NESTINGS {
            for context in ["same", "alias", "accessor", "callee", "param"] {
                for write_kind in ["element", "pop", "grow", "overwrite", "move"] {
                    for reference in [
                        "element",
                        "payload",
                        "nested",
                        "slice",
                        "slice:element",
                        "slice:payload",
                        "slice:nested",
                    ] {
                        // A slice is not returned, so the slice itself has no accessor context.
                        if reference == "slice" && context == "accessor" {
                            continue;
                        }
                        let name = format!(
                            "{}-{}-{context}-{write_kind}-{reference}",
                            kind.name(),
                            nesting.name()
                        );
                        let text = program(kind, nesting, context, write_kind, reference);
                        let want = expected(context, write_kind, reference);
                        let got = match outcome(&name, &text) {
                            Outcome::Ran => "ran".to_string(),
                            Outcome::Rejected(codes) => codes.join(","),
                            Outcome::Faulted(why) => format!("FAULT {why}"),
                        };
                        if got != want {
                            failures.push(format!("{name}: expected {want}, got {got}"));
                        }
                    }
                }
            }
        }
    }
    failures
}

#[test]
fn every_cell_of_the_matrix_has_its_outcome() {
    let failures = failing_cells();
    assert!(
        failures.is_empty(),
        "matrix cells differ:\n{}",
        failures.join("\n")
    );
}

/// A callee that overwrites an element through a parameter, reached through an alias and through
/// a reference that a generic accessor (`Vec.get`) returns from a nested vector. The checker must
/// reject it: running it frees the payload the reference names.
#[test]
fn a_write_through_an_alias_kills_a_nested_reference_from_a_generic_accessor() {
    let text = format!(
        "{IMPORT}type E {{ | Full Vec[Vec[Int]]
  | Nil }}
fn zap (e : edit E) -> Int = {{ e := Nil
  0 }}
fn f (a : view Vec[E]) (c : edit Vec[E]) -> Int = match a[0] {{
  | Some e -> match e {{
      | Full i -> match i[0] {{
          | Some inner -> match c.get_mut 0 {{
              | Some w -> {{ let z = zap w
                  inner.len }}
              | None -> 1 }}
          | None -> 2 }}
      | Nil -> 3 }}
  | None -> 4 }}
fn main () -> Int = {{ let v = Vec.new ()
  let x = Vec.new ()
  let y = Vec.new ()
  let a = x.push y
  let b = v.push (Full x)
  f v v }}\n"
    );
    match outcome("reported", &text) {
        Outcome::Rejected(codes) => assert_eq!(codes, vec!["use-after-kill".to_owned()]),
        Outcome::Ran => panic!("the program is accepted and runs"),
        Outcome::Faulted(why) => panic!("the program is accepted and faults: {why}"),
    }
}
