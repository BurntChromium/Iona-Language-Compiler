//! Constructs the compiler does not support yet must be rejected with their own diagnostic. A
//! binder that such a construct leaves unbound must not reach a compiler bug: the diagnostic
//! explains it. Each program below uses a construct that is not supported, with binders in the
//! places that construct does not desugar, and the driver must report no bug. Generic programs
//! are well-typed and are accepted by checking; running them is reported elsewhere.

use iona::pipeline::load_program;
use iona_base::SourceMap;

fn reads_without_bug(name: &str, text: &str) {
    let dir = std::env::temp_dir().join(format!("iona-unsupported-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("unsupported.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug for an unsupported construct: {:?}",
        read.bugs.iter().map(|b| b.check).collect::<Vec<_>>()
    );
    assert!(
        read.diagnostics
            .iter()
            .any(|d| d.severity() == iona_base::Severity::Error),
        "{name}: the program is rejected"
    );
}

#[test]
fn a_pattern_on_a_generic_constructor_binds_its_parts() {
    accepted_without_bug(
        "generic_ctor",
        "type L[A] { | Nil | Cons A L[A] }\n\
         fn f (xs : L[Int]) -> Int = match xs {\n  | Nil -> 0\n  | Cons h t -> h\n}\n\
         fn main () -> Int = 1\n",
    );
}

#[test]
fn a_generic_constructor_in_a_nested_pattern_binds_its_parts() {
    accepted_without_bug(
        "generic_nested",
        "type L[A] { | Nil | Cons A L[A] }\n\
         type P { x : Int, y : Int }\n\
         fn f (xs : L[Int]) -> Int = match xs {\n  | Nil -> 0\n  | Cons h Nil -> h + 1\n  | Cons h (Cons k t) -> h + k\n}\n\
         fn main () -> Int = 1\n",
    );
}

#[test]
fn a_generic_function_result_binds_its_uses() {
    accepted_without_bug(
        "generic_fn",
        "fn id[A] (x : A) -> A = x\n\
         fn main () -> Int = {\n  let y = id 1\n  let z = y + 1\n  z\n}\n",
    );
}

fn accepted_without_bug(name: &str, text: &str) {
    let dir = std::env::temp_dir().join(format!("iona-generic-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("generic.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug for a generic program: {:?}",
        read.bugs.iter().map(|b| b.check).collect::<Vec<_>>()
    );
    assert!(
        !read
            .diagnostics
            .iter()
            .any(|d| d.severity() == iona_base::Severity::Error),
        "{name}: a well-typed generic program is accepted"
    );
}

#[test]
fn a_tuple_pattern_binds_its_parts() {
    reads_without_bug(
        "tuple",
        "fn main () -> Int = {\n  let (a, b) = (1, 2)\n  a + b\n}\n",
    );
}

#[test]
fn a_generic_type_annotation_in_a_let_binds_its_uses() {
    accepted_without_bug(
        "generic_let",
        "type L[A] { | Nil | Cons A L[A] }\n\
         fn main () -> Int = {\n  let xs : L[Int] = Cons 1 Nil\n  match xs {\n    | Nil -> 0\n    | Cons h t -> h\n  }\n}\n",
    );
}
