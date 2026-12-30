//! Traits (slice one): a trait declares methods over its own `Self`, a data type implements it once,
//! a bound on a type parameter lets its methods be called, and a call of a generic function needs
//! an implementation for each bound. Well-formed programs run to the value they state; ill-formed
//! ones get the diagnostic of their rule, at the place the rule names.

use std::path::PathBuf;

use iona::pipeline::{Failure, Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

/// The errors a program gets, as `code line:column` of each primary label, and the bugs.
fn errors(name: &str, text: &str) -> (Vec<String>, Vec<&'static str>) {
    let dir = std::env::temp_dir().join(format!("iona-traits-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("traits.iona");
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

/// A well-formed program is accepted with no error and no bug.
fn accepted(name: &str, text: &str) {
    let (found, bugs) = errors(name, text);
    assert!(bugs.is_empty(), "{name}: a compiler bug: {bugs:?}");
    assert_eq!(found, Vec::<String>::new(), "{name}: rejected");
}

/// An ill-formed program gets exactly these errors, each at its place.
fn rejected(name: &str, text: &str, want: &[&str]) {
    let (found, bugs) = errors(name, text);
    assert!(bugs.is_empty(), "{name}: a compiler bug: {bugs:?}");
    assert_eq!(found, want, "{name}");
}

/// Runs a program: it must check cleanly, run to a value, and leave no object alive. Returns the
/// printed value.
fn run_value(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-traits-run-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("program.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    let errors: Vec<&str> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| d.code.name())
        .collect();
    assert!(errors.is_empty(), "{name}: rejected: {errors:?}");
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => {
            assert!(
                run.leaks.is_empty(),
                "{name}: {} objects left alive",
                run.leaks.len()
            );
            text
        }
        Ok(Ran::Stop { name: stop, .. }) => panic!("{name}: stopped: {stop}"),
        Err(Failure::Bug(message)) => panic!("{name}: bug: {message}"),
        Err(Failure::Fault(message)) => panic!("{name}: fault: {message}"),
        Err(Failure::Unsupported { what, .. }) => panic!("{name}: unsupported: {what}"),
    }
}

const SHOW: &str = "trait Show {\n  fn show (self : view Self) -> Int\n}\n";
const POINT: &str = "type Point {\n  x : Int\n  y : Int\n}\n";
const POINT_SHOW: &str =
    "impl Show for Point {\n  fn show (self : view Point) -> Int = self.x + self.y\n}\n";

// ----- Clean programs -----

#[test]
fn a_method_of_an_implementation_is_accepted() {
    accepted(
        "method",
        &format!("{POINT}{SHOW}{POINT_SHOW}fn main () -> Int = (Point {{ x = 1, y = 2 }}).show\n"),
    );
}

#[test]
fn a_bounded_parameter_has_the_trait_methods() {
    accepted(
        "bounded",
        &format!(
            "{POINT}{SHOW}{POINT_SHOW}fn twice[T] (v : view T) -> Int where T : Show = v.show + v.show\n\
             fn main () -> Int = twice (Point {{ x = 1, y = 2 }})\n"
        ),
    );
}

#[test]
fn a_bound_is_passed_on_by_a_caller_with_the_same_bound() {
    accepted(
        "forwarded",
        &format!(
            "{POINT}{SHOW}{POINT_SHOW}fn twice[T] (v : view T) -> Int where T : Show = v.show + v.show\n\
             fn quad[T] (v : view T) -> Int where T : Show = twice v + twice v\n\
             fn main () -> Int = quad (Point {{ x = 1, y = 2 }})\n"
        ),
    );
}

// ----- Running -----

#[test]
fn a_method_call_runs_the_implementation() {
    assert_eq!(
        run_value(
            "run_method",
            &format!(
                "{POINT}{SHOW}{POINT_SHOW}fn main () -> Int = (Point {{ x = 1, y = 2 }}).show\n"
            ),
        ),
        "3"
    );
}

#[test]
fn a_bounded_call_runs_each_use_at_its_implementation() {
    assert_eq!(
        run_value(
            "run_bounded",
            &format!(
                "{POINT}{SHOW}{POINT_SHOW}\
                 type Box {{\n  n : Int\n}}\n\
                 impl Show for Box {{\n  fn show (self : view Box) -> Int = self.n * 10\n}}\n\
                 fn twice[T] (v : view T) -> Int where T : Show = v.show + v.show\n\
                 fn quad[T] (v : view T) -> Int where T : Show = twice v + twice v\n\
                 fn main () -> Int = quad (Point {{ x = 1, y = 2 }}) + quad (Box {{ n = 1 }})\n"
            ),
        ),
        "52"
    );
}

#[test]
fn a_trait_method_on_a_data_type_with_no_bound_runs() {
    assert_eq!(
        run_value(
            "run_plain",
            &format!(
                "{POINT}{SHOW}{POINT_SHOW}fn read (p : view Point) -> Int = p.show * 2\n\
                 fn main () -> Int = read (Point {{ x = 4, y = 5 }})\n"
            ),
        ),
        "18"
    );
}

// ----- Ill-formed programs -----

#[test]
fn a_trait_function_without_self_runs() {
    let text = "trait Default {\n  fn default () -> Self\n}\n\
type Count { n : Int }\n\
impl Default for Count {\n  fn default () -> Count = Count { n = 7 }\n}\n\
fn make[T] () -> T where T : Default = Default.default ()\n\
fn main () -> Int = {\n  let c : Count = make ()\n  c.n\n}\n";
    assert_eq!(run_value("no_self", text), "7");
}

#[test]
fn an_unknown_trait_is_reported_where_it_is_named() {
    rejected(
        "unknown_trait",
        &format!(
            "{POINT}impl Nope for Point {{\n  fn show (self : view Point) -> Int = 1\n}}\nfn main () -> Int = 0\n"
        ),
        &["unknown-trait 5:6"],
    );
}

#[test]
fn a_missing_method_is_reported_at_the_implementation() {
    rejected(
        "missing",
        &format!(
            "{POINT}trait Both {{\n  fn show (self : view Self) -> Int\n  fn size (self : view Self) -> Int\n}}\n\
             impl Both for Point {{\n  fn show (self : view Point) -> Int = 1\n}}\nfn main () -> Int = 0\n"
        ),
        &["missing-method 9:1"],
    );
}

#[test]
fn an_extra_method_is_reported_where_it_is_declared() {
    rejected(
        "extra",
        &format!(
            "{POINT}{SHOW}impl Show for Point {{\n  fn show (self : view Point) -> Int = 1\n  \
             fn extra (self : view Point) -> Int = 2\n}}\nfn main () -> Int = 0\n"
        ),
        &["extra-method 10:6"],
    );
}

#[test]
fn a_method_with_another_signature_is_reported() {
    rejected(
        "signature",
        &format!(
            "{POINT}{SHOW}impl Show for Point {{\n  fn show (self : view Point) -> Bool = True\n}}\nfn main () -> Int = 0\n"
        ),
        &["signature-mismatch 9:6"],
    );
}

#[test]
fn a_second_implementation_for_a_type_is_a_duplicate() {
    rejected(
        "duplicate",
        &format!("{POINT}{SHOW}{POINT_SHOW}{POINT_SHOW}fn main () -> Int = 0\n"),
        &["duplicate-impl 11:1"],
    );
}

#[test]
fn a_type_that_does_not_implement_a_bound_is_refused_at_the_call() {
    rejected(
        "not_implemented",
        &format!(
            "{POINT}{SHOW}{POINT_SHOW}fn twice[T] (v : view T) -> Int where T : Show = v.show + v.show\n\
             fn main () -> Int = twice 3\n"
        ),
        &["trait-not-implemented 12:21"],
    );
}

#[test]
fn a_method_both_inherent_and_from_a_trait_is_ambiguous() {
    rejected(
        "clash",
        &format!(
            "type Point {{\n  x : Int\n  fn show (self : view Point) -> Int = 100\n}}\n{SHOW}impl Show for Point {{\n  fn show (self : view Point) -> Int = self.x\n}}\n\
             fn main () -> Int = (Point {{ x = 3 }}).show\n"
        ),
        &["ambiguous-method 11:39"],
    );
}

#[test]
fn an_implementation_for_a_generic_type_is_not_supported_yet() {
    rejected(
        "generic_impl",
        "type Box[A] {\n  | Full A\n  | Empty\n}\ntrait Show {\n  fn show (self : view Self) -> Int\n}\n\
         impl Show for Box[Int] {\n  fn show (self : view Box[Int]) -> Int = 1\n}\nfn main () -> Int = 0\n",
        &["not-supported-yet 8:15"],
    );
}

// ----- Tail calls with evidence -----

const AREA: &str = "trait Area {\n  fn area (self : view Self) -> Int\n}\n";
const SQUARE: &str = "type Sq {\n  s : Int\n}\n\
                      impl Area for Sq {\n  fn area (self : view Sq) -> Int = self.s * self.s\n}\n";

#[test]
fn a_self_tail_call_with_evidence_runs_in_constant_stack() {
    let text = format!(
        "{AREA}{SQUARE}partial fn loop[T] (x : view T) (n : Int) (acc : Int) -> Int where T : Area = \
         if n == 0 {{ acc }} else {{ loop x (n - 1) (acc + x.area) }}\n\
         partial fn main () -> Int = loop (Sq {{ s = 1 }}) 3000000 0\n"
    );
    assert_eq!(run_value("self_evidence", &text), "3000000");
}

#[test]
fn a_mutual_tail_call_with_evidence_runs_in_constant_stack() {
    let text = format!(
        "{AREA}{SQUARE}partial fn ev[T] (x : view T) (n : Int) (acc : Int) -> Int where T : Area = \
         if n == 0 {{ acc }} else {{ od x (n - 1) (acc + x.area) }}\n\
         partial fn od[T] (x : view T) (n : Int) (acc : Int) -> Int where T : Area = \
         if n == 0 {{ acc }} else {{ ev x (n - 1) (acc + x.area) }}\n\
         partial fn main () -> Int = ev (Sq {{ s = 1 }}) 3000000 0\n"
    );
    assert_eq!(run_value("mutual_evidence", &text), "3000000");
}

#[test]
fn a_method_that_recurses_through_its_trait_runs_in_constant_stack() {
    let text = "trait Walk {\n  partial fn walk (self : view Self) (n : Int) (acc : Int) -> Int\n}\n\
                type Sq {\n  s : Int\n}\n\
                impl Walk for Sq {\n  partial fn walk (self : view Sq) (n : Int) (acc : Int) -> Int = \
                if n == 0 { acc } else { self.walk (n - 1) (acc + self.s) }\n}\n\
                partial fn main () -> Int = (Sq { s = 1 }).walk 3000000 0\n";
    assert_eq!(run_value("through_trait", text), "3000000");
}

#[test]
fn a_tail_call_with_evidence_at_several_sites_runs_in_constant_stack() {
    let text = format!(
        "{AREA}{SQUARE}partial fn walk[T] (x : view T) (n : Int) (acc : Int) -> Int where T : Area = \
         if n == 0 {{ acc }} else {{ if n == 1 {{ walk x (n - 1) (acc + 1) }} else {{ \
         walk x (n - 1) (acc + x.area) }} }}\n\
         partial fn main () -> Int = walk (Sq {{ s = 1 }}) 3000000 0\n"
    );
    assert_eq!(run_value("several_sites", &text), "3000000");
}

// ----- Methods of a trait the type does not implement -----

#[test]
fn a_method_of_a_trait_the_type_does_not_implement_is_refused() {
    rejected(
        "unimplemented_field_read",
        "type Point {\n  x : Int\n  y : Int\n}\ntrait Other {\n  fn id (self : view Self) -> Int\n}\n\
         fn main () -> Int = (Point { x = 1, y = 2 }).id\n",
        &["trait-not-implemented 8:46"],
    );
}

#[test]
fn a_method_with_arguments_of_a_trait_the_type_does_not_implement_is_refused() {
    rejected(
        "unimplemented_call",
        "type Point {\n  x : Int\n  y : Int\n}\ntrait Other {\n  fn id (self : view Self) (k : Int) -> Int\n}\n\
         fn main () -> Int = (Point { x = 1, y = 2 }).id 3\n",
        &["trait-not-implemented 8:46"],
    );
}

#[test]
fn a_name_that_no_trait_declares_is_an_unknown_name() {
    rejected(
        "no_trait_declares",
        "type Point {\n  x : Int\n  y : Int\n}\ntrait Other {\n  fn id (self : view Self) -> Int\n}\n\
         fn main () -> Int = (Point { x = 1, y = 2 }).nothing\n",
        &["unknown-name 8:46"],
    );
}

// ----- Generic implementations -----

const SHOW_POINT: &str = "trait Show {\n  fn show (self : view Self) -> Int\n}\n\
                          type Point {\n  x : Int\n}\n\
                          impl Show for Point {\n  fn show (self : view Point) -> Int = self.x\n}\n\
                          type Box[A] {\n  | Full A\n  | Empty\n}\n\
                          impl[A] Show for Box[A] where A : Show {\n  \
                          fn show (self : view Box[A]) -> Int = match self {\n    \
                          | Full x -> x.show + 100\n    | Empty -> 0\n  }\n}\n\
                          fn none () -> Box[Point] = Empty\n";

#[test]
fn a_generic_implementation_runs_at_each_instance() {
    assert_eq!(
        run_value(
            "generic_impl_run",
            &format!(
                "{SHOW_POINT}fn main () -> Int = (Full (Point {{ x = 3 }})).show \
                 + (Full (Full (Point {{ x = 3 }}))).show + (none ()).show\n"
            ),
        ),
        "306"
    );
}

#[test]
fn a_bound_on_a_generic_type_is_passed_through_its_implementation() {
    assert_eq!(
        run_value(
            "generic_impl_bound",
            &format!(
                "{SHOW_POINT}fn sh[T] (b : view Box[T]) -> Int where T : Show = b.show\n\
                 fn main () -> Int = sh (Full (Point {{ x = 3 }})) + sh (Full (Full (Point {{ x = 1 }})))\n"
            ),
        ),
        "304"
    );
}

#[test]
fn a_generic_implementation_needs_the_bound_at_the_instance() {
    rejected(
        "generic_impl_missing",
        "trait Show {\n  fn show (self : view Self) -> Int\n}\n\
         type Box[A] {\n  | Full A\n  | Empty\n}\n\
         impl[A] Show for Box[A] where A : Show {\n  fn show (self : view Box[A]) -> Int = 1\n}\n\
         fn main () -> Int = (Full 3).show\n",
        &["trait-not-implemented 11:30"],
    );
}

#[test]
fn a_bound_on_a_parameter_the_head_does_not_mention_is_refused() {
    rejected(
        "paterson",
        "trait Show {\n  fn show (self : view Self) -> Int\n}\n\
         type Box[A] {\n  | Full A\n  | Empty\n}\n\
         impl[A, B] Show for Box[A] where B : Show {\n  fn show (self : view Box[A]) -> Int = 1\n}\n\
         fn main () -> Int = 0\n",
        &["paterson-condition 8:38"],
    );
}

#[test]
fn a_method_of_a_generic_implementation_at_a_larger_type_is_polymorphic_recursion() {
    rejected(
        "impl_polymorphic_recursion",
        "trait Show {\n  fn show (self : view Self) -> Int\n}\n\
         type Box[A] {\n  | Full A\n  | Empty\n}\n\
         fn grow[A] (b : view Box[A]) -> Box[Box[A]] = Full Empty\n\
         impl[A] Show for Box[A] where A : Show {\n  fn show (self : view Box[A]) -> Int = match self {\n    \
         | Full x -> 0\n    | Empty -> (grow self).show\n  }\n}\n\
         fn main () -> Int = 0\n",
        &["polymorphic-recursion 12:28"],
    );
}

// ----- Supertraits -----

const SUPER_POINT: &str = "trait Named {\n  fn name (self : view Self) -> Int\n}\n\
    trait Tagged where Self : Named {\n  fn tag (self : view Self) -> Int\n}\n\
    type Point {\n  x : Int\n}\n\
    impl Named for Point {\n  fn name (self : view Point) -> Int = self.x\n}\n\
    impl Tagged for Point {\n  fn tag (self : view Point) -> Int = self.x + 1\n}\n";

#[test]
fn a_bound_implies_its_supertraits_in_a_function() {
    assert_eq!(
        run_value(
            "supertrait_run",
            &format!(
                "{SUPER_POINT}fn both[T] (v : view T) -> Int where T : Tagged = v.name + v.tag\n\
                 fn main () -> Int = both (Point {{ x = 3 }})\n"
            ),
        ),
        "7"
    );
}

#[test]
fn a_supertrait_of_a_supertrait_is_implied_too() {
    assert_eq!(
        run_value(
            "supertrait_chain",
            &format!(
                "{SUPER_POINT}trait Sized where Self : Tagged {{\n  fn size (self : view Self) -> Int\n}}\n\
                 impl Sized for Point {{\n  fn size (self : view Point) -> Int = self.name * 10\n}}\n\
                 fn all[T] (v : view T) -> Int where T : Sized = v.size + v.name + v.tag\n\
                 fn main () -> Int = all (Point {{ x = 2 }})\n"
            ),
        ),
        "25"
    );
}

#[test]
fn an_implementation_needs_its_supertraits_implementations() {
    rejected(
        "supertrait_missing",
        "trait Named {\n  fn name (self : view Self) -> Int\n}\n\
         trait Tagged where Self : Named {\n  fn tag (self : view Self) -> Int\n}\n\
         type Point {\n  x : Int\n}\n\
         impl Tagged for Point {\n  fn tag (self : view Point) -> Int = 1\n}\n\
         fn main () -> Int = 0\n",
        &["trait-not-implemented 10:1"],
    );
}

#[test]
fn a_supertrait_cycle_is_refused_where_its_trait_is_declared() {
    rejected(
        "supertrait_cycle",
        "trait A where Self : B {\n  fn a (self : view Self) -> Int\n}\n\
         trait B where Self : A {\n  fn b (self : view Self) -> Int\n}\n\
         fn main () -> Int = 0\n",
        &["supertrait-cycle 1:7", "supertrait-cycle 4:7"],
    );
}

// ----- Default methods -----

const DEFAULTS: &str = "trait Show {\n  fn show (self : view Self) -> Int = 7\n  \
    fn twice (self : view Self) -> Int = self.show + self.show\n}\n\
    type Point {\n  x : Int\n}\n\
    impl Show for Point {\n  fn show (self : view Point) -> Int = self.x\n}\n\
    type Plain {\n  y : Int\n}\n\
    impl Show for Plain {}\n";

#[test]
fn a_default_method_runs_where_the_implementation_does_not_define_it() {
    assert_eq!(
        run_value(
            "default_run",
            &format!(
                "{DEFAULTS}fn main () -> Int = (Plain {{ y = 1 }}).show + (Plain {{ y = 1 }}).twice\n"
            ),
        ),
        "21"
    );
}

#[test]
fn an_implementation_overrides_a_default_method() {
    assert_eq!(
        run_value(
            "default_override",
            &format!(
                "{DEFAULTS}fn main () -> Int = (Point {{ x = 3 }}).show + (Point {{ x = 3 }}).twice\n"
            ),
        ),
        "9"
    );
}

#[test]
fn a_default_method_of_a_generic_implementation_uses_the_supertrait_evidence() {
    let text = "trait Named {\n  fn name (self : view Self) -> Int\n}\n\
        trait Tagged where Self : Named {\n  fn tag (self : view Self) -> Int = self.name + 1\n}\n\
        type Point {\n  x : Int\n}\n\
        impl Named for Point {\n  fn name (self : view Point) -> Int = self.x\n}\n\
        impl Tagged for Point {}\n\
        type Box[A] {\n  | Full A\n  | Empty\n}\n\
        impl[A] Named for Box[A] where A : Named {\n  fn name (self : view Box[A]) -> Int = match self {\n    \
        | Full x -> x.name\n    | Empty -> 0\n  }\n}\n\
        impl[A] Tagged for Box[A] where A : Tagged {}\n\
        fn main () -> Int = (Point { x = 4 }).tag + (Full (Point { x = 2 })).tag\n";
    assert_eq!(run_value("default_generic", text), "8");
}

#[test]
fn a_method_read_that_two_traits_declare_is_ambiguous() {
    rejected(
        "ambiguous_read",
        "trait A {\n  fn show (self : view Self) -> Int\n}\n\
         trait B {\n  fn show (self : view Self) -> Int = 3\n}\n\
         type Point {\n  x : Int\n}\n\
         impl A for Point {\n  fn show (self : view Point) -> Int = self.x\n}\n\
         impl B for Point {}\n\
         fn main () -> Int = (Point { x = 2 }).show\n",
        &["ambiguous-method 14:39"],
    );
}

/// The errors of a program of several modules, as [`errors`] gives them for one file. The entry is
/// `main.iona`, and the other modules are written beside it, under the names they are imported by.
fn errors_in_modules(name: &str, files: &[(&str, &str)]) -> (Vec<String>, Vec<&'static str>) {
    let dir = std::env::temp_dir().join(format!("iona-traits-mods-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    for (file, text) in files {
        std::fs::write(dir.join(file), text).expect("the module is written");
    }
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &dir.join("main.iona")).expect("the entry reads");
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

const TRAIT_MODULE: &str = "pub trait Show {\n  fn show (self : view Self) -> Int\n}\n";
const TYPE_MODULE: &str = "pub type Point {\n  x : Int\n}\n";

#[test]
fn an_implementation_in_a_module_of_neither_its_trait_nor_its_type_is_an_orphan() {
    let (found, bugs) = errors_in_modules(
        "orphan",
        &[
            ("traits.iona", TRAIT_MODULE),
            ("types.iona", TYPE_MODULE),
            (
                "main.iona",
                "import traits with Show\nimport types with Point\n\
                 impl Show for Point {\n  fn show (self : view Point) -> Int = self.x\n}\n\
                 fn main () -> Int = 0\n",
            ),
        ],
    );
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, vec!["orphan-impl 3:1".to_string()]);
}

#[test]
fn an_implementation_in_the_module_of_its_trait_for_another_modules_type_is_accepted() {
    let (found, bugs) = errors_in_modules(
        "not_orphan",
        &[
            ("types.iona", TYPE_MODULE),
            (
                "traits.iona",
                "import types with Point\n\
                 pub trait Show {\n  fn show (self : view Self) -> Int\n}\n\
                 impl Show for Point {\n  fn show (self : view Point) -> Int = self.x\n}\n",
            ),
            (
                "main.iona",
                "import traits with Show\nimport types with Point\n\
                 fn main () -> Int = (Point { x = 5 }).show\n",
            ),
        ],
    );
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found, Vec::<String>::new());
}

// ----- `Self` in an implementation is the whole head -----

/// A trait with a required method returning `Self`, a default that takes `Self`, a type, and a generic
/// implementation over a box whose `Self` is the head at its parameter, `Box[A]`. The spelled-out
/// variant writes the head instead of `Self` everywhere in the implementation.
const AREA_SELF: &str = "trait Area {\n  fn area (self : view Self) -> Int\n  fn grow (self : view Self) -> Self\n  \
    fn both (self : view Self) (other : view Self) -> Int = self.area + other.area\n}\n\
    type Sq {\n  s : Int\n}\n\
    impl Area for Sq {\n  fn area (self : view Self) -> Int = self.s * self.s\n  \
    fn grow (self : view Self) -> Self = Sq { s = self.s + 1 }\n}\n\
    type Box[A] {\n  v : A\n}\n\
    impl[A] Area for Box[A] where A : Area {\n  fn area (self : view Self) -> Int = self.v.area + 1\n  \
    fn grow (self : view Self) -> Self = Box { v = self.v.grow }\n}\n";

fn area_spelled() -> String {
    AREA_SELF
        .replace(
            "impl[A] Area for Box[A] where A : Area {\n  fn area (self : view Self)",
            "impl[A] Area for Box[A] where A : Area {\n  fn area (self : view Box[A])",
        )
        .replace(
            "fn grow (self : view Self) -> Self = Box",
            "fn grow (self : view Box[A]) -> Box[A] = Box",
        )
}

#[test]
fn self_in_a_generic_implementation_is_the_whole_head() {
    let main = "fn main () -> Int = (Box { v = Box { v = Box { v = Sq { s = 3 } } } }).area \
        + (Box { v = Sq { s = 1 } }).grow.area + (Box { v = Sq { s = 1 } }).both (Box { v = Sq { s = 2 } })\n";
    assert_eq!(run_value("self_head", &format!("{AREA_SELF}{main}")), "24");
    assert_eq!(
        run_value("spelled_head", &format!("{}{main}", area_spelled())),
        "24"
    );
}

#[test]
fn a_tail_loop_over_a_generic_implementation_runs_three_million_steps() {
    assert_eq!(
        run_value(
            "self_tail_loop",
            &format!(
                "{AREA_SELF}partial fn spin[A] (x : view A) (n : Int) -> Int where A : Area = \
                 if n == 0 {{ x.area }} else {{ spin x (n - 1) }}\n\
                 partial fn main () -> Int = spin (Box {{ v = Box {{ v = Box {{ v = Sq {{ s = 3 }} }} }} }}) 3000000\n"
            ),
        ),
        "12"
    );
}

#[test]
fn polymorphic_recursion_through_a_bound_is_rejected() {
    let text = format!(
        "{AREA_SELF}fn grow2 [T] (x : T) (n : Int) -> Int where T : Area = \
         if n == 0 {{ x.area }} else {{ grow2 (Box {{ v = x }}) (n - 1) }}\n\
         fn main () -> Int = grow2 (Sq {{ s = 1 }}) 3\n"
    );
    let (found, bugs) = errors("poly_rec_bound", &text);
    assert!(bugs.is_empty(), "a compiler bug: {bugs:?}");
    assert_eq!(found.len(), 1, "{found:?}");
    assert!(found[0].starts_with("polymorphic-recursion "), "{found:?}");
}

// ----- Operators -----

const EQ_POINT: &str = "impl Eq for Point {\n  fn eq (self : view Point) (other : view Point) -> Bool = self.x == other.x and self.y == other.y\n}\n";
const ORD_POINT: &str = "impl Ord for Point {\n  fn lt (self : view Point) (other : view Point) -> Bool = self.x < other.x\n  fn le (self : view Point) (other : view Point) -> Bool = self.x <= other.x\n}\n";
const ADD_POINT: &str = "impl Add for Point {\n  fn add (self : Point) (other : Point) -> Point = Point { x = self.x + other.x, y = self.y + other.y }\n}\n";

#[test]
fn an_operator_on_a_data_type_calls_its_implementation() {
    assert_eq!(
        run_value(
            "op_eq_user",
            &format!(
                "{POINT}{EQ_POINT}fn main () -> Int = if (Point {{ x = 1, y = 2 }}) == (Point {{ x = 1, y = 2 }}) {{ 1 }} else {{ 0 }}\n"
            ),
        ),
        "1"
    );
}

#[test]
fn not_equal_is_the_negation_of_the_equality_method() {
    assert_eq!(
        run_value(
            "op_ne_user",
            &format!(
                "{POINT}{EQ_POINT}fn main () -> Int = if (Point {{ x = 1, y = 2 }}) != (Point {{ x = 1, y = 3 }}) {{ 1 }} else {{ 0 }}\n"
            ),
        ),
        "1"
    );
}

#[test]
fn the_order_operators_call_lt_and_le_in_their_order() {
    assert_eq!(
        run_value(
            "op_order_user",
            &format!(
                "{POINT}{ORD_POINT}fn main () -> Int = {{\n  let a = Point {{ x = 1, y = 0 }}\n  let b = Point {{ x = 2, y = 0 }}\n  \
                 let lt = if a < b {{ 1 }} else {{ 0 }}\n  let le = if a <= b {{ 10 }} else {{ 0 }}\n  \
                 let gt = if a > b {{ 100 }} else {{ 0 }}\n  let ge = if a >= b {{ 1000 }} else {{ 0 }}\n  \
                 lt + le + gt + ge\n}}\n"
            ),
        ),
        "11"
    );
}

#[test]
fn an_arithmetic_operator_on_a_data_type_calls_its_implementation() {
    assert_eq!(
        run_value(
            "op_add_user",
            &format!(
                "{POINT}{ADD_POINT}fn main () -> Int = {{\n  let p = Point {{ x = 1, y = 2 }} + Point {{ x = 10, y = 20 }}\n  p.x * 100 + p.y\n}}\n"
            ),
        ),
        "1122"
    );
}

#[test]
fn an_operator_on_int_runs_through_the_library() {
    assert_eq!(
        run_value(
            "op_int_library",
            "fn main () -> Int = {\n  let a = 7\n  let b = 3\n  (a + b) * (a - b) + a / b + a % b - -a\n}\n",
        ),
        "50"
    );
}

#[test]
fn a_bounded_generic_function_uses_the_operator_of_its_bound() {
    assert_eq!(
        run_value(
            "op_generic",
            &format!(
                "{POINT}{ORD_POINT}{ADD_POINT}\
                 fn max [T] (a : T) (b : T) -> T where T : Ord = if a < b {{ b }} else {{ a }}\n\
                 fn sum [A] (a : A) (b : A) -> A where A : Add = a + b\n\
                 fn main () -> Int = {{\n  let far = max (Point {{ x = 1, y = 0 }}) (Point {{ x = 5, y = 9 }})\n  \
                 let total = sum (Point {{ x = 1, y = 1 }}) far\n  total.x * 10 + max 3 (sum 4 5)\n}}\n"
            ),
        ),
        "69"
    );
}

#[test]
fn comparing_a_value_by_view_does_not_consume_it() {
    assert_eq!(
        run_value(
            "op_by_view",
            "type Stack {\n  | Push Int Stack\n  | Empty\n}\n\
                 impl Eq for Stack {\n  fn eq (self : view Stack) (other : view Stack) -> Bool = match self {\n    \
                 | Empty -> match other {\n      | Empty -> True\n      | Push _ _ -> False\n    }\n    \
                 | Push a rest -> match other {\n      | Empty -> False\n      | Push b more -> a == b and rest == more\n    }\n  }\n}\n\
                 fn main () -> Int = {\n  let s = Push 1 (Push 2 Empty)\n  let same = if s == (Push 1 (Push 2 Empty)) { 1 } else { 0 }\n  \
                 let other = if s == Empty { 10 } else { 0 }\n  same + other + 100\n}\n"
        ),
        "101"
    );
}

#[test]
fn an_operator_on_a_type_without_its_trait_is_refused_at_the_operand() {
    rejected(
        "op_missing",
        &format!(
            "{POINT}fn main () -> Int = if (Point {{ x = 1, y = 2 }}) == (Point {{ x = 1, y = 2 }}) {{ 1 }} else {{ 0 }}\n"
        ),
        &["trait-not-implemented 5:49"],
    );
}

#[test]
fn a_negation_on_a_type_without_neg_is_refused() {
    rejected(
        "neg_missing",
        &format!("{POINT}fn main () -> Int = (-(Point {{ x = 1, y = 2 }})).x\n"),
        &["trait-not-implemented 5:22"],
    );
}

#[test]
fn a_view_operand_reads_its_place_after_the_other_operand_writes_it() {
    // A view of the left operand is read when the comparison runs, after the right operand wrote
    // the place: 11 < 11 is false.
    assert_eq!(
        run_value(
            "view_write_left",
            "fn bump (a : mut Int) -> Int = {\n  a := a + 10\n  a\n}\n\
             fn main () -> Int = {\n  let x = 1\n  if x < bump x { 1 } else { 0 }\n}\n"
        ),
        "0"
    );
    // The same write seen from the right: the left operand is the written value, 11 == 11.
    assert_eq!(
        run_value(
            "view_write_right",
            "fn bump (a : mut Int) -> Int = {\n  a := a + 10\n  a\n}\n\
             fn main () -> Int = {\n  let x = 1\n  if bump x == x { 1 } else { 0 }\n}\n"
        ),
        "1"
    );
}

// ----- Associated types -----

const ITER: &str = "trait Iter {\n  type Item\n  fn first (self : view Self) -> Self.Item\n}\n";
const COUNTER: &str = "type Counter {\n  n : Int\n}\n\
    impl Iter for Counter {\n  type Item = Int\n  fn first (self : view Counter) -> Int = self.n\n}\n";

#[test]
fn a_projection_of_a_concrete_type_is_its_implementation_type() {
    accepted(
        "assoc_concrete",
        &format!("{ITER}{COUNTER}fn main () -> Int = (Counter {{ n = 3 }}).first + 1\n"),
    );
}

#[test]
fn a_projection_of_a_concrete_type_runs_at_the_implementation_type() {
    assert_eq!(
        run_value(
            "assoc_run",
            &format!("{ITER}{COUNTER}fn main () -> Int = (Counter {{ n = 3 }}).first + 1\n"),
        ),
        "4"
    );
}

#[test]
fn a_projection_of_a_parameter_is_rigid_and_is_read_through_its_bound() {
    accepted(
        "assoc_param",
        &format!(
            "{ITER}{COUNTER}fn get[S] (s : view S) -> S.Item where S : Iter = s.first\n\
             fn main () -> Int = get (Counter {{ n = 3 }})\n"
        ),
    );
}

#[test]
fn a_projection_used_as_another_type_is_refused() {
    rejected(
        "assoc_rigid_mismatch",
        &format!(
            "{ITER}fn get[S] (s : view S) -> Bool where S : Iter = s.first\nfn main () -> Int = 0\n"
        ),
        &["type-mismatch 5:51"],
    );
}

#[test]
fn an_associated_type_given_a_reference_is_refused() {
    rejected(
        "assoc_ref",
        "trait Iter {\n  type Item\n}\ntype Counter {\n  n : Int\n}\nimpl Iter for Counter {\n  type Item = view Counter\n}\nfn main () -> Int = 0\n",
        &["assoc-type-reference 8:15"],
    );
}

#[test]
fn an_implementation_that_gives_no_associated_type_is_refused() {
    rejected(
        "assoc_missing",
        &format!(
            "{ITER}type Counter {{\n  n : Int\n}}\nimpl Iter for Counter {{\n  fn first (self : view Counter) -> Int = self.n\n}}\nfn main () -> Int = 0\n"
        ),
        &["missing-assoc-type 8:1"],
    );
}

#[test]
fn an_implementation_that_gives_an_undeclared_associated_type_is_refused() {
    rejected(
        "assoc_extra",
        &format!(
            "{ITER}type Counter {{\n  n : Int\n}}\nimpl Iter for Counter {{\n  type Item = Int\n  type Index = Int\n  fn first (self : view Counter) -> Int = self.n\n}}\nfn main () -> Int = 0\n"
        ),
        &["extra-assoc-type 10:8"],
    );
}

#[test]
fn a_projection_no_bound_declares_is_refused() {
    rejected(
        "assoc_unknown",
        &format!(
            "{ITER}fn get[S] (s : view S) -> S.Index where S : Iter = s.first\nfn main () -> Int = 0\n"
        ),
        &["unknown-assoc-type 5:29"],
    );
}

#[test]
fn an_implementation_method_with_the_wrong_projected_type_is_refused() {
    rejected(
        "assoc_sig",
        &format!(
            "{ITER}type Counter {{\n  n : Int\n}}\nimpl Iter for Counter {{\n  type Item = Bool\n  fn first (self : view Counter) -> Int = self.n\n}}\nfn main () -> Int = 0\n"
        ),
        &["signature-mismatch 10:6"],
    );
}

#[test]
fn an_associated_type_given_a_reference_is_refused_once() {
    rejected(
        "assoc_ref_once",
        &format!(
            "{ITER}type Counter {{\n  n : Int\n}}\nimpl Iter for Counter {{\n  type Item = view Counter\n  fn first (self : view Counter) -> Int = self.n\n}}\nfn main () -> Int = 0\n"
        ),
        &["assoc-type-reference 9:15"],
    );
}

#[test]
fn a_projection_of_a_reference_argument_reads_its_referent() {
    accepted(
        "assoc_ref_arg",
        &format!(
            "{ITER}{COUNTER}fn get[S] (x : S) -> S.Item where S : Iter = x.first\n\
             fn outer (c : view Counter) -> Int = get c\nfn main () -> Int = 0\n"
        ),
    );
}

#[test]
fn a_bound_on_a_projection_is_not_supported_yet() {
    rejected(
        "assoc_bound",
        &format!(
            "{ITER}fn f[S] (x : view S) -> Int where S.Item : Eq = 1\nfn main () -> Int = 0\n"
        ),
        &["not-supported-yet 5:35"],
    );
}

#[test]
fn an_associated_type_that_names_itself_is_reported() {
    rejected(
        "assoc_cycle",
        &format!(
            "{ITER}type Box[A] {{\n  | Full A\n  | Empty\n}}\nimpl[A] Iter for Box[A] {{\n  type Item = Self.Item\n  fn first (self : view Box[A]) -> Self.Item = self.first\n}}\nfn main () -> Int = 0\n"
        ),
        &["unknown-assoc-type", "unknown-assoc-type"],
    );
}

// ----- Generic code that uses an associated type runs -----

const GET: &str = "trait Get {\n  type Item\n  fn get (self : view Self) -> Self.Item\n}\n";
const GET_COUNTER: &str = "type Counter {\n  n : Int\n}\n\
    impl Get for Counter {\n  type Item = Int\n  fn get (self : view Counter) -> Int = self.n\n}\n";
const VIA: &str = "fn via[S] (s : view S) -> S.Item where S : Get = s.get\n";

#[test]
fn a_generic_call_through_an_associated_type_runs_at_the_concrete_type() {
    assert_eq!(
        run_value(
            "assoc_generic_run",
            &format!("{GET}{GET_COUNTER}{VIA}fn main () -> Int = via (Counter {{ n = 3 }}) + 1\n"),
        ),
        "4"
    );
}

#[test]
fn an_associated_type_at_a_heap_type_is_returned_and_freed_once() {
    assert_eq!(
        run_value(
            "assoc_heap",
            &format!(
                "{GET}type Stack {{\n  | Push Int Stack\n  | Empty\n}}\n\
                 type Holder {{\n  k : Int\n}}\n\
                 impl Get for Holder {{\n  type Item = Stack\n  fn get (self : view Holder) -> Stack = Push self.k (Push 2 Empty)\n}}\n\
                 {VIA}fn main () -> Int = match via (Holder {{ k = 1 }}) {{\n    | Push v rest -> v + 10\n    | Empty -> 0\n  }}\n"
            ),
        ),
        "11"
    );
}

#[test]
fn a_generic_implementation_gives_its_instance_the_projected_type() {
    assert_eq!(
        run_value(
            "assoc_generic_impl",
            &format!(
                "{GET}type Box[A] {{\n  | Full A\n  | Empty\n}}\n\
                 impl[A] Get for Box[A] {{\n  type Item = Box[A]\n  fn get (self : view Box[A]) -> Box[A] = Empty\n}}\n\
                 {VIA}fn main () -> Int = match via (Full 3) {{\n    | Full v -> v\n    | Empty -> 9\n  }}\n"
            ),
        ),
        "9"
    );
}

#[test]
fn a_reference_argument_through_a_generic_projection_reads_the_referent() {
    assert_eq!(
        run_value(
            "assoc_ref_run",
            &format!(
                "{GET}{GET_COUNTER}{VIA}fn outer (c : view Counter) -> Int = via c\nfn main () -> Int = outer (Counter {{ n = 6 }})\n"
            ),
        ),
        "6"
    );
}

#[test]
fn an_edit_reference_through_a_generic_projection_runs() {
    assert_eq!(
        run_value(
            "assoc_edit_run",
            &format!(
                "{GET}{GET_COUNTER}fn via_edit[S] (s : mut S) -> S.Item where S : Get = s.get\n\
                 fn outer (c : mut Counter) -> Int = via_edit c\n\
                 fn main () -> Int = outer (Counter {{ n = 8 }})\n"
            ),
        ),
        "8"
    );
}

#[test]
fn a_heap_associated_type_through_a_reference_is_freed_once() {
    assert_eq!(
        run_value(
            "assoc_heap_ref",
            &format!(
                "{GET}type Stack {{\n  | Push Int Stack\n  | Empty\n}}\n\
                 type Holder {{\n  k : Int\n}}\n\
                 impl Get for Holder {{\n  type Item = Stack\n  fn get (self : view Holder) -> Stack = Push self.k (Push 2 Empty)\n}}\n\
                 fn via[S] (s : view S) -> S.Item where S : Get = s.get\n\
                 fn twice (h : view Holder) -> Int = match via h {{\n    | Push v rest -> v\n    | Empty -> 0\n  }} + match via h {{\n    | Push v rest -> v\n    | Empty -> 0\n  }}\n\
                 fn main () -> Int = twice (Holder {{ k = 5 }})\n"
            ),
        ),
        "10"
    );
}

#[test]
fn a_type_applied_to_many_arguments_keeps_its_fields() {
    // Applying a type to 70 arguments nests 70 applications. Only associated-type expansions count
    // toward the limit on following projections, so the field's type is read and the field runs.
    let params: Vec<String> = (0..70).map(|i| format!("A{i}")).collect();
    let args = vec!["Int"; 70].join(", ");
    let text = format!(
        "type Big[{}] {{\n  x : Int\n}}\ntype R {{\n  f : Big[{args}]\n}}\n\
         fn main () -> Int = (R {{ f = Big {{ x = 4 }} }}).f.x\n",
        params.join(", ")
    );
    assert_eq!(run_value("many_args", &text), "4");
}

#[test]
fn a_field_of_an_associated_type_that_names_itself_is_reported() {
    rejected(
        "field_cycle",
        "trait Store {\n  type Item\n}\ntype Holder { n : Int }\n\
         impl Store for Holder {\n  type Item = Holder.Item\n}\n\
         type R { f : Holder.Item }\nfn main () -> Int = 0\n",
        &["unknown-assoc-type 8:14"],
    );
}
