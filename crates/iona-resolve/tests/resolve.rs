//! Resolution of multi-module programs. Each test gives the files of a program in memory, resolves
//! it, and checks the observable result: the diagnostics with their code and position, and, for
//! shadowing and visibility, which declaration each use refers to (`module:line:column` for a
//! definition, `local:line:column` for a binder).

use std::collections::HashMap;
use std::io;
use std::path::Path;

use iona_base::SourceMap;
use iona_resolve::{Lang, Res, Resolution, resolve_entry};
use iona_syntax::NodeKind;

/// A resolved program with the map that gives its positions.
struct Prog {
    map: SourceMap,
    res: Resolution,
}

/// Resolves the program whose files are given by path relative to the source root. The entry is
/// `main.iona`.
fn prog(files: &[(&str, &str)]) -> Prog {
    let files: HashMap<String, String> = files
        .iter()
        .map(|(path, text)| (path.to_string(), text.to_string()))
        .collect();
    let mut map = SourceMap::new();
    let mut read = |path: &Path| -> io::Result<String> {
        let rel = path
            .strip_prefix("/src")
            .unwrap_or(path)
            .to_string_lossy()
            .trim_start_matches('/')
            .to_string();
        files
            .get(&rel)
            .cloned()
            .ok_or_else(|| io::Error::new(io::ErrorKind::NotFound, "no such file"))
    };
    let res = resolve_entry(&mut map, Path::new("/src/main.iona"), &mut read);
    Prog { map, res }
}

impl Prog {
    /// The diagnostics as `code path:line:column` of their primary label, sorted.
    fn codes(&self) -> Vec<String> {
        let mut out: Vec<String> = self
            .res
            .diagnostics
            .iter()
            .map(|d| {
                let at = match &d.primary {
                    Some(label) => {
                        let lc = self.map.line_col(label.span.file, label.span.start);
                        let path = self.map.path(label.span.file).trim_start_matches("/src/");
                        format!("{path}:{}:{}", lc.line, lc.column)
                    }
                    None => "-".to_string(),
                };
                format!("{} {at}", d.code.name())
            })
            .collect();
        out.sort();
        out
    }

    /// Asserts the diagnostics are exactly these, as `code path:line:column`.
    fn expect(&self, expected: &[&str]) {
        let mut want: Vec<String> = expected.iter().map(|s| s.to_string()).collect();
        want.sort();
        assert_eq!(self.codes(), want, "diagnostics:\n{}", self.render());
    }

    fn expect_clean(&self) {
        self.expect(&[]);
    }

    fn render(&self) -> String {
        self.res
            .diagnostics
            .iter()
            .map(|d| iona_base::render(d, &self.map, &iona_base::Options { color: false }))
            .collect()
    }

    /// The name node of `module` whose token starts at `line:column`.
    fn name_node(&self, module: &str, line: u32, column: u32) -> (iona_resolve::ModId, usize) {
        let id = (0..self.res.modules.len())
            .map(|index| iona_resolve::ModId(index as u32))
            .find(|&id| self.res.module_name(id) == module)
            .unwrap_or_else(|| panic!("no module `{module}`"));
        let info = &self.res.modules[id.index()];
        let tree = &info.parsed.tree;
        for node in 0..tree.len() {
            if !matches!(tree.kinds[node], NodeKind::Name | NodeKind::Bind) {
                continue;
            }
            let span = info.parsed.tokens[tree.tokens[node] as usize].span;
            let lc = self.map.line_col(info.file, span.start);
            if lc.line == line && lc.column == column {
                return (id, node);
            }
        }
        panic!("no name at {module}:{line}:{column}");
    }

    /// Where the name at `module:line:column` refers to: `module:line:column` of the definition's
    /// name, `local:line:column` of a binder, or `unresolved`.
    fn refers(&self, module: &str, line: u32, column: u32) -> String {
        let (id, node) = self.name_node(module, line, column);
        match self.res.res(id, node) {
            Res::Def(def) => {
                let d = self.res.def(def);
                let span = d.span;
                let owner = self.res.module_name(d.module);
                let lc = self.map.line_col(span.file, span.start);
                format!("{owner}:{}:{}", lc.line, lc.column)
            }
            Res::Local(local) => {
                let info = self.res.local(id, local).expect("a local");
                let lc = self.map.line_col(info.span.file, info.span.start);
                format!("local:{}:{}", lc.line, lc.column)
            }
            Res::Candidates(index) => {
                let spans: Vec<String> = self
                    .res
                    .candidates_of(index)
                    .iter()
                    .map(|&def| {
                        let d = self.res.def(def);
                        let lc = self.map.line_col(d.span.file, d.span.start);
                        format!(
                            "{}:{}:{}",
                            self.res.module_name(d.module),
                            lc.line,
                            lc.column
                        )
                    })
                    .collect();
                format!("candidates:{}", spans.join(","))
            }
            Res::Nothing => "unresolved".to_string(),
        }
    }
}

// ----- Imports and qualifiers -----

#[test]
fn qualified_and_renamed_imports_resolve() {
    let p = prog(&[
        (
            "main.iona",
            "import util.strings\nimport util.strings as s with shout\n\nfn main () -> Int = shout 3 + strings.twice 1 + s.twice 2\n",
        ),
        (
            "util/strings.iona",
            "pub fn shout (x : Int) -> Int = x + 1\npub fn twice (x : Int) -> Int = x + x\n",
        ),
    ]);
    p.expect_clean();
    assert_eq!(p.refers("main", 4, 21), "util.strings:1:8");
    assert_eq!(p.refers("main", 4, 39), "util.strings:2:8");
}

#[test]
fn a_qualifier_is_not_a_bare_name() {
    let p = prog(&[
        (
            "main.iona",
            "import util.strings\n\nfn main () -> Int = twice 1\n",
        ),
        (
            "util/strings.iona",
            "pub fn twice (x : Int) -> Int = x + x\n",
        ),
    ]);
    p.expect(&["unknown-name main.iona:3:21"]);
}

#[test]
fn a_with_list_binds_names_and_renames_bind_the_new_name() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m with first as f, Box\n\nfn main () -> Int = f 1\nfn g (b : Box) -> Int = 0\n",
        ),
        (
            "util/m.iona",
            "pub fn first (x : Int) -> Int = x\npub type Box { | Box Int }\n",
        ),
    ]);
    p.expect_clean();
    let p = prog(&[
        (
            "main.iona",
            "import util.m with first as f\n\nfn main () -> Int = first 1\n",
        ),
        ("util/m.iona", "pub fn first (x : Int) -> Int = x\n"),
    ]);
    p.expect(&["unknown-name main.iona:3:21"]);
}

#[test]
fn a_renamed_type_does_not_bring_its_constructor_into_scope() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m with Box as Crate\n\nfn g (b : Crate) -> Int = 0\nfn h () -> Int = Box 1\n",
        ),
        ("util/m.iona", "pub type Box { | Box Int }\n"),
    ]);
    p.expect(&["unknown-name main.iona:4:18"]);
}

#[test]
fn a_private_name_cannot_be_imported() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m with secret\n\nfn main () -> Int = 1\n",
        ),
        ("util/m.iona", "fn secret () -> Int = 1\n"),
    ]);
    p.expect(&["private-access main.iona:1:20"]);
}

#[test]
fn a_private_name_cannot_be_used_qualified() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m\n\nfn main () -> Int = m.secret ()\n",
        ),
        ("util/m.iona", "fn secret () -> Int = 1\n"),
    ]);
    p.expect(&["private-access main.iona:3:23"]);
    let p = prog(&[
        (
            "main.iona",
            "import util.m\n\nfn main () -> Int = m.open ()\n",
        ),
        ("util/m.iona", "pub fn open () -> Int = 1\n"),
    ]);
    p.expect_clean();
}

#[test]
fn a_missing_name_in_a_with_list_is_unknown_and_suggests_a_close_one() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m with lenght\n\nfn main () -> Int = 1\n",
        ),
        ("util/m.iona", "pub fn length (x : Int) -> Int = x\n"),
    ]);
    p.expect(&["unknown-name main.iona:1:20"]);
    assert!(
        p.render().contains("did you mean `length`?"),
        "{}",
        p.render()
    );
}

#[test]
fn a_missing_module_is_reported_and_its_names_are_not_reported_again() {
    let p = prog(&[(
        "main.iona",
        "import nope.here with f\nimport nope.gone\n\nfn main () -> Int = f 1 + gone.x 2\n",
    )]);
    p.expect(&[
        "missing-module main.iona:1:8",
        "missing-module main.iona:2:8",
    ]);
}

#[test]
fn a_pub_import_without_a_list_is_an_error() {
    let p = prog(&[
        ("main.iona", "pub import util.m\n\nfn main () -> Int = 1\n"),
        ("util/m.iona", "pub fn f () -> Int = 1\n"),
    ]);
    p.expect(&["pub-import-needs-list main.iona:1:1"]);
}

#[test]
fn a_second_import_of_the_same_qualifier_is_a_duplicate() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m\nimport other.m\n\nfn main () -> Int = 1\n",
        ),
        ("util/m.iona", "pub fn f () -> Int = 1\n"),
        ("other/m.iona", "pub fn g () -> Int = 1\n"),
    ]);
    p.expect(&["duplicate-name main.iona:2:14"]);
}

#[test]
fn a_declaration_that_clashes_with_an_import_is_a_duplicate() {
    let p = prog(&[
        ("main.iona", "import util.m with f\n\nfn f () -> Int = 1\n"),
        ("util/m.iona", "pub fn f () -> Int = 1\n"),
    ]);
    p.expect(&["duplicate-name main.iona:1:20"]);
}

// ----- Re-exports and the prelude -----

#[test]
fn re_exports_form_chains_across_modules() {
    let p = prog(&[
        ("main.iona", "import c\n\nfn main () -> Int = c.deep 1\n"),
        ("c.iona", "pub import b with deep\n"),
        ("b.iona", "pub import a with deep\n"),
        ("a.iona", "pub fn deep (x : Int) -> Int = x\n"),
    ]);
    p.expect_clean();
    assert_eq!(p.refers("main", 3, 23), "a:1:8");
}

#[test]
fn a_name_that_is_imported_but_not_re_exported_is_private_downstream() {
    let p = prog(&[
        ("main.iona", "import c\n\nfn main () -> Int = c.deep 1\n"),
        ("c.iona", "import b with deep\n"),
        ("b.iona", "pub fn deep (x : Int) -> Int = x\n"),
    ]);
    p.expect(&["private-access main.iona:3:23"]);
}

#[test]
fn the_prelude_names_are_visible_without_an_import() {
    let p = prog(&[(
        "main.iona",
        "fn pick (o : Option[Int]) -> Int =\n  match o {\n    | Some v -> v\n    | None -> 0\n  }\n\nfn ok (x : Int) -> Result[Int, Int] = Ok x\n\nfn flag () -> Bool = True\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 3, 12), "local:3:12");
    assert_ne!(p.refers("main", 3, 7), "unresolved");
    assert_ne!(p.refers("main", 3, 7), "local:3:12");
}

#[test]
fn a_local_type_overrides_the_prelude_type_but_not_its_constructors() {
    // A local `Option` shadows the prelude's type name; `None` is still the prelude's constructor
    // because the prelude's names are resolved one by one.
    let p = prog(&[(
        "main.iona",
        "type Option[A] {\n  | Nothing\n  | Just A\n}\n\nfn pick (o : Option[Int]) -> Int =\n  match o {\n    | Just v -> v\n    | Nothing -> 0\n  }\n\nfn none () -> Int = None\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 6, 14), "main:1:6");
}

#[test]
fn int_is_visible_everywhere() {
    let p = prog(&[("main.iona", "fn id (x : Int) -> Int = x\n")]);
    p.expect_clean();
}

// ----- Shadowing and binders -----

#[test]
fn a_let_shadows_a_parameter_and_the_newest_binding_wins() {
    let p = prog(&[(
        "main.iona",
        "fn f (x : Int) -> Int = {\n  let x = x + 1\n  let x = x * 2\n  x\n}\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 2, 11), "local:1:7");
    assert_eq!(p.refers("main", 3, 11), "local:2:7");
    assert_eq!(p.refers("main", 4, 3), "local:3:7");
}

#[test]
fn a_pattern_variable_shadows_a_module_name_inside_its_arm_only() {
    let p = prog(&[(
        "main.iona",
        "fn total (x : Int) -> Int = x\n\nfn g (o : Option[Int]) -> Int =\n  match o {\n    | Some total -> total\n    | None -> total 0\n  }\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 5, 21), "local:5:12");
    assert_eq!(p.refers("main", 6, 15), "main:1:4");
}

#[test]
fn a_pattern_may_not_bind_a_name_twice() {
    let p = prog(&[(
        "main.iona",
        "fn f (p : (Int, Int)) -> Int =\n  match p {\n    | (x, x) -> x\n  }\n",
    )]);
    p.expect(&["duplicate-name main.iona:3:11"]);
}

#[test]
fn parameters_may_not_share_a_name() {
    let p = prog(&[("main.iona", "fn f (x : Int) (x : Int) -> Int = x\n")]);
    p.expect(&["duplicate-name main.iona:1:17"]);
}

#[test]
fn a_lambda_parameter_shadows_and_its_body_sees_it() {
    let p = prog(&[(
        "main.iona",
        "fn f (x : Int) -> Int = {\n  let g = (fn x -> x + 1)\n  g x\n}\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 2, 20), "local:2:15");
    assert_eq!(p.refers("main", 3, 5), "local:1:7");
}

#[test]
fn a_let_value_sees_the_old_binding() {
    let p = prog(&[(
        "main.iona",
        "fn f (x : Int) -> Int = {\n  let x = x + 1\n  x\n}\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 2, 11), "local:1:7");
}

#[test]
fn the_shadowing_listing_shows_each_use_and_its_target() {
    let p = prog(&[(
        "main.iona",
        "fn f (x : Int) -> Int = {\n  let x = x + 1\n  x\n}\n",
    )]);
    p.expect_clean();
    let listing = p.res.debug_shadowing(&p.map);
    assert!(listing.contains("main:2:7 -> local:2:7\n"), "{listing}");
    assert!(listing.contains("main:2:11 -> local:1:7\n"), "{listing}");
    assert!(listing.contains("main:3:3 -> local:2:7\n"), "{listing}");
}

// ----- Cycles -----

#[test]
fn a_two_module_import_cycle_is_reported() {
    let p = prog(&[
        ("main.iona", "import a\n\nfn main () -> Int = 1\n"),
        ("a.iona", "import b\n\npub fn f () -> Int = 1\n"),
        ("b.iona", "import a\n\npub fn g () -> Int = 1\n"),
    ]);
    let codes = p.codes();
    assert!(
        codes.iter().any(|c| c.starts_with("import-cycle")),
        "{codes:?}\n{}",
        p.render()
    );
    let text = p.render();
    assert!(
        text.contains("a -> b -> a") || text.contains("b -> a -> b"),
        "{text}"
    );
}

#[test]
fn a_three_module_import_cycle_names_all_three() {
    let p = prog(&[
        ("main.iona", "import a\n\nfn main () -> Int = 1\n"),
        ("a.iona", "import b\n\npub fn f () -> Int = 1\n"),
        ("b.iona", "import c\n\npub fn g () -> Int = 1\n"),
        ("c.iona", "import a\n\npub fn h () -> Int = 1\n"),
    ]);
    let codes = p.codes();
    assert_eq!(
        codes
            .iter()
            .filter(|c| c.starts_with("import-cycle"))
            .count(),
        1,
        "{codes:?}"
    );
    let text = p.render();
    assert!(text.contains("a -> b -> c -> a"), "{text}");
}

#[test]
fn a_module_that_imports_itself_is_a_cycle() {
    let p = prog(&[("main.iona", "import main\n\nfn main () -> Int = 1\n")]);
    assert!(
        p.codes().iter().any(|c| c.starts_with("import-cycle")),
        "{}",
        p.render()
    );
}

// ----- Visibility of types, constructors and fields -----

#[test]
fn an_opaque_constructor_is_hidden_and_a_public_one_is_not() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m\n\nfn ok () -> m.Plain = m.Plain.Mk 1\nfn bad () -> m.Secret = m.Secret.Hide 1\n",
        ),
        (
            "util/m.iona",
            "pub type Plain { | Mk Int }\npub opaque type Secret { | Hide Int }\n",
        ),
    ]);
    p.expect(&["private-access main.iona:4:34"]);
}

#[test]
fn a_private_type_hides_its_constructors_outside_the_module() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m\n\nfn bad () -> Int = m.Hidden.Mk 1\n",
        ),
        (
            "util/m.iona",
            "type Hidden { | Mk Int }\npub fn f () -> Int = 1\n",
        ),
    ]);
    p.expect(&["private-access main.iona:3:22"]);
}

#[test]
fn a_type_member_is_checked_for_visibility_too() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m\n\nfn bad () -> Int = m.Counter.reset 1\n",
        ),
        (
            "util/m.iona",
            "pub type Counter { | Mk Int\n\n  fn reset (n : Int) -> Int = n\n}\n",
        ),
    ]);
    p.expect(&["private-access main.iona:3:30"]);
}

#[test]
fn an_unknown_member_of_a_type_is_reported() {
    let p = prog(&[(
        "main.iona",
        "type Counter { | Mk Int\n\n  pub fn reset (n : Int) -> Int = n\n}\n\nfn ok () -> Int = Counter.reset 1\nfn bad () -> Int = Counter.zero 1\n",
    )]);
    p.expect(&["unknown-name main.iona:7:28"]);
    assert_eq!(p.refers("main", 6, 27), "main:3:10");
}

#[test]
fn a_record_constructor_is_named_after_its_type() {
    let p = prog(&[(
        "main.iona",
        "type Point { x : Int, y : Int }\n\nfn origin () -> Point = Point 0 0\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 3, 25), "main:1:6");
}

#[test]
fn a_newtype_has_its_constructor_and_a_value_field() {
    let p = prog(&[(
        "main.iona",
        "type Money = Int\n\nfn one () -> Money = Money 1\n",
    )]);
    p.expect_clean();
}

// ----- tests blocks -----

#[test]
fn names_declared_in_tests_are_visible_only_inside_it() {
    let p = prog(&[(
        "main.iona",
        "fn main () -> Int = 1\n\ntests {\n  fn helper () -> Int = 2\n\n  test \"helper\" { helper () == 2 }\n}\n\nfn bad () -> Int = helper ()\n",
    )]);
    p.expect(&["unknown-name main.iona:9:20"]);
}

#[test]
fn tests_see_the_module_names() {
    let p = prog(&[(
        "main.iona",
        "fn double (x : Int) -> Int = x + x\n\ntests {\n  test \"double\" { double 2 == 4 }\n}\n",
    )]);
    p.expect_clean();
}

// ----- Signature rules -----

#[test]
fn a_public_function_writes_its_result_type() {
    let p = prog(&[("main.iona", "pub fn double (x : Int) = x + x\n")]);
    p.expect(&["missing-result-type main.iona:1:8"]);
}

#[test]
fn a_function_without_a_body_is_allowed_only_in_a_trait() {
    let p = prog(&[("main.iona", "fn size (x : Int) -> Int\n")]);
    p.expect(&["missing-body main.iona:1:4"]);
    let p = prog(&[(
        "main.iona",
        "trait Sized {\n  fn size (self : view Self) -> Int\n}\n\nfn ok () -> Int = 1\n",
    )]);
    p.expect_clean();
}

#[test]
fn a_method_may_not_have_a_field_name() {
    let p = prog(&[(
        "main.iona",
        "type Account {\n  balance : Int\n\n  pub fn balance (self : view Self) -> Int = 0\n}\n",
    )]);
    p.expect(&["duplicate-name main.iona:4:10"]);
}

#[test]
fn a_method_is_a_member_of_its_type() {
    let p = prog(&[(
        "main.iona",
        "type Account {\n  balance : Int\n\n  pub fn deposit (self : edit Self) (amount : Int) -> () = {\n    self.balance := self.balance + amount\n  }\n}\n\nfn ok () -> () = Account.deposit\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 9, 26), "main:4:10");
}

#[test]
fn a_lang_marker_outside_the_standard_library_is_an_error() {
    let p = prog(&[("main.iona", "lang \"bool\" pub type Flag { | Off | On }\n")]);
    p.expect(&["lang-outside-std main.iona:1:1"]);
}

// ----- Type names, parameters and effects -----

#[test]
fn type_parameters_scope_over_their_declaration() {
    let p = prog(&[(
        "main.iona",
        "fn id[A] (x : A) -> A = x\n\nfn bad (x : B) -> Int = 1\n",
    )]);
    p.expect(&["unknown-name main.iona:3:13"]);
    assert_eq!(p.refers("main", 1, 15), "main:1:7");
}

#[test]
fn a_type_argument_is_resolved_as_a_type() {
    let p = prog(&[(
        "main.iona",
        "type Box[A] { | Box A }\n\nfn f (b : Box[Missing]) -> Int = 1\n",
    )]);
    p.expect(&["unknown-name main.iona:3:15"]);
}

#[test]
fn self_names_the_enclosing_type() {
    let p = prog(&[(
        "main.iona",
        "type List[A] {\n  | Nil\n  | Cons A List[A]\n\n  pub fn len (self : view Self) -> Int = 0\n}\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 5, 27), "main:1:6");
}

#[test]
fn an_effect_row_names_resources_and_their_operations() {
    let p = prog(&[(
        "main.iona",
        "resource file {\n  fn read (path : Int) -> Int\n  fn write (path : Int) -> Int\n  commute read, write\n}\n\nfn load () -> Int ! {file.read} = 1\nfn bad () -> Int ! {file.delete} = 1\n",
    )]);
    p.expect(&["unknown-name main.iona:8:26"]);
}

#[test]
fn an_effect_row_alias_and_a_row_variable_are_names_of_the_type_namespace() {
    let p = prog(&[(
        "main.iona",
        "resource net {\n  fn send (x : Int) -> Int\n}\n\nalias Io = { net.send }\n\nfn go[R] (x : Int) -> Int ! {R, net.*} = x\nfn run () -> Int ! Io = go 1\n",
    )]);
    p.expect_clean();
}

// ----- Patterns and paths -----

#[test]
fn a_constructor_pattern_resolves_to_its_constructor() {
    let p = prog(&[(
        "main.iona",
        "type Shape { | Circle Int | Square Int }\n\nfn area (s : Shape) -> Int =\n  match s {\n    | Circle r -> r\n    | Square side -> side\n  }\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 5, 7), "main:1:16");
    assert_eq!(p.refers("main", 5, 19), "local:5:14");
}

#[test]
fn an_unqualified_constructor_not_in_scope_is_left_to_inference() {
    let p = prog(&[(
        "main.iona",
        "fn f (e : Int) -> Int =\n  match e {\n    | Other -> 1\n    | _ -> 0\n  }\n",
    )]);
    p.expect_clean();
}

#[test]
fn a_qualified_constructor_pattern_must_exist() {
    let p = prog(&[(
        "main.iona",
        "type Error { | Other | Io }\n\nfn f (e : Error) -> Int =\n  match e {\n    | Error.Other -> 1\n    | Error.Missing -> 2\n    | _ -> 0\n  }\n",
    )]);
    p.expect(&["unknown-name main.iona:6:13"]);
}

#[test]
fn a_value_head_leaves_its_fields_and_methods_unresolved() {
    let p = prog(&[(
        "main.iona",
        "type Point { x : Int, y : Int }\n\nfn norm (p : Point) -> Int = p.x + p.len\n",
    )]);
    p.expect_clean();
    let (id, node) = p.name_node("main", 3, 38);
    assert_eq!(
        p.res.res(id, node),
        Res::Nothing,
        "the field after a local is not decided here"
    );
}

#[test]
fn a_pipe_stage_that_is_a_bare_name_is_left_when_it_is_not_a_function() {
    let p = prog(&[(
        "main.iona",
        "fn twice (x : Int) -> Int = x + x\n\nfn f (xs : Int) -> Int = xs |> twice |> frob\n",
    )]);
    p.expect_clean();
    let p = prog(&[("main.iona", "fn f (xs : Int) -> Int = xs |> util.frob\n")]);
    p.expect(&["unknown-name main.iona:1:32"]);
}

#[test]
fn a_module_is_not_a_value() {
    let p = prog(&[
        ("main.iona", "import util.m\n\nfn f () -> Int = m\n"),
        ("util/m.iona", "pub fn g () -> Int = 1\n"),
    ]);
    p.expect(&["unknown-name main.iona:3:18"]);
}

#[test]
fn a_type_is_not_a_value() {
    let p = prog(&[(
        "main.iona",
        "type Box[A] { | Wrap A }\n\nfn f () -> Int = Box\n",
    )]);
    p.expect(&["unknown-name main.iona:3:18"]);
}

#[test]
fn a_misspelt_name_suggests_the_close_one() {
    let p = prog(&[(
        "main.iona",
        "fn length (x : Int) -> Int = x\n\nfn f () -> Int = lenght 1\n",
    )]);
    p.expect(&["unknown-name main.iona:3:18"]);
    let text = p.render();
    assert!(text.contains("did you mean `length`?"), "{text}");
}

#[test]
fn from_and_disjoint_name_parameters() {
    let p = prog(&[(
        "main.iona",
        "fn first (xs : view Int) -> Int from xs = 1\nfn swap (a : edit Int) (b : edit Int) -> () where disjoint a b = ()\n",
    )]);
    p.expect_clean();
    let p = prog(&[("main.iona", "fn first (xs : view Int) -> Int from ys = 1\n")]);
    p.expect(&["unknown-name main.iona:1:38"]);
}

// ----- Traits and impls -----

#[test]
fn a_trait_method_and_its_self_resolve_inside_the_trait() {
    let p = prog(&[(
        "main.iona",
        "trait Show {\n  type Out\n  fn show (self : view Self) -> Int\n}\n\nimpl Show for Int {\n  type Out = Int\n  fn show (self : view Int) -> Int = self\n}\n",
    )]);
    p.expect_clean();
}

// ----- The walk visits a long chain without recursion -----

#[test]
fn a_long_chain_of_operators_resolves() {
    let mut text = String::from("fn f (x : Int) -> Int = x");
    for _ in 0..20_000 {
        text.push_str(" + x");
    }
    text.push('\n');
    let p = prog(&[("main.iona", &text)]);
    p.expect_clean();
}

#[test]
fn a_record_name_in_a_with_list_binds_its_type_and_constructor() {
    let p = prog(&[
        (
            "main.iona",
            "import util.m with Point\n\nfn mk (a : Int) -> Point = Point { x = a, y = a }\n",
        ),
        ("util/m.iona", "pub type Point { x : Int, y : Int }\n"),
    ]);
    p.expect_clean();
    let p = prog(&[
        (
            "main.iona",
            "import util.m with Point as P\n\nfn mk (a : Int) -> P = P { x = a, y = a }\n",
        ),
        ("util/m.iona", "pub type Point { x : Int, y : Int }\n"),
    ]);
    p.expect_clean();
}

#[test]
fn a_pub_import_re_exports_a_record_name_as_type_and_constructor() {
    let p = prog(&[
        (
            "main.iona",
            "import front with Point\n\nfn mk (a : Int) -> Point = Point { x = a, y = a }\n",
        ),
        ("front.iona", "pub import util.m with Point\n"),
        ("util/m.iona", "pub type Point { x : Int, y : Int }\n"),
    ]);
    p.expect_clean();
}

#[test]
fn the_standard_library_marks_every_lang_role_once() {
    // Each role is found in std, and its shape is checked there: a broken std is a diagnostic
    // at the library, so a clean program means every role is present and well formed.
    let p = prog(&[("main.iona", "fn main () -> Int = 1\n")]);
    p.expect_clean();
    for lang in Lang::ALL.into_iter().filter(|lang| !lang.optional_in_std()) {
        assert!(p.res.lang(lang).is_some(), "no `{}` role", lang.word());
    }
}

// ----- Shared constructor names -----

#[test]
fn constructors_of_two_sum_types_may_share_a_name() {
    let p = prog(&[(
        "main.iona",
        "type A {\n  | Other\n  | Only\n}\n\ntype B {\n  | Other\n  | Both Int\n}\n\nfn f (a : A) -> Int =\n  match a {\n    | Other -> 1\n    | Only -> 2\n  }\n\nfn g () -> Int =\n  match Both 1 {\n    | Other -> 3\n    | Both n -> n\n  }\n",
    )]);
    p.expect_clean();
    // A shared name is a candidate set, in binding order; a name bound once is its definition.
    assert_eq!(p.refers("main", 13, 7), "candidates:main:2:5,main:7:5");
    assert_eq!(p.refers("main", 14, 7), "main:3:5");
    assert_eq!(p.refers("main", 18, 9), "main:8:5");
    assert_eq!(p.refers("main", 19, 7), "candidates:main:2:5,main:7:5");
}

#[test]
fn a_constructor_may_not_share_a_name_with_a_record_constructor() {
    let p = prog(&[("main.iona", "type R {\n  x : Int\n}\ntype A {\n  | R\n}\n")]);
    p.expect(&["duplicate-name main.iona:5:5"]);
}

#[test]
fn a_with_list_brings_in_every_exported_constructor_of_the_name() {
    let p = prog(&[
        (
            "util.iona",
            "pub type A {\n  | Other\n}\npub type B {\n  | Other Int\n}\n",
        ),
        (
            "main.iona",
            "import util with Other\n\nfn g (b : util.B) -> Int =\n  match b {\n    | Other 1 -> 1\n    | Other n -> n\n  }\n",
        ),
    ]);
    p.expect_clean();
    assert_eq!(p.refers("main", 5, 7), "candidates:util:2:5,util:5:5");
}

#[test]
fn a_qualified_constructor_is_exact_even_when_its_name_is_shared() {
    let p = prog(&[(
        "main.iona",
        "type A {\n  | Other\n}\ntype B {\n  | Other\n}\n\nfn f () -> Int =\n  match A.Other {\n    | A.Other -> 1\n  }\n",
    )]);
    p.expect_clean();
    assert_eq!(p.refers("main", 10, 9), "main:2:5");
}
