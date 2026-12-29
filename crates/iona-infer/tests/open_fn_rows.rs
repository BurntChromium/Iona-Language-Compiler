//! Integration tests for open function-value effect rows (`{ℓ | e}`), `Ty::Fn`,
//! `Kind::FnRef`, `Kind::Closure`, `Kind::CallValue`, and `with` discharge on callbacks.

use std::io;
use std::path::Path;

use iona_base::{Diagnostic, SourceMap};
use iona_desugar::desugar;
use iona_infer::infer;
use iona_resolve::resolve_entry;

fn check(source: &str) -> (Vec<Diagnostic>, SourceMap) {
    let mut map = SourceMap::new();
    let mut read = |path: &Path| -> io::Result<String> {
        if path.ends_with("main.iona") {
            Ok(source.to_string())
        } else {
            Err(io::Error::new(io::ErrorKind::NotFound, "no such file"))
        }
    };
    let resolved = resolve_entry(&mut map, Path::new("/src/main.iona"), &mut read);
    assert!(
        resolved.diagnostics.is_empty(),
        "resolve diagnostics: {:?}",
        resolved.diagnostics
    );
    let mut desugared = desugar(&map, &resolved);
    assert!(
        desugared.diagnostics.is_empty(),
        "desugar diagnostics: {:?}",
        desugared.diagnostics
    );
    let diags = infer(&mut desugared.program);
    (diags, map)
}

fn codes(source: &str) -> Vec<&'static str> {
    let (diags, _) = check(source);
    diags.iter().map(|d| d.code.name()).collect()
}

const PRELUDE: &str = r#"
resource fs {
  fn read (x : Int) -> Int
}

resource clock {
  fn now -> Int
}

type FakeClock {
  t : Int
  fn now (self : view FakeClock) -> Int = self.t
}
"#;

#[test]
fn pure_and_effectful_callbacks_mix_in_branches() {
    let src = format!(
        r#"{PRELUDE}
fn pure_cb (x : Int) -> Int = x
fn read_cb (x : Int) -> Int ! {{fs.read}} = fs.read x
fn pick (c : Bool) -> fn (Int) -> Int ! {{fs.read}} =
  if c {{ pure_cb }} else {{ read_cb }}
"#
    );
    assert_eq!(codes(&src), Vec::<&str>::new());
}

#[test]
fn higher_order_callback_propagates_effect_row() {
    let src = format!(
        r#"{PRELUDE}
fn apply (f : fn (Int) -> Int ! {{fs.read}}) (x : Int) -> Int ! {{fs.read}} =
  f x
"#
    );
    assert_eq!(codes(&src), Vec::<&str>::new());
}

#[test]
fn undeclared_indirect_effect_is_rejected() {
    let src = format!(
        r#"{PRELUDE}
fn bad (f : fn (Int) -> Int ! {{fs.read}}) (x : Int) -> Int =
  f x
"#
    );
    assert_eq!(codes(&src), vec!["undeclared-effect"]);
}

#[test]
fn pure_pub_fn_stays_pure_with_effectful_callback() {
    let src = format!(
        r#"{PRELUDE}
pub fn bad_pub (f : fn (Int) -> Int ! {{fs.read}}) (x : Int) -> Int =
  f x
"#
    );
    assert_eq!(codes(&src), vec!["undeclared-effect"]);
}

#[test]
fn with_handler_discharges_callback_effect() {
    let src = format!(
        r#"{PRELUDE}
fn run_with_fake (f : fn (Int) -> Int ! {{clock.now}}) -> Int =
  with clock = FakeClock {{ t = 42 }} {{
    f 0
  }}
"#
    );
    assert_eq!(codes(&src), Vec::<&str>::new());
}

#[test]
fn open_row_tail_syntax_with_e_is_accepted() {
    let src = format!(
        r#"{PRELUDE}
fn wrap (f : fn (Int) -> Int ! {{fs.read | e}}) (x : Int) -> Int ! {{fs.read}} =
  f x
"#
    );
    assert_eq!(codes(&src), Vec::<&str>::new());
}

#[test]
fn lambda_expression_typechecks_with_expected_fn_type() {
    let src = r#"
fn apply (f : fn (Int) -> Int) (x : Int) -> Int = f x
fn main () -> Int = apply (fn y -> y) 7
"#;
    assert_eq!(codes(src), Vec::<&str>::new());
}
