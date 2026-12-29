//! End-to-end execution tests for first-class function values, closures with captures,
//! and open function-value effect rows (`{ℓ | e}`) discharged under `with`.

use std::path::PathBuf;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::{Severity, SourceMap};
use iona_vm::Limits;

fn run_ok(name: &str, text: &str) -> String {
    let dir = std::env::temp_dir().join(format!("iona-closures-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path: PathBuf = dir.join("closures.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(
        read.bugs.is_empty(),
        "{name}: a compiler bug: {:?}",
        read.bugs
    );
    let errors: Vec<_> = read
        .diagnostics
        .iter()
        .filter(|d| d.severity() == Severity::Error)
        .map(|d| format!("{}: {}", d.code.name(), d.message))
        .collect();
    assert!(errors.is_empty(), "{name}: unexpected errors: {errors:?}");
    let limits = Limits::default();
    match run_main(&read.program, &map, &limits).expect("main runs cleanly") {
        Ran::Value { text, run } => {
            assert!(
                run.leaks.is_empty(),
                "{name}: leaked objects: {:?}",
                run.leaks
            );
            text
        }
        Ran::Stop { name: stop, .. } => {
            panic!("{name}: stopped with {stop}");
        }
    }
}

#[test]
fn top_level_fn_passed_as_callback_runs() {
    let text = "
fn double (x : Int) -> Int = x + x
fn apply (f : fn (Int) -> Int) (x : Int) -> Int = f x
fn main () -> Int = apply double 21
";
    assert_eq!(run_ok("fnref_callback", text), "42");
}

#[test]
fn lambda_without_captures_runs() {
    let text = "
fn apply (f : fn (Int) -> Int) (x : Int) -> Int = f x
fn main () -> Int = apply (fn (x : Int) -> x + 1) 41
";
    assert_eq!(run_ok("lambda_no_cap", text), "42");
}

#[test]
fn closure_capturing_int_local_runs() {
    let text = "
fn apply (f : fn (Int) -> Int) (x : Int) -> Int = f x
fn main () -> Int = {
  let k = 10
  apply (fn (x : Int) -> x + k) 32
}
";
    assert_eq!(run_ok("closure_cap_int", text), "42");
}

#[test]
fn closure_capturing_multiple_locals_runs() {
    let text = "
fn apply (f : fn (Int) -> Int) (x : Int) -> Int = f x
fn main () -> Int = {
  let a = 10
  let b = 20
  apply (fn (x : Int) -> x + a + b) 12
}
";
    assert_eq!(run_ok("closure_multi_cap", text), "42");
}

#[test]
fn open_effect_row_branch_mix_and_with_discharge_run() {
    let text = "
resource clock {
  fn now -> Int
}
type FakeClock {
  t : Int
  fn now (self : view FakeClock) -> Int = self.t
}
fn pure_cb (x : Int) -> Int = x + 1
fn clock_cb (x : Int) -> Int ! {clock.now} = x + clock.now
fn pick (c : Bool) -> fn (Int) -> Int ! {clock.now} =
  if c { pure_cb } else { clock_cb }
fn main () -> Int = with clock = FakeClock { t = 40 } {
  let f = pick False
  f 2
}
";
    assert_eq!(run_ok("open_row_with", text), "42");
}
