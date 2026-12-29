//! A piped value into a function with no parameters: a `()` is passed on as no argument, and the
//! value is evaluated first, so its effects happen. The value that is not `()` is a type error.

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

/// Runs a program text as `iona run` does, and returns the printed value or the stop's name.
fn run(name: &str, text: &str) -> Result<String, String> {
    let dir = std::env::temp_dir().join(format!("iona-pipe-unit-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("pipe.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.bugs.is_empty(), "{name}: a compiler bug");
    if !read.diagnostics.is_empty() {
        return Err(format!(
            "diagnostics: {:?}",
            read.diagnostics
                .iter()
                .map(|d| d.code.name())
                .collect::<Vec<_>>()
        ));
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, .. }) => Ok(text),
        Ok(Ran::Stop { name, .. }) => Err(format!("stopped: {name}")),
        Err(_) => Err("run failed".to_string()),
    }
}

#[test]
fn a_unit_piped_into_a_zero_parameter_function_runs_it() {
    let text = "fn seven () -> Int = 7\nfn unit () = ()\nfn main () -> Int = unit () |> seven\n";
    assert_eq!(run("unit", text), Ok("7".to_string()));
}

#[test]
fn a_unit_literal_piped_into_a_zero_parameter_function_runs_it() {
    let text = "fn seven () -> Int = 7\nfn main () -> Int = () |> seven\n";
    assert_eq!(run("literal", text), Ok("7".to_string()));
}

#[test]
fn the_piped_unit_is_evaluated_before_the_call() {
    let text = "fn seven () -> Int = 7\n\
                partial fn spin (n : Int) -> Int = spin (n + 1) + 1\n\
                partial fn drive () = { let z = spin 0 \n () }\n\
                partial fn main () -> Int = drive () |> seven\n";
    assert_eq!(
        run("effect", text),
        Err("stopped: stack-depth-exceeded".to_string())
    );
}

#[test]
fn a_piped_value_that_is_not_unit_is_a_type_error() {
    let text = "fn seven () -> Int = 7\nfn main () -> Int = 3 |> seven\n";
    assert!(run("int", text).is_err());
}
