//! Runs every surface program in `tests/surface` through the driver's load and run path, and
//! reports every file whose outcome differs from its stated expectation.
//!
//! Each file states its expectation in a `//` comment:
//!
//! - `// expect: <value>`: `main` returns this printed value, with no diagnostics.
//! - `// expect-error: <code>`: the program gets an error with this code and no run happens.
//!
//! A program with a `.core` file beside it has a textual twin, which must give the same value.

use std::path::Path;

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

enum Expect {
    Value(String),
    Error(String),
}

fn expectation(text: &str) -> Option<Expect> {
    for line in text.lines() {
        let line = line.trim_start();
        if let Some(value) = line.strip_prefix("// expect: ") {
            return Some(Expect::Value(value.trim().to_string()));
        }
        if let Some(code) = line.strip_prefix("// expect-error: ") {
            let code = code.split_whitespace().next().unwrap_or("");
            return Some(Expect::Error(code.to_string()));
        }
    }
    None
}

/// A surface program with a textual twin beside it, `name.core`, must give the same value in its
/// textual form. Returns the failure, if there is one.
fn textual_twin_disagrees(path: &Path, value: &str) -> Option<String> {
    let twin = path.with_extension("core");
    if !twin.exists() {
        return None;
    }
    let mut map = SourceMap::new();
    let read = match load_program(&mut map, &twin) {
        Ok(read) => read,
        Err(message) => return Some(format!("{}: {message}", twin.display())),
    };
    if !read.diagnostics.is_empty() || !read.bugs.is_empty() {
        return Some(format!("{}: textual twin has diagnostics", twin.display()));
    }
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, .. }) if text == value => None,
        Ok(Ran::Value { text, .. }) => Some(format!(
            "{}: textual twin gives {text}, the surface program {value}",
            twin.display()
        )),
        _ => Some(format!("{}: textual twin did not run", twin.display())),
    }
}

#[test]
fn surface_programs_meet_their_expectations() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/surface");
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .expect("tests/surface exists")
        .map(|entry| entry.expect("readable entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "iona"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "no surface programs found");
    let mut failures = Vec::new();
    for path in &files {
        let text = std::fs::read_to_string(path).expect("readable program");
        let Some(expect) = expectation(&text) else {
            failures.push(format!("{}: no expectation", path.display()));
            continue;
        };
        let mut map = SourceMap::new();
        let outcome = match load_program(&mut map, path) {
            Ok(read) => read,
            Err(message) => {
                failures.push(format!("{}: {message}", path.display()));
                continue;
            }
        };
        match expect {
            Expect::Error(code) => {
                let found = outcome.diagnostics.iter().any(|d| d.code.name() == code);
                if !found {
                    failures.push(format!(
                        "{}: expected error `{code}`, got {:?}",
                        path.display(),
                        outcome
                            .diagnostics
                            .iter()
                            .map(|d| d.code.name())
                            .collect::<Vec<_>>()
                    ));
                }
            }
            Expect::Value(value) => {
                if !outcome.diagnostics.is_empty() || !outcome.bugs.is_empty() {
                    failures.push(format!("{}: unexpected diagnostics", path.display()));
                    continue;
                }
                match run_main(&outcome.program, &map, &Limits::default()) {
                    Ok(Ran::Value { text, .. }) if text == value => {
                        if let Some(message) = textual_twin_disagrees(path, &value) {
                            failures.push(message);
                        }
                    }
                    Ok(Ran::Value { text, .. }) => {
                        failures.push(format!("{}: expected {value}, got {text}", path.display()));
                    }
                    Ok(Ran::Stop { name, .. }) => {
                        failures.push(format!("{}: stopped: {name}", path.display()));
                    }
                    Err(_) => failures.push(format!("{}: run failed", path.display())),
                }
            }
        }
    }
    assert!(
        failures.is_empty(),
        "surface failures:\n{}",
        failures.join("\n")
    );
}
