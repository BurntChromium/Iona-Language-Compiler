//! The Iona compiler driver.

use std::io::IsTerminal;
use std::process::ExitCode;

use iona::pipeline::{self, Failure, Ran};
use iona_base::{
    Code, Diagnostic, Options, Severity, SourceMap, color_enabled, exit_status, render, render_bug,
    sort_diagnostics,
};
use iona_core::read;
use iona_vm::Limits;

const USAGE: &str = "usage: iona explain <code>\n       iona run <file>";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["explain", name] => explain(name),
        ["run", path] => run_file(path),
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(1)
        }
    }
}

/// Prints the explanation of a diagnostic code, or lists the known codes.
fn explain(name: &str) -> ExitCode {
    match Code::from_name(name) {
        Some(code) => {
            print!("{}", code.explanation());
            ExitCode::SUCCESS
        }
        None => {
            let known: Vec<&str> = Code::ALL.iter().map(|code| code.name()).collect();
            eprintln!(
                "unknown diagnostic code `{name}`; known codes: {}",
                known.join(", ")
            );
            ExitCode::from(1)
        }
    }
}

/// Reads a file, reports its diagnostics, and runs its `main`.
///
/// Exit status: 0 when `main` returns, 1 when the program has errors, 2 when the run stops,
/// and 101 for a compiler bug, as [`iona_base::exit_status`] gives.
fn run_file(path: &str) -> ExitCode {
    let text = match std::fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("iona: cannot read `{path}`: {error}");
            return ExitCode::from(1);
        }
    };
    let mut map = SourceMap::new();
    let file = match map.add(path, text) {
        Ok(file) => file,
        Err(error) => {
            eprintln!("iona: {error}");
            return ExitCode::from(1);
        }
    };
    let options = Options {
        color: color_enabled(
            std::io::stderr().is_terminal(),
            std::env::var_os("NO_COLOR").is_some(),
        ),
    };
    let mut read = read(&mut map, &[file]);
    for (name, span) in pipeline::unimplemented_intrinsics(&read.program) {
        read.diagnostics.push(
            Diagnostic::new(
                Code::UnknownName,
                format!("no implementation of the intrinsic `{name}`"),
            )
            .with_primary(span, "this intrinsic is declared but not implemented")
            .with_note("intrinsics are implemented by the runtime, and the pipeline lowers only the ones it names"),
        );
    }
    // Ownership runs only on a program that read without errors or compiler bugs.
    let read_clean = read.bugs.is_empty()
        && !read
            .diagnostics
            .iter()
            .any(|d| d.severity() == Severity::Error);
    if read_clean {
        read.diagnostics
            .extend(iona_check::check(&mut read.program));
    }
    sort_diagnostics(&mut read.diagnostics, &map);
    let mut stderr = String::new();
    for diagnostic in &read.diagnostics {
        stderr.push_str(&render(diagnostic, &map, &options));
    }
    for bug in &read.bugs {
        stderr.push_str(&render_bug(bug, &map, &options));
    }
    let has_errors = read
        .diagnostics
        .iter()
        .any(|d| d.severity() == Severity::Error);
    eprint!("{stderr}");
    if !read.bugs.is_empty() || has_errors {
        let status = exit_status(&read.diagnostics, !read.bugs.is_empty());
        return ExitCode::from(status);
    }

    match pipeline::run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, .. }) => {
            println!("{text}");
            ExitCode::SUCCESS
        }
        Ok(Ran::Stop { name, .. }) => {
            eprintln!("iona: the run stopped: {name}");
            ExitCode::from(2)
        }
        Err(Failure::Unsupported { what, span }) => {
            let at = map
                .text(span.file)
                .get(span.start as usize..span.end as usize)
                .unwrap_or("");
            eprintln!("iona: not supported yet: {what} (at `{at}`)");
            ExitCode::from(101)
        }
        Err(Failure::Fault(fault)) => {
            eprintln!("iona: compiler bug: the run faulted: {fault}");
            ExitCode::from(101)
        }
        Err(Failure::Bug(message)) => {
            eprintln!("iona: compiler bug: {message}");
            ExitCode::from(101)
        }
    }
}
