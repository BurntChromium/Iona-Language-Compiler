//! Runs every program in `tests/corpus` in this process, and reports every file that fails.
//!
//! Each file states what it expects, in comments, on the line of the diagnostic's primary span
//! or on any line for an outcome:
//!
//! - `; expect: <value>`: `main` returns this printed value.
//! - `; expect-stop: stack-depth-exceeded`: the run stops with this stop.
//! - `; expect-fault`: the run ends in a fault, which the program states at a `match` with no
//!   arm for its value.
//! - `; expect-error: <code>` and `; expect-warning: <code>`: a diagnostic with this code at
//!   the line of its primary span. Every diagnostic the file gets must be stated.
//! - `; expect-unlocated-error: <code>`: an error with no source location.
//! - `; stack-limit: <frames>`: the run's stack limit, if not the default.
//!
//! Message text is never asserted.

use std::fs;
use std::path::{Path, PathBuf};

use iona::pipeline::{self, Failure, Ran};
use iona_base::{Severity, SourceMap};
use iona_core::read;
use iona_vm::Limits;

#[derive(Debug, Default)]
struct Expectations {
    value: Option<String>,
    stop: Option<String>,
    fault: bool,
    /// Each stated diagnostic: its code, its line, and its severity.
    diagnostics: Vec<(String, usize, &'static str)>,
    stack_limit: Option<usize>,
}

fn expectations(text: &str) -> Expectations {
    let mut out = Expectations::default();
    for (index, line) in text.lines().enumerate() {
        let line_no = index + 1;
        let Some(at) = line.find(';') else { continue };
        let comment = line[at + 1..].trim();
        if let Some(value) = comment.strip_prefix("expect:") {
            out.value = Some(value.trim().to_string());
        } else if let Some(name) = comment.strip_prefix("expect-stop:") {
            out.stop = Some(name.trim().to_string());
        } else if comment == "expect-fault" {
            out.fault = true;
        } else if let Some(code) = comment.strip_prefix("expect-error:") {
            out.diagnostics
                .push((code.trim().to_string(), line_no, Severity::Error.word()));
        } else if let Some(code) = comment.strip_prefix("expect-unlocated-error:") {
            // A diagnostic with no source location, such as a missing `main`.
            out.diagnostics
                .push((code.trim().to_string(), 0, Severity::Error.word()));
        } else if let Some(code) = comment.strip_prefix("expect-warning:") {
            out.diagnostics
                .push((code.trim().to_string(), line_no, Severity::Warning.word()));
        } else if let Some(limit) = comment.strip_prefix("stack-limit:") {
            out.stack_limit = limit.trim().parse().ok();
        }
    }
    out
}

/// Checks one file. Returns every way it fails.
fn check(path: &Path, text: &str) -> Vec<String> {
    let mut failures = Vec::new();
    let expected = expectations(text);
    let mut map = SourceMap::new();
    let file = map
        .add(path.display().to_string(), text)
        .expect("corpus file");
    let mut read = read(&mut map, &[file]);
    for (name, span) in pipeline::unimplemented_intrinsics(&read.program) {
        read.diagnostics.push(
            iona_base::Diagnostic::new(
                iona_base::Code::UnknownName,
                format!("no implementation of the intrinsic `{name}`"),
            )
            .with_primary(span, "this intrinsic is declared but not implemented"),
        );
    }
    // Ownership runs only on a program that read without errors.
    if !read
        .diagnostics
        .iter()
        .any(|d| d.severity() == Severity::Error)
    {
        let owned = iona_check::check(&mut read.program);
        read.diagnostics.extend(owned);
    }

    if !read.bugs.is_empty() {
        failures.push(format!(
            "the reader reported a compiler bug: {:?}",
            read.bugs
        ));
    }
    let mut got: Vec<(String, usize, &'static str)> = read
        .diagnostics
        .iter()
        .map(|d| {
            let line = d.primary.as_ref().map_or(0, |label| {
                map.line_col(label.span.file, label.span.start).line as usize
            });
            (d.code.name().to_string(), line, d.severity().word())
        })
        .collect();
    let mut want = expected.diagnostics.clone();
    got.sort();
    want.sort();
    if got != want {
        failures.push(format!("diagnostics: expected {want:?}, got {got:?}"));
    }

    let has_errors = read
        .diagnostics
        .iter()
        .any(|d| d.severity() == Severity::Error);
    if has_errors {
        if expected.value.is_some() || expected.stop.is_some() || expected.fault {
            failures
                .push("the program has errors, so it cannot run, yet an outcome is stated".into());
        }
        return failures;
    }
    if expected.value.is_none() && expected.stop.is_none() && !expected.fault {
        failures.push("no outcome is stated for a program with no errors".into());
        return failures;
    }

    let limits = Limits {
        frames: expected.stack_limit.unwrap_or(Limits::default().frames),
        ..Limits::default()
    };
    match (pipeline::run_main(&read.program, &map, &limits), &expected) {
        (
            Ok(Ran::Value { text, .. }),
            Expectations {
                value: Some(want), ..
            },
        ) if &text == want => {}
        (
            Ok(Ran::Stop { name, .. }),
            Expectations {
                stop: Some(want), ..
            },
        ) if name == want => {}
        (Err(Failure::Fault(_)), Expectations { fault: true, .. }) => {}
        (other, _) => failures.push(format!(
            "outcome: expected {expected:?}, got {}",
            describe(&other)
        )),
    }
    failures
}

fn describe(result: &Result<Ran, Failure>) -> String {
    match result {
        Ok(Ran::Value { text, .. }) => format!("the value {text}"),
        Ok(Ran::Stop { name, .. }) => format!("the stop {name}"),
        Err(failure) => format!("{failure:?}"),
    }
}

fn corpus_dir() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/corpus")
}

#[test]
fn every_corpus_file_behaves_as_it_states() {
    let mut paths: Vec<PathBuf> = fs::read_dir(corpus_dir())
        .expect("the corpus directory exists")
        .map(|entry| entry.expect("a directory entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "core"))
        .collect();
    paths.sort();
    assert!(!paths.is_empty(), "the corpus has programs");

    let mut report = Vec::new();
    for path in &paths {
        let text = fs::read_to_string(path).expect("a readable corpus file");
        for failure in check(path, &text) {
            report.push(format!(
                "{}: {failure}",
                path.file_name().unwrap().to_string_lossy()
            ));
        }
    }
    assert!(
        report.is_empty(),
        "{} of {} corpus files failed:\n{}",
        report.len(),
        paths.len(),
        report.join("\n")
    );
}
