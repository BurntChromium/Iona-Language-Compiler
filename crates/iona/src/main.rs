//! The Iona compiler driver.

use std::io::IsTerminal;
use std::process::ExitCode;

use iona::pipeline::{self, Failure, Ran, Verdict};
use iona_base::{
    Bug, Code, Diagnostic, Options, Severity, SourceMap, color_enabled, exit_status, render,
    render_bug, sort_diagnostics,
};
use iona_mir::opt::{OptLevel, OptSettings};
use iona_vm::Limits;

const USAGE: &str = "usage: iona explain <code>\n       iona parse <file>\n       iona resolve <file>\n       iona desugar <file>\n       iona check <file>\n       iona run [--stats] [--manifest <path>] [--workers <N>] [-O0|-O1|-O2] <file>\n       iona test [--workers <N>] [-O0|-O1|-O2] <file>";

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let args: Vec<&str> = args.iter().map(String::as_str).collect();
    match args.as_slice() {
        ["explain", name] => explain(name),
        ["parse", path] => parse_file(path),
        ["resolve", path] => resolve_file(path),
        ["desugar", path] => desugar_file(path),
        ["check", path] => check_file(path),
        ["run", rest @ ..] => {
            let mut stats = false;
            let mut level = OptLevel::O1;
            let mut workers = Limits::default().workers;
            let mut manifest_path: Option<&str> = None;
            let mut path: Option<&str> = None;
            let mut i = 0;
            while i < rest.len() {
                match rest[i] {
                    "--stats" => stats = true,
                    "--manifest" => {
                        let Some(val) = rest.get(i + 1).copied() else {
                            eprintln!("{USAGE}");
                            return ExitCode::from(1);
                        };
                        manifest_path = Some(val);
                        i += 1;
                    }
                    other if other.starts_with("--manifest=") => {
                        manifest_path = Some(&other["--manifest=".len()..]);
                    }
                    "--workers" => {
                        let Some(val) = rest.get(i + 1).and_then(|s| s.parse::<usize>().ok())
                        else {
                            eprintln!("{USAGE}");
                            return ExitCode::from(1);
                        };
                        workers = val;
                        i += 1;
                    }
                    other if other.starts_with("--workers=") => {
                        let Some(val) = other["--workers=".len()..].parse::<usize>().ok() else {
                            eprintln!("{USAGE}");
                            return ExitCode::from(1);
                        };
                        workers = val;
                    }
                    "-O0" => level = OptLevel::O0,
                    "-O1" => level = OptLevel::O1,
                    "-O2" => level = OptLevel::O2,
                    other if !other.starts_with('-') && path.is_none() => path = Some(other),
                    _ => {
                        eprintln!("{USAGE}");
                        return ExitCode::from(1);
                    }
                }
                i += 1;
            }
            let limits = Limits {
                workers,
                ..Limits::default()
            };
            match path {
                Some(path) => run_file(
                    path,
                    stats,
                    manifest_path,
                    &limits,
                    &OptSettings::with_level(level),
                ),
                None => {
                    eprintln!("{USAGE}");
                    ExitCode::from(1)
                }
            }
        }
        ["test", rest @ ..] => {
            let mut level = OptLevel::O1;
            let mut workers = Limits::default().workers;
            let mut manifest_path: Option<&str> = None;
            let mut path: Option<&str> = None;
            let mut i = 0;
            while i < rest.len() {
                match rest[i] {
                    "--manifest" => {
                        let Some(val) = rest.get(i + 1).copied() else {
                            eprintln!("{USAGE}");
                            return ExitCode::from(1);
                        };
                        manifest_path = Some(val);
                        i += 1;
                    }
                    other if other.starts_with("--manifest=") => {
                        manifest_path = Some(&other["--manifest=".len()..]);
                    }
                    "--workers" => {
                        let Some(val) = rest.get(i + 1).and_then(|s| s.parse::<usize>().ok())
                        else {
                            eprintln!("{USAGE}");
                            return ExitCode::from(1);
                        };
                        workers = val;
                        i += 1;
                    }
                    other if other.starts_with("--workers=") => {
                        let Some(val) = other["--workers=".len()..].parse::<usize>().ok() else {
                            eprintln!("{USAGE}");
                            return ExitCode::from(1);
                        };
                        workers = val;
                    }
                    "-O0" => level = OptLevel::O0,
                    "-O1" => level = OptLevel::O1,
                    "-O2" => level = OptLevel::O2,
                    other if !other.starts_with('-') && path.is_none() => path = Some(other),
                    _ => {
                        eprintln!("{USAGE}");
                        return ExitCode::from(1);
                    }
                }
                i += 1;
            }
            let limits = Limits {
                workers,
                ..Limits::default()
            };
            match path {
                Some(path) => test_file(
                    path,
                    manifest_path,
                    &limits,
                    &OptSettings::with_level(level),
                ),
                None => {
                    eprintln!("{USAGE}");
                    ExitCode::from(1)
                }
            }
        }
        _ => {
            eprintln!("{USAGE}");
            ExitCode::from(1)
        }
    }
}

/// Writes the diagnostics and the compiler bugs to standard error, colored when it is a terminal
/// and `NO_COLOR` is not set.
fn report(map: &SourceMap, diagnostics: &[Diagnostic], bugs: &[Bug]) {
    let options = Options {
        color: color_enabled(
            std::io::stderr().is_terminal(),
            std::env::var_os("NO_COLOR").is_some(),
        ),
    };
    let mut stderr = String::new();
    for diagnostic in diagnostics {
        stderr.push_str(&render(diagnostic, map, &options));
    }
    for bug in bugs {
        stderr.push_str(&render_bug(bug, map, &options));
    }
    eprint!("{stderr}");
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

/// Parses a file and prints its lexical and syntax diagnostics. Exit status: 0 when there are
/// none, 1 when there are errors, and 1 when the file cannot be read.
fn parse_file(path: &str) -> ExitCode {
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
    let text = map.text(file).to_string();
    let mut diagnostics = iona_syntax::parse(file, &text).diagnostics;
    sort_diagnostics(&mut diagnostics, &map);
    report(&map, &diagnostics, &[]);
    ExitCode::from(exit_status(&diagnostics, false))
}

/// Resolves a program from its entry file: loads its modules, resolves names and reports the
/// diagnostics of every module. Exit status: 0 when there are no errors, 1 otherwise (including a
/// file that cannot be read).
fn resolve_file(path: &str) -> ExitCode {
    let mut map = SourceMap::new();
    let entry = std::path::Path::new(path);
    let mut read = |p: &std::path::Path| std::fs::read_to_string(p);
    let resolution = iona_resolve::resolve_entry(&mut map, entry, &mut read);
    let mut diagnostics = resolution.diagnostics.clone();
    sort_diagnostics(&mut diagnostics, &map);
    report(&map, &diagnostics, &[]);
    ExitCode::from(exit_status(&diagnostics, false))
}

/// Resolves and desugars a program, reporting its diagnostics. Exit status: 0 when the program
/// desugars, 1 when it has errors, and 101 for a compiler bug.
fn desugar_file(path: &str) -> ExitCode {
    let mut map = SourceMap::new();
    let entry = std::path::Path::new(path);
    let mut read = |p: &std::path::Path| std::fs::read_to_string(p);
    let resolution = iona_resolve::resolve_entry(&mut map, entry, &mut read);
    let mut diagnostics = resolution.diagnostics.clone();
    let mut bugs = Vec::new();
    if !resolution.has_errors() {
        let desugared = iona_desugar::desugar(&map, &resolution);
        diagnostics.extend(desugared.diagnostics);
        bugs.extend(desugared.bugs);
    }
    sort_diagnostics(&mut diagnostics, &map);
    report(&map, &diagnostics, &bugs);
    ExitCode::from(exit_status(&diagnostics, !bugs.is_empty()))
}

/// Checks a program from its entry file: a surface program is resolved, desugared, inferred and
/// checked for ownership, and a `.core` file is read in its textual form. Exit status: 0 when the
/// program checks, 1 when it has errors, and 101 for a compiler bug.
fn check_file(path: &str) -> ExitCode {
    let mut map = SourceMap::new();
    let read = match pipeline::load_program(&mut map, std::path::Path::new(path)) {
        Ok(read) => read,
        Err(message) => {
            eprintln!("iona: {message}");
            return ExitCode::from(1);
        }
    };
    report(&map, &read.diagnostics, &read.bugs);
    ExitCode::from(exit_status(&read.diagnostics, !read.bugs.is_empty()))
}

/// Loads a program from its entry file, reports its diagnostics, and runs its `main`. With
/// `stats`, the heap's counters of the run go to standard error after the result.
///
/// Exit status: 0 when `main` returns, 1 when the program has errors, 2 when the run stops,
/// and 101 for a compiler bug, as [`iona_base::exit_status`] gives.
fn run_file(
    path: &str,
    stats: bool,
    manifest_path: Option<&str>,
    limits: &Limits,
    opt: &OptSettings,
) -> ExitCode {
    let mut map = SourceMap::new();
    let read = match pipeline::load_program(&mut map, std::path::Path::new(path)) {
        Ok(read) => read,
        Err(message) => {
            eprintln!("iona: {message}");
            return ExitCode::from(1);
        }
    };
    report(&map, &read.diagnostics, &read.bugs);
    let has_errors = read
        .diagnostics
        .iter()
        .any(|d| d.severity() == Severity::Error);
    if !read.bugs.is_empty() || has_errors {
        return ExitCode::from(exit_status(&read.diagnostics, !read.bugs.is_empty()));
    }
    // A program with no `main` checks, but has nothing to run.
    if read.program.main.is_none() {
        let diagnostics = [iona_core::call::main_missing()];
        report(&map, &diagnostics, &[]);
        return ExitCode::from(exit_status(&diagnostics, false));
    }

    let host: Box<dyn iona_vm::host::HostBackend> = match load_manifest_for(path, manifest_path) {
        Ok(Some(m)) => {
            let grants = m.run;
            let missing = iona::manifest::check_entry_grants(&read.program, &grants);
            if !missing.is_empty() {
                eprintln!(
                    "iona: entry point requires ungranted effects: {}",
                    missing.join(", ")
                );
                return ExitCode::from(1);
            }
            Box::new(iona_vm::SandboxedHostBackend::new(
                iona_vm::host::default_backend(),
                grants,
            ))
        }
        Ok(None) => iona_vm::host::default_backend(),
        Err(err) => {
            eprintln!("iona: {err}");
            return ExitCode::from(1);
        }
    };

    match pipeline::run_main_with_opt_and_host(&read.program, &map, limits, opt, host) {
        Ok(Ran::Value { text, run }) => {
            if text != "Unit" {
                println!("{text}");
            }
            if stats {
                print_stats(&run.heap);
            }
            ExitCode::SUCCESS
        }
        Ok(Ran::Stop { name, run }) => {
            if stats {
                print_stats(&run.heap);
            }
            eprintln!("iona: the run stopped: {name}");
            ExitCode::from(2)
        }
        Err(Failure::Unsupported { what, span, item }) => {
            let diagnostic = pipeline::unsupported_diagnostic(what, item, span);
            report(&map, std::slice::from_ref(&diagnostic), &[]);
            ExitCode::from(exit_status(std::slice::from_ref(&diagnostic), false))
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

fn load_manifest_for(
    source_path: &str,
    explicit: Option<&str>,
) -> Result<Option<iona::manifest::ManifestGrants>, String> {
    let path = match explicit {
        Some(p) => std::path::PathBuf::from(p),
        None => match iona::manifest::find_sibling(std::path::Path::new(source_path)) {
            Some(p) => p,
            None => return Ok(None),
        },
    };
    iona::manifest::ManifestGrants::load(&path).map(Some)
}

/// Runs the tests of the entry file, in declaration order, and prints each one's result with its
/// location, then a summary line. Diagnostics stop the run as they do for `run`.
///
/// Exit status: 0 when every test passes, 1 when a test fails or stops or the program has errors,
/// and 101 for a compiler bug, which a fault of a test is.
fn test_file(
    path: &str,
    manifest_path: Option<&str>,
    limits: &Limits,
    opt: &OptSettings,
) -> ExitCode {
    let mut map = SourceMap::new();
    let read = match pipeline::load_program(&mut map, std::path::Path::new(path)) {
        Ok(read) => read,
        Err(message) => {
            eprintln!("iona: {message}");
            return ExitCode::from(1);
        }
    };
    report(&map, &read.diagnostics, &read.bugs);
    if !read.bugs.is_empty()
        || read
            .diagnostics
            .iter()
            .any(|d| d.severity() == Severity::Error)
    {
        return ExitCode::from(exit_status(&read.diagnostics, !read.bugs.is_empty()));
    }
    let test_grants = match load_manifest_for(path, manifest_path) {
        Ok(Some(m)) => {
            let missing = iona::manifest::check_tests_grants(&read.program, &m.test, true);
            if !missing.is_empty() {
                eprintln!(
                    "iona: tests require ungranted effects: {}",
                    missing.join(", ")
                );
                return ExitCode::from(1);
            }
            Some(m.test)
        }
        Ok(None) => None,
        Err(err) => {
            eprintln!("iona: {err}");
            return ExitCode::from(1);
        }
    };
    let runs = match pipeline::run_tests_with_opt_and_grants(
        &read.program,
        &map,
        limits,
        true,
        opt,
        test_grants.as_ref(),
    ) {
        Ok(runs) => runs,
        Err(Failure::Unsupported { what, span, item }) => {
            let diagnostic = pipeline::unsupported_diagnostic(what, item, span);
            report(&map, std::slice::from_ref(&diagnostic), &[]);
            return ExitCode::from(exit_status(std::slice::from_ref(&diagnostic), false));
        }
        Err(Failure::Fault(message) | Failure::Bug(message)) => {
            eprintln!("iona: compiler bug: {message}");
            return ExitCode::from(101);
        }
    };
    let (mut passed, mut failed, mut stopped, mut bugs) = (0, 0, 0, 0);
    for run in &runs {
        let at = map.line_col(run.span.file, run.span.start);
        let location = format!("{}:{}:{}", map.path(run.span.file), at.line, at.column);
        let name = &run.name;
        match &run.verdict {
            Verdict::Passed => {
                passed += 1;
                println!("{location}: test \"{name}\" ... ok");
            }
            Verdict::Failed(values) => {
                failed += 1;
                println!("{location}: test \"{name}\" ... FAILED");
                if let Some((left, right)) = values {
                    println!("    left = {left}, right = {right}");
                }
            }
            Verdict::Leaked(count) => {
                failed += 1;
                println!("{location}: test \"{name}\" ... FAILED");
                println!("    the test leaked {count} objects");
            }
            Verdict::Stopped(stop) => {
                stopped += 1;
                println!("{location}: test \"{name}\" ... STOPPED");
                println!("    the run stopped: {stop}");
            }
            Verdict::Faulted(fault) => {
                bugs += 1;
                println!("{location}: test \"{name}\" ... BUG");
                println!("    the run faulted: {fault}");
            }
        }
    }
    let outcome = if failed + stopped + bugs == 0 {
        "ok"
    } else {
        "FAILED"
    };
    println!(
        "test result: {outcome}. {passed} passed; {failed} failed; {stopped} stopped; {bugs} bugs"
    );
    ExitCode::from(if bugs > 0 {
        101
    } else if failed + stopped > 0 {
        1
    } else {
        0
    })
}

/// Writes the heap's counters of a run to standard error, one line.
fn print_stats(heap: &iona_vm::HeapStats) {
    eprintln!(
        "stats: allocations {} ({} bytes allocated); peak live objects {}, peak live bytes {}",
        heap.allocations, heap.allocated_bytes, heap.peak_objects, heap.peak_bytes
    );
}
