//! MIR text round-trips for real programs. Every surface program in `tests/surface` that checks
//! cleanly is lowered to MIR, printed, read back and verified. The printed text must read back to
//! the same text, and the reread module must run to the value the program states, so a name the
//! printer writes that the reader refuses shows up here.

use std::path::{Path, PathBuf};

use iona::pipeline::load_program;
use iona_base::{Severity, SourceMap};
use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_mir::build::build;
use iona_mir::{emit, parse, print, verify};
use iona_vm::{Limits, Outcome, load, render, run_consuming};

/// The surface programs that check cleanly and state the value they return.
fn runnable_programs() -> Vec<(PathBuf, String)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/surface");
    let mut out = Vec::new();
    for entry in std::fs::read_dir(&dir).expect("tests/surface exists") {
        let path = entry.expect("an entry").path();
        if path.extension().is_none_or(|e| e != "iona") {
            continue;
        }
        let text = std::fs::read_to_string(&path).expect("readable");
        let expected = text.lines().find_map(|line| {
            line.trim_start()
                .strip_prefix("// expect: ")
                .map(|v| v.trim().to_owned())
        });
        if let Some(expected) = expected {
            out.push((path, expected));
        }
    }
    out.sort();
    out
}

/// Lowers a surface program to MIR the way the run path does, and returns its printed text.
/// `None` when the program has diagnostics: those files are not runnable.
fn printed_mir(path: &Path) -> Result<Option<String>, String> {
    let mut map = SourceMap::new();
    let read = load_program(&mut map, path).map_err(|e| e.to_string())?;
    let errors = read
        .diagnostics
        .iter()
        .any(|d| d.severity() == Severity::Error);
    if errors || !read.bugs.is_empty() {
        return Ok(None);
    }
    let mut program = read.program.clone();
    let (module, origins) =
        iona_sir::lower_with_defs(&program, &map).map_err(|e| format!("lower: {e:?}"))?;
    let (module, _) = iona_sir::monomorphize(&mut program, &module, &origins)
        .map_err(|e| format!("monomorphize: {e:?}"))?;
    let mir = build(&module).map_err(|e| format!("build: {e}"))?;
    Ok(Some(print(&mir)))
}

/// Reads printed MIR back, verifies it, and runs `main`, returning the printed value.
fn run_reread(name: &str, text: &str) -> Result<String, String> {
    let module = parse(name, text).map_err(|e| format!("reread: {e}"))?;
    let verified = verify(module).map_err(|e| format!("verify: {e}"))?;
    let unit = emit(verified).map_err(|e| format!("emit: {e}"))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| format!("decode: {e:?}"))?;
    let verified_unit = verify_unit(unit).map_err(|e| format!("bytecode verify: {e}"))?;
    let loaded = load(verified_unit.unit).map_err(|e| format!("load: {e:?}"))?;
    let result = loaded
        .verified
        .unit
        .entries
        .iter()
        .find(|entry| entry.name == "main")
        .ok_or_else(|| "no `main`".to_owned())?
        .result;
    let (run, text) = run_consuming(&loaded, "main", &[], &Limits::default(), |heap, words| {
        let mut out = String::new();
        match result {
            Some(ty) => render(&loaded.verified.unit, heap, words, ty, &mut out).map(|()| out),
            None => Ok(out),
        }
    })
    .map_err(|e| format!("run: {e:?}"))?;
    match run.outcome {
        Outcome::Returned(_) => {}
        other => return Err(format!("the reread program did not return: {other:?}")),
    }
    match text {
        Some(Ok(text)) => Ok(text),
        Some(Err(message)) => Err(message),
        None => Ok(String::new()),
    }
}

#[test]
fn every_surface_program_prints_and_reads_back() {
    let programs = runnable_programs();
    assert!(
        !programs.is_empty(),
        "the surface corpus has runnable programs"
    );
    let mut failures = Vec::new();
    let mut checked = 0;
    for (path, expected) in &programs {
        let name = path.display().to_string();
        let printed = match printed_mir(path) {
            Ok(Some(printed)) => printed,
            Ok(None) => {
                failures.push(format!("{name}: has diagnostics but states a value"));
                continue;
            }
            Err(message) => {
                failures.push(format!("{name}: {message}"));
                continue;
            }
        };
        let reread = match parse(&name, &printed) {
            Ok(module) => module,
            Err(e) => {
                failures.push(format!("{name}: does not read back: {e}"));
                continue;
            }
        };
        let again = print(&reread);
        if again != printed {
            failures.push(format!("{name}: printing the reread module differs"));
            continue;
        }
        match run_reread(&name, &printed) {
            Ok(value) if value == *expected => checked += 1,
            Ok(value) => {
                failures.push(format!("{name}: reread gives {value}, expected {expected}"))
            }
            Err(message) => failures.push(format!("{name}: {message}")),
        }
    }
    assert!(
        failures.is_empty(),
        "{} of {} programs failed ({checked} agree):\n{}",
        failures.len(),
        programs.len(),
        failures.join("\n")
    );
}
