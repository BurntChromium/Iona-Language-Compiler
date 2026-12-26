//! The MIR corpus: every file in `tests/corpus/` runs end to end, in process.
//!
//! Each file is parsed, verified, emitted, encoded, decoded, verified as bytecode, loaded and
//! run. The stated expectations are comments:
//!
//! - `# args: v1 v2 ...` the entry's arguments, decimal (signed) or `0x` hex
//! - `# expect: v1 v2 ...` the entry's results
//! - `# expect-fault: NAME` the run faults: `unreachable`, `double-free`, or `invalid-access`
//! - `# expect-stop: NAME` the run stops: `heap-exhausted`, `stack-exhausted`, or `interrupted`
//! - `# expect-leaks: N` the number of objects live at exit
//! - `# entry: NAME` the entry point, `main` by default
//!
//! The harness also checks that printing a module and parsing the text again gives the same
//! text. It checks behavior only, never instruction counts or IR shapes.

use std::fs;
use std::path::{Path, PathBuf};

use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_mir::{emit, parse, print, verify};
use iona_vm::{Fault, Limits, Outcome, load, run};

#[derive(Default)]
struct Expect {
    entry: Option<String>,
    args: Vec<u64>,
    results: Option<Vec<u64>>,
    fault: Option<String>,
    stop: Option<String>,
    leaks: Option<usize>,
}

fn word(text: &str) -> Result<u64, String> {
    match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).map_err(|e| format!("{text}: {e}")),
        None => text
            .parse::<i64>()
            .map(|v| v as u64)
            .map_err(|e| format!("{text}: {e}")),
    }
}

fn expectations(text: &str) -> Result<Expect, String> {
    let mut expect = Expect::default();
    for line in text.lines() {
        let Some(comment) = line.trim_start().strip_prefix('#') else {
            continue;
        };
        let Some((key, value)) = comment.trim().split_once(':') else {
            continue;
        };
        let value = value.trim();
        match key.trim() {
            "entry" => expect.entry = Some(value.to_owned()),
            "args" => {
                expect.args = value
                    .split_whitespace()
                    .map(word)
                    .collect::<Result<_, _>>()?;
            }
            "expect" => {
                expect.results = Some(
                    value
                        .split_whitespace()
                        .map(word)
                        .collect::<Result<_, _>>()?,
                );
            }
            "expect-fault" => expect.fault = Some(value.to_owned()),
            "expect-stop" => expect.stop = Some(value.to_owned()),
            "expect-leaks" => {
                expect.leaks = Some(value.parse().map_err(|e| format!("leaks: {e}"))?);
            }
            _ => {}
        }
    }
    Ok(expect)
}

fn fault_matches(name: &str, fault: &Fault) -> bool {
    match name {
        "unreachable" => matches!(fault, Fault::Unreachable),
        "double-free" => matches!(fault, Fault::DoubleFree),
        "invalid-access" => matches!(fault, Fault::InvalidAccess(_)),
        _ => false,
    }
}

/// Runs one file through the pipeline and checks its expectations.
fn check(path: &Path) -> Result<(), String> {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let expect = expectations(&src)?;
    let file = path.file_name().unwrap().to_string_lossy().into_owned();

    let module = parse(&file, &src).map_err(|e| format!("parse: {e}"))?;
    let printed = print(&module);
    let reparsed = parse(&file, &printed).map_err(|e| format!("reparse: {e}\n{printed}"))?;
    if print(&reparsed) != printed {
        return Err(format!("printing is not stable:\n{printed}"));
    }

    let verified = verify(module).map_err(|e| format!("verify: {e}"))?;
    let unit = emit(verified).map_err(|e| format!("emit: {e}"))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| format!("decode: {e:?}"))?;
    let verified_unit = verify_unit(unit).map_err(|e| format!("bytecode verify: {e}"))?;
    let program = load(verified_unit.unit).map_err(|e| format!("load: {e:?}"))?;

    let entry = expect.entry.clone().unwrap_or_else(|| "main".to_owned());
    let limits = Limits::default();
    let outcome =
        run(&program, &entry, &expect.args, &limits).map_err(|e| format!("run: {e:?}"))?;

    match &outcome.outcome {
        Outcome::Returned(values) => {
            if let Some(want) = &expect.results {
                if values != want {
                    return Err(format!("expected {want:?}, got {values:?}"));
                }
            } else if expect.fault.is_none() && expect.stop.is_none() {
                return Err(format!("returned {values:?}, but no expectation is stated"));
            }
            if expect.fault.is_some() || expect.stop.is_some() {
                return Err(format!("expected a fault or a stop, got {values:?}"));
            }
        }
        Outcome::Faulted(fault) => match &expect.fault {
            Some(name) if fault_matches(name, fault) => {}
            _ => return Err(format!("unexpected fault {fault:?}")),
        },
        Outcome::Stopped(stop) => match &expect.stop {
            Some(name) if name == stop.code.name() => {}
            _ => return Err(format!("unexpected stop {stop:?}")),
        },
    }
    if let Some(leaks) = expect.leaks {
        if outcome.leaks.len() != leaks {
            return Err(format!("expected {leaks} leaks, got {:?}", outcome.leaks));
        }
    }
    Ok(())
}

#[test]
fn corpus() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/corpus");
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("the corpus directory exists")
        .map(|e| e.expect("a readable entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "mir"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "the corpus is not empty");
    let mut failures = Vec::new();
    for path in &files {
        if let Err(message) = check(path) {
            failures.push(format!("{}: {message}", path.display()));
        }
    }
    assert!(
        failures.is_empty(),
        "{} failed:\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}
