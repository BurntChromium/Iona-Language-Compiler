//! SIR end to end: text to SIR, SIR verified, built to MIR, MIR verified, emitted, encoded,
//! decoded, verified as bytecode, loaded and run on the VM, all in process.
//!
//! Each file under `tests/sir/` states its expectations as comments: `# expect: v...` for the
//! entry's results, `# expect-fault: NAME` or `# expect-stop: NAME` for a run that faults or stops,
//! and `# expect-leaks: N` for the objects live at exit (which must be 0 for every program).

use std::fs;
use std::path::{Path, PathBuf};

use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_mir::build::build;
use iona_mir::{emit, print, verify};
use iona_vm::{Limits, Outcome, load, run};

/// Runs SIR text through every stage. The entry is `main` unless the file names another.
pub fn run_sir(src: &str, entry: &str, args: &[u64]) -> Result<iona_vm::Run, String> {
    let module = iona_sir::parse(src).map_err(|e| format!("sir parse: {e}"))?;
    iona_sir::verify(&module).map_err(|e| format!("sir verify: {e}"))?;
    let mir = build(&module).map_err(|e| format!("build: {e}"))?;
    let verified = verify(mir).map_err(|e| format!("mir verify: {e}"))?;
    let unit = emit(verified).map_err(|e| format!("emit: {e}"))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| format!("decode: {e:?}"))?;
    let verified_unit = verify_unit(unit).map_err(|e| format!("bytecode verify: {e}"))?;
    let program = load(verified_unit.unit).map_err(|e| format!("load: {e:?}"))?;
    run(&program, entry, args, &Limits::default()).map_err(|e| format!("run: {e:?}"))
}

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

/// Checks one file: it must give the stated outcome, and leave no objects behind.
fn check(path: &Path) -> Result<(), String> {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let expect = expectations(&src)?;
    let entry = expect.entry.clone().unwrap_or_else(|| "main".to_owned());
    let run = run_sir(&src, &entry, &expect.args)?;
    match &run.outcome {
        Outcome::Returned(values) => {
            if expect.fault.is_some() || expect.stop.is_some() {
                return Err(format!("expected a fault or a stop, got {values:?}"));
            }
            match &expect.results {
                Some(want) if want == values => {}
                Some(want) => return Err(format!("expected {want:?}, got {values:?}")),
                None => return Err(format!("returned {values:?}, but no expectation is stated")),
            }
        }
        other => return Err(format!("expected a return, got {other:?}")),
    }
    let leaks = run.leaks.len();
    if let Some(want) = expect.leaks {
        if want != leaks {
            return Err(format!("expected {want} leaks, got {:?}", run.leaks));
        }
    } else if leaks != 0 {
        return Err(format!("{leaks} objects are live at exit: {:?}", run.leaks));
    }
    Ok(())
}

fn files(dir: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let mut out: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("the directory exists")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "sir"))
        .collect();
    out.sort();
    out
}

#[test]
fn corpus_runs_end_to_end_without_leaks() {
    let paths = files("tests/sir");
    assert!(!paths.is_empty(), "the corpus is not empty");
    let mut failures = Vec::new();
    for path in &paths {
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

#[test]
fn mir_text_of_a_built_module_round_trips() {
    let src =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/sir/list_sum.sir"))
            .expect("readable");
    let module = iona_sir::parse(&src).expect("parses");
    let mir = build(&module).expect("builds");
    let text = print(&mir);
    let again =
        iona_mir::parse("built.mir", &text).unwrap_or_else(|e| panic!("reparse: {e}\n{text}"));
    assert_eq!(print(&again), text, "MIR printing is stable");
}
