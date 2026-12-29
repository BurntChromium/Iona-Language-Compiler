//! The test corpus: every file in `corpus/` is a program with its expectation inside it.
//!
//! The expectation lines are comments:
//!
//! - `# expect: v1 v2 ...` the entry point's results, decimal (signed) or `0x` hex
//! - `# expect-fault: NAME` the run faults, with a name such as `double-free` or
//!   `invalid-access:above-top`
//! - `# expect-stop: NAME` and optionally `# expect-resource: NAME`
//! - `# expect-leaks: N` the number of objects live at exit
//! - `# args: v1 v2 ...` arguments of the entry point
//! - `# limit: NAME VALUE` a configured limit: `heap`, `objects`, `frames`, `registers`, `slot-bytes`, `budget`
//! - `# entry: NAME` the entry point, `main` by default
//!
//! Each file is assembled, encoded, decoded, loaded and run in this process, so the whole
//! pipeline from text to outcome is tested in one place. The harness checks observable
//! behavior only: results, stops, faults and leaks.

use std::fs;
use std::path::{Path, PathBuf};

use iona_bc::asm::assemble;
use iona_bc::codec::{decode, encode};
use iona_vm::{Access, Fault, Limits, Outcome, load, run};

/// The expectations of one file.
#[derive(Default)]
struct Expect {
    entry: Option<String>,
    args: Vec<u64>,
    results: Option<Vec<u64>>,
    fault: Option<String>,
    stop: Option<String>,
    resource: Option<String>,
    leaks: Option<usize>,
    limits: Limits,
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

fn parse_expect(text: &str) -> Result<Expect, String> {
    let mut expect = Expect {
        limits: Limits::default(),
        ..Expect::default()
    };
    for line in text.lines() {
        let Some(comment) = line.trim_start().strip_prefix('#') else {
            continue;
        };
        let comment = comment.trim();
        let Some((key, value)) = comment.split_once(':') else {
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
            "expect-resource" => expect.resource = Some(value.to_owned()),
            "expect-leaks" => {
                expect.leaks = Some(value.parse().map_err(|e| format!("leaks: {e}"))?);
            }
            "limit" => {
                let (name, amount) = value
                    .split_once(' ')
                    .ok_or_else(|| format!("a limit needs a name and a value: {value}"))?;
                let amount: u64 = amount
                    .trim()
                    .parse()
                    .map_err(|e| format!("{amount}: {e}"))?;
                match name {
                    "heap" => expect.limits.heap_bytes = amount,
                    "objects" => expect.limits.objects = amount as usize,
                    "frames" => expect.limits.frames = amount as usize,
                    "registers" => expect.limits.registers = amount as usize,
                    "slot-bytes" => expect.limits.slot_bytes = amount as usize,
                    "budget" => expect.limits.budget = amount,
                    other => return Err(format!("unknown limit `{other}`")),
                }
            }
            _ => {}
        }
    }
    Ok(expect)
}

fn fault_name(fault: &Fault) -> String {
    let access = |access: &Access| match access {
        Access::Null => "null",
        Access::NotHeap => "not-heap",
        Access::UnknownHandle => "unknown-handle",
        Access::UseAfterFree => "use-after-free",
        Access::OutOfBounds { .. } => "out-of-bounds",
        Access::AboveTop => "above-top",
        Access::OffsetRange => "offset-range",
        Access::Interior => "interior",
        Access::Dropped => "dropped",
    };
    match fault {
        Fault::Unreachable => "unreachable".to_owned(),
        Fault::InvalidAccess(a) => format!("invalid-access:{}", access(a)),
        Fault::DoubleFree => "double-free".to_owned(),
        Fault::SharedFree { .. } => "shared-free".to_owned(),
        Fault::CountOverflow => "count-overflow".to_owned(),
        Fault::DropResurrected => "drop-resurrected".to_owned(),
        Fault::NoIntrinsic(_) => "no-intrinsic".to_owned(),
        Fault::BadCall { .. } => "bad-call".to_owned(),
        Fault::Deadlock => "deadlock".to_owned(),
        Fault::Internal(message) => format!("internal: {message}"),
        Fault::NoProvider { resource, op } => format!("no-provider {resource}.{op}"),
    }
}

/// Runs one file through the whole pipeline and returns the first mismatch, if any.
fn check(path: &Path) -> Result<(), String> {
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let expect = parse_expect(&text)?;
    let unit = assemble(&text).map_err(|e| e.to_string())?;
    // The binary form is part of the pipeline: encode, decode, then load.
    let bytes = encode(&unit);
    let back = decode(&bytes).map_err(|e| e.to_string())?;
    if back != unit {
        return Err("the unit does not survive the binary codec".to_owned());
    }
    let program = load(back).map_err(|e| e.to_string())?;
    let entry = expect.entry.as_deref().unwrap_or("main");
    let report = run(&program, entry, &expect.args, &expect.limits).map_err(|e| e.to_string())?;
    let mut problems = Vec::new();
    match &report.outcome {
        Outcome::Returned(values) => {
            if let Some(wanted) = &expect.results {
                if wanted != values {
                    problems.push(format!("results {values:?}, expected {wanted:?}"));
                }
            } else {
                problems.push(format!("returned {values:?} but no results are expected"));
            }
        }
        Outcome::Faulted(fault) => {
            let name = fault_name(fault);
            if expect.fault.as_deref() != Some(name.as_str()) {
                problems.push(format!("fault {name}, expected {:?}", expect.fault));
            }
        }
        Outcome::Stopped(stop) => {
            if expect.stop.as_deref() != Some(stop.code.name()) {
                problems.push(format!(
                    "stop {}, expected {:?}",
                    stop.code.name(),
                    expect.stop
                ));
            }
            if let Some(resource) = &expect.resource
                && resource != stop.resource
            {
                problems.push(format!("stop on {}, expected {resource}", stop.resource));
            }
        }
    }
    if let Some(leaks) = expect.leaks
        && report.leaks.len() != leaks
    {
        problems.push(format!(
            "{} objects live at exit, expected {leaks}",
            report.leaks.len()
        ));
    }
    if problems.is_empty() {
        Ok(())
    } else {
        Err(problems.join("; "))
    }
}

#[test]
fn every_corpus_file_behaves_as_its_expectation_says() {
    let dir: PathBuf = [env!("CARGO_MANIFEST_DIR"), "tests", "corpus"]
        .iter()
        .collect();
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("the corpus directory exists")
        .map(|entry| entry.expect("a directory entry").path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "iasm"))
        .collect();
    files.sort();
    assert!(files.len() >= 20, "the corpus has {} files", files.len());
    let mut failures = Vec::new();
    for path in &files {
        if let Err(problem) = check(path) {
            let name = path
                .file_name()
                .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
            failures.push(format!("{name}: {problem}"));
        }
    }
    assert!(
        failures.is_empty(),
        "corpus failures:\n{}",
        failures.join("\n")
    );
}
