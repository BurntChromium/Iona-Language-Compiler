#![allow(dead_code)]
//! Shared helpers for the SIR tests: the pipeline from SIR text to the VM, and the expectations
//! that the corpus files state in comments.

use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_mir::build::build;
use iona_mir::{emit, verify};
use iona_vm::{Limits, Run, load, run};

/// Runs SIR text through every stage with the default limits: see [`run_sir_with`].
pub fn run_sir(src: &str, entry: &str, args: &[u64]) -> Result<Run, String> {
    run_sir_with(src, entry, args, &Limits::default())
}

/// Runs SIR text through every stage: parse, SIR verify, build, MIR verify, emit, encode, decode,
/// bytecode verify, load and run on the VM, under `limits`.
pub fn run_sir_with(src: &str, entry: &str, args: &[u64], limits: &Limits) -> Result<Run, String> {
    let module = iona_sir::parse(src).map_err(|e| format!("sir parse: {e}"))?;
    iona_sir::verify(&module).map_err(|e| format!("sir verify: {e}"))?;
    let mir = build(&module).map_err(|e| format!("build: {e}"))?;
    let verified = verify(mir).map_err(|e| format!("mir verify: {e}"))?;
    let unit = emit(verified).map_err(|e| format!("emit: {e}"))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| format!("decode: {e:?}"))?;
    let verified_unit = verify_unit(unit).map_err(|e| format!("bytecode verify: {e}"))?;
    let program = load(verified_unit.unit).map_err(|e| format!("load: {e:?}"))?;
    run(&program, entry, args, limits).map_err(|e| format!("run: {e:?}"))
}

/// What a corpus file states about its run.
#[derive(Default)]
pub struct Expect {
    pub entry: Option<String>,
    pub args: Vec<u64>,
    pub results: Option<Vec<u64>>,
    pub fault: Option<String>,
    pub stop: Option<String>,
    pub leaks: Option<usize>,
    /// The most frames the run may use, if the file gives a smaller limit than the default.
    pub frames: Option<usize>,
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

/// Reads the `# key: value` comments of a corpus file.
pub fn expectations(text: &str) -> Result<Expect, String> {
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
            "frames" => {
                expect.frames = Some(value.parse().map_err(|e| format!("frames: {e}"))?);
            }
            _ => {}
        }
    }
    Ok(expect)
}
