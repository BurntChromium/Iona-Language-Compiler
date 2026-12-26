//! The pipeline shared by the tests: text to a run outcome, in process.

#![allow(dead_code)]

use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_mir::{emit, parse, print, verify};
use iona_vm::{Limits, Run, load, run};

/// Runs a module's text through every stage, and checks that printing and reparsing agree.
pub fn run_source(file: &str, src: &str, entry: &str, args: &[u64]) -> Result<Run, String> {
    let module = parse(file, src).map_err(|e| format!("parse: {e}"))?;
    let printed = print(&module);
    let reparsed = parse(file, &printed).map_err(|e| format!("reparse: {e}\n{printed}"))?;
    if print(&reparsed) != printed {
        return Err(format!("printing is not stable:\n{printed}"));
    }
    let verified = verify(module).map_err(|e| format!("verify: {e}"))?;
    let unit = emit(verified).map_err(|e| format!("emit: {e}"))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| format!("decode: {e:?}"))?;
    let verified_unit = verify_unit(unit).map_err(|e| format!("bytecode verify: {e}"))?;
    let program = load(verified_unit.unit).map_err(|e| format!("load: {e:?}"))?;
    run(&program, entry, args, &Limits::default()).map_err(|e| format!("run: {e:?}"))
}
