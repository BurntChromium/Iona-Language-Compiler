//! The run pipeline: a checked core program, lowered to SIR, built to MIR, emitted as bytecode,
//! verified, loaded and run on the VM, with its result printed in the surface form.
//!
//! Every stage after the lowering is a compiler stage, so its failure is a compiler bug. A stop
//! is the program's own outcome, and a fault of a checked program is a bug as well.

use std::collections::HashMap;
use std::path::Path;

use iona_base::{Code, FileId, SourceMap, Span, has_errors, sort_diagnostics};
use iona_bc::codec::{decode, encode};
use iona_bc::unit::StopCode;
use iona_bc::verify::verify as verify_unit;
use iona_core::{Program, Read};
use iona_mir::build::build;
use iona_mir::{emit, verify};
use iona_sir::Module;
use iona_vm::{Limits, Outcome, Run, load, render, run_consuming, run_function_consuming};

/// What running a program gave.
pub enum Ran {
    /// The program returned this value, in the printed form.
    Value { text: String, run: Run },
    /// The run stopped on a limit, by the name the surface uses.
    Stop { name: &'static str, run: Run },
}

/// A failure of a stage: the lowering's limit, or a compiler bug.
#[derive(Debug)]
pub enum Failure {
    /// A form the compiler does not lower yet, at a source span.
    Unsupported { what: &'static str, span: Span },
    /// The program faulted. A checked program does not fault, except at a `match` with no arm for
    /// its value, which is a fault the program states.
    Fault(String),
    /// A compiler stage failed or disagreed with another. The message names the stage.
    Bug(String),
}

/// Loads a program from its entry file and checks it. A `.core` file is read in its textual form.
/// Any other file is a surface program: it is resolved, desugared and inferred, and then checked
/// for ownership, which runs only on a program with no error or compiler bug before it. The
/// diagnostics come back sorted for output. Returns an error when the file cannot be read.
pub fn load_program(map: &mut SourceMap, path: &Path) -> Result<Read, String> {
    if path.extension().is_some_and(|ext| ext == "core") {
        let text = std::fs::read_to_string(path)
            .map_err(|error| format!("cannot read `{}`: {error}", path.display()))?;
        let file = map
            .add(path.display().to_string(), text)
            .map_err(|error| error.to_string())?;
        return Ok(read_and_check(map, file));
    }
    let mut read_file = |p: &Path| std::fs::read_to_string(p);
    let resolution = iona_resolve::resolve_entry(map, path, &mut read_file);
    let mut diagnostics = resolution.diagnostics.clone();
    if diagnostics.iter().any(|d| d.code == Code::SyntaxError) {
        // A syntax error leaves names out, so the resolution errors after it only repeat it.
        diagnostics.retain(|d| d.code == Code::SyntaxError);
    }
    let mut bugs = Vec::new();
    if resolution.has_errors() {
        sort_diagnostics(&mut diagnostics, map);
        return Ok(Read {
            program: Program::default(),
            diagnostics,
            bugs,
        });
    }
    let mut desugared = iona_desugar::desugar(map, &resolution);
    diagnostics.extend(desugared.diagnostics);
    bugs.extend(desugared.bugs);
    if has_errors(&diagnostics) || !bugs.is_empty() {
        sort_diagnostics(&mut diagnostics, map);
        return Ok(Read {
            program: desugared.program,
            diagnostics,
            bugs,
        });
    }
    diagnostics.extend(iona_infer::infer(&mut desugared.program));
    if !has_errors(&diagnostics) {
        diagnostics.extend(iona_check::check(&mut desugared.program));
    }
    sort_diagnostics(&mut diagnostics, map);
    Ok(Read {
        program: desugared.program,
        diagnostics,
        bugs,
    })
}

/// Whether a list of diagnostics has an error.
/// Reads a textual `.core` file and checks it. The ownership check runs only on a program that read
/// without errors or compiler bugs, and the diagnostics come back sorted for output.
pub fn read_and_check(map: &mut SourceMap, file: FileId) -> Read {
    let mut read = iona_infer::read_textual(map, &[file]);
    let read_clean = read.bugs.is_empty() && !has_errors(&read.diagnostics);
    if read_clean {
        read.diagnostics
            .extend(iona_check::check(&mut read.program));
    }
    sort_diagnostics(&mut read.diagnostics, map);
    read
}

/// Runs `main` of a checked program on the VM under `limits`.
pub fn run_main(program: &Program, map: &SourceMap, limits: &Limits) -> Result<Ran, Failure> {
    let (module, origins) = iona_sir::lower_with_defs(program, map).map_err(lower_failure)?;
    // Monomorphization decides the capabilities of the instances it makes, so it works on a copy of
    // the checked program.
    let mut program = program.clone();
    let module =
        iona_sir::monomorphize(&mut program, &module, &origins).map_err(|error| match error {
            iona_sir::MonoError::TooMany { function, limit } => {
                let def = function
                    .map(|f| origins.func[f.ix()])
                    .or(program.main)
                    .map(|d| program.defs[d.index()].span);
                match def {
                    Some(span) => Failure::Unsupported {
                        what: "more instances of generic code than the compiler makes",
                        span,
                    },
                    None => Failure::Bug(format!("monomorphization passed its limit of {limit}")),
                }
            }
            iona_sir::MonoError::Bug(detail) => Failure::Bug(format!("monomorphization: {detail}")),
        })?;
    run_module(&module, limits)
}

fn lower_failure(error: iona_sir::LowerError) -> Failure {
    match error {
        iona_sir::LowerError::Unsupported { what, span } => Failure::Unsupported { what, span },
        iona_sir::LowerError::Bug { check, detail } => {
            Failure::Bug(format!("lowering: {check}: {detail}"))
        }
    }
}

/// Compiles a lowered module to a loaded unit: SIR verify, build, MIR verify, emit, bytecode
/// verify, load. Every entry of the module is an entry of the unit.
fn load_module(module: &Module) -> Result<iona_vm::Program, Failure> {
    iona_sir::verify(module).map_err(|e| Failure::Bug(format!("sir verify: {e}")))?;
    let mir = build(module).map_err(|e| Failure::Bug(format!("build: {e}")))?;
    let verified = verify(mir).map_err(|e| Failure::Bug(format!("mir verify: {e}")))?;
    let unit = emit(verified).map_err(|e| Failure::Bug(format!("emit: {e}")))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| Failure::Bug(format!("decode: {e:?}")))?;
    let verified_unit =
        verify_unit(unit).map_err(|e| Failure::Bug(format!("bytecode verify: {e}")))?;
    load(verified_unit.unit).map_err(|e| Failure::Bug(format!("load: {e:?}")))
}

/// Runs `main` of a lowered module: it is loaded, and the result is printed from the loaded unit
/// alone.
pub fn run_module(module: &Module, limits: &Limits) -> Result<Ran, Failure> {
    let loaded = load_module(module)?;
    let main = loaded
        .verified
        .unit
        .entries
        .iter()
        .find(|entry| entry.name == "main")
        .ok_or_else(|| Failure::Bug("the program has no `main`".to_owned()))?;
    let result = main.result;
    let (run, text) = run_consuming(&loaded, "main", &[], limits, |heap, words| {
        let mut out = String::new();
        match result {
            Some(ty) => render(&loaded.verified.unit, heap, words, ty, &mut out).map(|()| out),
            None => Ok(out),
        }
    })
    .map_err(|e| Failure::Bug(format!("run: {e:?}")))?;
    let text = match text {
        Some(Ok(text)) => Some(text),
        Some(Err(message)) => return Err(Failure::Bug(message)),
        None => None,
    };
    if !run.leaks.is_empty() && matches!(run.outcome, Outcome::Returned(_)) {
        return Err(Failure::Bug(format!(
            "the run leaked {} objects",
            run.leaks.len()
        )));
    }
    match &run.outcome {
        Outcome::Returned(_) => Ok(Ran::Value {
            text: text.unwrap_or_default(),
            run,
        }),
        Outcome::Stopped(stop) => {
            let name = surface_stop_name(stop.code);
            Ok(Ran::Stop { name, run })
        }
        Outcome::Faulted(fault) => Err(Failure::Fault(format!("{fault:?}"))),
    }
}

/// The surface name of a stop. The VM's frame limit is the surface's stack-depth limit.
fn surface_stop_name(code: StopCode) -> &'static str {
    match code {
        StopCode::StackExhausted => "stack-depth-exceeded",
        StopCode::HeapExhausted => "heap-exhausted",
        StopCode::Interrupted => "interrupted",
    }
}

/// How one test ended.
#[derive(Debug, PartialEq, Eq)]
pub enum Verdict {
    /// The test returned `True`, or, for a comparison, `Pass`.
    Passed,
    /// The test returned `False`. A comparison gives its two operands, as printed.
    Failed(Option<(String, String)>),
    /// The test returned, and left this many objects allocated.
    Leaked(usize),
    /// The run stopped, by the name the surface uses.
    Stopped(&'static str),
    /// The run faulted, which is a compiler bug.
    Faulted(String),
}

/// The outcome of one test, with where it is declared.
pub struct TestRun {
    pub name: String,
    pub span: Span,
    pub verdict: Verdict,
}

/// Runs the tests of a checked program, in declaration order. The module is lowered and compiled
/// once; each test is then one entry of the loaded unit, run on its own heap. With `entry_only`,
/// only the tests of the entry module run.
pub fn run_tests(
    program: &Program,
    map: &SourceMap,
    limits: &Limits,
    entry_only: bool,
) -> Result<Vec<TestRun>, Failure> {
    let (module, origins) = iona_sir::lower_tests_with_defs(program, map).map_err(lower_failure)?;
    // As for `main`, monomorphization works on a copy of the checked program.
    let mut program = program.clone();
    let module = iona_sir::monomorphize(&mut program, &module, &origins).map_err(|error| {
        Failure::Bug(match error {
            iona_sir::MonoError::TooMany { limit, .. } => {
                format!("monomorphization passed its limit of {limit}")
            }
            iona_sir::MonoError::Bug(detail) => format!("monomorphization: {detail}"),
        })
    })?;
    let loaded = load_module(&module)?;
    // Each entry is found once, by name: a name is looked up for each test, so the lookup is a map.
    let functions: HashMap<&str, (u32, Option<iona_bc::unit::DescTy>)> = loaded
        .verified
        .unit
        .entries
        .iter()
        .map(|entry| (entry.name.as_str(), (entry.function, entry.result)))
        .collect();
    let mut runs = Vec::new();
    for case in &program.tests {
        if entry_only && !case.entry {
            continue;
        }
        let name = program.defs[case.def.index()].name.as_str();
        let Some(&(function, result)) = functions.get(name) else {
            return Err(Failure::Bug(format!(
                "the test `{}` has no entry",
                case.name
            )));
        };
        let (run, text) = run_function_consuming(&loaded, function, &[], limits, |heap, words| {
            let mut out = String::new();
            match result {
                Some(ty) => render(&loaded.verified.unit, heap, words, ty, &mut out).map(|()| out),
                None => Ok(out),
            }
        })
        .map_err(|e| Failure::Bug(format!("run: {e:?}")))?;
        let verdict = match &run.outcome {
            Outcome::Returned(_) => {
                let text = match text {
                    Some(Ok(text)) => text,
                    Some(Err(message)) => return Err(Failure::Bug(message)),
                    None => String::new(),
                };
                if !run.leaks.is_empty() {
                    Verdict::Leaked(run.leaks.len())
                } else {
                    outcome_of(&text, case.compare)?
                }
            }
            Outcome::Stopped(stop) => Verdict::Stopped(surface_stop_name(stop.code)),
            Outcome::Faulted(fault) => Verdict::Faulted(format!("{fault:?}")),
        };
        runs.push(TestRun {
            name: case.name.clone(),
            span: case.span,
            verdict,
        });
    }
    Ok(runs)
}

/// The verdict of a test that returned, from its printed result: `True` or `False`, or for a
/// comparison `Pass` or `(Fail left right)`, which the printer writes with the constructor's name
/// and its fields in turn.
fn outcome_of(text: &str, compare: bool) -> Result<Verdict, Failure> {
    if !compare {
        return match text {
            "True" => Ok(Verdict::Passed),
            "False" => Ok(Verdict::Failed(None)),
            _ => Err(Failure::Bug(format!(
                "a test returned `{text}`, not a Bool"
            ))),
        };
    }
    if text == "Pass" {
        return Ok(Verdict::Passed);
    }
    let inner = text
        .strip_prefix('(')
        .and_then(|rest| rest.strip_suffix(')'))
        .unwrap_or("");
    match inner.split_whitespace().collect::<Vec<_>>()[..] {
        ["Fail", left, right] => Ok(Verdict::Failed(Some((left.to_owned(), right.to_owned())))),
        _ => Err(Failure::Bug(format!("a comparison test returned `{text}`"))),
    }
}
