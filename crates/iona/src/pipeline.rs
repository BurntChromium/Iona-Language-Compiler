//! The run pipeline: a checked core program, lowered to SIR, built to MIR, emitted as bytecode,
//! verified, loaded and run on the VM, with its result printed in the surface form.
//!
//! Every stage after the lowering is a compiler stage, so its failure is a compiler bug. A stop
//! is the program's own outcome, and a fault of a checked program is a bug as well.

use std::collections::HashMap;
use std::path::Path;

use iona_base::{Code, Diagnostic, FileId, SourceMap, Span, has_errors, sort_diagnostics};
use iona_bc::codec::{decode, encode};
use iona_bc::unit::StopCode;
use iona_bc::verify::verify as verify_unit;
use iona_core::{DefId, Program, Read};
use iona_mir::build::build;
use iona_mir::opt::{self, OptSettings};
use iona_mir::{emit, verify};
use iona_sir::Module;
use iona_vm::host::HostBackend;
use iona_vm::{
    Limits, Outcome, Run, load, read_outcome, render, run_function_consuming,
    run_function_consuming_with_host,
};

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
    /// A form the compiler does not lower yet, at a source span. `item` is the roadmap item that
    /// adds it, or empty when there is none.
    Unsupported {
        what: &'static str,
        span: Span,
        item: &'static str,
    },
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

/// Runs `main` of a checked program on the VM under `limits` with default optimization (`O1`).
pub fn run_main(program: &Program, map: &SourceMap, limits: &Limits) -> Result<Ran, Failure> {
    run_main_with_opt(program, map, limits, &OptSettings::default())
}

/// Runs `main` of a checked program on the VM under `limits` and explicit `opt` settings.
pub fn run_main_with_opt(
    program: &Program,
    map: &SourceMap,
    limits: &Limits,
    opt: &OptSettings,
) -> Result<Ran, Failure> {
    let (module, origins) = iona_sir::lower_with_defs(program, map).map_err(lower_failure)?;
    let (loaded, fn_defs) = compile(program, &module, &origins, opt)?;
    run_loaded_main(&loaded, main_function(program, &fn_defs)?, limits, None)
}

/// Runs `main` of a checked program on the VM under `limits`, explicit `opt` settings, and a
/// default [`HostBackend`] for host effects without an active `with` override.
pub fn run_main_with_opt_and_host(
    program: &Program,
    map: &SourceMap,
    limits: &Limits,
    opt: &OptSettings,
    host: Box<dyn HostBackend>,
) -> Result<Ran, Failure> {
    let (module, origins) = iona_sir::lower_with_defs(program, map).map_err(lower_failure)?;
    let (loaded, fn_defs) = compile(program, &module, &origins, opt)?;
    run_loaded_main(
        &loaded,
        main_function(program, &fn_defs)?,
        limits,
        Some(host),
    )
}

/// The results of [`run_main_and_tests`]: the run of `main`, and the runs of the tests.
pub struct Both {
    pub main: Result<Ran, Failure>,
    pub tests: Result<Vec<TestRun>, Failure>,
}

/// Runs `main` and the tests of a checked program, from one compilation: the program is lowered with
/// its tests, and each is run from the loaded unit. The outer error is a failure to compile, which
/// both runs share; each run then has its own result.
pub fn run_main_and_tests(
    program: &Program,
    map: &SourceMap,
    limits: &Limits,
    entry_only: bool,
) -> Result<Both, Failure> {
    let (module, origins) = iona_sir::lower_tests_with_defs(program, map).map_err(lower_failure)?;
    let (loaded, fn_defs) = compile(program, &module, &origins, &OptSettings::default())?;
    let main =
        main_function(program, &fn_defs).and_then(|f| run_loaded_main(&loaded, f, limits, None));
    let tests = run_loaded_tests(&loaded, &fn_defs, program, limits, entry_only, None);
    Ok(Both { main, tests })
}

/// Monomorphizes a lowered module and loads it. Monomorphization works on a copy of the checked
/// program, since it decides the capabilities of the instances it makes. The result is the loaded
/// unit and the definition each of its functions was copied from, by function id.
fn compile(
    program: &Program,
    module: &Module,
    origins: &iona_sir::Origins,
    opt: &OptSettings,
) -> Result<(iona_vm::Program, Vec<DefId>), Failure> {
    let mut program = program.clone();
    let (module, fn_defs) =
        iona_sir::monomorphize(&mut program, module, origins).map_err(|error| match error {
            iona_sir::MonoError::TooMany { function, limit } => {
                let def = function
                    .map(|f| origins.func[f.ix()])
                    .or(program.main)
                    .map(|d| program.defs[d.index()].span);
                match def {
                    Some(span) => Failure::Unsupported {
                        what: "more instances of generic code than the compiler makes",
                        span,
                        item: "",
                    },
                    None => Failure::Bug(format!("monomorphization passed its limit of {limit}")),
                }
            }
            iona_sir::MonoError::Bug(detail) => Failure::Bug(format!("monomorphization: {detail}")),
        })?;
    Ok((load_module(&module, opt)?, fn_defs))
}

/// The function of the program's `main`, by its id in the loaded unit.
fn main_function(program: &Program, fn_defs: &[DefId]) -> Result<u32, Failure> {
    let main = program
        .main
        .ok_or_else(|| Failure::Bug("the program has no `main`".to_owned()))?;
    let index = fn_defs.iter().position(|&def| def == main);
    index
        .map(|index| index as u32)
        .ok_or_else(|| Failure::Bug("the program's `main` was not compiled".to_owned()))
}

/// The diagnostic for a form the run does not lower yet. It is a limit of the compiler, reported
/// at the form as the front end reports its own unsupported forms, and the program is not run.
pub fn unsupported_diagnostic(what: &str, item: &str, span: Span) -> Diagnostic {
    let message = if item.is_empty() {
        format!("{what} is not supported yet")
    } else {
        format!("{what} is not supported yet (roadmap item {item})")
    };
    let help = if item.is_empty() {
        "the compiler does not run this form yet".to_owned()
    } else {
        format!("it arrives with roadmap item {item}")
    };
    Diagnostic::new(Code::NotSupportedYet, message)
        .with_primary(span, "not supported yet")
        .with_help(help)
}

fn lower_failure(error: iona_sir::LowerError) -> Failure {
    match error {
        iona_sir::LowerError::Unsupported { what, span, item } => {
            Failure::Unsupported { what, span, item }
        }
        iona_sir::LowerError::Bug { check, detail } => {
            Failure::Bug(format!("lowering: {check}: {detail}"))
        }
    }
}

/// Compiles a lowered module to a loaded unit: SIR verify, build, MIR verify, optimize, emit,
/// bytecode verify, load. Every entry of the module is an entry of the unit.
fn load_module(module: &Module, opt: &OptSettings) -> Result<iona_vm::Program, Failure> {
    iona_sir::verify(module).map_err(|e| Failure::Bug(format!("sir verify: {e}")))?;
    let mir = build(module).map_err(|e| Failure::Bug(format!("build: {e}")))?;
    let verified = verify(mir).map_err(|e| Failure::Bug(format!("mir verify: {e}")))?;
    let optimized =
        opt::run(verified.module, opt).map_err(|e| Failure::Bug(format!("mir opt: {e}")))?;
    let verified = verify(optimized).map_err(|e| Failure::Bug(format!("mir verify: {e}")))?;
    let unit = emit(verified).map_err(|e| Failure::Bug(format!("emit: {e}")))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| Failure::Bug(format!("decode: {e:?}")))?;
    let verified_unit =
        verify_unit(unit).map_err(|e| Failure::Bug(format!("bytecode verify: {e}")))?;
    load(verified_unit.unit).map_err(|e| Failure::Bug(format!("load: {e:?}")))
}

/// The result type of each entry of a loaded unit, by its function. Each entry is one function of
/// the module, so a lookup by function is a map, built once.
fn entry_results(loaded: &iona_vm::Program) -> HashMap<u32, Option<iona_bc::unit::DescTy>> {
    loaded
        .verified
        .unit
        .entries
        .iter()
        .map(|entry| (entry.function, entry.result))
        .collect()
}

/// Runs a loaded `main`, and prints its result from the loaded unit alone.
fn run_loaded_main(
    loaded: &iona_vm::Program,
    function: u32,
    limits: &Limits,
    host: Option<Box<dyn HostBackend>>,
) -> Result<Ran, Failure> {
    let result = entry_results(loaded)
        .get(&function)
        .copied()
        .ok_or_else(|| Failure::Bug("the program's `main` has no entry".to_owned()))?;
    let consume = |heap: &mut iona_vm::Heap, words: &[u64]| {
        let mut out = String::new();
        match result {
            Some(ty) => render(&loaded.verified.unit, heap, words, ty, &mut out).map(|()| out),
            None => Ok(out),
        }
    };
    let (run, text) = match host {
        Some(host) => {
            run_function_consuming_with_host(loaded, function, &[], limits, host, consume)
        }
        None => run_function_consuming(loaded, function, &[], limits, consume),
    }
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
/// Runs the tests of a checked program with default optimization (`O1`).
pub fn run_tests(
    program: &Program,
    map: &SourceMap,
    limits: &Limits,
    entry_only: bool,
) -> Result<Vec<TestRun>, Failure> {
    run_tests_with_opt(program, map, limits, entry_only, &OptSettings::default())
}

/// Runs the tests of a checked program with explicit `opt` settings.
pub fn run_tests_with_opt(
    program: &Program,
    map: &SourceMap,
    limits: &Limits,
    entry_only: bool,
    opt: &OptSettings,
) -> Result<Vec<TestRun>, Failure> {
    run_tests_with_opt_and_grants(program, map, limits, entry_only, opt, None)
}

/// Runs the tests of a checked program with explicit `opt` settings and optional manifest grants.
pub fn run_tests_with_opt_and_grants(
    program: &Program,
    map: &SourceMap,
    limits: &Limits,
    entry_only: bool,
    opt: &OptSettings,
    grants: Option<&iona_vm::GrantSet>,
) -> Result<Vec<TestRun>, Failure> {
    let (module, origins) = iona_sir::lower_tests_with_defs(program, map).map_err(lower_failure)?;
    let (loaded, fn_defs) = compile(program, &module, &origins, opt)?;
    run_loaded_tests(&loaded, &fn_defs, program, limits, entry_only, grants)
}

/// Runs the tests of a loaded program, as [`run_tests`] does.
fn run_loaded_tests(
    loaded: &iona_vm::Program,
    fn_defs: &[DefId],
    program: &Program,
    limits: &Limits,
    entry_only: bool,
    grants: Option<&iona_vm::GrantSet>,
) -> Result<Vec<TestRun>, Failure> {
    // Each test is found by its definition: the output function copied from it, and the entry of
    // that function. The lookups are maps, built once.
    let results = entry_results(loaded);
    let function_of_def: HashMap<DefId, u32> = fn_defs
        .iter()
        .enumerate()
        .map(|(function, &def)| (def, function as u32))
        .collect();
    let mut runs = Vec::new();
    for case in &program.tests {
        if entry_only && !case.entry {
            continue;
        }
        let function = function_of_def.get(&case.def).copied();
        let result = function.and_then(|function| results.get(&function).copied());
        let (Some(function), Some(result)) = (function, result) else {
            return Err(Failure::Bug(format!(
                "the test `{}` has no entry",
                case.name
            )));
        };
        let consume = |heap: &mut iona_vm::Heap, words: &[u64]| match result {
            Some(ty) => read_outcome(&loaded.verified.unit, heap, words, ty),
            None => Err("a test has no result type".to_owned()),
        };
        let (run, value) = match grants {
            Some(g) => {
                let host = Box::new(iona_vm::SandboxedHostBackend::new(
                    iona_vm::host::default_backend(),
                    g.clone(),
                ));
                run_function_consuming_with_host(loaded, function, &[], limits, host, consume)
            }
            None => run_function_consuming(loaded, function, &[], limits, consume),
        }
        .map_err(|e| Failure::Bug(format!("run: {e:?}")))?;
        let verdict = match &run.outcome {
            Outcome::Returned(_) => {
                let value = match value {
                    Some(Ok(value)) => value,
                    Some(Err(message)) => return Err(Failure::Bug(message)),
                    None => return Err(Failure::Bug("a test returned no value".to_owned())),
                };
                if !run.leaks.is_empty() {
                    Verdict::Leaked(run.leaks.len())
                } else {
                    outcome_of(value, case.compare)?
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

/// The tags of the outcome types, which are the constructors' positions in their types. `Bool` is
/// the lang item with `False` first (see `Lang::Bool`); the test outcome is declared by the
/// desugaring with `Pass` first, then `Fail`.
const FALSE_TAG: u64 = 0;
const TRUE_TAG: u64 = 1;
const PASS_TAG: u64 = 0;
const FAIL_TAG: u64 = 1;

/// The verdict of a test that returned, from its outcome: for a plain test the tag of its `Bool`, and
/// for a comparison the tag of `Pass`, or of `Fail` over the two operands, each printed when the
/// printer can print its type.
fn outcome_of(
    (tag, fields): (u64, Vec<Option<String>>),
    compare: bool,
) -> Result<Verdict, Failure> {
    match (compare, tag, fields.as_slice()) {
        (false, TRUE_TAG, []) => Ok(Verdict::Passed),
        (false, FALSE_TAG, []) => Ok(Verdict::Failed(None)),
        (true, PASS_TAG, []) => Ok(Verdict::Passed),
        (true, FAIL_TAG, [left, right]) => Ok(Verdict::Failed(match (left, right) {
            (Some(left), Some(right)) => Some((left.clone(), right.clone())),
            _ => None,
        })),
        _ => Err(Failure::Bug(format!(
            "a test returned the tag {tag} with {} fields, which is not an outcome of its kind",
            fields.len()
        ))),
    }
}
