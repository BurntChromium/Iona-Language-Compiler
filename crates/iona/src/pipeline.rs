//! The run pipeline: a checked core program, lowered to SIR, built to MIR, emitted as bytecode,
//! verified, loaded and run on the VM, with its result printed in the surface form.
//!
//! Every stage after the lowering is a compiler stage, so its failure is a compiler bug. A stop
//! is the program's own outcome, and a fault of a checked program is a bug as well.

use std::path::Path;

use iona_base::{Code, FileId, Severity, SourceMap, Span, sort_diagnostics};
use iona_bc::codec::{decode, encode};
use iona_bc::unit::StopCode;
use iona_bc::verify::verify as verify_unit;
use iona_core::{DefKind, NO_INST, Program, Read, Ty, TypeId};
use iona_mir::build::build;
use iona_mir::{emit, verify};
use iona_sir::Module;
use iona_vm::{Limits, Outcome, Run, load, render, run_consuming};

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
pub fn has_errors(diagnostics: &[iona_base::Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.severity() == Severity::Error)
}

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

/// The first use of generic code in a checked program, with what it is, when there is one. The back
/// end does not lower generic code yet: checking accepts it, and running reports it here, as a
/// construct that arrives with monomorphization. The generic types of the standard library are
/// reported only where a program's code uses them, so a program that does not use them runs as it
/// did before.
pub fn generic_use(program: &Program) -> Option<(Span, &'static str)> {
    if let Some(span) = program.first_generic {
        return Some((span, "a generic declaration"));
    }
    let generic = generic_types(&program.types);
    for def in &program.defs {
        let DefKind::Fn {
            params, ret, body, ..
        } = &def.kind
        else {
            continue;
        };
        let signature = params.iter().map(|p| p.ty).chain(std::iter::once(*ret));
        if signature.flatten().any(|ty| generic[ty.index()]) {
            return Some((def.span, "a generic type"));
        }
        let Some(body) = body.as_deref() else {
            continue;
        };
        for i in 0..body.len() {
            if body.inst[i] != NO_INST {
                return Some((body.origin[i], "a use of a generic function or constructor"));
            }
            if generic[body.ty[i].index()] {
                return Some((body.origin[i], "a generic type"));
            }
        }
    }
    None
}

/// Whether each interned type mentions a type parameter or an application, by its id. A type is
/// interned after its parts, so one pass in id order decides every type.
fn generic_types(types: &iona_core::Types) -> Vec<bool> {
    let mut out = Vec::with_capacity(types.len());
    for index in 0..types.len() {
        let generic = match types.get(TypeId::new(index)) {
            Ty::Param { .. } | Ty::Apply(..) => true,
            Ty::Ref(_, inner) => out[inner.index()],
            Ty::Int | Ty::Data(_) | Ty::Unknown => false,
        };
        out.push(generic);
    }
    out
}

/// Runs `main` of a checked program on the VM under `limits`.
pub fn run_main(program: &Program, map: &SourceMap, limits: &Limits) -> Result<Ran, Failure> {
    let module = iona_sir::lower(program, map).map_err(lower_failure)?;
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

/// Runs `main` of a lowered module: SIR verify, build, MIR verify, emit, bytecode verify, load and
/// run. The result is printed from the loaded unit alone.
pub fn run_module(module: &Module, limits: &Limits) -> Result<Ran, Failure> {
    iona_sir::verify(module).map_err(|e| Failure::Bug(format!("sir verify: {e}")))?;
    let mir = build(module).map_err(|e| Failure::Bug(format!("build: {e}")))?;
    let verified = verify(mir).map_err(|e| Failure::Bug(format!("mir verify: {e}")))?;
    let unit = emit(verified).map_err(|e| Failure::Bug(format!("emit: {e}")))?;
    let bytes = encode(&unit);
    let unit = decode(&bytes).map_err(|e| Failure::Bug(format!("decode: {e:?}")))?;
    let verified_unit =
        verify_unit(unit).map_err(|e| Failure::Bug(format!("bytecode verify: {e}")))?;
    let loaded = load(verified_unit.unit).map_err(|e| Failure::Bug(format!("load: {e:?}")))?;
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
