//! The run pipeline: a checked core program, lowered to SIR, built to MIR, emitted as bytecode,
//! verified, loaded and run on the VM, with its result printed in the surface form.
//!
//! Every stage after the lowering is a compiler stage, so its failure is a compiler bug. A stop
//! is the program's own outcome, and a fault of a checked program is a bug as well.

use iona_base::{Code, Diagnostic, SourceMap, Span};
use iona_bc::codec::{decode, encode};
use iona_bc::verify::verify as verify_unit;
use iona_core::Program;
use iona_mir::build::build;
use iona_mir::model::{BinOp, UnOp};
use iona_mir::{emit, verify};
use iona_sir::{Ctor, Module, Ty as SirTy, TyId};
use iona_vm::{Heap, Limits, Outcome, Run, load, run_consuming};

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

/// The intrinsics the runtime implements, by name. A declared intrinsic outside this set is a
/// user error, reported before the run.
pub fn intrinsic_implemented(name: &str) -> bool {
    BinOp::from_name(name).is_some() || UnOp::from_name(name).is_some()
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
/// run.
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
    let main = module
        .fns
        .iter()
        .find(|f| module.name(f.name) == "main")
        .ok_or_else(|| Failure::Bug("the program has no `main`".to_owned()))?;
    let ret = main.ret;
    let (run, text) = run_consuming(&loaded, "main", &[], limits, |heap, words| {
        let mut out = String::new();
        render(module, heap, words, ret, &mut out);
        out
    })
    .map_err(|e| Failure::Bug(format!("run: {e:?}")))?;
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
            let name = surface_stop_name(stop.code.name());
            Ok(Ran::Stop { name, run })
        }
        Outcome::Faulted(fault) => Err(Failure::Fault(format!("{fault:?}"))),
    }
}

/// The surface name of a VM stop. The VM names the frame limit `stack-exhausted`.
fn surface_stop_name(vm: &str) -> &'static str {
    match vm {
        "stack-exhausted" => "stack-depth-exceeded",
        "heap-exhausted" => "heap-exhausted",
        _ => "interrupted",
    }
}

/// Prints a returned value of type `ty` from the words the run returned, and frees the heap
/// objects it reads, so that the result is not a leak. The walk is iterative, so a deep structure
/// cannot overflow the stack.
pub fn render(module: &Module, heap: &mut Heap, words: &[u64], ty: TyId, out: &mut String) {
    enum Item {
        Value(u64, TyId),
        Text(&'static str),
    }
    let mut stack: Vec<Item> = Vec::new();
    stack.push(Item::Value(words.first().copied().unwrap_or(0), ty));
    while let Some(item) = stack.pop() {
        match item {
            Item::Text(text) => out.push_str(text),
            Item::Value(word, ty) => match module.ty(ty) {
                SirTy::Int => out.push_str(&(word as i64).to_string()),
                SirTy::Ref(..) => out.push_str("&?"),
                SirTy::Data(data) => {
                    let ctors = module.ctors_of(data);
                    if module.is_tag_type(data) {
                        // A tag type's value is its constructor's tag.
                        out.push_str(module.name(ctors[ctor_position(ctors, word)].name));
                        continue;
                    }
                    let Some(slot) = heap.resolve(word) else {
                        out.push_str("<dangling>");
                        continue;
                    };
                    // The object's tag names its constructor, and its fields follow the tag word.
                    let (tag, field_words) = {
                        let object = heap.object(slot);
                        let tag = read_word(&object.bytes, 0);
                        let ctor = &ctors[ctor_position(ctors, tag)];
                        let words: Vec<u64> = (0..ctor.fields.len as usize)
                            .map(|i| read_word(&object.bytes, 8 * (i + 1)))
                            .collect();
                        (tag, words)
                    };
                    heap.free(slot);
                    let ctor = &ctors[ctor_position(ctors, tag)];
                    if field_words.is_empty() {
                        out.push_str(module.name(ctor.name));
                        continue;
                    }
                    out.push('(');
                    out.push_str(module.name(ctor.name));
                    // Pushed last first, so that each field's space comes before its value.
                    stack.push(Item::Text(")"));
                    for (k, &field_word) in field_words.iter().enumerate().rev() {
                        let field_ty = module.fields[(ctor.fields.start as usize) + k].ty;
                        stack.push(Item::Value(field_word, field_ty));
                        stack.push(Item::Text(" "));
                    }
                }
            },
        }
    }
}

/// The position, in its data type, of the constructor with a tag. A tag the type lacks is a
/// value the program could not have built, so the first constructor stands in for it.
fn ctor_position(ctors: &[Ctor], tag: u64) -> usize {
    ctors
        .iter()
        .position(|c| u64::from(c.tag) == tag)
        .unwrap_or(0)
}

fn read_word(bytes: &[u8], at: usize) -> u64 {
    let mut word = [0u8; 8];
    word.copy_from_slice(&bytes[at..at + 8]);
    u64::from_le_bytes(word)
}

/// The intrinsics a program declares that the runtime does not implement, as diagnostic texts.
/// A diagnostic for each declared intrinsic the pipeline does not implement, to be added to the
/// read's diagnostics before the program is checked.
pub fn intrinsic_diagnostics(program: &Program) -> Vec<Diagnostic> {
    unimplemented_intrinsics(program)
        .into_iter()
        .map(|(name, span)| {
            Diagnostic::new(
                Code::UnknownName,
                format!("no implementation of the intrinsic `{name}`"),
            )
            .with_primary(span, "this intrinsic is declared but not implemented")
            .with_note(
                "intrinsics are implemented by the runtime, and the pipeline lowers only the ones it names",
            )
        })
        .collect()
}

pub fn unimplemented_intrinsics(program: &Program) -> Vec<(String, Span)> {
    program
        .defs
        .iter()
        .filter(|def| matches!(def.kind, iona_core::DefKind::Intrinsic { .. }))
        .filter(|def| !intrinsic_implemented(&def.name))
        .map(|def| (def.name.clone(), def.span))
        .collect()
}
