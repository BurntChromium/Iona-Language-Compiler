//! The run pipeline: a checked core program, lowered to SIR, built to MIR, emitted as bytecode,
//! verified, loaded and run on the VM, with its result printed in the surface form.
//!
//! Every stage after the lowering is a compiler stage, so its failure is a compiler bug. A stop
//! is the program's own outcome, and a fault of a checked program is a bug as well.

use iona_base::{FileId, Severity, SourceMap, Span, sort_diagnostics};
use iona_bc::codec::{decode, encode};
use iona_bc::unit::StopCode;
use iona_bc::verify::verify as verify_unit;
use iona_core::Program;
use iona_core::Read;
use iona_mir::build::build;
use iona_mir::layout::{TAG_OFFSET, field_offset};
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

/// Reads a file and checks it, as the driver does. The ownership check runs only on a program that
/// read without errors or compiler bugs, and the diagnostics come back sorted for output.
pub fn read_and_check(map: &mut SourceMap, file: FileId) -> Read {
    let mut read = iona_core::read(map, &[file]);
    let read_clean = read.bugs.is_empty()
        && !read
            .diagnostics
            .iter()
            .any(|d| d.severity() == Severity::Error);
    if read_clean {
        read.diagnostics
            .extend(iona_check::check(&mut read.program));
    }
    sort_diagnostics(&mut read.diagnostics, map);
    read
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
        render(module, heap, words, ret, &mut out).map(|()| out)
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

/// Prints a returned value of type `ty` from the words the run returned, and frees the heap
/// objects it reads, so that the result is not a leak. The walk is iterative, so a deep structure
/// cannot overflow the stack. A heap object whose tag names no constructor of its type is a bug.
pub fn render(
    module: &Module,
    heap: &mut Heap,
    words: &[u64],
    ty: TyId,
    out: &mut String,
) -> Result<(), String> {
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
                        out.push_str(module.name(ctor_of_tag(ctors, word)?.name));
                        continue;
                    }
                    let Some(slot) = heap.resolve(word) else {
                        out.push_str("<dangling>");
                        continue;
                    };
                    // The object's tag names its constructor, and its fields follow the tag word.
                    let (ctor, field_words) = {
                        let object = heap.object(slot);
                        let ctor =
                            ctor_of_tag(ctors, read_word(&object.bytes, TAG_OFFSET as usize))?;
                        let words: Vec<u64> = (0..ctor.fields.len as usize)
                            .map(|i| read_word(&object.bytes, field_offset(i) as usize))
                            .collect();
                        (ctor, words)
                    };
                    heap.free(slot);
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
    Ok(())
}

/// The constructor a tag names. A tag is its constructor's index in the data type, so the tag is
/// the index, and a tag the type lacks is a value the program could not have built.
fn ctor_of_tag(ctors: &[Ctor], tag: u64) -> Result<&Ctor, String> {
    usize::try_from(tag)
        .ok()
        .and_then(|index| ctors.get(index))
        .filter(|ctor| u64::from(ctor.tag) == tag)
        .ok_or_else(|| format!("a value has tag {tag}, which its type does not have"))
}

fn read_word(bytes: &[u8], at: usize) -> u64 {
    let mut word = [0u8; 8];
    word.copy_from_slice(&bytes[at..at + 8]);
    u64::from_le_bytes(word)
}
