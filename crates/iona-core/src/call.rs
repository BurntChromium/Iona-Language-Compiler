//! The diagnostics of calls and of a function's frame, shared by the two front ends: the reader,
//! which checks textual core, and the desugaring stage, which checks surface programs. Each rule
//! and its message is stated here once, so both report the same code, text and spans for the same
//! mistake.

use iona_base::{Code, Diagnostic, Span, limits};

/// The plural ending for a count: `""` for one, `"s"` otherwise.
pub(crate) fn plural(count: usize) -> &'static str {
    if count == 1 { "" } else { "s" }
}

/// What a mismatched list counts: the arguments of a function, or the fields of a constructor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Listed {
    Function,
    Constructor,
}

/// The arity mismatch of a call: `name` takes `expected` arguments (or fields), and the call
/// passes `given`. `decl` is where the callee is declared, and `call` is the call.
pub fn arity_mismatch(
    listed: Listed,
    name: &str,
    expected: usize,
    given: usize,
    call: Span,
    decl: Span,
) -> Diagnostic {
    let (noun, param) = match listed {
        Listed::Function => ("argument", "parameter"),
        Listed::Constructor => ("field", "field"),
    };
    Diagnostic::new(
        Code::WrongArgumentCount,
        format!(
            "`{name}` takes {expected} {noun}{}, but {given} {} given",
            plural(expected),
            if given == 1 { "was" } else { "were" }
        ),
    )
    .with_primary(call, format!("{given} {noun}{} here", plural(given)))
    .with_secondary(
        decl,
        format!(
            "`{name}` is declared with {expected} {param}{}",
            plural(expected)
        ),
    )
}

/// The frame overflow of a function with `params` parameters: its frame cannot hold them with the
/// scratch registers and one result. `name` is the function, and `span` its declaration.
pub fn too_many_parameters(name: &str, params: usize, span: Span) -> Option<Diagnostic> {
    if limits::frame_fits(params, 0) {
        return None;
    }
    Some(
        Diagnostic::new(
            Code::Frame,
            format!(
                "`{name}` has {params} parameters, and a function has at most {}",
                limits::MAX_PARAMS
            ),
        )
        .with_primary(span, "this function has too many parameters for one frame"),
    )
}

/// The frame overflow of a call that passes `given` arguments from a function with
/// `caller_params` parameters, or `None` when the call fits its caller's frame. The rule is
/// `iona_base::limits::frame_fits`, which both front ends use.
pub fn frame_overflow(caller_params: usize, given: usize, call: Span) -> Option<Diagnostic> {
    if limits::frame_fits(caller_params, given) {
        return None;
    }
    let room = limits::FRAME_REGISTERS.saturating_sub(limits::SCRATCH_REGISTERS + caller_params);
    Some(
        Diagnostic::new(
            Code::Frame,
            format!("this call passes {given} arguments, which the frame cannot hold"),
        )
        .with_primary(
            call,
            format!("the caller has {caller_params} parameters, so at most {room} arguments fit"),
        ),
    )
}

/// The diagnostic for an entry `main` that takes parameters: `main` is run with none. Shared by
/// the front ends and inference, so each reports the rule the same way.
pub fn main_takes_parameters(span: Span) -> Diagnostic {
    Diagnostic::new(Code::WrongArgumentCount, "`main` takes no parameters")
        .with_primary(span, "`main` is declared with parameters here")
        .with_help("remove the parameters: `main` is run with none")
}

/// The diagnostic for a program with no entry `main`. Shared by the textual reader and the driver of
/// `run`, so a program that cannot run reports the rule the same way on both paths.
pub fn main_missing() -> Diagnostic {
    Diagnostic::new(Code::UnknownName, "the program has no `main` function")
}

/// The diagnostic for an entry `main` that is not a function.
pub fn main_not_function(span: Span) -> Diagnostic {
    Diagnostic::new(Code::UnknownName, "`main` is not a function")
        .with_primary(span, "`main` is declared here, without a body")
        .with_help("declare `main` with `fn`")
}
