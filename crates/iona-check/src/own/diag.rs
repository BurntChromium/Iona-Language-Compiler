//! The ownership diagnostics. Each names the one mistake it reports: the primary label is the
//! offending use, and secondary labels show where the reference was borrowed, moved or written.
//!
//! A value is passed in as the message shows it: [`local_subject`] for a local, or a quoted path.
//! That keeps the wording of a temporary in one place.

use iona_base::{Code, Diagnostic, Span};

use super::store::{Cause, CauseKind};

/// How a message shows a local: its name in backticks, or "a temporary value" for a temporary the
/// ownership pass bound, which the source does not name.
pub fn local_subject(name: &str, temporary: bool) -> String {
    if temporary {
        "a temporary value".to_owned()
    } else {
        format!("`{name}`")
    }
}

/// A path used after the local it starts from was moved.
pub fn use_after_move(
    used: &str,
    moved_local: &str,
    use_span: Span,
    moved: Cause,
    reason: Option<String>,
    param: Option<&str>,
) -> Diagnostic {
    let label = match reason {
        Some(reason) => format!("moved here: {reason}"),
        None => "moved here".to_string(),
    };
    let help = match param {
        Some(param) => format!(
            "a value of type parameter `{param}` cannot be copied, so it can be used once; take the parameter as `view {param}` to read it without moving it"
        ),
        None => "a value that is not copyable can be used once; take the parameter as `view T` to read it without moving it".to_string(),
    };
    Diagnostic::new(
        Code::UseAfterMove,
        format!("{used} is used after {moved_local} was moved"),
    )
    .with_primary(use_span, "used here, after the move")
    .with_secondary(moved.span, label)
    .with_help(help)
}

/// A reference used after a change to the place it points into.
pub fn use_after_kill(
    subject: &str,
    use_span: Span,
    cause: Cause,
    borrow: Span,
    summary: bool,
) -> Diagnostic {
    let (state, label, help) = match cause.kind {
        CauseKind::Moved => (
            "moved",
            "moved here",
            "use the reference before the value is moved",
        ),
        CauseKind::Dropped => (
            "dropped",
            "ends here",
            "use the reference before the value is dropped",
        ),
        CauseKind::Written => (
            "changed",
            "written here",
            "borrow the value again after the change",
        ),
    };
    let mut diagnostic = Diagnostic::new(
        Code::UseAfterKill,
        format!("{subject} refers to a value that was {state}, so it cannot be used"),
    )
    .with_primary(use_span, "used here")
    .with_secondary(borrow, "borrowed here")
    .with_secondary(cause.span, label)
    .with_help(help);
    if summary && cause.kind == CauseKind::Written {
        diagnostic = diagnostic.with_note(
            "this reference covers every part of the value it borrows, so a change to any part ends it",
        );
    }
    diagnostic
}

/// A part of an owned value moved out on its own.
pub fn partial_move(path: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::PartialMove,
        format!("only a whole value can be moved, and {path} is part of a larger value"),
    )
    .with_primary(span, format!("moves {path}"))
    .with_help("move the whole value; a part that is copyable is read without moving it")
}

/// A part of the value a reference points to, moved out through the reference.
pub fn move_out_of_reference(path: &str, span: Span, borrow: Span) -> Diagnostic {
    Diagnostic::new(
        Code::MoveOutOfReference,
        format!("{path} cannot be moved out of a reference, because the reference does not own it"),
    )
    .with_primary(span, "moved out here")
    .with_secondary(borrow, "borrowed here")
    .with_help("take the parameter as `view T` to read the part, or take the value itself")
}

/// A change through a reference that only views its value.
pub fn edit_through_view(path: &str, view: &str, span: Span, borrow: Span) -> Diagnostic {
    Diagnostic::new(
        Code::EditThroughView,
        format!("{path} cannot be changed through {view}, which is a view"),
    )
    .with_primary(span, "changed here")
    .with_secondary(borrow, "viewed here")
    .with_help("take the parameter as `edit T` to change it")
}

/// A reference to a value that ends before the reference does.
pub fn reference_escapes(subject: &str, span: Span, borrow: Span) -> Diagnostic {
    Diagnostic::new(
        Code::ReferenceEscapes,
        format!("the result refers to {subject}, which ends before the result is used"),
    )
    .with_primary(span, format!("{subject} ends here"))
    .with_secondary(borrow, "borrowed here")
    .with_help("return a reference to a parameter, or a value rather than a reference")
}

/// A data type with a reference in one of its fields.
pub fn stored_reference(field: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::StoredReference,
        format!("the field `{field}` is a reference, and a data type cannot hold a reference"),
    )
    .with_primary(span, "a reference is stored here")
    .with_help("store the value itself, and pass references to the functions that need them")
}

/// Two arguments the callee requires to be disjoint may overlap.
pub fn not_disjoint(callee: &str, first: Span, second: Span) -> Diagnostic {
    Diagnostic::new(
        Code::NotDisjoint,
        format!(
            "these arguments of `{callee}` may overlap, but `{callee}` requires that they do not"
        ),
    )
    .with_primary(second, "overlaps the argument before it")
    .with_secondary(first, "borrowed here")
    .with_help("pass places that cannot overlap")
}

/// A value that cannot be copied is copied.
pub fn not_copyable(name: &str, span: Span) -> Diagnostic {
    Diagnostic::new(Code::NotCopyable, format!("{name} cannot be copied"))
        .with_primary(span, "copied here")
}

/// A value of a type parameter is copied. A parameter has no copy whatever type it is instantiated
/// at, so the value is only moved or dropped.
pub fn not_copyable_param(name: &str, param: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::NotCopyable,
        format!("a value of type parameter `{param}` cannot be copied"),
    )
    .with_primary(span, format!("{name} is copied here"))
    .with_help("a type parameter has no copy: move the value, or take it as `view` to read it")
}

/// A sum holding a reference that a constructor makes where it is not the body's result: the sum
/// would be stored in a value.
pub fn stored_reference_sum(span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::StoredReference,
        "a sum that holds a reference can only be returned, and this one is stored",
    )
    .with_primary(span, "a reference is stored here")
    .with_help("return the sum from the function, or store the value it refers to")
}

/// A sum holding a reference that a call gives, or a constructor returns: the arms that match it
/// are not checked yet.
pub fn sum_with_reference_unsupported(span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::NotSupportedYet,
        "a sum that holds a reference is not supported yet (roadmap item 15a)",
    )
    .with_primary(span, "not supported yet")
    .with_help("it arrives with the element reads of buffers, roadmap item 15a")
}

/// A sum holding a reference that a call gives, where it is not matched at once: it would be bound,
/// passed on, or dropped.
pub fn sum_bound(span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::StoredReference,
        "a sum that holds a reference must be matched where the call gives it",
    )
    .with_primary(span, "this sum is bound, passed on or dropped")
    .with_help("match on the call's result at once, and use the references in the arms")
}
