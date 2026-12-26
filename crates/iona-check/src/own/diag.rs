//! The ownership diagnostics. Each names the one mistake it reports: the primary label is the
//! offending use, and secondary labels show where the reference was borrowed, moved or written.

use iona_base::{Code, Diagnostic, Span};

use super::store::{Cause, CauseKind};

/// A path used after the local it starts from was moved.
pub fn use_after_move(used: &str, moved_local: &str, use_span: Span, moved: Cause) -> Diagnostic {
    Diagnostic::new(
        Code::UseAfterMove,
        format!("`{used}` is used after `{moved_local}` was moved"),
    )
    .with_primary(use_span, "used here, after the move")
    .with_secondary(moved.span, "moved here")
    .with_help("copy the value with `(copy ...)` before the move if it is needed later")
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
        format!("only a whole value can be moved, and `{path}` is part of a larger value"),
    )
    .with_primary(span, format!("moves `{path}`"))
    .with_help("move the whole value, or copy the part with `(copy ...)`")
}

/// A part of the value a reference points to, moved out through the reference.
pub fn move_out_of_reference(path: &str, span: Span, borrow: Span) -> Diagnostic {
    Diagnostic::new(
        Code::MoveOutOfReference,
        format!(
            "`{path}` cannot be moved out of a reference, because the reference does not own it"
        ),
    )
    .with_primary(span, "moved out here")
    .with_secondary(borrow, "borrowed here")
    .with_help("copy the part with `(copy ...)`, or view it with `(view ...)`")
}

/// A change through a reference that only views its value.
pub fn edit_through_view(path: &str, view: &str, span: Span, borrow: Span) -> Diagnostic {
    Diagnostic::new(
        Code::EditThroughView,
        format!("`{path}` cannot be changed through `{view}`, which is a view"),
    )
    .with_primary(span, "changed here")
    .with_secondary(borrow, "viewed here")
    .with_help("borrow the value with `(edit ...)` to change it")
}

/// A reference to a value that ends before the reference does.
pub fn reference_escapes(name: &str, span: Span, borrow: Span) -> Diagnostic {
    Diagnostic::new(
        Code::ReferenceEscapes,
        format!("the result refers to `{name}`, which ends before the result is used"),
    )
    .with_primary(span, format!("`{name}` ends here"))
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
    Diagnostic::new(Code::NotCopyable, format!("`{name}` cannot be copied"))
        .with_primary(span, "copied here")
}

/// A construct the compiler does not lower yet, at the span that uses it.
pub fn not_supported(span: Span, what: &str, item: &str) -> Diagnostic {
    Diagnostic::new(
        Code::NotSupportedYet,
        format!("{what} is not supported yet (roadmap item {item})"),
    )
    .with_primary(span, "not supported yet")
    .with_help(format!("it arrives with roadmap item {item}"))
}
