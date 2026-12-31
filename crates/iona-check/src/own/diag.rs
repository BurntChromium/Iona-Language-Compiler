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
pub fn use_after_kill(subject: &str, use_span: Span, cause: Cause, borrow: Span) -> Diagnostic {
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
    Diagnostic::new(
        Code::UseAfterKill,
        format!("{subject} refers to a value that was {state}, so it cannot be used"),
    )
    .with_primary(use_span, "used here")
    .with_secondary(borrow, "borrowed here")
    .with_secondary(cause.span, label)
    .with_help(help)
}

/// A V2 borrow-exclusivity conflict detected by the per-root borrow-count path trie.
pub fn borrow_conflict(subject: &str, span: Span, mode: iona_core::RefMode) -> Diagnostic {
    let (msg, help) = match mode {
        iona_core::RefMode::View => (
            format!("cannot borrow {subject} as `view` while an overlapping `mut` borrow is active"),
            "end the `mut` borrow before borrowing as `view`",
        ),
        iona_core::RefMode::Mut => (
            format!("cannot borrow {subject} as `mut` while an overlapping borrow is active"),
            "end all overlapping `view` and `mut` borrows before borrowing as `mut`",
        ),
    };
    Diagnostic::new(Code::UseAfterKill, msg)
        .with_primary(span, "conflicting borrow here")
        .with_help(help)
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

/// A shared (possibly aliased) value passed to a parameter annotated `unique`.
pub fn unique_required(subject: &str, param: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::NotCopyable,
        format!("{subject} may be shared, but parameter `{param}` requires a `unique` value"),
    )
    .with_primary(span, "expected a uniquely owned value here")
    .with_help("pass a freshly created value, a `unique` parameter, or avoid copying/slicing it before this call")
}

/// A `local` parameter returned from a function, escaping its scope.
pub fn local_escapes(param: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::ReferenceEscapes,
        format!("`{param}` is declared `local` and may not escape this function"),
    )
    .with_primary(span, "declared `local` here")
    .with_help("remove `local` from the parameter or return an owned value instead")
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

/// A `Strict` value consumed on one branch of a match while left live on another.
pub fn strict_branch_mismatch(subject: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::UseAfterMove,
        format!("{subject} is a strict value consumed on one branch but not another"),
    )
    .with_primary(span, "branches disagree on consuming this strict value")
    .with_help("consume the strict value on every branch, or on none")
}

/// A `Strict` value left unconsumed at a block or function exit boundary.
pub fn strict_leak(subject: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        Code::UseAfterMove,
        format!("{subject} is a strict value that is not consumed before leaving scope"),
    )
    .with_primary(span, "strict value still live here")
    .with_help("consume or return the strict value before exiting this scope")
}
