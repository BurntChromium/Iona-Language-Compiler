//! The ownership checker over the typed core of `iona-core`.
//!
//! It decides, for each function body, whether every use of a value or a reference is allowed:
//! an owned value is moved at most once and not after a move, a reference is used only while
//! the place it points into has not been changed, and a reference result refers only to what
//! its function was given. Its one output is diagnostics; the program is not changed.
//!
//! The check is transitioning to the rules of the V2 Lean model (`formalization/Iona/V2`):
//! 3-tier capabilities, scoped zero-RC `view` borrows, exclusive path-disjoint `mut` borrows,
//! static uniqueness (`Uniq`), Perceus actions, `BelowV` joins, and `VDone` block exits.

#![forbid(unsafe_code)]

mod own;
mod terminate;

pub use own::borrow::{
    BorrowTrie, BoundaryQual, JoinOutcome, PerceusAction, Uniq, V2Error, VEntry, VPath, VStep,
    check_vdone, has_split, join_contexts, prod_only,
};
pub use own::{check, termination};
