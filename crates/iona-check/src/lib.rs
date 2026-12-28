//! The ownership checker over the typed core of `iona-core`.
//!
//! It decides, for each function body, whether every use of a value or a reference is allowed:
//! an owned value is moved at most once and not after a move, a reference is used only while
//! the place it points into has not been changed, and a reference result refers only to what
//! its function was given. Its one output is diagnostics; the program is not changed.
//!
//! The check follows the rules of the Lean model (`formalization/Iona/Core`): the kill of a
//! write, the kill of a consume, and the alias kill between declared-disjoint parameters.
//! Functions are checked callee first, one strongly connected component at a time. Each one's
//! contract (what it writes through its parameters and what its result refers to) is inferred
//! from its body, and a recursive component is iterated until its contracts stop growing.
//!
//! Out of scope, by design: the check does not free anything. The drops, roots and returns it
//! decides are written back to each body as residue for the back end to carry out, and nothing
//! else is kept. It does not check termination: a function that does not terminate is not an
//! ownership error.
//!
//! ```
//! use iona_base::{SourceMap, has_errors};
//! use iona_check::check;
//! use iona_infer::read_textual;
//!
//! let mut map = SourceMap::default();
//! let file = map.add("main.core", "(fn main () Int 42)\n").unwrap();
//! let mut out = read_textual(&mut map, &[file]);
//! assert!(!has_errors(&out.diagnostics));
//! let diags = check(&mut out.program);
//! assert!(!has_errors(&diags));
//! ```

#![forbid(unsafe_code)]

mod own;
mod terminate;

pub use own::{check, termination};
