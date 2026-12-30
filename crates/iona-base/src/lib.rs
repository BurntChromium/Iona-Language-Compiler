//! Diagnostics for the Iona compiler: source positions, the diagnostic model, and its text
//! and JSON renderings.
//!
//! The crate has no dependencies and no `unsafe` code.
//!
//! ```
//! use iona_base::{Code, Diagnostic, Options, SourceMap, Span, has_errors, render};
//!
//! let mut map = SourceMap::default();
//! let file = map.add("example.iona", "fn main() = 1\n").unwrap();
//! let diag = Diagnostic::new(Code::TypeMismatch, "expected Int")
//!     .with_primary(Span { file, start: 12, end: 13 }, "here");
//! assert!(has_errors(&[diag.clone()]));
//! let text = render(&diag, &map, &Options { color: false });
//! assert!(text.contains("expected Int"));
//! ```

#![deny(unsafe_code)]

mod code;
mod diagnostic;
pub mod index;
mod json;
mod lang;
pub mod limits;
mod render;
pub mod scc;
mod source;
pub mod suggest;

pub use code::{Code, Severity};
pub use diagnostic::{
    Applicability, Bug, Diagnostic, Edit, Fix, Label, Phase, exit_status, has_errors,
    sort_diagnostics,
};
pub use index::{IndexKind, parse_atom_str};
pub use json::{bug_to_json, to_json};
pub use lang::LangRole;
pub use render::{Options, color_enabled, render, render_bug};
pub use source::{FileId, LineCol, SourceError, SourceMap, Span};
