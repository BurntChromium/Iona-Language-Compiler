//! Diagnostics for the Iona compiler: source positions, the diagnostic model, and its text
//! and JSON renderings.
//!
//! The crate has no dependencies and no `unsafe` code.

#![deny(unsafe_code)]

mod code;
mod diagnostic;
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
pub use json::{bug_to_json, to_json};
pub use lang::LangRole;
pub use render::{Options, color_enabled, render, render_bug};
pub use source::{FileId, LineCol, SourceError, SourceMap, Span};
