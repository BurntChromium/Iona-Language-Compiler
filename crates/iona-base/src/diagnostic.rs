//! The diagnostic model. A user diagnostic and a compiler bug are kept apart: a bug is never
//! shown as a user error, and a user error is never reported as a bug.

use crate::code::{Code, Severity};
use crate::source::{SourceMap, Span};

/// A span with the text that says what happens there.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Label {
    pub span: Span,
    pub text: String,
}

/// A user-facing error or warning.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Diagnostic {
    pub code: Code,
    pub message: String,
    /// Absent only for errors with no source location, such as a missing file.
    pub primary: Option<Label>,
    /// Causes of the problem, such as "moved here" or "declared here".
    pub secondary: Vec<Label>,
    pub notes: Vec<String>,
    pub helps: Vec<String>,
    pub fixes: Vec<Fix>,
}

impl Diagnostic {
    /// A diagnostic with no labels, notes, helps or fixes.
    pub fn new(code: Code, message: impl Into<String>) -> Self {
        Diagnostic {
            code,
            message: message.into(),
            primary: None,
            secondary: Vec::new(),
            notes: Vec::new(),
            helps: Vec::new(),
            fixes: Vec::new(),
        }
    }

    /// Sets the primary label, where the problem shows.
    pub fn with_primary(mut self, span: Span, text: impl Into<String>) -> Self {
        self.primary = Some(Label {
            span,
            text: text.into(),
        });
        self
    }

    /// Adds a secondary label, a cause of the problem.
    pub fn with_secondary(mut self, span: Span, text: impl Into<String>) -> Self {
        self.secondary.push(Label {
            span,
            text: text.into(),
        });
        self
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Self {
        self.notes.push(note.into());
        self
    }

    pub fn with_help(mut self, help: impl Into<String>) -> Self {
        self.helps.push(help.into());
        self
    }

    pub fn with_fix(mut self, fix: Fix) -> Self {
        self.fixes.push(fix);
        self
    }

    /// The severity of the code.
    pub fn severity(&self) -> Severity {
        self.code.severity()
    }
}

/// A suggested change, as structured edits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fix {
    pub title: String,
    pub applicability: Applicability,
    pub edits: Vec<Edit>,
}

impl Fix {
    pub fn new(title: impl Into<String>, applicability: Applicability) -> Self {
        Fix {
            title: title.into(),
            applicability,
            edits: Vec::new(),
        }
    }

    /// Adds an edit that replaces the text at `span` with `replacement`.
    pub fn with_edit(mut self, span: Span, replacement: impl Into<String>) -> Self {
        self.edits.push(Edit {
            span,
            replacement: replacement.into(),
        });
        self
    }
}

/// Replaces the text at `span` with `replacement`. An empty span is an insertion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edit {
    pub span: Span,
    pub replacement: String,
}

/// How far a fix can be trusted.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Applicability {
    /// Applying it keeps the meaning, and the program compiles past the diagnostic.
    Safe,
    /// Applying it may not be what the user meant.
    Unsure,
    /// It has placeholders for the user to fill in.
    Template,
}

impl Applicability {
    /// The lowercase name used in JSON.
    pub fn name(self) -> &'static str {
        match self {
            Applicability::Safe => "safe",
            Applicability::Unsure => "unsure",
            Applicability::Template => "template",
        }
    }
}

/// A compiler defect: a check that failed inside the compiler, not a mistake in the input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Bug {
    pub phase: Phase,
    /// The invariant or check that failed.
    pub check: &'static str,
    pub detail: String,
    pub span: Option<Span>,
}

impl Bug {
    pub fn new(phase: Phase, check: &'static str, detail: impl Into<String>) -> Self {
        Bug {
            phase,
            check,
            detail: detail.into(),
            span: None,
        }
    }

    pub fn with_span(mut self, span: Span) -> Self {
        self.span = Some(span);
        self
    }
}

/// The compiler's phases, in pipeline order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Phase {
    Lex,
    Parse,
    Resolve,
    Desugar,
    Infer,
    Own,
    Terminate,
    Effects,
    Lower,
    Monomorphize,
    BuildMir,
    Optimize,
    Emit,
    Run,
    Driver,
}

impl Phase {
    /// The lowercase name, with hyphens between words.
    pub fn name(self) -> &'static str {
        match self {
            Phase::Lex => "lex",
            Phase::Parse => "parse",
            Phase::Resolve => "resolve",
            Phase::Desugar => "desugar",
            Phase::Infer => "infer",
            Phase::Own => "own",
            Phase::Terminate => "terminate",
            Phase::Effects => "effects",
            Phase::Lower => "lower",
            Phase::Monomorphize => "monomorphize",
            Phase::BuildMir => "build-mir",
            Phase::Optimize => "optimize",
            Phase::Emit => "emit",
            Phase::Run => "run",
            Phase::Driver => "driver",
        }
    }
}

/// Sorts diagnostics by the path of their primary file, then by the primary span, then by code
/// name and message. A diagnostic without a primary label comes first.
pub fn sort_diagnostics(diagnostics: &mut [Diagnostic], map: &SourceMap) {
    diagnostics.sort_by(|a, b| sort_key(a, map).cmp(&sort_key(b, map)));
}

fn sort_key<'a>(
    diagnostic: &'a Diagnostic,
    map: &'a SourceMap,
) -> (Option<(&'a str, u32, u32)>, &'static str, &'a str) {
    let location = diagnostic
        .primary
        .as_ref()
        .map(|label| (map.path(label.span.file), label.span.start, label.span.end));
    (location, diagnostic.code.name(), &diagnostic.message)
}

/// Whether any diagnostic is an error, which fails the compilation.
pub fn has_errors(diagnostics: &[Diagnostic]) -> bool {
    diagnostics.iter().any(|d| d.severity() == Severity::Error)
}

/// The process exit status: 101 if a compiler bug was reported, 1 if any diagnostic is an error,
/// and 0 otherwise.
pub fn exit_status(diagnostics: &[Diagnostic], has_bug: bool) -> u8 {
    if has_bug {
        101
    } else if has_errors(diagnostics) {
        1
    } else {
        0
    }
}
