//! One-line JSON for diagnostics and bugs, for tools. Each function returns one line without a
//! trailing newline.

use crate::diagnostic::{Bug, Diagnostic, Edit, Fix, Label};
use crate::source::{SourceMap, Span};

/// A user diagnostic as one line of JSON.
pub fn to_json(diagnostic: &Diagnostic, map: &SourceMap) -> String {
    let mut out = String::from("{\"kind\":\"diagnostic\",\"code\":");
    push_string(&mut out, diagnostic.code.name());
    out.push_str(",\"severity\":");
    push_string(&mut out, diagnostic.severity().word());
    out.push_str(",\"message\":");
    push_string(&mut out, &diagnostic.message);
    out.push_str(",\"primary\":");
    match &diagnostic.primary {
        Some(label) => push_label(&mut out, label, map),
        None => out.push_str("null"),
    }
    out.push_str(",\"secondary\":[");
    push_list(&mut out, &diagnostic.secondary, |out, label| {
        push_label(out, label, map)
    });
    out.push_str("],\"notes\":");
    push_strings(&mut out, &diagnostic.notes);
    out.push_str(",\"helps\":");
    push_strings(&mut out, &diagnostic.helps);
    out.push_str(",\"fixes\":[");
    push_list(&mut out, &diagnostic.fixes, |out, fix| {
        push_fix(out, fix, map)
    });
    out.push_str("]}");
    out
}

/// A compiler bug as one line of JSON.
pub fn bug_to_json(bug: &Bug, map: &SourceMap) -> String {
    let mut out = String::from("{\"kind\":\"bug\",\"phase\":");
    push_string(&mut out, bug.phase.name());
    out.push_str(",\"check\":");
    push_string(&mut out, bug.check);
    out.push_str(",\"detail\":");
    push_string(&mut out, &bug.detail);
    out.push_str(",\"span\":");
    match bug.span {
        Some(span) => {
            out.push('{');
            push_location(&mut out, span, map);
            out.push('}');
        }
        None => out.push_str("null"),
    }
    out.push('}');
    out
}

fn push_label(out: &mut String, label: &Label, map: &SourceMap) {
    out.push('{');
    push_location(out, label.span, map);
    out.push_str(",\"text\":");
    push_string(out, &label.text);
    out.push('}');
}

fn push_fix(out: &mut String, fix: &Fix, map: &SourceMap) {
    out.push_str("{\"title\":");
    push_string(out, &fix.title);
    out.push_str(",\"applicability\":");
    push_string(out, fix.applicability.name());
    out.push_str(",\"edits\":[");
    push_list(out, &fix.edits, |out, edit| push_edit(out, edit, map));
    out.push_str("]}");
}

fn push_edit(out: &mut String, edit: &Edit, map: &SourceMap) {
    out.push('{');
    push_location(out, edit.span, map);
    out.push_str(",\"replacement\":");
    push_string(out, &edit.replacement);
    out.push('}');
}

/// The file, byte offsets and line and column positions of a span, as object members.
fn push_location(out: &mut String, span: Span, map: &SourceMap) {
    let start = map.line_col(span.file, span.start);
    let end = map.line_col(span.file, span.end);
    out.push_str("\"file\":");
    push_string(out, map.path(span.file));
    out.push_str(&format!(
        ",\"start\":{},\"end\":{},\"line\":{},\"column\":{},\"end_line\":{},\"end_column\":{}",
        span.start, span.end, start.line, start.column, end.line, end.column
    ));
}

fn push_list<T>(out: &mut String, items: &[T], mut push: impl FnMut(&mut String, &T)) {
    for (index, item) in items.iter().enumerate() {
        if index > 0 {
            out.push(',');
        }
        push(out, item);
    }
}

fn push_strings(out: &mut String, items: &[String]) {
    out.push('[');
    push_list(out, items, |out, item| push_string(out, item));
    out.push(']');
}

/// Appends a JSON string literal, escaping quotes, backslashes and control characters.
fn push_string(out: &mut String, text: &str) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}
