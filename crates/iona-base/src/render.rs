//! Text rendering of diagnostics and bugs.
//!
//! A rendered diagnostic is a list of rows. Each row is a list of coloured cells, so trailing
//! spaces can be removed across cell boundaries before the colour escapes are written.
//!
//! Labels are placed by character column and displayed with tabs expanded. A line longer than
//! `MAX_LINE` characters is shown as windows around its labels. Locating a window costs
//! logarithmic time in the line length, because the source map keeps character checkpoints.

use std::collections::HashMap;
use std::ops::Range;

use crate::code::Severity;
use crate::diagnostic::{Applicability, Bug, Diagnostic, Edit, Fix, Label};
use crate::source::{FileId, SourceFile, SourceMap, Span};

/// A source line longer than this many characters is shown in windows.
const MAX_LINE: usize = 160;
/// Characters of context kept on each side of a label in a window.
const CONTEXT: usize = 30;
/// The width of a tab in rendered output.
const TAB_WIDTH: usize = 4;
/// Marks a cut in a line that is shown in part.
const CUT: &str = "...";
/// Replaces control characters, so that source text cannot inject terminal escapes.
const REPLACEMENT: char = '\u{FFFD}';
const RESET: &str = "\x1b[0m";
const BUG_NOTE: &str = "this is a bug in the Iona compiler; please report it at https://github.com/BurntChromium/linear-iona/issues";

/// How to render.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Options {
    /// Whether to colour the output with ANSI escapes.
    pub color: bool,
}

/// Whether to colour output: only on a terminal, and not when `NO_COLOR` is set.
pub fn color_enabled(is_terminal: bool, no_color_set: bool) -> bool {
    is_terminal && !no_color_set
}

/// Renders a user diagnostic: its header, its excerpts, its notes and helps, then its fixes.
pub fn render(diagnostic: &Diagnostic, map: &SourceMap, options: &Options) -> String {
    let groups = file_groups(diagnostic, map);
    let fixes: Vec<FixView> = diagnostic
        .fixes
        .iter()
        .map(|fix| FixView::new(fix, map))
        .collect();
    let width = gutter_width(&groups, &fixes);

    let mut rows: Vec<Row> = vec![vec![
        (
            severity_paint(diagnostic.severity()),
            diagnostic.severity().word().to_string(),
        ),
        (
            Paint::Plain,
            format!(
                "[{}]: {}",
                diagnostic.code.name(),
                sanitize(&diagnostic.message)
            ),
        ),
    ]];
    if let Some(label) = diagnostic.primary.as_ref().or(diagnostic.secondary.first()) {
        rows.push(prefixed(width, "--> ", &location(map, label.span)));
        rows.push(bar(width));
    }
    for (index, group) in groups.iter().enumerate() {
        if index > 0 {
            rows.push(prefixed(width + 1, "::: ", &location(map, group.anchor)));
            rows.push(bar(width));
        }
        excerpt(&mut rows, map.get(group.file), &group.parts, width);
    }
    if !diagnostic.notes.is_empty() || !diagnostic.helps.is_empty() {
        // Notes and helps follow the excerpt after a bare bar, if there is an excerpt.
        if !groups.is_empty() {
            rows.push(bar(width));
        }
    }
    for note in &diagnostic.notes {
        rows.push(labelled(width, "note", note));
    }
    for help in &diagnostic.helps {
        rows.push(labelled(width, "help", help));
    }
    for fix in &fixes {
        fix.push_rows(&mut rows, width);
    }
    emit(rows, options.color)
}

/// Renders a compiler bug. It is never shown as a user error.
pub fn render_bug(bug: &Bug, map: &SourceMap, options: &Options) -> String {
    let width = bug.span.map_or(1, |span| {
        digits(map.line_col(span.file, span.start).line as usize)
    });
    let mut rows: Vec<Row> = vec![vec![
        (Paint::Error, "internal compiler error".to_string()),
        (
            Paint::Plain,
            format!(": {} (in {})", sanitize(bug.check), bug.phase.name()),
        ),
    ]];
    if let Some(span) = bug.span {
        rows.push(prefixed(width, "--> ", &location(map, span)));
        rows.push(bar(width));
    }
    for line in bug.detail.lines() {
        rows.push(vec![(
            Paint::Plain,
            format!("{}{}", " ".repeat(width + 1), sanitize(line)),
        )]);
    }
    rows.push(labelled(width, "note", BUG_NOTE));
    emit(rows, options.color)
}

/// One cell of a row: how it is painted, and its text.
type Cell = (Paint, String);
type Row = Vec<Cell>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Paint {
    Plain,
    Gutter,
    Primary,
    Secondary,
    Error,
    Warning,
}

impl Paint {
    fn escape(self) -> &'static str {
        match self {
            Paint::Plain => "",
            Paint::Gutter | Paint::Secondary => "\x1b[34m",
            Paint::Primary => "\x1b[31m",
            Paint::Error => "\x1b[1;31m",
            Paint::Warning => "\x1b[1;33m",
        }
    }
}

fn severity_paint(severity: Severity) -> Paint {
    match severity {
        Severity::Error => Paint::Error,
        Severity::Warning => Paint::Warning,
    }
}

/// The labels of one file, with the line each part of a label falls on.
struct Group<'a> {
    file: FileId,
    /// The first label in this file, which locates the file in a `:::` line.
    anchor: Span,
    /// Sorted by line, then by start and end column.
    parts: Vec<Part<'a>>,
}

/// The part of a label that falls on one line. A label that spans lines has a part on its
/// first line, which has no text, and a part on its last line, which carries the text.
struct Part<'a> {
    line: usize,
    /// Character columns on the line, from 0.
    start: usize,
    end: usize,
    primary: bool,
    text: Option<&'a str>,
}

fn file_groups<'a>(diagnostic: &'a Diagnostic, map: &SourceMap) -> Vec<Group<'a>> {
    let labels = diagnostic
        .primary
        .iter()
        .map(|label| (label, true))
        .chain(diagnostic.secondary.iter().map(|label| (label, false)));
    let mut groups: Vec<Group<'a>> = Vec::new();
    let mut slots: HashMap<FileId, usize> = HashMap::new();
    for (label, primary) in labels {
        let file = label.span.file;
        let slot = *slots.entry(file).or_insert_with(|| {
            groups.push(Group {
                file,
                anchor: label.span,
                parts: Vec::new(),
            });
            groups.len() - 1
        });
        push_label_parts(&mut groups[slot].parts, map.get(file), label, primary);
    }
    for group in &mut groups {
        group
            .parts
            .sort_by_key(|part| (part.line, part.start, part.end));
    }
    // The primary's file comes first; the others follow in path order.
    if groups.len() > 1 {
        groups[1..].sort_by(|a, b| {
            map.path(a.file)
                .cmp(map.path(b.file))
                .then(a.file.cmp(&b.file))
        });
    }
    groups
}

fn push_label_parts<'a>(
    parts: &mut Vec<Part<'a>>,
    source: &SourceFile,
    label: &'a Label,
    primary: bool,
) {
    let (start, mut end) = source.clamp(label.span.start, label.span.end);
    let first = source.line_index(start);
    let mut last = source.line_index(end);
    if last > first && end == source.line_start(last) {
        // A span that ends just after a newline is shown on the line it ends.
        last -= 1;
        end = source.content_end(last);
    }
    if first == last {
        parts.push(Part {
            line: first,
            start: source.col(first, start),
            end: source.col(first, end),
            primary,
            text: Some(&label.text),
        });
    } else {
        parts.push(Part {
            line: first,
            start: source.col(first, start),
            end: source.line_len(first),
            primary,
            text: None,
        });
        // The last line is underlined from its first non-blank character, so that the
        // indentation is not marked.
        let from = source.first_non_blank(last).min(end);
        parts.push(Part {
            line: last,
            start: source.col(last, from),
            end: source.col(last, end),
            primary,
            text: Some(&label.text),
        });
    }
}

/// The width of the line-number gutter: the digits of the largest line number shown.
fn gutter_width(groups: &[Group], fixes: &[FixView]) -> usize {
    let largest = groups
        .iter()
        .flat_map(|group| group.parts.iter().map(|part| part.line + 1))
        .chain(fixes.iter().flat_map(|fix| {
            fix.blocks
                .iter()
                .map(|block| block.first + block.lines.len())
        }))
        .max()
        .unwrap_or(1);
    digits(largest)
}

/// Writes the excerpt of one file. Lines with labels are shown in order. A single unlabelled
/// line between two of them is shown; a longer gap is marked with `...`.
fn excerpt(rows: &mut Vec<Row>, source: &SourceFile, parts: &[Part], width: usize) {
    let mut previous: Option<usize> = None;
    let mut index = 0;
    while index < parts.len() {
        let line = parts[index].line;
        let end = index + parts[index..].iter().take_while(|p| p.line == line).count();
        if let Some(before) = previous {
            if line == before + 2 {
                source_line(rows, source, before + 1, &[], width);
            } else if line > before + 2 {
                rows.push(vec![(Paint::Gutter, "...".to_string())]);
            }
        }
        source_line(rows, source, line, &parts[index..end], width);
        previous = Some(line);
        index = end;
    }
}

/// Writes one line of the source, in one or more windows, each followed by its underlines.
fn source_line(
    rows: &mut Vec<Row>,
    source: &SourceFile,
    line: usize,
    parts: &[Part],
    width: usize,
) {
    let len = source.line_len(line);
    for plan in plan_windows(parts, len) {
        let shown = lay_out(
            source.line_slice(line, plan.start, plan.end),
            plan.start > 0,
            plan.end < len,
        );
        rows.push(vec![
            (Paint::Gutter, number(line + 1, width)),
            (Paint::Gutter, " | ".to_string()),
            (Paint::Plain, shown.text),
        ]);
        for part in &parts[plan.parts.clone()] {
            let from = part.start.clamp(plan.start, plan.end) - plan.start;
            let to = part.end.clamp(plan.start, plan.end) - plan.start;
            let marks = if part.start == part.end {
                1
            } else {
                (shown.col[to] - shown.col[from]).max(1)
            };
            let (glyph, paint) = if part.primary {
                ('^', Paint::Primary)
            } else {
                ('-', Paint::Secondary)
            };
            let mut row = vec![
                (Paint::Gutter, " ".repeat(width)),
                (Paint::Gutter, " | ".to_string()),
                (Paint::Plain, " ".repeat(shown.col[from])),
                (paint, glyph.to_string().repeat(marks)),
            ];
            if let Some(text) = part.text.filter(|text| !text.is_empty()) {
                row.push((Paint::Plain, format!(" {}", sanitize(text))));
            }
            rows.push(row);
        }
    }
}

/// A window of a line: the characters `start..end`, and the parts shown in it.
struct Plan {
    start: usize,
    end: usize,
    parts: Range<usize>,
}

/// Splits a line of `len` characters into windows. A line that fits is one window with all of
/// its parts. A longer line gets a window around each cluster of labels, and a window that
/// would exceed `MAX_LINE` is split, so that no window is wider than that.
fn plan_windows(parts: &[Part], len: usize) -> Vec<Plan> {
    if len <= MAX_LINE || parts.is_empty() {
        return vec![Plan {
            start: 0,
            end: len.min(MAX_LINE),
            parts: 0..parts.len(),
        }];
    }
    let mut plans: Vec<Plan> = Vec::new();
    for (index, part) in parts.iter().enumerate() {
        let start = part.start.saturating_sub(CONTEXT);
        let mut end = (part.end + CONTEXT).min(len);
        if end - start > MAX_LINE {
            // A label wider than a window keeps its start, and its underline is cut.
            end = start + MAX_LINE;
        }
        match plans.last_mut() {
            Some(plan) if start <= plan.end && end.max(plan.end) - plan.start <= MAX_LINE => {
                plan.end = plan.end.max(end);
                plan.parts.end = index + 1;
            }
            _ => plans.push(Plan {
                start,
                end,
                parts: index..index + 1,
            }),
        }
    }
    plans
}

/// A line's displayed text, and the display column at which each character starts. The
/// vector has one more entry than there are characters, for the position after the last.
struct Laid {
    text: String,
    col: Vec<usize>,
}

fn lay_out(line: &str, cut_left: bool, cut_right: bool) -> Laid {
    let mut text = String::with_capacity(line.len() + 2 * CUT.len());
    let mut col = Vec::with_capacity(line.len() + 1);
    let mut width = 0;
    if cut_left {
        text.push_str(CUT);
        width += CUT.len();
    }
    for c in line.chars() {
        col.push(width);
        width += push_display(&mut text, c);
    }
    col.push(width);
    if cut_right {
        text.push_str(CUT);
    }
    Laid { text, col }
}

/// Appends one character as it is displayed, and returns its display width.
fn push_display(out: &mut String, c: char) -> usize {
    match c {
        '\t' => {
            out.push_str(&" ".repeat(TAB_WIDTH));
            TAB_WIDTH
        }
        c if c.is_control() || is_bidi_control(c) => {
            out.push(REPLACEMENT);
            1
        }
        c => {
            out.push(c);
            1
        }
    }
}

/// Bidirectional formatting characters, which can reorder the text a reader sees.
fn is_bidi_control(c: char) -> bool {
    matches!(c, '\u{202A}'..='\u{202E}' | '\u{2066}'..='\u{2069}')
}

/// Text as it is displayed, with tabs expanded and control characters replaced.
fn sanitize(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for c in text.chars() {
        push_display(&mut out, c);
    }
    out
}

/// The `file:line:column` of a span's start.
fn location(map: &SourceMap, span: Span) -> String {
    let at = map.line_col(span.file, span.start);
    format!(
        "{}:{}:{}",
        sanitize(map.path(span.file)),
        at.line,
        at.column
    )
}

/// A fix, as it is shown.
struct FixView {
    heading: String,
    /// Empty when the fix cannot be shown as text: it has no edits, its edits span several
    /// files, they overlap, or they touch a line longer than `MAX_LINE` characters.
    blocks: Vec<Block>,
}

impl FixView {
    fn new(fix: &Fix, map: &SourceMap) -> FixView {
        let suffix = match fix.applicability {
            Applicability::Safe => "",
            Applicability::Unsure => " (may not be what you meant)",
            Applicability::Template => " (fill in the placeholders)",
        };
        FixView {
            heading: format!("help: {}{suffix}", sanitize(&fix.title)),
            blocks: fix_blocks(&fix.edits, map).unwrap_or_default(),
        }
    }

    fn push_rows(&self, rows: &mut Vec<Row>, width: usize) {
        rows.push(vec![(Paint::Plain, self.heading.clone())]);
        if self.blocks.is_empty() {
            return;
        }
        rows.push(bar(width));
        for (index, block) in self.blocks.iter().enumerate() {
            if index > 0 {
                rows.push(vec![(Paint::Gutter, "...".to_string())]);
            }
            for (offset, line) in block.lines.iter().enumerate() {
                fixed_line(rows, block.first + offset + 1, line, width);
            }
        }
    }
}

/// Consecutive lines that an edit touches, as they read after the edits.
struct Block {
    /// The 0-based number of the first original line.
    first: usize,
    lines: Vec<NewLine>,
}

struct NewLine {
    text: String,
    /// The character column of the first replacement on the line, or 0.
    focus: usize,
}

/// An edit as a clamped byte range and its replacement.
type Edited<'a> = (usize, usize, &'a str);

/// The blocks of a fix, or `None` when it cannot be shown as text.
fn fix_blocks(edits: &[Edit], map: &SourceMap) -> Option<Vec<Block>> {
    let file = edits.first()?.span.file;
    if edits.iter().any(|edit| edit.span.file != file) {
        return None;
    }
    let source = map.get(file);
    let mut spans: Vec<Edited> = edits
        .iter()
        .map(|edit| {
            let (start, end) = source.clamp(edit.span.start, edit.span.end);
            (start, end, edit.replacement.as_str())
        })
        .collect();
    spans.sort_by_key(|&(start, end, _)| (start, end));
    if spans.windows(2).any(|pair| pair[1].0 < pair[0].1) {
        return None;
    }

    // Group edits whose lines touch, so that each block is one run of consecutive lines.
    let mut groups: Vec<(usize, usize, Vec<Edited>)> = Vec::new();
    for (start, end, replacement) in spans {
        let first = source.line_index(start);
        let last = source.line_index(end);
        match groups.last_mut() {
            Some((_, group_last, members)) if first <= *group_last + 1 => {
                *group_last = (*group_last).max(last);
                members.push((start, end, replacement));
            }
            _ => groups.push((first, last, vec![(start, end, replacement)])),
        }
    }

    // Each block copies the original text between its edits, and shows every line it covers.
    // A line too long to show is therefore not copied: such a fix shows its title only.
    let fits = |from: usize, to: usize| {
        (source.line_index(from)..=source.line_index(to))
            .all(|line| source.line_len(line) <= MAX_LINE)
    };
    for (first, last, members) in &groups {
        let mut from = source.line_start(*first);
        for &(start, end, _) in members {
            if !fits(from, start) {
                return None;
            }
            from = end;
        }
        if !fits(from, source.line_end(*last)) {
            return None;
        }
    }
    Some(
        groups
            .into_iter()
            .map(|(first, last, members)| block(source, first, last, &members))
            .collect(),
    )
}

fn block(source: &SourceFile, first: usize, last: usize, members: &[Edited]) -> Block {
    let original = source.text();
    let start = source.line_start(first);
    let end = source.line_end(last);
    let mut text = String::new();
    let mut marks = Vec::with_capacity(members.len());
    let mut at = start;
    for &(from, to, replacement) in members {
        text.push_str(&original[at..from]);
        marks.push(text.len());
        text.push_str(replacement);
        at = to;
    }
    text.push_str(&original[at..end]);

    let mut lines = Vec::new();
    let mut mark = 0;
    let mut line_start = 0;
    loop {
        let raw_end = text[line_start..]
            .find('\n')
            .map_or(text.len(), |offset| line_start + offset);
        let content_end = if raw_end > line_start && text.as_bytes()[raw_end - 1] == b'\r' {
            raw_end - 1
        } else {
            raw_end
        };
        while mark < marks.len() && marks[mark] < line_start {
            mark += 1;
        }
        let focus = match marks.get(mark) {
            Some(&at) if at <= raw_end => text[line_start..at].chars().count(),
            _ => 0,
        };
        lines.push(NewLine {
            text: text[line_start..content_end].to_string(),
            focus,
        });
        if raw_end == text.len() {
            break;
        }
        line_start = raw_end + 1;
    }
    Block { first, lines }
}

fn fixed_line(rows: &mut Vec<Row>, number_: usize, line: &NewLine, width: usize) {
    let chars: Vec<char> = line.text.chars().collect();
    let len = chars.len();
    let start = if len <= MAX_LINE {
        0
    } else {
        line.focus.saturating_sub(CONTEXT).min(len - MAX_LINE)
    };
    let end = (start + MAX_LINE).min(len);
    let window: String = chars[start..end].iter().collect();
    let shown = lay_out(&window, start > 0, end < len);
    rows.push(vec![
        (Paint::Gutter, number(number_, width)),
        (Paint::Gutter, " | ".to_string()),
        (Paint::Plain, shown.text),
    ]);
}

/// The gutter bar that follows a location or precedes a block of source.
fn bar(width: usize) -> Row {
    vec![(Paint::Gutter, format!("{}|", " ".repeat(width + 1)))]
}

/// A row that starts with a marker in the gutter, such as `--> ` or `::: `.
fn prefixed(indent: usize, marker: &str, text: &str) -> Row {
    vec![
        (Paint::Gutter, format!("{}{marker}", " ".repeat(indent))),
        (Paint::Plain, text.to_string()),
    ]
}

/// A note or help: `= note: ...`.
fn labelled(width: usize, kind: &str, text: &str) -> Row {
    vec![
        (Paint::Gutter, format!("{}= ", " ".repeat(width + 1))),
        (Paint::Plain, format!("{kind}: {}", sanitize(text))),
    ]
}

fn number(line: usize, width: usize) -> String {
    format!("{line:>width$}")
}

fn digits(n: usize) -> usize {
    n.checked_ilog10().map_or(1, |d| d as usize + 1)
}

/// Writes the rows, without trailing spaces, with colour escapes if asked for.
fn emit(rows: Vec<Row>, color: bool) -> String {
    let mut out = String::new();
    for mut row in rows {
        trim_row(&mut row);
        // Escapes are written only where the paint changes.
        let mut current = Paint::Plain;
        for (paint, text) in &row {
            if *paint != current {
                if color && current != Paint::Plain {
                    out.push_str(RESET);
                }
                if color {
                    out.push_str(paint.escape());
                }
                current = *paint;
            }
            out.push_str(text);
        }
        if color && current != Paint::Plain {
            out.push_str(RESET);
        }
        out.push('\n');
    }
    out
}

fn trim_row(row: &mut Row) {
    while let Some((_, text)) = row.last_mut() {
        let kept = text.trim_end_matches(' ').len();
        text.truncate(kept);
        if !text.is_empty() {
            break;
        }
        row.pop();
    }
}
