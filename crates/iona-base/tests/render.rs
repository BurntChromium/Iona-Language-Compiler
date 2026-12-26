//! Exact-output tests of the text renderer, over hand-built diagnostics. Each expected string
//! was written from the layout rules before the renderer was run.

use iona_base::{
    Applicability, Bug, Code, Diagnostic, Fix, Options, Phase, SourceMap, Span, color_enabled,
    render, render_bug,
};

fn plain() -> Options {
    Options { color: false }
}

fn span(file: iona_base::FileId, start: u32, end: u32) -> Span {
    Span { file, start, end }
}

/// Removes ANSI colour escapes, so that coloured output can be compared with plain output.
fn strip_escapes(text: &str) -> String {
    let mut out = String::new();
    let mut chars = text.chars();
    while let Some(c) = chars.next() {
        if c == '\u{1b}' {
            for next in chars.by_ref() {
                if next == 'm' {
                    break;
                }
            }
        } else {
            out.push(c);
        }
    }
    out
}

#[test]
fn single_label() {
    let mut map = SourceMap::new();
    let file = map.add("main.iona", "let x = foo\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`foo` is not defined")
        .with_primary(span(file, 8, 11), "not found here");
    let expected = r#"error[unknown-name]: `foo` is not defined
 --> main.iona:1:9
  |
1 | let x = foo
  |         ^^^ not found here
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn several_labels_on_one_line() {
    let mut map = SourceMap::new();
    let file = map
        .add("main.iona", "let total = add(left, right)\n")
        .unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`right` has the wrong type")
        .with_secondary(span(file, 12, 15), "called here")
        .with_primary(span(file, 22, 27), "expected Int, found Str");
    // The underline rows follow the order of the start columns, not the order of the labels.
    let expected = r#"error[unknown-name]: `right` has the wrong type
 --> main.iona:1:23
  |
1 | let total = add(left, right)
  |             --- called here
  |                       ^^^^^ expected Int, found Str
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn multi_line_span_with_elided_middle() {
    let mut map = SourceMap::new();
    let text = "alpha beta\ngamma delta\nmore text\nepsilon zeta\n";
    let file = map.add("m.iona", text).unwrap();
    // From the `b` of `beta` on line 1 to the space after `epsilon` on line 4.
    let diagnostic = Diagnostic::new(Code::UnknownName, "the span crosses four lines")
        .with_primary(span(file, 6, 41), "spans to here");
    // Line 1 is underlined to its end with no text. Lines 2 and 3 are not labelled and are
    // elided. Line 4 is underlined from its first non-blank character, with the text.
    let expected = r#"error[unknown-name]: the span crosses four lines
 --> m.iona:1:7
  |
1 | alpha beta
  |       ^^^^
...
4 | epsilon zeta
  | ^^^^^^^^ spans to here
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn two_files() {
    let mut map = SourceMap::new();
    // Added first, so its id is smaller; it sorts after `a.iona` by path all the same.
    let b = map.add("b.iona", "x y\n").unwrap();
    let a = map.add("a.iona", "one\ntwo\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`two` is used but not declared")
        .with_secondary(span(b, 2, 3), "declared here")
        .with_primary(span(a, 4, 7), "used here");
    let expected = r#"error[unknown-name]: `two` is used but not declared
 --> a.iona:2:1
  |
2 | two
  | ^^^ used here
  ::: b.iona:1:3
  |
1 | x y
  |   - declared here
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn one_unlabelled_line_is_shown_and_a_longer_gap_is_elided() {
    let mut map = SourceMap::new();
    let text = "one\ntwo\nthree\nfour\nfive\nsix\n";
    let file = map.add("g.iona", text).unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "gaps are shown or elided")
        .with_primary(span(file, 0, 3), "a")
        .with_secondary(span(file, 8, 13), "b")
        .with_secondary(span(file, 24, 27), "c");
    // Line 2 is a gap of one line, so it is shown. Lines 4 and 5 are a longer gap.
    let expected = r#"error[unknown-name]: gaps are shown or elided
 --> g.iona:1:1
  |
1 | one
  | ^^^ a
2 | two
3 | three
  | ----- b
...
6 | six
  | --- c
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn tabs_expand_to_four_spaces_and_underlines_follow() {
    let mut map = SourceMap::new();
    let file = map.add("t.iona", "\tlet x = y\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`y` is not defined")
        .with_primary(span(file, 9, 10), "not defined");
    // The column counts characters, so `y` is column 10. It is displayed after the tab.
    let expected = r#"error[unknown-name]: `y` is not defined
 --> t.iona:1:10
  |
1 |     let x = y
  |             ^ not defined
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn columns_count_characters_not_bytes() {
    let mut map = SourceMap::new();
    // `é` is two bytes and `日` is three; `x` is at byte 5 and character column 3.
    let file = map.add("m.iona", "é日x\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "unknown")
        .with_primary(span(file, 5, 6), "after two wide characters");
    let expected = r#"error[unknown-name]: unknown
 --> m.iona:1:3
  |
1 | é日x
  |   ^ after two wide characters
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn an_offset_inside_a_character_rounds_down() {
    let mut map = SourceMap::new();
    let file = map.add("m.iona", "é日x\n").unwrap();
    // Bytes 3 and 4 are inside `日`, which begins at byte 2. The end, byte 5, is its boundary.
    let diagnostic = Diagnostic::new(Code::SyntaxError, "rounds down")
        .with_primary(span(file, 3, 5), "wide char");
    let expected = r#"error[syntax-error]: rounds down
 --> m.iona:1:2
  |
1 | é日x
  |  ^ wide char
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn empty_span_at_end_of_file_with_trailing_newline() {
    let mut map = SourceMap::new();
    let file = map.add("e.iona", "let x\n").unwrap();
    let diagnostic = Diagnostic::new(Code::SyntaxError, "unexpected end of file")
        .with_primary(span(file, 6, 6), "expected more here");
    // The offset after the newline is on an empty second line, in column 1.
    let expected = r#"error[syntax-error]: unexpected end of file
 --> e.iona:2:1
  |
2 |
  | ^ expected more here
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn empty_span_at_end_of_file_without_trailing_newline() {
    let mut map = SourceMap::new();
    let file = map.add("e.iona", "let x").unwrap();
    let diagnostic = Diagnostic::new(Code::SyntaxError, "unexpected end of file")
        .with_primary(span(file, 5, 5), "expected more here");
    // The empty span is one mark just after the last character.
    let expected = r#"error[syntax-error]: unexpected end of file
 --> e.iona:1:6
  |
1 | let x
  |      ^ expected more here
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn crlf_line_endings_are_not_shown() {
    let mut map = SourceMap::new();
    let file = map.add("c.iona", "ab\r\ncd\r\n").unwrap();
    let diagnostic =
        Diagnostic::new(Code::UnknownName, "crlf").with_primary(span(file, 4, 6), "here");
    let expected = r#"error[unknown-name]: crlf
 --> c.iona:2:1
  |
2 | cd
  | ^^ here
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn long_line_is_shown_in_windows_that_repeat_the_line_number() {
    let mut map = SourceMap::new();
    // Three hundred characters, with the digit of each column equal to its column mod 10.
    let line: String = "0123456789".repeat(30);
    let text = format!("{line}\n");
    let file = map.add("long.iona", text).unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "message")
        .with_primary(span(file, 5, 6), "first")
        .with_secondary(span(file, 250, 251), "second");
    // The first label gets a window that starts at the line start. The second is far away, so
    // it gets its own window, with cuts on both sides.
    let expected = r#"error[unknown-name]: message
 --> long.iona:1:6
  |
1 | 012345678901234567890123456789012345...
  |      ^ first
1 | ...0123456789012345678901234567890123456789012345678901234567890...
  |                                  - second
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn control_characters_are_replaced_in_source_and_text() {
    let mut map = SourceMap::new();
    // The escape character is at byte 1, and `red` begins at byte 6, column 7.
    let file = map.add("c.iona", "a\u{1b}[31mred\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "bad\u{7}name")
        .with_primary(span(file, 6, 9), "bad\u{1b}text");
    let expected = "error[unknown-name]: bad\u{fffd}name
 --> c.iona:1:7
  |
1 | a\u{fffd}[31mred
  |       ^^^ bad\u{fffd}text
";
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn safe_fix_shows_the_line_after_its_edits() {
    let mut map = SourceMap::new();
    let file = map.add("f.iona", "let x = 1\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`x` is not defined")
        .with_primary(span(file, 4, 5), "not defined here")
        .with_fix(
            Fix::new("rename and change", Applicability::Safe)
                .with_edit(span(file, 4, 5), "y")
                .with_edit(span(file, 8, 9), "2"),
        );
    let expected = r#"error[unknown-name]: `x` is not defined
 --> f.iona:1:5
  |
1 | let x = 1
  |     ^ not defined here
help: rename and change
  |
1 | let y = 2
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn unsure_fix_says_it_may_not_be_what_was_meant() {
    let mut map = SourceMap::new();
    let file = map.add("f.iona", "let x = 1\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`x` is not defined")
        .with_primary(span(file, 4, 5), "not defined here")
        .with_fix(
            Fix::new("use `y` instead", Applicability::Unsure).with_edit(span(file, 4, 5), "y"),
        );
    let expected = r#"error[unknown-name]: `x` is not defined
 --> f.iona:1:5
  |
1 | let x = 1
  |     ^ not defined here
help: use `y` instead (may not be what you meant)
  |
1 | let y = 1
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn template_fix_asks_for_placeholders() {
    let mut map = SourceMap::new();
    let file = map.add("f.iona", "let x = 1\n").unwrap();
    let diagnostic = Diagnostic::new(Code::SyntaxError, "a value is missing")
        .with_primary(span(file, 8, 9), "missing")
        .with_fix(
            Fix::new("give it a value", Applicability::Template)
                .with_edit(span(file, 8, 9), "<value>"),
        );
    let expected = r#"error[syntax-error]: a value is missing
 --> f.iona:1:9
  |
1 | let x = 1
  |         ^ missing
help: give it a value (fill in the placeholders)
  |
1 | let x = <value>
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn overlapping_edits_show_only_the_title() {
    let mut map = SourceMap::new();
    let file = map.add("f.iona", "let x = 1\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`x` is not defined")
        .with_primary(span(file, 4, 5), "not defined here")
        .with_fix(
            Fix::new("overlapping edits", Applicability::Safe)
                .with_edit(span(file, 4, 5), "y")
                .with_edit(span(file, 4, 6), "zz"),
        );
    let expected = r#"error[unknown-name]: `x` is not defined
 --> f.iona:1:5
  |
1 | let x = 1
  |     ^ not defined here
help: overlapping edits
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn multi_line_fix_without_a_location() {
    let mut map = SourceMap::new();
    let file = map.add("f.iona", "one two\nthree\n").unwrap();
    // Replacing `two\nthree` with `2\n3` leaves two lines: `one 2` and `3`.
    let diagnostic = Diagnostic::new(Code::UnknownName, "the lines should be joined").with_fix(
        Fix::new("join the lines", Applicability::Safe).with_edit(span(file, 4, 13), "2\n3"),
    );
    let expected = r#"error[unknown-name]: the lines should be joined
help: join the lines
  |
1 | one 2
2 | 3
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn no_location_shows_notes_and_helps_only() {
    let diagnostic = Diagnostic::new(Code::UnknownName, "the module could not be loaded")
        .with_note("it was looked up in the search path")
        .with_help("check the spelling of the name");
    let map = SourceMap::new();
    let expected = r#"error[unknown-name]: the module could not be loaded
  = note: it was looked up in the search path
  = help: check the spelling of the name
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn notes_follow_the_excerpt_after_a_bar() {
    let mut map = SourceMap::new();
    let file = map.add("main.iona", "let x = foo\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`foo` is not defined")
        .with_primary(span(file, 8, 11), "not found here")
        .with_note("a note")
        .with_help("a help");
    let expected = r#"error[unknown-name]: `foo` is not defined
 --> main.iona:1:9
  |
1 | let x = foo
  |         ^^^ not found here
  |
  = note: a note
  = help: a help
"#;
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn colour_is_written_only_where_asked() {
    let mut map = SourceMap::new();
    let file = map.add("main.iona", "let x = foo\n").unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "`foo` is not defined")
        .with_primary(span(file, 8, 11), "not found here");
    let coloured = render(&diagnostic, &map, &Options { color: true });
    // The header's `error` is bold red, the gutter is blue, and the carets are red.
    let expected = "\u{1b}[1;31merror\u{1b}[0m[unknown-name]: `foo` is not defined
\u{1b}[34m --> \u{1b}[0mmain.iona:1:9
\u{1b}[34m  |\u{1b}[0m
\u{1b}[34m1 | \u{1b}[0mlet x = foo
\u{1b}[34m  | \u{1b}[0m        \u{1b}[31m^^^\u{1b}[0m not found here
";
    assert_eq!(coloured, expected);
    assert_eq!(
        strip_escapes(&coloured),
        render(&diagnostic, &map, &plain())
    );
    assert!(!render(&diagnostic, &map, &plain()).contains('\u{1b}'));
}

#[test]
fn colour_is_enabled_only_on_a_terminal_without_no_color() {
    assert!(color_enabled(true, false));
    assert!(!color_enabled(true, true));
    assert!(!color_enabled(false, false));
    assert!(!color_enabled(false, true));
}

#[test]
fn bug_with_a_location() {
    let mut map = SourceMap::new();
    let file = map.add("b.iona", "a\nxyz\n").unwrap();
    let bug = Bug::new(
        Phase::Lower,
        "every call has a signature",
        "callee `f` has no entry\nsecond line",
    )
    .with_span(span(file, 4, 5));
    let expected = "internal compiler error: every call has a signature (in lower)
 --> b.iona:2:3
  |
  callee `f` has no entry
  second line
  = note: this is a bug in the Iona compiler; please report it at https://github.com/BurntChromium/linear-iona/issues
";
    assert_eq!(render_bug(&bug, &map, &plain()), expected);
}

#[test]
fn bug_without_a_location() {
    let map = SourceMap::new();
    let bug = Bug::new(Phase::Emit, "the stack is balanced", "2 values left over");
    let expected = "internal compiler error: the stack is balanced (in emit)
  2 values left over
  = note: this is a bug in the Iona compiler; please report it at https://github.com/BurntChromium/linear-iona/issues
";
    assert_eq!(render_bug(&bug, &map, &plain()), expected);
}

#[test]
fn output_never_ends_in_spaces_and_has_one_final_newline() {
    let mut map = SourceMap::new();
    let file = map.add("s.iona", "x   \n").unwrap();
    let diagnostic = Diagnostic::new(Code::SyntaxError, "trailing  ")
        .with_primary(span(file, 1, 4), "   ")
        .with_note("note  ");
    let out = render(&diagnostic, &map, &plain());
    assert!(out.ends_with('\n') && !out.ends_with("\n\n"));
    for line in out.lines() {
        assert_eq!(line, line.trim_end(), "trailing spaces in {line:?}");
    }
}

#[test]
fn fix_on_a_line_too_long_to_show_shows_only_its_title() {
    let mut map = SourceMap::new();
    let file = map
        .add("long.iona", format!("{}\n", "a".repeat(200)))
        .unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "m")
        .with_fix(Fix::new("rewrite", Applicability::Safe).with_edit(span(file, 0, 1), "b"));
    let expected = "error[unknown-name]: m\nhelp: rewrite\n";
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn fix_on_a_line_of_the_maximum_width_is_shown() {
    let mut map = SourceMap::new();
    let file = map
        .add("max.iona", format!("{}\n", "a".repeat(160)))
        .unwrap();
    let diagnostic = Diagnostic::new(Code::UnknownName, "m")
        .with_fix(Fix::new("rewrite", Applicability::Safe).with_edit(span(file, 0, 1), "b"));
    let expected = format!(
        "error[unknown-name]: m\nhelp: rewrite\n  |\n1 | b{}\n",
        "a".repeat(159)
    );
    assert_eq!(render(&diagnostic, &map, &plain()), expected);
}

#[test]
fn bidi_formatting_characters_are_replaced() {
    let mut map = SourceMap::new();
    let file = map.add("b.iona", "a\u{202e}b\u{2069}c\n").unwrap();
    let diagnostic =
        Diagnostic::new(Code::UnknownName, "x\u{2066}y").with_primary(span(file, 0, 1), "z");
    let text = render(&diagnostic, &map, &plain());
    assert!(text.contains("x\u{fffd}y"), "{text}");
    assert!(text.contains("a\u{fffd}b\u{fffd}c"), "{text}");
}
