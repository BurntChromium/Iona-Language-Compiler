//! Tests of line and column positions.

use iona_base::{LineCol, SourceMap};

#[test]
fn positions_in_a_crlf_file() {
    let mut map = SourceMap::new();
    let file = map.add("c.iona", "a\r\nb").unwrap();
    assert_eq!(map.line_col(file, 1), LineCol { line: 1, column: 2 });
    // The carriage return is a character, and the newline begins line 2.
    assert_eq!(map.line_col(file, 2), LineCol { line: 1, column: 3 });
    assert_eq!(map.line_col(file, 3), LineCol { line: 2, column: 1 });
    assert_eq!(map.line_col(file, 4), LineCol { line: 2, column: 2 });
}

#[test]
fn a_very_long_line_gives_the_same_positions_as_a_short_one() {
    let mut map = SourceMap::new();
    // A single line of 50 000 three-byte characters followed by `x`.
    let text = format!("{}x", "日".repeat(50_000));
    let file = map.add("long.iona", text).unwrap();
    let x = 150_000;
    assert_eq!(
        map.line_col(file, x),
        LineCol {
            line: 1,
            column: 50_001
        }
    );
    assert_eq!(
        map.line_col(file, x + 1),
        LineCol {
            line: 1,
            column: 50_002
        }
    );
    // Inside the first character rounds down to column 1.
    assert_eq!(map.line_col(file, 1), LineCol { line: 1, column: 1 });
    // Far past the end clamps to the end.
    assert_eq!(
        map.line_col(file, u32::MAX),
        LineCol {
            line: 1,
            column: 50_002
        }
    );
}
