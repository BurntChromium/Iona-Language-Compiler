//! Source files and the byte offsets within them.
//!
//! A [`SourceMap`] owns the text of every file. When a file is added it precomputes the start
//! of each line, the first non-blank byte of each line, and a character count every
//! `CHECKPOINT` bytes. Those tables make a byte offset map to a line and a character column in
//! time bounded by the checkpoint interval, whatever the length of the line.

use std::fmt;

/// Bytes between character-count checkpoints.
const CHECKPOINT: usize = 128;

/// Identifies a file in one [`SourceMap`]. Only the map creates these.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FileId(u32);

/// Byte offsets into one file, half open: `start..end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

/// A 1-based line and a 1-based column counted in characters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LineCol {
    pub line: u32,
    pub column: u32,
}

/// Why a file could not be added to a [`SourceMap`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SourceError {
    /// The text is longer than `u32::MAX` bytes, so its offsets do not fit in a [`Span`].
    TooLarge { path: String, len: usize },
    /// The map already holds as many files as a [`FileId`] can name.
    TooManyFiles,
}

impl fmt::Display for SourceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            SourceError::TooLarge { path, len } => write!(
                f,
                "`{path}` is {len} bytes, more than the {} bytes a span can address",
                u32::MAX
            ),
            SourceError::TooManyFiles => write!(f, "too many source files"),
        }
    }
}

impl std::error::Error for SourceError {}

/// The text of every source file a compilation reads.
#[derive(Debug, Default)]
pub struct SourceMap {
    files: Vec<SourceFile>,
}

impl SourceMap {
    /// An empty map.
    pub fn new() -> Self {
        Self::default()
    }

    /// Adds a file and returns its id. `path` is kept as given, for display.
    pub fn add(
        &mut self,
        path: impl Into<String>,
        text: impl Into<String>,
    ) -> Result<FileId, SourceError> {
        let path = path.into();
        let text = text.into();
        if text.len() > u32::MAX as usize {
            return Err(SourceError::TooLarge {
                path,
                len: text.len(),
            });
        }
        let index = u32::try_from(self.files.len()).map_err(|_| SourceError::TooManyFiles)?;
        self.files.push(SourceFile::new(path, text));
        Ok(FileId(index))
    }

    /// The path the file was added with.
    ///
    /// # Panics
    ///
    /// Panics if `file` came from another map.
    pub fn path(&self, file: FileId) -> &str {
        self.get(file).path()
    }

    /// The text of the file.
    ///
    /// # Panics
    ///
    /// Panics if `file` came from another map.
    pub fn text(&self, file: FileId) -> &str {
        self.get(file).text()
    }

    /// The 1-based line and character column of a byte offset.
    ///
    /// An offset inside a multi-byte character rounds down to the start of that character. An
    /// offset past the end of the file is treated as the end of the file.
    ///
    /// # Panics
    ///
    /// Panics if `file` came from another map.
    pub fn line_col(&self, file: FileId, offset: u32) -> LineCol {
        let source = self.get(file);
        let byte = source.floor_boundary(offset as usize);
        let line = source.line_index(byte);
        LineCol {
            line: line as u32 + 1,
            column: source.col(line, byte) as u32 + 1,
        }
    }

    pub(crate) fn get(&self, file: FileId) -> &SourceFile {
        &self.files[file.0 as usize]
    }
}

/// One file with its line and character tables.
#[derive(Debug)]
pub(crate) struct SourceFile {
    path: String,
    text: String,
    /// The byte offset where each line begins. Line 0 begins at 0, and each newline starts the
    /// next line, so text that ends in a newline ends with an empty line.
    line_starts: Vec<u32>,
    /// For each line, the byte offset of its first character that is not a space or a tab, or
    /// the end of its content when it has none.
    first_non_blank: Vec<u32>,
    /// `starts_before[k]` is the number of characters that begin before byte `k * CHECKPOINT`.
    starts_before: Vec<u32>,
    /// The number of characters in the whole text.
    char_count: u32,
}

impl SourceFile {
    fn new(path: String, text: String) -> SourceFile {
        let bytes = text.as_bytes();
        let mut line_starts = vec![0];
        let mut starts_before = Vec::with_capacity(bytes.len() / CHECKPOINT + 1);
        let mut chars = 0u32;
        for (index, &byte) in bytes.iter().enumerate() {
            if index.is_multiple_of(CHECKPOINT) {
                starts_before.push(chars);
            }
            if byte == b'\n' {
                line_starts.push(index as u32 + 1);
            }
            if is_char_start(byte) {
                chars += 1;
            }
        }
        if bytes.len().is_multiple_of(CHECKPOINT) {
            starts_before.push(chars);
        }

        let mut file = SourceFile {
            path,
            text,
            line_starts,
            first_non_blank: Vec::new(),
            starts_before,
            char_count: chars,
        };
        file.first_non_blank = (0..file.line_starts.len())
            .map(|line| file.scan_first_non_blank(line) as u32)
            .collect();
        file
    }

    pub(crate) fn path(&self) -> &str {
        &self.path
    }

    pub(crate) fn text(&self) -> &str {
        &self.text
    }

    fn len(&self) -> usize {
        self.text.len()
    }

    /// The byte offset where a line begins.
    pub(crate) fn line_start(&self, line: usize) -> usize {
        self.line_starts[line] as usize
    }

    /// The index of the line that contains a byte offset. The offset must not be past the end.
    pub(crate) fn line_index(&self, byte: usize) -> usize {
        self.line_starts
            .partition_point(|&start| start as usize <= byte)
            - 1
    }

    /// The end of a line's bytes: the offset of its newline, or the end of the text.
    pub(crate) fn line_end(&self, line: usize) -> usize {
        match self.line_starts.get(line + 1) {
            Some(&next) => next as usize - 1,
            None => self.len(),
        }
    }

    /// The end of a line's content: before its newline and before a carriage return that
    /// precedes the newline.
    pub(crate) fn content_end(&self, line: usize) -> usize {
        let start = self.line_start(line);
        let end = self.line_end(line);
        if end > start && self.text.as_bytes()[end - 1] == b'\r' {
            end - 1
        } else {
            end
        }
    }

    fn scan_first_non_blank(&self, line: usize) -> usize {
        let bytes = self.text.as_bytes();
        let end = self.content_end(line);
        let mut index = self.line_start(line);
        while index < end && matches!(bytes[index], b' ' | b'\t') {
            index += 1;
        }
        index
    }

    /// The byte offset of the first non-blank character of a line.
    pub(crate) fn first_non_blank(&self, line: usize) -> usize {
        self.first_non_blank[line] as usize
    }

    /// The number of characters that begin before a byte offset. At a character boundary this
    /// is the index of the character that starts there.
    fn char_index(&self, byte: usize) -> usize {
        let block = byte / CHECKPOINT;
        let tail = &self.text.as_bytes()[block * CHECKPOINT..byte];
        self.starts_before[block] as usize + tail.iter().filter(|&&b| is_char_start(b)).count()
    }

    /// The byte offset of the character with the given index, or the end of the text when the
    /// index is past the last character.
    fn byte_of_char(&self, index: usize) -> usize {
        if index >= self.char_count as usize {
            return self.len();
        }
        // The last checkpoint whose count does not exceed `index` begins at or before the
        // character, and the next one begins after it, so the scan stays within one block.
        let block = self
            .starts_before
            .partition_point(|&count| count as usize <= index)
            - 1;
        let bytes = self.text.as_bytes();
        let mut seen = self.starts_before[block] as usize;
        let mut byte = block * CHECKPOINT;
        loop {
            if is_char_start(bytes[byte]) {
                if seen == index {
                    return byte;
                }
                seen += 1;
            }
            byte += 1;
        }
    }

    /// Rounds a byte offset down to a character boundary, clamping it to the text.
    pub(crate) fn floor_boundary(&self, byte: usize) -> usize {
        let bytes = self.text.as_bytes();
        let mut byte = byte.min(self.len());
        while byte < self.len() && !is_char_start(bytes[byte]) {
            byte -= 1;
        }
        byte
    }

    /// A span's offsets, rounded down to character boundaries, clamped to the text, with the
    /// end never before the start.
    pub(crate) fn clamp(&self, start: u32, end: u32) -> (usize, usize) {
        let start = self.floor_boundary(start as usize);
        let end = self.floor_boundary(end as usize).max(start);
        (start, end)
    }

    /// The character column of a byte offset on a line, counted from 0.
    pub(crate) fn col(&self, line: usize, byte: usize) -> usize {
        self.char_index(byte) - self.char_index(self.line_start(line))
    }

    /// The number of characters in a line's content.
    pub(crate) fn line_len(&self, line: usize) -> usize {
        self.col(line, self.content_end(line))
    }

    /// The text of a line between two character columns, which must lie within the line.
    pub(crate) fn line_slice(&self, line: usize, from: usize, to: usize) -> &str {
        let base = self.char_index(self.line_start(line));
        let start = self.byte_of_char(base + from);
        let end = self.byte_of_char(base + to);
        &self.text[start..end]
    }
}

fn is_char_start(byte: u8) -> bool {
    byte & 0xC0 != 0x80
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checkpoints_agree_with_a_naive_count() {
        // Multi-byte characters of several widths, so checkpoints fall inside characters.
        let unit = "aé日😀\n";
        let text: String = unit.repeat(300);
        let mut map = SourceMap::new();
        let file = map.add("t", text.clone()).unwrap();
        let mut line = 1;
        let mut column = 1;
        for (offset, c) in text.char_indices() {
            let got = map.line_col(file, offset as u32);
            assert_eq!((got.line, got.column), (line, column), "offset {offset}");
            if c == '\n' {
                line += 1;
                column = 1;
            } else {
                column += 1;
            }
        }
    }

    #[test]
    fn offset_inside_a_character_rounds_down() {
        let mut map = SourceMap::new();
        let file = map.add("t", "a日b").unwrap();
        // '日' occupies bytes 1..4; bytes 2 and 3 are inside it.
        assert_eq!(map.line_col(file, 2), LineCol { line: 1, column: 2 });
        assert_eq!(map.line_col(file, 3), LineCol { line: 1, column: 2 });
        assert_eq!(map.line_col(file, 4), LineCol { line: 1, column: 3 });
    }

    #[test]
    fn offset_past_the_end_clamps() {
        let mut map = SourceMap::new();
        let file = map.add("t", "ab\ncd").unwrap();
        assert_eq!(map.line_col(file, 99), LineCol { line: 2, column: 3 });
    }

    #[test]
    fn text_ending_in_newline_has_an_empty_last_line() {
        let mut map = SourceMap::new();
        let file = map.add("t", "ab\n").unwrap();
        assert_eq!(map.line_col(file, 2), LineCol { line: 1, column: 3 });
        assert_eq!(map.line_col(file, 3), LineCol { line: 2, column: 1 });
    }

    #[test]
    fn empty_file_has_one_position() {
        let mut map = SourceMap::new();
        let file = map.add("t", "").unwrap();
        assert_eq!(map.line_col(file, 0), LineCol { line: 1, column: 1 });
    }

    #[test]
    fn files_keep_their_own_paths_and_text() {
        let mut map = SourceMap::new();
        let a = map.add("a.iona", "one").unwrap();
        let b = map.add("b.iona", "two").unwrap();
        assert_ne!(a, b);
        assert_eq!(map.path(b), "b.iona");
        assert_eq!(map.text(a), "one");
    }
}
