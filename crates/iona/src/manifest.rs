//! Static manifest reader for `manifest.iona` files.
//!
//! Grants are literal data read without executing any code (so build logic in the same file
//! can never compute, extend, or forward a grant):
//!
//! ```iona
//! grants run {
//!   "file.read[\"examples/read-file/**\"]",
//!   "console.write_line",
//! }
//!
//! grants test {
//!   "console.*",
//! }
//! ```
//!
//! Every atom literal is parsed through [`iona_vm::GrantSet::from_atom_strs`], which delegates to
//! the single shared parser and index normalizer in `iona_base::index`.

use std::path::Path;

use iona_core::Program;
use iona_vm::GrantSet;

/// Parsed grant sections from a `manifest.iona` file.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ManifestGrants {
    pub build: GrantSet,
    pub test: GrantSet,
    pub run: GrantSet,
    pub audit: GrantSet,
}

impl ManifestGrants {
    /// Reads and parses a `manifest.iona` file from disk without executing it.
    pub fn load(path: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("failed to read manifest `{}`: {e}", path.display()))?;
        Self::parse(&text)
    }

    /// Parses `grants {build,test,run,audit} { "..." , ... }` blocks from Iona manifest source.
    /// Other top-level items (such as future build script functions) are skipped without
    /// execution.
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut grants = ManifestGrants::default();
        let bytes = text.as_bytes();
        let mut i = 0usize;
        let mut line = 1usize;

        while i < bytes.len() {
            match bytes[i] {
                b'\n' => {
                    line += 1;
                    i += 1;
                }
                b' ' | b'\t' | b'\r' => i += 1,
                b'/' if bytes.get(i + 1) == Some(&b'/') => {
                    while i < bytes.len() && bytes[i] != b'\n' {
                        i += 1;
                    }
                }
                b'/' if bytes.get(i + 1) == Some(&b'*') => {
                    i += 2;
                    while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                        if bytes[i] == b'\n' {
                            line += 1;
                        }
                        i += 1;
                    }
                    if i + 1 < bytes.len() {
                        i += 2;
                    } else {
                        return Err(format!("line {line}: unterminated block comment"));
                    }
                }
                b'"' => {
                    // Skip top-level string literals outside `grants` blocks.
                    let (_, next_i, next_line) = parse_quoted_string(text, i, line)?;
                    i = next_i;
                    line = next_line;
                }
                c if c.is_ascii_alphabetic() || c == b'_' => {
                    let start = i;
                    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_')
                    {
                        i += 1;
                    }
                    let word = &text[start..i];
                    if word != "grants" {
                        continue;
                    }
                    let (next_i, next_line) = skip_ws_and_comments(bytes, i, line)?;
                    i = next_i;
                    line = next_line;
                    let phase_start = i;
                    while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_')
                    {
                        i += 1;
                    }
                    let phase = &text[phase_start..i];
                    if !matches!(phase, "build" | "test" | "run" | "audit") {
                        return Err(format!(
                            "line {line}: expected grant phase `build`, `test`, `run`, or `audit`, got `{phase}`"
                        ));
                    }
                    let (next_i, next_line) = skip_ws_and_comments(bytes, i, line)?;
                    i = next_i;
                    line = next_line;
                    if bytes.get(i) != Some(&b'{') {
                        return Err(format!("line {line}: expected `{{` after `grants {phase}`"));
                    }
                    i += 1;
                    let (atoms, end_i, end_line) = parse_grant_block(text, i, line)?;
                    i = end_i;
                    line = end_line;
                    let set = GrantSet::from_atom_strs(&atoms)?;
                    match phase {
                        "build" => grants.build = set,
                        "test" => grants.test = set,
                        "run" => grants.run = set,
                        "audit" => grants.audit = set,
                        _ => {}
                    }
                }
                _ => i += 1,
            }
        }
        Ok(grants)
    }
}

/// Checks whether a program's `main` entry point is allowed to load under `grants`.
/// Indexed atoms must match strictly; unindexed atoms are allowed to load if at least one grant
/// covers `(resource, op)` (and `SandboxedHostBackend` enforces index bounds at runtime).
pub fn check_entry_grants(program: &Program, grants: &GrantSet) -> Vec<String> {
    let Some(main_id) = program.main else {
        return Vec::new();
    };
    check_def_grants(program, main_id, grants)
}

/// Checks whether a program's test definitions are allowed to load under `grants`.
/// Returns ungranted effect atoms (deduplicated, in encounter order).
pub fn check_tests_grants(program: &Program, grants: &GrantSet, entry_only: bool) -> Vec<String> {
    let mut missing = Vec::new();
    for case in &program.tests {
        if entry_only && !case.entry {
            continue;
        }
        for atom in check_def_grants(program, case.def, grants) {
            if !missing.contains(&atom) {
                missing.push(atom);
            }
        }
    }
    missing
}

/// Looks for a `manifest.iona` file in the same directory as `source_path`.
pub fn find_sibling(source_path: &Path) -> Option<std::path::PathBuf> {
    let candidate = source_path.parent()?.join("manifest.iona");
    candidate.is_file().then_some(candidate)
}

fn check_def_grants(program: &Program, def: iona_core::DefId, grants: &GrantSet) -> Vec<String> {
    let row = &program.defs[def.index()].effects.row;
    let mut missing = Vec::new();
    for &atom_id in row.atoms() {
        let atom = &program.atoms[atom_id.index()];
        let resource = program.symbols[atom.resource.index()].as_str();
        let op = atom.op.map(|s| program.symbols[s.index()].as_str());
        let index = atom.index.as_deref();
        if !grants.covers_atom_load(resource, op, index) {
            missing.push(atom.show(&program.symbols));
        }
    }
    missing
}

fn skip_ws_and_comments(
    bytes: &[u8],
    mut i: usize,
    mut line: usize,
) -> Result<(usize, usize), String> {
    while i < bytes.len() {
        match bytes[i] {
            b'\n' => {
                line += 1;
                i += 1;
            }
            b' ' | b'\t' | b'\r' => i += 1,
            b'/' if bytes.get(i + 1) == Some(&b'/') => {
                while i < bytes.len() && bytes[i] != b'\n' {
                    i += 1;
                }
            }
            b'/' if bytes.get(i + 1) == Some(&b'*') => {
                i += 2;
                while i + 1 < bytes.len() && !(bytes[i] == b'*' && bytes[i + 1] == b'/') {
                    if bytes[i] == b'\n' {
                        line += 1;
                    }
                    i += 1;
                }
                if i + 1 < bytes.len() {
                    i += 2;
                } else {
                    return Err(format!("line {line}: unterminated block comment"));
                }
            }
            _ => break,
        }
    }
    Ok((i, line))
}

fn parse_grant_block(
    text: &str,
    mut i: usize,
    mut line: usize,
) -> Result<(Vec<String>, usize, usize), String> {
    let bytes = text.as_bytes();
    let mut items = Vec::new();
    loop {
        let (next_i, next_line) = skip_ws_and_comments(bytes, i, line)?;
        i = next_i;
        line = next_line;
        let Some(&b) = bytes.get(i) else {
            return Err(format!("line {line}: unclosed `grants` block"));
        };
        match b {
            b'}' => return Ok((items, i + 1, line)),
            b',' => i += 1,
            b'"' => {
                let (val, next_i, next_line) = parse_quoted_string(text, i, line)?;
                items.push(val);
                i = next_i;
                line = next_line;
            }
            other => {
                return Err(format!(
                    "line {line}: expected quoted ROI atom or `}}` in `grants` block, got `{}`",
                    other as char
                ));
            }
        }
    }
}

fn parse_quoted_string(
    text: &str,
    start: usize,
    mut line: usize,
) -> Result<(String, usize, usize), String> {
    let mut val = String::new();
    let mut chars = text[start + 1..].char_indices();
    while let Some((offset, ch)) = chars.next() {
        match ch {
            '\\' => {
                let Some((_, esc)) = chars.next() else {
                    return Err(format!("line {line}: trailing escape in string"));
                };
                match esc {
                    '"' => val.push('"'),
                    '\\' => val.push('\\'),
                    'n' => val.push('\n'),
                    't' => val.push('\t'),
                    other => val.push(other),
                }
            }
            '"' => return Ok((val, start + 1 + offset + 1, line)),
            '\n' => {
                line += 1;
                val.push(ch);
            }
            other => val.push(other),
        }
    }
    Err(format!("line {line}: unterminated string in manifest"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_iona_manifest_grant_blocks() {
        let src = r#"
// Example package manifest.
grants run {
  "file.read[\"examples/read-file/**\"]",
  "console.write_line", // trailing comment
}

grants test {
  "console.*",
}

// Non-grant build script items are skipped without execution.
pub fn describe () -> String = "demo"
"#;
        let parsed = ManifestGrants::parse(src).unwrap();
        assert!(
            parsed
                .run
                .allows("file", "read", Some("examples/read-file/hello.txt"))
        );
        assert!(
            !parsed
                .run
                .allows("file", "read", Some("examples/other/secret.txt"))
        );
        assert!(
            !parsed
                .run
                .allows("file", "write", Some("examples/read-file/a.txt"))
        );
        assert!(parsed.run.allows("console", "write_line", None));
        assert!(!parsed.run.allows("console", "read_line", None));
        assert!(parsed.test.allows("console", "read_line", None));
        assert!(parsed.run.covers_atom_load("file", Some("read"), None));
        assert!(!parsed.run.covers_atom_load("file", Some("write"), None));
        assert!(!parsed.build.allows("console", "write_line", None));
    }
}
