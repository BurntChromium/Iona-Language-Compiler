//! Minimal zero-dependency manifest parser for ROI grants (`iona.toml`).
//!
//! Supports the four phase sections from the specification:
//!
//! ```toml
//! [grants.run]
//! allow = ["file.read[\"./docs/**\"]", "console.write_line"]
//!
//! [grants.test]
//! allow = ["console.*"]
//! ```
//!
//! Every atom literal is parsed through [`iona_vm::GrantSet::from_atom_strs`], which delegates to
//! the single shared parser and index normalizer in `iona_base::index`.

use std::path::Path;

use iona_core::Program;
use iona_vm::GrantSet;

/// Parsed grant sections from an `iona.toml` manifest.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ManifestGrants {
    pub build: GrantSet,
    pub test: GrantSet,
    pub run: GrantSet,
    pub audit: GrantSet,
}

impl ManifestGrants {
    /// Reads and parses a manifest file from disk.
    pub fn load(path: &Path) -> Result<Self, String> {
        let text = std::fs::read_to_string(path)
            .map_err(|e| format!("failed to read manifest `{}`: {e}", path.display()))?;
        Self::parse(&text)
    }

    /// Parses manifest TOML text containing `[grants.{build,test,run,audit}]` sections.
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut grants = ManifestGrants::default();
        let mut section: Option<&str> = None;
        let mut buf: Vec<String> = Vec::new();
        let mut in_array = false;
        let mut current_phase: Option<&str> = None;

        let flush = |grants: &mut ManifestGrants,
                     phase: Option<&str>,
                     items: &mut Vec<String>|
         -> Result<(), String> {
            let Some(p) = phase else {
                items.clear();
                return Ok(());
            };
            let set = GrantSet::from_atom_strs(items)?;
            match p {
                "build" => grants.build = set,
                "test" => grants.test = set,
                "run" => grants.run = set,
                "audit" => grants.audit = set,
                _ => {}
            }
            items.clear();
            Ok(())
        };

        for (lineno, raw_line) in text.lines().enumerate() {
            let line = strip_comment(raw_line).trim();
            if line.is_empty() {
                continue;
            }
            if !in_array && line.starts_with('[') && line.ends_with(']') {
                flush(&mut grants, current_phase.take(), &mut buf)?;
                let header = line[1..line.len() - 1].trim();
                section = match header {
                    "grants.build" => Some("build"),
                    "grants.test" => Some("test"),
                    "grants.run" => Some("run"),
                    "grants.audit" => Some("audit"),
                    _ => None,
                };
                continue;
            }
            let Some(phase) = section else {
                continue;
            };
            let chunk = if in_array {
                line
            } else if let Some((k, v)) = line.split_once('=') {
                if k.trim() != "allow" {
                    continue;
                }
                let v = v.trim();
                let Some(after_open) = v.strip_prefix('[') else {
                    return Err(format!("line {}: expected `[` after `allow =`", lineno + 1));
                };
                current_phase = Some(phase);
                in_array = true;
                after_open
            } else {
                return Err(format!(
                    "line {}: unexpected manifest line `{line}`",
                    lineno + 1
                ));
            };

            let (items, closed) = parse_string_array_chunk(chunk, lineno + 1)?;
            buf.extend(items);
            if closed {
                in_array = false;
                flush(&mut grants, current_phase.take(), &mut buf)?;
            }
        }
        if in_array {
            return Err("unclosed `allow = [...]` array in manifest".to_owned());
        }
        Ok(grants)
    }
}

/// Checks whether a program's `main` entry point is covered by `grants`.
/// Returns a list of ungranted effect atom strings (empty if allowed).
pub fn check_entry_grants(program: &Program, grants: &GrantSet) -> Vec<String> {
    let Some(main_id) = program.main else {
        return Vec::new();
    };
    let row = &program.defs[main_id.index()].effects.row;
    let mut missing = Vec::new();
    for &atom_id in row.atoms() {
        let atom = &program.atoms[atom_id.index()];
        let resource = program.symbols[atom.resource.index()].as_str();
        let op = atom.op.map(|s| program.symbols[s.index()].as_str());
        let index = atom.index.as_deref();
        if !grants.covers_atom(resource, op, index) {
            missing.push(atom.show(&program.symbols));
        }
    }
    missing
}

/// Strips a `#` comment outside double-quoted strings.
fn strip_comment(line: &str) -> &str {
    let mut in_str = false;
    let mut escaped = false;
    for (idx, ch) in line.char_indices() {
        if escaped {
            escaped = false;
            continue;
        }
        if ch == '\\' && in_str {
            escaped = true;
            continue;
        }
        if ch == '"' {
            in_str = !in_str;
            continue;
        }
        if ch == '#' && !in_str {
            return &line[..idx];
        }
    }
    line
}

/// Parses quoted strings from a slice of a TOML array line, returning `(items, saw_closing_bracket)`.
fn parse_string_array_chunk(chunk: &str, lineno: usize) -> Result<(Vec<String>, bool), String> {
    let mut items = Vec::new();
    let mut chars = chunk.chars().peekable();
    let mut closed = false;
    while let Some(ch) = chars.next() {
        match ch {
            ' ' | '\t' | ',' => continue,
            ']' => {
                closed = true;
                break;
            }
            '"' => {
                let mut val = String::new();
                let mut ended = false;
                while let Some(c) = chars.next() {
                    match c {
                        '\\' => {
                            let Some(esc) = chars.next() else {
                                return Err(format!("line {lineno}: trailing escape in string"));
                            };
                            match esc {
                                '"' => val.push('"'),
                                '\\' => val.push('\\'),
                                'n' => val.push('\n'),
                                't' => val.push('\t'),
                                other => val.push(other),
                            }
                        }
                        '"' => {
                            ended = true;
                            break;
                        }
                        other => val.push(other),
                    }
                }
                if !ended {
                    return Err(format!("line {lineno}: unterminated string in grant array"));
                }
                items.push(val);
            }
            other => {
                return Err(format!(
                    "line {lineno}: unexpected character `{other}` in grant array"
                ));
            }
        }
    }
    Ok((items, closed))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_manifest_grant_sections() {
        let toml = r#"
[package]
name = "demo"

[grants.run]
allow = [
  "file.read[\"./docs/**\"]",
  "console.write_line", # trailing comment
]

[grants.test]
allow = ["console.*"]
"#;
        let parsed = ManifestGrants::parse(toml).unwrap();
        assert!(parsed.run.allows("file", "read", Some("./docs/guide.md")));
        assert!(!parsed.run.allows("file", "write", Some("./docs/guide.md")));
        assert!(parsed.run.allows("console", "write_line", None));
        assert!(!parsed.run.allows("console", "read_line", None));
        assert!(parsed.test.allows("console", "read_line", None));
        assert!(!parsed.build.allows("console", "write_line", None));
    }
}
