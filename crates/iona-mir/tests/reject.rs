//! Verifier rejection tests: every file in `tests/reject/` must parse, and must fail to verify
//! with the stated class of error at the stated line.
//!
//! The expectations are comments:
//!
//! - `# reject: CLASS` the error class, as [`iona_mir::Code::name`] names it
//! - `# at: TEXT` the error's span starts on the line that contains `TEXT`

use std::fs;
use std::path::PathBuf;

use iona_mir::{parse, verify};

fn line_of(src: &str, offset: u32) -> usize {
    src[..offset as usize].matches('\n').count() + 1
}

#[test]
fn rejects_with_class_and_line() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/reject");
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("the reject directory exists")
        .map(|e| e.expect("a readable entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "mir"))
        .collect();
    files.sort();
    assert!(!files.is_empty(), "the reject corpus is not empty");

    let mut failures = Vec::new();
    for path in &files {
        let src = fs::read_to_string(path).expect("readable");
        let file = path.file_name().unwrap().to_string_lossy().into_owned();
        let mut class = None;
        let mut marker = None;
        for line in src.lines() {
            if let Some(c) = line.strip_prefix("# reject:") {
                class = Some(c.trim().to_owned());
            } else if let Some(m) = line.strip_prefix("# at:") {
                marker = Some(m.trim().to_owned());
            }
        }
        let (Some(class), Some(marker)) = (class, marker) else {
            failures.push(format!("{file}: missing `# reject:` or `# at:`"));
            continue;
        };
        let module = match parse(&file, &src) {
            Ok(m) => m,
            Err(e) => {
                failures.push(format!("{file}: does not parse: {e}"));
                continue;
            }
        };
        let Err(error) = verify(module) else {
            failures.push(format!("{file}: verifies, but `{class}` is expected"));
            continue;
        };
        if error.code.name() != class {
            failures.push(format!(
                "{file}: expected `{class}`, got `{}`: {error}",
                error.code.name()
            ));
            continue;
        }
        let want_line = src
            .lines()
            .position(|l| !l.starts_with('#') && l.contains(&marker))
            .map(|i| i + 1);
        let got_line = error.offset.map(|o| line_of(&src, o));
        if got_line != want_line {
            failures.push(format!(
                "{file}: `{class}` points at line {got_line:?}, expected line {want_line:?} ({marker})"
            ));
        }
    }
    assert!(
        failures.is_empty(),
        "{} failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
}
