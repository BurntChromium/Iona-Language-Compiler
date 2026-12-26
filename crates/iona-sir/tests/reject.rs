//! SIR rejections: each file states the error class it must get, and each class of the verifier
//! has a file. `# expect-error: parse` means the parser must refuse the text.

use std::fs;
use std::path::Path;

#[test]
fn every_rejection_gets_its_stated_class() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/reject");
    let mut files: Vec<_> = fs::read_dir(&dir)
        .expect("the directory exists")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "sir"))
        .collect();
    files.sort();
    assert!(!files.is_empty());
    let mut failures = Vec::new();
    for path in &files {
        let src = fs::read_to_string(path).expect("readable");
        let want = src
            .lines()
            .find_map(|l| l.strip_prefix("# expect-error: "))
            .unwrap_or_else(|| panic!("{}: no expect-error line", path.display()))
            .trim()
            .to_owned();
        let got = match iona_sir::parse(&src) {
            Err(e) => {
                if want == "parse" {
                    continue;
                }
                failures.push(format!("{}: parse failed: {e}", path.display()));
                continue;
            }
            Ok(module) => match iona_sir::verify(&module) {
                Ok(()) => "accepted".to_owned(),
                Err(e) => e.code.name().to_owned(),
            },
        };
        if want == "parse" {
            failures.push(format!(
                "{}: expected a parse error, got {got}",
                path.display()
            ));
        } else if got != want {
            failures.push(format!("{}: expected {want}, got {got}", path.display()));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
