//! SIR text: every corpus file parses, prints, reparses to the same text, and verifies.

use std::fs;
use std::path::{Path, PathBuf};

fn files(dir: &str) -> Vec<PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join(dir);
    let mut out: Vec<PathBuf> = fs::read_dir(&dir)
        .expect("the directory exists")
        .map(|e| e.expect("an entry").path())
        .filter(|p| p.extension().is_some_and(|e| e == "sir"))
        .collect();
    out.sort();
    out
}

#[test]
fn corpus_round_trips_and_verifies() {
    let paths = files("tests/corpus");
    assert!(!paths.is_empty(), "the corpus is not empty");
    for path in paths {
        let src = fs::read_to_string(&path).expect("readable");
        let module =
            iona_sir::parse(&src).unwrap_or_else(|e| panic!("{}: parse: {e}", path.display()));
        let printed = iona_sir::print(&module);
        let again = iona_sir::parse(&printed)
            .unwrap_or_else(|e| panic!("{}: reparse: {e}\n{printed}", path.display()));
        assert_eq!(
            iona_sir::print(&again),
            printed,
            "{}: printing is not stable",
            path.display()
        );
        if let Err(e) = iona_sir::verify(&module) {
            panic!("{}: verify: {e}", path.display());
        }
    }
}
