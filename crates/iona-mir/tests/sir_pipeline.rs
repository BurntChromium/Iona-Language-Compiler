//! SIR end to end, on the corpus files and on hand-written long lists. Each file under
//! `tests/sir/` states its expectations as comments: `# expect: v...` for the entry's results,
//! `# expect-fault: NAME` or `# expect-stop: NAME` for a run that faults or stops, and
//! `# expect-leaks: N` for the objects live at exit (0 unless the file says otherwise), and
//! `# frames: N` for a frame limit below the default, for a file whose depth is about that limit.

mod sir_support;

use std::fs;
use std::path::{Path, PathBuf};

use iona_mir::print;
use iona_vm::{Limits, Outcome};
use sir_support::{expectations, run_sir, run_sir_with};

/// Checks one file: it must give the stated outcome, and leave no objects behind.
fn check(path: &Path) -> Result<(), String> {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let expect = expectations(&src)?;
    let entry = expect.entry.clone().unwrap_or_else(|| "main".to_owned());
    // A file may give a smaller frame limit, so that a deep structure stays deeper than it at a
    // size that is quick to run.
    let limits = Limits {
        frames: expect.frames.unwrap_or(Limits::default().frames),
        ..Limits::default()
    };
    let run = run_sir_with(&src, &entry, &expect.args, &limits)?;
    match &run.outcome {
        Outcome::Returned(values) => {
            if expect.fault.is_some() || expect.stop.is_some() {
                return Err(format!("expected a fault or a stop, got {values:?}"));
            }
            match &expect.results {
                Some(want) => {
                    let want_tagged: Vec<u64> = want
                        .iter()
                        .map(|&v| {
                            iona_bc::eval::tag_i63(v as i64)
                                .expect("corpus expectation fits in i63")
                        })
                        .collect();
                    if &want_tagged != values {
                        return Err(format!("expected {want_tagged:?}, got {values:?}"));
                    }
                }
                None => return Err(format!("returned {values:?}, but no expectation is stated")),
            }
        }
        other => return Err(format!("expected a return, got {other:?}")),
    }
    let leaks = run.leaks.len();
    if let Some(want) = expect.leaks {
        if want != leaks {
            return Err(format!("expected {want} leaks, got {:?}", run.leaks));
        }
    } else if leaks != 0 {
        return Err(format!("{leaks} objects are live at exit: {:?}", run.leaks));
    }
    Ok(())
}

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
fn corpus_runs_end_to_end_without_leaks() {
    let paths = files("tests/sir");
    assert!(!paths.is_empty(), "the corpus is not empty");
    let mut failures = Vec::new();
    for path in &paths {
        if let Err(message) = check(path) {
            failures.push(format!("{}: {message}", path.display()));
        }
    }
    assert!(
        failures.is_empty(),
        "{} failed:\n{}",
        failures.len(),
        failures.join("\n\n")
    );
}

#[test]
fn mir_text_of_a_built_module_round_trips() {
    let src =
        fs::read_to_string(Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/sir/list_sum.sir"))
            .expect("readable");
    let module = iona_sir::parse(&src).expect("parses");
    let mir = iona_mir::build::build(&module).expect("builds");
    let text = print(&mir);
    let again =
        iona_mir::parse("built.mir", &text).unwrap_or_else(|e| panic!("reparse: {e}\n{text}"));
    assert_eq!(print(&again), text, "MIR printing is stable");
}

/// Builds a list of `n` cells in one local, copies it and drops both. Copy and drop run as loops
/// along the spine, so a long list needs no deep recursion; a fault or a leak fails the test.
fn long_list_source(n: usize) -> String {
    let mut s = String::from(
        "data List = Nil | Cons(head: Int, tail: List)\n\
         fn main() -> Int !{} {\n\
           let acc: List;\n\
           let c: List;\n\
           acc = construct Nil();\n",
    );
    for i in 0..n {
        s.push_str(&format!("  acc = construct Cons({}, move acc);\n", i % 7));
    }
    s.push_str(
        "  c = copy acc;\n  drop acc;\n  drop c;\n  _0 = 1;\n}\n# expect: 1\n# expect-leaks: 0\n",
    );
    s
}

#[test]
fn long_lists_copy_and_drop_without_recursion() {
    for n in [10, 1000, 4000] {
        let src = long_list_source(n);
        let run = run_sir(&src, "main", &[]).unwrap_or_else(|e| panic!("{n} cells: {e}"));
        assert_eq!(
            run.outcome,
            Outcome::Returned(vec![iona_bc::eval::tag_i63(1).unwrap()]),
            "{n} cells"
        );
        assert!(run.leaks.is_empty(), "{n} cells leak: {:?}", run.leaks);
    }
}
