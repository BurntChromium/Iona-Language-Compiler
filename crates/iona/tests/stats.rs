//! The heap's counters of a run: what the driver reports for `iona run --stats`. The counters
//! count what the run did, and they do not change the run's value.

use iona::pipeline::{Ran, load_program, run_main};
use iona_base::SourceMap;
use iona_vm::Limits;

/// Runs a surface program, as `iona run` does, and returns its printed value and the heap's
/// counters. `name` keeps the temporary directory of each test apart from the others.
fn run(name: &str, text: &str) -> (String, iona_vm::HeapStats) {
    let dir = std::env::temp_dir().join(format!("iona-stats-{}-{name}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a writable temporary directory");
    let path = dir.join("stats.iona");
    std::fs::write(&path, text).expect("the program is written");
    let mut map = SourceMap::new();
    let read = load_program(&mut map, &path).expect("the file reads");
    let _ = std::fs::remove_dir_all(&dir);
    assert!(read.diagnostics.is_empty() && read.bugs.is_empty());
    match run_main(&read.program, &map, &Limits::default()) {
        Ok(Ran::Value { text, run }) => (text, run.heap),
        _ => panic!("the program runs to a value"),
    }
}

#[test]
fn a_program_with_no_allocation_reports_none() {
    let (value, heap) = run("no_allocation", "fn main () -> Int = 1 + 2\n");
    assert_eq!(value, "3");
    assert_eq!(heap.allocations, 0);
    assert_eq!(heap.peak_objects, 0);
    assert_eq!(heap.peak_bytes, 0);
}

#[test]
fn a_built_tree_is_live_at_once_and_counted() {
    // A tree of depth 3 has seven `Node`s and eight `Leaf`s, each allocated, and all of them are
    // live until the fold, so the peak holds at least the seven nodes.
    let text = "type Tree { | Leaf | Node Tree Int Tree }\n\
         partial fn build (d : Int) -> Tree = if d == 0 { Leaf } else { Node (build (d - 1)) d (build (d - 1)) }\n\
         fn total (t : Tree) -> Int = match t {\n  | Leaf -> 0\n  | Node l v r -> total l + v + total r\n}\n\
         partial fn main () -> Int = total (build 3)\n";
    let (value, heap) = run("built_tree", text);
    // Each node's value is its depth: 3 + 2 * 2 + 4 * 1.
    assert_eq!(value, "11");
    assert!(heap.allocations >= 7, "{heap:?}");
    assert!(heap.peak_objects >= 7 && heap.peak_objects as u64 <= heap.allocations);
    assert!(heap.peak_bytes <= heap.allocated_bytes);
    assert!(heap.peak_bytes > 0);
}
