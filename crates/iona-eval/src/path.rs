//! Paths into values, hash-consed so that a path is a small integer.
//!
//! A path is the chain of steps from a root local into a value. Each node of the chain is
//! interned by its parent and its step, so extending a path is one hash lookup, and two equal
//! paths share one id. A [`Place`](crate::value::Place) holds an id, which keeps references
//! `Copy` and cheap to pass around.
//!
//! Walking a path to the value it names takes time proportional to its depth. That cost is
//! inherent in the model: a reference names its place by the path from a root, so reaching it
//! means following each step. The walk collects the steps into one scratch buffer that is
//! reused, and the table holds no reference-counted chain, so dropping a path is never
//! recursive. Nodes are never freed: the table grows with the number of distinct paths the run
//! creates, which is the cost of sharing them.

use std::cell::RefCell;
use std::collections::HashMap;

use iona_core::DefId;

/// One step of a path from a root local into a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Step {
    /// The field at this index of a record.
    Field(u32),
    /// The field at this index of a constructor's payload. Walking it fails if the value is
    /// now a different constructor, which is how a reference into a changed variant is caught.
    Payload { ctor: DefId, index: u32 },
}

/// A node of the path table: the empty path, or a step below a parent.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PathId(u32);

/// The empty path, which names the root local itself.
pub const ROOT: PathId = PathId(0);

/// The interned paths of one run.
#[derive(Debug)]
pub struct Paths {
    /// Node `i` is the path `parents[i].0` extended by `parents[i].1`. Node 0 is the root and
    /// its entry is never read.
    parents: Vec<(PathId, Step)>,
    index: HashMap<(PathId, Step), PathId>,
    /// The steps of the path being walked, root first. Reused across walks.
    scratch: RefCell<Vec<Step>>,
}

impl Default for Paths {
    fn default() -> Paths {
        Paths {
            parents: vec![(ROOT, Step::Field(0))],
            index: HashMap::new(),
            scratch: RefCell::new(Vec::new()),
        }
    }
}

impl Paths {
    /// The path `parent` extended by `step`. Equal extensions give equal ids.
    pub fn extend(&mut self, parent: PathId, step: Step) -> PathId {
        if let Some(&id) = self.index.get(&(parent, step)) {
            return id;
        }
        let id = PathId(self.parents.len() as u32);
        self.parents.push((parent, step));
        self.index.insert((parent, step), id);
        id
    }

    /// Calls `f` with the steps of `path`, root first. `f` must not walk a path itself.
    pub fn walk<T>(&self, path: PathId, f: impl FnOnce(&[Step]) -> T) -> T {
        let mut scratch = self.scratch.borrow_mut();
        scratch.clear();
        let mut at = path;
        while at != ROOT {
            let (parent, step) = self.parents[at.0 as usize];
            scratch.push(step);
            at = parent;
        }
        scratch.reverse();
        f(&scratch)
    }
}
