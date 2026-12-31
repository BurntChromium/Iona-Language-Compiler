//! The state of one body's ownership check, built directly on V2 `VPath` / `VStep` / `VEntry`.
//!
//! - Active local borrows live in `super::borrow::BorrowTrie` (`O(depth)` conflict checks and rollback).
//! - Reference values carry `Rc<[RefPath]>` (their `VPath` plus creation timestamp) directly.

use std::rc::Rc;

use iona_base::Span;
use iona_core::{Cap, RefMode};

use super::borrow::{BorrowTrie, Uniq, VEntry, VPath, VStep};

/// What ended a local's ownership (for move/drop diagnostics).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CauseKind {
    Moved,
}

/// When, where, and why a local became dead.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cause {
    pub time: u32,
    pub span: Span,
    pub kind: CauseKind,
}

/// The constructor of a step into a buffer's element. The index is a value, so the element stands for
/// the path `[*]` of the buffer.
pub const ELEMENT: u32 = u32::MAX;

/// The constructor of a step from a buffer to its contents, the place a slice borrows.
pub const CONTENTS: u32 = u32::MAX - 1;

/// A reference target path paired with the timestamp when the reference was created.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RefPath {
    pub path: VPath,
    pub time: u32,
}

/// The state of a local.
#[derive(Clone, Debug, PartialEq)]
pub enum Entry {
    Owned,
    Ref {
        mode: RefMode,
        paths: Rc<[RefPath]>,
        span: Span,
    },
    /// The local cannot be used. `None` means the error was already reported, and later uses
    /// are not reported again.
    Dead(Option<Cause>),
}

#[derive(Debug)]
enum Undo {
    Local {
        id: u32,
        old: Option<Entry>,
    },
    ActiveBorrow {
        id: u32,
        old: Vec<(u32, Vec<VStep>, RefMode)>,
    },
}

/// Extends a `VPath` by `steps`.
pub fn extend_path(path: &VPath, steps: &[VStep]) -> VPath {
    let mut out = Vec::with_capacity(path.steps.len() + steps.len());
    out.extend_from_slice(&path.steps);
    out.extend_from_slice(steps);
    VPath {
        root: path.root,
        steps: out,
    }
}

/// Deduplicates a list of `RefPath`s in canonical order.
pub fn dedup_paths(mut paths: Vec<RefPath>) -> Rc<[RefPath]> {
    paths.sort();
    paths.dedup();
    Rc::from(paths)
}

/// The mutable state of one body's check.
pub struct Store {
    /// The first abstract root id: locals are roots below it, parameter roots from it on.
    pub local_count: u32,
    /// V2 per-root borrow-count path trie (`O(depth)` conflict checks and undo-log rollback).
    pub borrows: BorrowTrie,
    /// The `(root, vsteps, mode)` paths currently registered in `borrows` for each bound ref local.
    active_borrows: Vec<Vec<(u32, Vec<VStep>, RefMode)>>,
    pub locals: Vec<Option<Entry>>,
    /// The locals that were ever bound to an owned value, on any path. An early exit may hold any
    /// of them, so Own's residue lists them once for the whole body.
    owned_ever: Vec<bool>,
    undo: Vec<Undo>,
    /// Whether changes are recorded for a rollback. True while a match is open.
    pub logging: bool,
    clock: u32,
}

impl Store {
    pub fn new(local_count: u32) -> Self {
        Store {
            local_count,
            borrows: BorrowTrie::new(),
            active_borrows: vec![Vec::new(); local_count as usize],
            locals: vec![None; local_count as usize],
            owned_ever: vec![false; local_count as usize],
            undo: Vec::new(),
            logging: false,
            clock: 0,
        }
    }

    /// A fresh time. Kills and creations are ordered by it.
    pub fn tick(&mut self) -> u32 {
        self.clock += 1;
        self.clock
    }

    pub fn is_abstract(&self, root: u32) -> bool {
        root >= self.local_count
    }

    /// The abstract root of parameter `param`.
    pub fn param_root(&self, param: u32) -> u32 {
        self.local_count + param
    }

    /// Extends each `RefPath` by `steps` at timestamp `now`.
    pub fn extend_all(&self, paths: &[RefPath], steps: &[VStep], now: u32) -> Vec<RefPath> {
        paths
            .iter()
            .map(|rp| RefPath {
                path: extend_path(&rp.path, steps),
                time: now,
            })
            .collect()
    }

    /// Extends each `RefPath` by `steps`, preserving its original creation timestamp.
    pub fn extend_kept(&self, paths: &[RefPath], steps: &[VStep]) -> Vec<RefPath> {
        paths
            .iter()
            .map(|rp| RefPath {
                path: extend_path(&rp.path, steps),
                time: rp.time,
            })
            .collect()
    }

    fn note_owned(&mut self, id: u32, entry: &Entry) {
        if matches!(entry, Entry::Owned) {
            self.owned_ever[id as usize] = true;
        }
    }

    /// The locals that were bound to an owned value on some path, in increasing order.
    pub fn owned_locals(&self) -> Vec<u32> {
        (0..self.local_count)
            .filter(|&id| self.owned_ever[id as usize])
            .collect()
    }

    /// Returns whether borrowing `(root, steps)` with `mode` conflicts with any active borrow.
    pub fn has_borrow_conflict(&self, root: u32, steps: &[VStep], mode: RefMode) -> bool {
        match mode {
            RefMode::View => self.borrows.has_mut_conflict(root, steps),
            RefMode::Mut => self.borrows.has_any_borrow_conflict(root, steps),
        }
    }

    /// Returns whether writing/borrowing `paths` (extended by `steps`) conflicts with any active
    /// borrow *other* than those held by `owner` itself.
    pub fn has_other_borrow_conflict(
        &mut self,
        owner: u32,
        paths: &[RefPath],
        steps: &[VStep],
        mode: RefMode,
    ) -> bool {
        let saved_logging = self.borrows.logging;
        self.borrows.logging = false;
        let own = &self.active_borrows[owner as usize];
        for (root, s, m) in own {
            self.borrows.end_borrow(*root, s, *m);
        }
        let conflict = paths.iter().any(|rp| {
            let full = extend_path(&rp.path, steps);
            self.has_borrow_conflict(full.root, &full.steps, mode)
        });
        for (root, s, m) in own {
            self.borrows.add_borrow(*root, s, *m);
        }
        self.borrows.logging = saved_logging;
        conflict
    }

    fn vpaths_of_entry(entry: &Entry) -> Vec<(u32, Vec<VStep>, RefMode)> {
        let Entry::Ref { mode, paths, .. } = entry else {
            return Vec::new();
        };
        paths
            .iter()
            .map(|p| (p.path.root, p.path.steps.clone(), *mode))
            .collect()
    }

    pub(super) fn release_active_borrow(&mut self, id: u32) {
        let old = std::mem::take(&mut self.active_borrows[id as usize]);
        if !old.is_empty() {
            for (root, steps, mode) in &old {
                self.borrows.end_borrow(*root, steps, *mode);
            }
            if self.logging {
                self.undo.push(Undo::ActiveBorrow { id, old });
            }
        }
    }

    pub fn set_local(&mut self, id: u32, entry: Entry) {
        self.note_owned(id, &entry);
        self.release_active_borrow(id);
        let new_paths = Self::vpaths_of_entry(&entry);
        if !new_paths.is_empty() {
            for (root, steps, mode) in &new_paths {
                self.borrows.add_borrow(*root, steps, *mode);
            }
            let old = std::mem::replace(&mut self.active_borrows[id as usize], new_paths);
            if self.logging {
                self.undo.push(Undo::ActiveBorrow { id, old });
            }
        }
        let old = self.locals[id as usize].replace(entry);
        if self.logging {
            self.undo.push(Undo::Local { id, old });
        }
    }

    /// Ends a local's scope: it is no longer bound. Logged like any change, so an arm that bound
    /// a local records it as unbound, and the join of the arms agrees about it.
    pub fn end_local(&mut self, id: u32) {
        self.release_active_borrow(id);
        let old = self.locals[id as usize].take();
        if self.logging {
            self.undo.push(Undo::Local { id, old });
        }
    }

    pub fn set_logging(&mut self, logging: bool) {
        self.logging = logging;
        self.borrows.logging = logging;
    }

    pub fn mark(&self) -> (usize, usize) {
        (self.undo.len(), self.borrows.mark())
    }

    /// The locals whose entries changed since `mark`, each once.
    pub fn touched_since(&self, mark: (usize, usize)) -> Vec<u32> {
        let mut out: Vec<u32> = self.undo[mark.0..]
            .iter()
            .filter_map(|u| match u {
                Undo::Local { id, .. } => Some(*id),
                _ => None,
            })
            .collect();
        out.sort_unstable();
        out.dedup();
        out
    }

    /// Undoes every change recorded since `mark`.
    pub fn rollback(&mut self, mark: (usize, usize)) {
        self.borrows.rollback(mark.1);
        while self.undo.len() > mark.0 {
            match self.undo.pop().expect("the log is longer than the mark") {
                Undo::Local { id, old } => self.locals[id as usize] = old,
                Undo::ActiveBorrow { id, old } => self.active_borrows[id as usize] = old,
            }
        }
    }

    /// Projects a local's entry into V2 `VEntry` form for `join_contexts` / `check_vdone`.
    pub fn to_ventry(&self, entry: Option<&Entry>, cap: Cap) -> Option<VEntry> {
        match entry? {
            Entry::Owned => Some(VEntry::Val {
                uniq: Uniq::Shared,
                cap,
            }),
            Entry::Ref { mode, paths, .. } => {
                let (root, steps) = paths
                    .first()
                    .map_or((0, Vec::new()), |p| (p.path.root, p.path.steps.clone()));
                Some(match mode {
                    RefMode::View => VEntry::View { root, steps },
                    RefMode::Mut => VEntry::Mut { root, steps },
                })
            }
            Entry::Dead(_) => Some(VEntry::Gone),
        }
    }
}
