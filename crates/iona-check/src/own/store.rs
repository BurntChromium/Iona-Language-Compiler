//! The state of one body's ownership check, built directly on V2 `VPath` / `VStep` / `VEntry`.
//!
//! - Active local borrows live in `super::borrow::BorrowTrie` (`O(depth)` conflict checks and rollback).
//! - Kills (moves, drops, writes) are tracked in a per-root `VStep` trie storing the latest
//!   `Cause` for `use-after-kill` diagnostics (`O(depth)` insert and query, undo-log rollback).
//! - Reference values carry `Rc<[RefPath]>` (their `VPath` plus creation timestamp) directly.

use std::collections::HashMap;
use std::rc::Rc;

use iona_base::Span;
use iona_core::{Cap, RefMode};

use super::borrow::{BorrowTrie, Uniq, VEntry, VPath, VStep};

const NONE: u32 = u32::MAX;

/// What a kill was.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CauseKind {
    Moved,
    Written,
    Dropped,
}

/// The latest kill at a place: when it happened, where, and what it was.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cause {
    pub time: u32,
    pub span: Span,
    pub kind: CauseKind,
}

/// A kill recorded on a `VPath` for replay across match joins.
#[derive(Clone, Debug)]
pub struct Kill {
    pub path: VPath,
    pub cause: Cause,
}

/// The constructor of a step into a buffer's element. The index is a value, so the element stands for
/// the path `[*]` of the buffer: a write to the buffer kills it, and a write inside one element does
/// not kill a reference to the element itself.
pub const ELEMENT: u32 = u32::MAX;

/// The constructor of a step from a buffer to its contents, the place a slice borrows. A slice is a
/// step below its buffer, so a write of the buffer (a pop, grow, delete or overwrite) kills the slice,
/// while a write to an element does not. Every element reference of a buffer, a slice's or not, is
/// reached through this step, so an element write through either path kills the other.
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum KillSlot {
    ConsumeHere,
    WriteHere,
    ConsumeDesc,
}

#[derive(Debug)]
struct KillNode {
    parent: u32,
    consume_here: Option<Cause>,
    write_here: Option<Cause>,
    consume_desc: Option<Cause>,
    children: HashMap<VStep, u32>,
}

#[derive(Debug)]
enum Undo {
    KillSlot {
        node: u32,
        slot: KillSlot,
        old: Option<Cause>,
    },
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
    kill_nodes: Vec<KillNode>,
    kill_roots: HashMap<u32, u32>,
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
    pub kills: Vec<Kill>,
    clock: u32,
}

impl Store {
    pub fn new(local_count: u32) -> Self {
        Store {
            kill_nodes: Vec::new(),
            kill_roots: HashMap::new(),
            local_count,
            borrows: BorrowTrie::new(),
            active_borrows: vec![Vec::new(); local_count as usize],
            locals: vec![None; local_count as usize],
            owned_ever: vec![false; local_count as usize],
            undo: Vec::new(),
            logging: false,
            kills: Vec::new(),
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

    fn intern_kill_node(&mut self, root: u32, steps: &[VStep]) -> u32 {
        let mut cur = match self.kill_roots.get(&root) {
            Some(&id) => id,
            None => {
                let id = self.kill_nodes.len() as u32;
                self.kill_nodes.push(KillNode {
                    parent: NONE,
                    consume_here: None,
                    write_here: None,
                    consume_desc: None,
                    children: HashMap::new(),
                });
                self.kill_roots.insert(root, id);
                id
            }
        };
        for &step in steps {
            if let Some(&child) = self.kill_nodes[cur as usize].children.get(&step) {
                cur = child;
            } else {
                let id = self.kill_nodes.len() as u32;
                self.kill_nodes.push(KillNode {
                    parent: cur,
                    consume_here: None,
                    write_here: None,
                    consume_desc: None,
                    children: HashMap::new(),
                });
                self.kill_nodes[cur as usize].children.insert(step, id);
                cur = id;
            }
        }
        cur
    }

    fn set_kill_slot(&mut self, node: u32, slot: KillSlot, cause: Cause) {
        let n = &mut self.kill_nodes[node as usize];
        let field = match slot {
            KillSlot::ConsumeHere => &mut n.consume_here,
            KillSlot::WriteHere => &mut n.write_here,
            KillSlot::ConsumeDesc => &mut n.consume_desc,
        };
        if field.is_none_or(|old| old.time < cause.time) {
            let old = *field;
            *field = Some(cause);
            if self.logging {
                self.undo.push(Undo::KillSlot { node, slot, old });
            }
        }
    }

    /// Records a consume (move/drop) or write kill at `path`. Logged for replay when a match is open.
    pub fn record_kill(&mut self, path: &VPath, cause: Cause) {
        if self.logging {
            self.kills.push(Kill {
                path: path.clone(),
                cause,
            });
        }
        let node = self.intern_kill_node(path.root, &path.steps);
        match cause.kind {
            CauseKind::Moved | CauseKind::Dropped => {
                self.set_kill_slot(node, KillSlot::ConsumeHere, cause);
                let mut cur = self.kill_nodes[node as usize].parent;
                while cur != NONE {
                    self.set_kill_slot(cur, KillSlot::ConsumeDesc, cause);
                    cur = self.kill_nodes[cur as usize].parent;
                }
            }
            CauseKind::Written => {
                self.set_kill_slot(node, KillSlot::WriteHere, cause);
            }
        }
    }

    /// The first kill that makes a reference to `path` (created at `created`) dead, if any.
    ///
    /// - A consume at `path`, any ancestor, or any descendant kills it.
    /// - A write at any strict ancestor kills it.
    pub fn dead(&self, path: &VPath, created: u32) -> Option<Cause> {
        let later = |slot: Option<Cause>| slot.filter(|k| k.time > created);
        let mut cur = *self.kill_roots.get(&path.root)?;
        for &step in &path.steps {
            let n = &self.kill_nodes[cur as usize];
            if let Some(k) = later(n.consume_here).or_else(|| later(n.write_here)) {
                return Some(k);
            }
            match n.children.get(&step) {
                Some(&next) => cur = next,
                None => return None,
            }
        }
        let n = &self.kill_nodes[cur as usize];
        later(n.consume_here).or_else(|| later(n.consume_desc))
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

    fn vpaths_of_entry(entry: &Entry) -> Vec<(u32, Vec<VStep>, RefMode)> {
        let Entry::Ref { mode, paths, .. } = entry else {
            return Vec::new();
        };
        paths
            .iter()
            .map(|p| (p.path.root, p.path.steps.clone(), *mode))
            .collect()
    }

    fn release_active_borrow(&mut self, id: u32) {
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
        let mut added = Vec::new();
        for (root, steps, mode) in new_paths {
            let ok = match mode {
                RefMode::View => self.borrows.borrow_view(root, &steps),
                RefMode::Mut => self.borrows.borrow_mut(root, &steps),
            };
            if ok {
                added.push((root, steps, mode));
            }
        }
        if !added.is_empty() {
            let old = std::mem::replace(&mut self.active_borrows[id as usize], added);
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
                Undo::KillSlot { node, slot, old } => {
                    let n = &mut self.kill_nodes[node as usize];
                    let field = match slot {
                        KillSlot::ConsumeHere => &mut n.consume_here,
                        KillSlot::WriteHere => &mut n.write_here,
                        KillSlot::ConsumeDesc => &mut n.consume_desc,
                    };
                    *field = old;
                }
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
