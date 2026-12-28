//! V2 ownership primitives mirroring `formalization/Iona/V2/Syntax.lean` and `V2/Typing.lean`.
//!
//! Tracks active borrows in a per-root borrow-count path trie:
//! - Every conflict check (`has_mut_conflict`, `has_any_borrow_conflict`) runs in `O(path depth)`.
//! - Every borrow add/remove/split runs in `O(path depth)` with undo-log rollback for branches.
//! - Uniqueness (`Uniq::Uniq` / `Uniq::Shared`) tracks whether a `Value` binding is statically
//!   known to have `rc == 1`, enabling branchless in-place CoW mutation in MIR/VM.

use std::collections::HashMap;

use iona_core::{Cap, RefMode};

/// Static uniqueness of a live `Val` binding (`Uniq` in `V2/Syntax.lean`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Uniq {
    /// Statically guaranteed `rc == 1` (`AllRcOne` in `V2/Heap.lean`).
    Uniq,
    /// Possibly aliased (`rc >= 1`); runtime CoW checks `rc == 1`.
    Shared,
}

impl Uniq {
    /// Lattice meet used by `pair` (`joinUniq` in `V2/Typing.lean`) and `BelowV` joins.
    pub const fn join(self, other: Uniq) -> Uniq {
        match (self, other) {
            (Uniq::Uniq, Uniq::Uniq) => Uniq::Uniq,
            _ => Uniq::Shared,
        }
    }
}

/// Optional OxCaml-style boundary qualifier on parameter/return signatures (FQ1).
/// Normal unannotated code uses `BoundaryQual::None` with seamless Perceus fallback.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum BoundaryQual {
    #[default]
    None,
    /// Guarantees `rc == 1` on entry/exit (`unique T <: T`) for branchless in-place mutation.
    Unique,
    /// Guarantees non-escaping scoped borrow (`T <: local T`) with zero RC traffic.
    Local,
}

impl BoundaryQual {
    /// Checks whether a caller holding uniqueness `actual` satisfies a parameter's boundary.
    pub const fn accepts_uniq(self, actual: Uniq) -> bool {
        match self {
            BoundaryQual::Unique => matches!(actual, Uniq::Uniq),
            BoundaryQual::None | BoundaryQual::Local => true,
        }
    }

    /// Checks whether a value with qualifier `self` may escape its enclosing scope (e.g. be
    /// returned, captured by a reusable closure, or stored in a container).
    pub const fn may_escape(self) -> bool {
        !matches!(self, BoundaryQual::Local)
    }
}

/// One step along a borrow path (`VStep` in `V2/Syntax.lean`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum VStep {
    /// Projection into a product/record/sum field.
    Field { ctor: u32, field: u32 },
    /// Left half of a `split_mut` with unique split identifier `id`.
    SplitL(u32),
    /// Right half of a `split_mut` with unique split identifier `id`.
    SplitR(u32),
}

impl VStep {
    pub const fn is_split(self) -> bool {
        matches!(self, VStep::SplitL(_) | VStep::SplitR(_))
    }
}

/// Whether a path contains any split step (`hasSplit` in `V2/Syntax.lean`).
pub fn has_split(steps: &[VStep]) -> bool {
    steps.iter().any(|s| s.is_split())
}

/// Whether a path consists purely of product/field steps (`prodOnly` in `V2/Typing.lean`).
pub fn prod_only(steps: &[VStep]) -> bool {
    steps.iter().all(|s| !s.is_split())
}

/// A borrow path rooted at a local (`VPath` in `V2/Syntax.lean`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VPath {
    pub root: u32,
    pub steps: Vec<VStep>,
}

impl VPath {
    pub fn root(root: u32) -> Self {
        Self {
            root,
            steps: Vec::new(),
        }
    }

    pub fn ext(&self, step: VStep) -> Self {
        let mut steps = self.steps.clone();
        steps.push(step);
        Self {
            root: self.root,
            steps,
        }
    }
}

/// Borrow state of a single node in the per-root path trie.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct Counts {
    /// Active `view` borrows ending exactly at this path.
    view_count: u32,
    /// Active `mut` borrows ending exactly at this path.
    mut_count: u32,
    /// Active `view` borrows strictly below this path.
    subtree_views: u32,
    /// Active `mut` borrows strictly below this path.
    subtree_muts: u32,
}

impl Counts {
    fn is_zero(self) -> bool {
        self.view_count == 0
            && self.mut_count == 0
            && self.subtree_views == 0
            && self.subtree_muts == 0
    }
}

#[derive(Clone, Debug)]
struct TrieNode {
    parent: u32,
    counts: Counts,
    children: HashMap<VStep, u32>,
}

const NO_PARENT: u32 = u32::MAX;

#[derive(Clone, Copy, Debug)]
struct UndoCounts {
    node: u32,
    old: Counts,
}

/// Per-root borrow-count path trie (`O(depth)` conflict checks and updates).
#[derive(Debug, Default)]
pub struct BorrowTrie {
    nodes: Vec<TrieNode>,
    roots: HashMap<u32, u32>,
    undo: Vec<UndoCounts>,
    pub logging: bool,
    next_split_id: u32,
}

impl BorrowTrie {
    pub fn new() -> Self {
        Self::default()
    }

    /// Returns a fresh unique identifier for `split_mut`.
    pub fn fresh_split_id(&mut self) -> u32 {
        let id = self.next_split_id;
        self.next_split_id += 1;
        id
    }

    /// Savepoint for rolling back borrow counts across a `case`/`match` arm.
    pub fn mark(&self) -> usize {
        self.undo.len()
    }

    /// Roll back all borrow-count updates since `mark`.
    pub fn rollback(&mut self, mark: usize) {
        while self.undo.len() > mark {
            let entry = self.undo.pop().expect("undo len > mark");
            self.nodes[entry.node as usize].counts = entry.old;
        }
    }

    fn record(&mut self, node: u32) {
        if self.logging {
            let old = self.nodes[node as usize].counts;
            self.undo.push(UndoCounts { node, old });
        }
    }

    fn find_node(&self, root: u32, steps: &[VStep]) -> Option<u32> {
        let mut cur = *self.roots.get(&root)?;
        for &step in steps {
            cur = *self.nodes[cur as usize].children.get(&step)?;
        }
        Some(cur)
    }

    fn intern_node(&mut self, root: u32, steps: &[VStep]) -> u32 {
        let mut cur = match self.roots.get(&root) {
            Some(&id) => id,
            None => {
                let id = self.nodes.len() as u32;
                self.nodes.push(TrieNode {
                    parent: NO_PARENT,
                    counts: Counts::default(),
                    children: HashMap::new(),
                });
                self.roots.insert(root, id);
                id
            }
        };
        for &step in steps {
            if let Some(&child) = self.nodes[cur as usize].children.get(&step) {
                cur = child;
            } else {
                let id = self.nodes.len() as u32;
                self.nodes.push(TrieNode {
                    parent: cur,
                    counts: Counts::default(),
                    children: HashMap::new(),
                });
                self.nodes[cur as usize].children.insert(step, id);
                cur = id;
            }
        }
        cur
    }

    /// `HasMutConflict` in `V2/Typing.lean`: true when any active `mut` borrow overlaps
    /// `(root, steps)` (ancestor, self, or descendant). `O(steps.len())`.
    pub fn has_mut_conflict(&self, root: u32, steps: &[VStep]) -> bool {
        let Some(mut cur) = self.roots.get(&root).copied() else {
            return false;
        };
        for &step in steps {
            if self.nodes[cur as usize].counts.mut_count > 0 {
                return true;
            }
            match self.nodes[cur as usize].children.get(&step) {
                Some(&next) => cur = next,
                None => return false,
            }
        }
        let c = self.nodes[cur as usize].counts;
        c.mut_count > 0 || c.subtree_muts > 0
    }

    /// `HasAnyBorrowConflict` in `V2/Typing.lean`: true when any active `view` or `mut` borrow
    /// overlaps `(root, steps)` (ancestor, self, or descendant). `O(steps.len())`.
    pub fn has_any_borrow_conflict(&self, root: u32, steps: &[VStep]) -> bool {
        let Some(mut cur) = self.roots.get(&root).copied() else {
            return false;
        };
        for &step in steps {
            let c = self.nodes[cur as usize].counts;
            if c.view_count > 0 || c.mut_count > 0 {
                return true;
            }
            match self.nodes[cur as usize].children.get(&step) {
                Some(&next) => cur = next,
                None => return false,
            }
        }
        let c = self.nodes[cur as usize].counts;
        c.view_count > 0 || c.mut_count > 0 || c.subtree_views > 0 || c.subtree_muts > 0
    }

    /// Whether any borrow at all is active anywhere under `root` (`VDone` check).
    pub fn has_any_borrow_on_root(&self, root: u32) -> bool {
        self.roots
            .get(&root)
            .is_some_and(|&id| !self.nodes[id as usize].counts.is_zero())
    }

    /// Registers a `view` borrow at `(root, steps)`. Fails with `false` if a `mut` conflicts.
    pub fn borrow_view(&mut self, root: u32, steps: &[VStep]) -> bool {
        if self.has_mut_conflict(root, steps) {
            return false;
        }
        self.adjust_counts(root, steps, RefMode::View, true);
        true
    }

    /// Registers a `mut` borrow at `(root, steps)`. Fails with `false` if any borrow conflicts.
    pub fn borrow_mut(&mut self, root: u32, steps: &[VStep]) -> bool {
        if self.has_any_borrow_conflict(root, steps) {
            return false;
        }
        self.adjust_counts(root, steps, RefMode::Mut, true);
        true
    }

    /// Releases a `view` or `mut` borrow at `(root, steps)`.
    pub fn end_borrow(&mut self, root: u32, steps: &[VStep], mode: RefMode) {
        self.adjust_counts(root, steps, mode, false);
    }

    /// Splits an active `mut` borrow at `(root, steps)` into two incomparable `splitL`/`splitR`
    /// `mut` borrows, returning `(left_steps, right_steps)` on success.
    pub fn split_mut(&mut self, root: u32, steps: &[VStep]) -> Option<(Vec<VStep>, Vec<VStep>)> {
        let node = self.find_node(root, steps)?;
        if self.nodes[node as usize].counts.mut_count == 0 {
            return None;
        }
        let id = self.fresh_split_id();
        self.end_borrow(root, steps, RefMode::Mut);
        let mut left = steps.to_vec();
        left.push(VStep::SplitL(id));
        let mut right = steps.to_vec();
        right.push(VStep::SplitR(id));
        self.adjust_counts(root, &left, RefMode::Mut, true);
        self.adjust_counts(root, &right, RefMode::Mut, true);
        Some((left, right))
    }

    fn adjust_counts(&mut self, root: u32, steps: &[VStep], mode: RefMode, add: bool) {
        let target = self.intern_node(root, steps);
        self.record(target);
        match (mode, add) {
            (RefMode::View, true) => self.nodes[target as usize].counts.view_count += 1,
            (RefMode::View, false) => {
                debug_assert!(self.nodes[target as usize].counts.view_count > 0);
                self.nodes[target as usize].counts.view_count -= 1;
            }
            (RefMode::Mut, true) => self.nodes[target as usize].counts.mut_count += 1,
            (RefMode::Mut, false) => {
                debug_assert!(self.nodes[target as usize].counts.mut_count > 0);
                self.nodes[target as usize].counts.mut_count -= 1;
            }
        }
        let mut anc = self.nodes[target as usize].parent;
        while anc != NO_PARENT {
            self.record(anc);
            match (mode, add) {
                (RefMode::View, true) => self.nodes[anc as usize].counts.subtree_views += 1,
                (RefMode::View, false) => {
                    debug_assert!(self.nodes[anc as usize].counts.subtree_views > 0);
                    self.nodes[anc as usize].counts.subtree_views -= 1;
                }
                (RefMode::Mut, true) => self.nodes[anc as usize].counts.subtree_muts += 1,
                (RefMode::Mut, false) => {
                    debug_assert!(self.nodes[anc as usize].counts.subtree_muts > 0);
                    self.nodes[anc as usize].counts.subtree_muts -= 1;
                }
            }
            anc = self.nodes[anc as usize].parent;
        }
    }
}

/// Entry of a local in the V2 typing context (`VEntry` in `V2/Syntax.lean`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VEntry {
    Val { uniq: Uniq, cap: Cap },
    View { root: u32, steps: Vec<VStep> },
    Mut { root: u32, steps: Vec<VStep> },
    Gone,
}

/// Explicit Perceus ownership action emitted by V2 `Own` for SIR lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PerceusAction {
    /// Increment RC (for `Value`) or no-op (for `Plain`).
    Retain { local: u32 },
    /// Decrement RC and free when zero (for `Value`) or no-op (for `Plain`).
    Drop { local: u32 },
    /// Copy-on-write buffer guard: in-place if statically `Uniq` or dynamically `rc == 1`.
    CowBuf { local: u32, uniq: Uniq },
    /// Lexical end of a `view` or `mut` borrow (zero runtime cost).
    EndBorrow { local: u32, mode: RefMode },
    /// Split a `mut` buffer borrow into two disjoint child borrows.
    SplitMut {
        src: u32,
        left: u32,
        right: u32,
        split_id: u32,
    },
}

/// Errors produced by `BelowV` branch joins and `VDone` block exits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum V2Error {
    /// One branch consumed a `Strict` resource while another kept it alive.
    StrictBranchMismatch { local: u32 },
    /// A `Strict` resource was still live at block/function exit.
    StrictLeak { local: u32 },
    /// A `view` or `mut` borrow tried to escape a block/function exit.
    BorrowEscape { local: u32 },
}

/// Result of a `BelowV` branch join: the joined context and explicit Perceus drops for each arm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JoinOutcome {
    pub ctx: Vec<Option<VEntry>>,
    pub drop_left: Vec<PerceusAction>,
    pub drop_right: Vec<PerceusAction>,
}

/// Computes the `BelowV` join of two branch contexts (`V2/Typing.lean`):
/// - Matching `Val` entries join uniqueness (`uniq ⊓ shared = shared`).
/// - One-sided consumption of a `Value` emits an explicit `PerceusAction::Drop` on the arm that
///   kept it alive.
/// - One-sided consumption of a `Strict` resource is a `V2Error::StrictBranchMismatch`.
pub fn join_contexts(
    left: &[Option<VEntry>],
    right: &[Option<VEntry>],
) -> Result<JoinOutcome, V2Error> {
    let n = left.len().max(right.len());
    let mut joined = Vec::with_capacity(n);
    let mut drop_left = Vec::new();
    let mut drop_right = Vec::new();
    for i in 0..n {
        let l = left.get(i).and_then(|e| e.as_ref());
        let r = right.get(i).and_then(|e| e.as_ref());
        let entry = match (l, r) {
            (None, None) => None,
            (Some(VEntry::Gone), Some(VEntry::Gone))
            | (Some(VEntry::Gone), None)
            | (None, Some(VEntry::Gone)) => Some(VEntry::Gone),
            (Some(VEntry::Val { uniq: ul, cap: cl }), Some(VEntry::Val { uniq: ur, cap: cr })) => {
                Some(VEntry::Val {
                    uniq: ul.join(*ur),
                    cap: cl.join(*cr),
                })
            }
            (Some(VEntry::Val { cap, .. }), Some(VEntry::Gone) | None) => {
                if cap.is_strict() {
                    return Err(V2Error::StrictBranchMismatch { local: i as u32 });
                }
                if cap.is_value() {
                    drop_left.push(PerceusAction::Drop { local: i as u32 });
                }
                Some(VEntry::Gone)
            }
            (Some(VEntry::Gone) | None, Some(VEntry::Val { cap, .. })) => {
                if cap.is_strict() {
                    return Err(V2Error::StrictBranchMismatch { local: i as u32 });
                }
                if cap.is_value() {
                    drop_right.push(PerceusAction::Drop { local: i as u32 });
                }
                Some(VEntry::Gone)
            }
            (Some(a), Some(b)) if a == b => Some(a.clone()),
            _ => Some(VEntry::Gone),
        };
        joined.push(entry);
    }
    Ok(JoinOutcome {
        ctx: joined,
        drop_left,
        drop_right,
    })
}

/// Checks `VDone` at a `blk`/`exit` boundary (`V2/Typing.lean`):
/// - `dest` must hold a `Val` (never a `View` or `Mut` borrow).
/// - Every other local must be `None` or `Gone` (no leaked `Strict` values, no escaping borrows).
pub fn check_vdone(dest: u32, ctx: &[Option<VEntry>]) -> Result<(), V2Error> {
    if let Some(Some(VEntry::View { .. } | VEntry::Mut { .. })) = ctx.get(dest as usize) {
        return Err(V2Error::BorrowEscape { local: dest });
    }
    for (i, slot) in ctx.iter().enumerate() {
        if i as u32 == dest {
            continue;
        }
        match slot {
            None | Some(VEntry::Gone) => {}
            Some(VEntry::View { .. } | VEntry::Mut { .. }) => {
                return Err(V2Error::BorrowEscape { local: i as u32 });
            }
            Some(VEntry::Val { cap, .. }) if cap.is_strict() => {
                return Err(V2Error::StrictLeak { local: i as u32 });
            }
            Some(VEntry::Val { .. }) => {}
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn field(ctor: u32, f: u32) -> VStep {
        VStep::Field { ctor, field: f }
    }

    #[test]
    fn view_borrows_coexist_but_block_mut() {
        let mut trie = BorrowTrie::new();
        let fst = [field(0, 0)];
        let snd = [field(0, 1)];
        assert!(trie.borrow_view(0, &fst));
        assert!(trie.borrow_view(0, &fst));
        assert!(!trie.borrow_mut(0, &fst));
        assert!(!trie.borrow_mut(0, &[]));
        assert!(trie.borrow_mut(0, &snd));
        trie.end_borrow(0, &fst, RefMode::View);
        assert!(!trie.borrow_mut(0, &fst));
        trie.end_borrow(0, &fst, RefMode::View);
        assert!(trie.borrow_mut(0, &fst));
    }

    #[test]
    fn split_mut_produces_disjoint_child_borrows() {
        let mut trie = BorrowTrie::new();
        assert!(trie.borrow_mut(0, &[]));
        let (left, right) = trie.split_mut(0, &[]).expect("split succeeds");
        assert!(!trie.borrow_mut(0, &[]));
        assert!(!trie.borrow_mut(0, &left));
        assert!(!trie.borrow_mut(0, &right));
        assert!(!trie.borrow_mut(0, &[]));
        // Distinct split children do not conflict with each other.
        assert_ne!(left, right);
        trie.end_borrow(0, &left, RefMode::Mut);
        assert!(trie.borrow_mut(0, &left));
        assert!(!trie.borrow_mut(0, &right));
        trie.end_borrow(0, &left, RefMode::Mut);
        trie.end_borrow(0, &right, RefMode::Mut);
        assert!(!trie.has_any_borrow_on_root(0));
        assert!(trie.borrow_mut(0, &[]));
    }

    #[test]
    fn rollback_restores_borrow_counts() {
        let mut trie = BorrowTrie::new();
        let mark = trie.mark();
        trie.logging = true;
        assert!(trie.borrow_mut(0, &[field(0, 0)]));
        assert!(trie.has_any_borrow_conflict(0, &[]));
        trie.rollback(mark);
        assert!(!trie.has_any_borrow_conflict(0, &[]));
        assert!(trie.borrow_mut(0, &[]));
    }

    #[test]
    fn below_v_join_handles_uniq_value_and_strict() {
        let l = vec![
            Some(VEntry::Val {
                uniq: Uniq::Uniq,
                cap: Cap::Value,
            }),
            Some(VEntry::Val {
                uniq: Uniq::Uniq,
                cap: Cap::Value,
            }),
        ];
        let r = vec![
            Some(VEntry::Val {
                uniq: Uniq::Shared,
                cap: Cap::Value,
            }),
            Some(VEntry::Gone),
        ];
        let out = join_contexts(&l, &r).expect("join ok");
        assert_eq!(
            out.ctx[0],
            Some(VEntry::Val {
                uniq: Uniq::Shared,
                cap: Cap::Value,
            })
        );
        assert_eq!(out.ctx[1], Some(VEntry::Gone));
        assert_eq!(out.drop_left, vec![PerceusAction::Drop { local: 1 }]);
        assert!(out.drop_right.is_empty());

        let s_l = vec![Some(VEntry::Val {
            uniq: Uniq::Uniq,
            cap: Cap::Strict,
        })];
        let s_r = vec![Some(VEntry::Gone)];
        assert_eq!(
            join_contexts(&s_l, &s_r),
            Err(V2Error::StrictBranchMismatch { local: 0 })
        );
    }

    #[test]
    fn vdone_forbids_escaping_borrow_and_strict_leak() {
        let ok = vec![
            Some(VEntry::Val {
                uniq: Uniq::Uniq,
                cap: Cap::Plain,
            }),
            Some(VEntry::Gone),
        ];
        assert!(check_vdone(0, &ok).is_ok());

        let esc = vec![Some(VEntry::View {
            root: 1,
            steps: vec![],
        })];
        assert_eq!(
            check_vdone(0, &esc),
            Err(V2Error::BorrowEscape { local: 0 })
        );

        let leak = vec![
            Some(VEntry::Val {
                uniq: Uniq::Uniq,
                cap: Cap::Plain,
            }),
            Some(VEntry::Val {
                uniq: Uniq::Uniq,
                cap: Cap::Strict,
            }),
        ];
        assert_eq!(check_vdone(0, &leak), Err(V2Error::StrictLeak { local: 1 }));
    }
}
