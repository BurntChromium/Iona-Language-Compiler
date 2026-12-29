//! Effect row variables: a union-find table implementing Rémy–Leijen row rewriting.
//!
//! A row variable is either unbound (an open tail `?e`), bound to a [`RowTerm::Row`] (a sorted,
//! deduplicated set of host [`AtomId`]s plus an optional tail variable), a rigid signature
//! parameter [`RowTerm::Param`], or [`RowTerm::Err`] after a reported error.
//!
//! Unifying `{ℓ̄₁ | ?e₁}` with `{ℓ̄₂ | ?e₂}` performs a single O(|ℓ̄₁| + |ℓ̄₂|) two-pointer scan
//! to compute `only₁ = ℓ̄₁ \ ℓ̄₂` and `only₂ = ℓ̄₂ \ ℓ̄₁`, allocates a fresh shared tail `?e`, and
//! binds `?e₁ := {only₂ | ?e}` and `?e₂ := {only₁ | ?e}`.

use std::collections::{HashMap, HashSet};

use iona_core::{AtomId, EffRow, Program, RowId, RowTail, SymbolId, Types};

/// A row variable inside [`RowVars`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RowVar(u32);

/// What a row variable is bound to.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RowTerm {
    /// Concrete sorted host labels plus an optional tail (`None` = closed, `Some(e)` = open).
    Row {
        atoms: Vec<AtomId>,
        tail: Option<RowVar>,
    },
    /// A rigid row parameter from a signature.
    Param { index: u32, name: SymbolId },
}

/// A frozen (interned) row read from [`RowVars`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FrozenRow {
    Row(RowId),
    Cycle,
}

/// Undo entry recorded when `trailing` is active on [`RowVars`].
#[derive(Clone, Debug)]
enum RowUndo {
    Parent(u32),
    Term(u32, Option<RowTerm>),
}

/// Result of flattening a row variable by following bound tails.
enum TailEnd {
    Closed,
    Var(u32),
    Param { index: u32, name: SymbolId },
    Cycle,
}

struct FlatRow {
    /// Sorted, deduplicated atoms gathered along the chain.
    atoms: Vec<AtomId>,
    end: TailEnd,
}

/// Memo table shared across freezing walks in a body.
pub type RowFreezeMemo = HashMap<u32, FrozenRow>;

/// Union-find table for effect rows.
#[derive(Default)]
pub struct RowVars {
    parent: Vec<u32>,
    term: Vec<Option<RowTerm>>,
    trailing: bool,
    trail: Vec<RowUndo>,
}

impl RowVars {
    /// Allocates a fresh unbound (open) row variable `?e`.
    pub fn new_var(&mut self) -> RowVar {
        let index = self.parent.len() as u32;
        self.parent.push(index);
        self.term.push(None);
        RowVar(index)
    }

    /// Allocates a row variable bound to a closed set of atoms.
    pub fn closed(&mut self, mut atoms: Vec<AtomId>) -> RowVar {
        atoms.sort_unstable();
        atoms.dedup();
        self.with_term(RowTerm::Row { atoms, tail: None })
    }

    /// Allocates a row variable bound to an open row `{atoms | ?e}` with a fresh tail variable.
    pub fn open(&mut self, mut atoms: Vec<AtomId>) -> (RowVar, RowVar) {
        atoms.sort_unstable();
        atoms.dedup();
        let tail = self.new_var();
        let rv = self.with_term(RowTerm::Row {
            atoms,
            tail: Some(tail),
        });
        (rv, tail)
    }

    /// Allocates a row variable bound to `term`.
    pub fn with_term(&mut self, term: RowTerm) -> RowVar {
        let rv = self.new_var();
        self.term[rv.0 as usize] = Some(term);
        rv
    }

    /// Converts an interned [`EffRow`] into a [`RowVar`].
    pub fn intern_eff_row(&mut self, row: &EffRow) -> RowVar {
        let atoms = row.atoms.to_vec();
        match row.tail {
            RowTail::Closed => self.closed(atoms),
            RowTail::Param { index, name } => {
                let tail = self.with_term(RowTerm::Param { index, name });
                if atoms.is_empty() {
                    tail
                } else {
                    self.with_term(RowTerm::Row {
                        atoms,
                        tail: Some(tail),
                    })
                }
            }
        }
    }

    /// Starts recording mutations for atomic rollback on mismatch.
    pub fn begin_trail(&mut self) {
        self.trail.clear();
        self.trailing = true;
    }

    /// Stops trailing and discards recorded undo entries (on unification success).
    pub fn commit_trail(&mut self) {
        self.trailing = false;
        self.trail.clear();
    }

    /// Stops trailing and rolls back all mutations since [`Self::begin_trail`].
    pub fn rollback_trail(&mut self) {
        self.trailing = false;
        let trail = std::mem::take(&mut self.trail);
        for undo in trail.into_iter().rev() {
            match undo {
                RowUndo::Parent(root) => self.parent[root as usize] = root,
                RowUndo::Term(root, prev) => self.term[root as usize] = prev,
            }
        }
    }

    /// Representative root of `rv`. Uses path halving when not trailing.
    pub fn find(&mut self, rv: RowVar) -> u32 {
        let mut x = rv.0;
        if self.trailing {
            while self.parent[x as usize] != x {
                x = self.parent[x as usize];
            }
            return x;
        }
        while self.parent[x as usize] != x {
            let up = self.parent[x as usize];
            self.parent[x as usize] = self.parent[up as usize];
            x = self.parent[x as usize];
        }
        x
    }

    fn set_parent(&mut self, root: u32, parent: u32) {
        if self.trailing {
            self.trail.push(RowUndo::Parent(root));
        }
        self.parent[root as usize] = parent;
    }

    fn set_term(&mut self, root: u32, new_term: RowTerm) {
        if self.trailing {
            let prev = self.term[root as usize].clone();
            self.trail.push(RowUndo::Term(root, prev));
        }
        self.term[root as usize] = Some(new_term);
    }

    /// Follows bound `RowTerm::Row` tails iteratively, collecting sorted deduplicated atoms.
    fn flatten(&mut self, rv: RowVar) -> FlatRow {
        let mut atoms = Vec::new();
        let mut seen = HashSet::new();
        let mut cur = rv;
        loop {
            let root = self.find(cur);
            if !seen.insert(root) {
                atoms.sort_unstable();
                atoms.dedup();
                return FlatRow {
                    atoms,
                    end: TailEnd::Cycle,
                };
            }
            match self.term[root as usize].clone() {
                None => {
                    atoms.sort_unstable();
                    atoms.dedup();
                    return FlatRow {
                        atoms,
                        end: TailEnd::Var(root),
                    };
                }
                Some(RowTerm::Param { index, name }) => {
                    atoms.sort_unstable();
                    atoms.dedup();
                    return FlatRow {
                        atoms,
                        end: TailEnd::Param { index, name },
                    };
                }
                Some(RowTerm::Row { atoms: a, tail }) => {
                    atoms.extend(a);
                    match tail {
                        Some(next) => cur = next,
                        None => {
                            atoms.sort_unstable();
                            atoms.dedup();
                            return FlatRow {
                                atoms,
                                end: TailEnd::Closed,
                            };
                        }
                    }
                }
            }
        }
    }

    /// Computes `(a \ b, b \ a)` in O(|a| + |b|) using a two-pointer merge over sorted slices.
    fn diff_sorted(a: &[AtomId], b: &[AtomId]) -> (Vec<AtomId>, Vec<AtomId>) {
        let mut only_a = Vec::new();
        let mut only_b = Vec::new();
        let (mut i, mut j) = (0, 0);
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                std::cmp::Ordering::Less => {
                    only_a.push(a[i]);
                    i += 1;
                }
                std::cmp::Ordering::Greater => {
                    only_b.push(b[j]);
                    j += 1;
                }
                std::cmp::Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        only_a.extend_from_slice(&a[i..]);
        only_b.extend_from_slice(&b[j..]);
        (only_a, only_b)
    }

    /// Unifies two effect rows using Rémy–Leijen row rewriting.
    /// Returns `true` if unification succeeded, `false` on a mismatch.
    pub fn unify(&mut self, a: RowVar, b: RowVar) -> bool {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return true;
        }
        let fa = self.flatten(a);
        let fb = self.flatten(b);
        if matches!(fa.end, TailEnd::Cycle) || matches!(fb.end, TailEnd::Cycle) {
            return false;
        }
        let (only_a, only_b) = Self::diff_sorted(&fa.atoms, &fb.atoms);
        match (fa.end, fb.end) {
            (TailEnd::Closed, TailEnd::Closed) => only_a.is_empty() && only_b.is_empty(),
            (TailEnd::Var(va), TailEnd::Closed) => {
                if !only_a.is_empty() {
                    return false;
                }
                self.set_term(
                    va,
                    RowTerm::Row {
                        atoms: only_b,
                        tail: None,
                    },
                );
                true
            }
            (TailEnd::Closed, TailEnd::Var(vb)) => {
                if !only_b.is_empty() {
                    return false;
                }
                self.set_term(
                    vb,
                    RowTerm::Row {
                        atoms: only_a,
                        tail: None,
                    },
                );
                true
            }
            (TailEnd::Var(va), TailEnd::Var(vb)) => {
                if va == vb {
                    return only_a.is_empty() && only_b.is_empty();
                }
                if only_a.is_empty() && only_b.is_empty() {
                    self.set_parent(va, vb);
                    return true;
                }
                let fresh = self.new_var();
                self.set_term(
                    va,
                    RowTerm::Row {
                        atoms: only_b,
                        tail: Some(fresh),
                    },
                );
                self.set_term(
                    vb,
                    RowTerm::Row {
                        atoms: only_a,
                        tail: Some(fresh),
                    },
                );
                true
            }
            (
                TailEnd::Param {
                    index: i1,
                    name: n1,
                },
                TailEnd::Param {
                    index: i2,
                    name: n2,
                },
            ) => i1 == i2 && n1 == n2 && only_a.is_empty() && only_b.is_empty(),
            (TailEnd::Var(va), TailEnd::Param { index, name }) => {
                if !only_a.is_empty() {
                    return false;
                }
                let tail = self.with_term(RowTerm::Param { index, name });
                self.set_term(
                    va,
                    RowTerm::Row {
                        atoms: only_b,
                        tail: Some(tail),
                    },
                );
                true
            }
            (TailEnd::Param { index, name }, TailEnd::Var(vb)) => {
                if !only_b.is_empty() {
                    return false;
                }
                let tail = self.with_term(RowTerm::Param { index, name });
                self.set_term(
                    vb,
                    RowTerm::Row {
                        atoms: only_a,
                        tail: Some(tail),
                    },
                );
                true
            }
            (TailEnd::Closed, TailEnd::Param { .. }) | (TailEnd::Param { .. }, TailEnd::Closed) => {
                false
            }
            (TailEnd::Cycle, _) | (_, TailEnd::Cycle) => unreachable!("handled above"),
        }
    }

    /// Closes any unbound open tail reachable from `rv`.
    pub fn default_unbound(&mut self, rv: RowVar) {
        let flat = self.flatten(rv);
        if let TailEnd::Var(root) = flat.end {
            self.set_term(
                root,
                RowTerm::Row {
                    atoms: Vec::new(),
                    tail: None,
                },
            );
        }
    }

    /// Returns the concrete sorted atoms currently known in `rv` (ignoring any open tail).
    #[cfg(test)]
    pub fn known_atoms(&mut self, rv: RowVar) -> Vec<AtomId> {
        self.flatten(rv).atoms
    }

    /// Freezes a row variable into an interned [`RowId`] inside `types`.
    pub fn freeze(&mut self, rv: RowVar, types: &mut Types, memo: &mut RowFreezeMemo) -> FrozenRow {
        let root = self.find(rv);
        if let Some(&known) = memo.get(&root) {
            return known;
        }
        let flat = self.flatten(rv);
        let frozen = match flat.end {
            TailEnd::Cycle => FrozenRow::Cycle,
            TailEnd::Closed | TailEnd::Var(_) => {
                FrozenRow::Row(types.intern_row(flat.atoms, RowTail::Closed))
            }
            TailEnd::Param { index, name } => {
                FrozenRow::Row(types.intern_row(flat.atoms, RowTail::Param { index, name }))
            }
        };
        memo.insert(root, frozen);
        frozen
    }

    /// Renders a row variable for diagnostics, e.g. `{}` or `{fs.read | ?e}`.
    pub fn show(&mut self, rv: RowVar, program: &Program) -> String {
        let flat = self.flatten(rv);
        let mut out = String::from("{");
        for (k, &atom) in flat.atoms.iter().enumerate() {
            if k > 0 {
                out.push_str(", ");
            }
            out.push_str(&program.atoms[atom.index()].show(&program.symbols));
        }
        match flat.end {
            TailEnd::Closed => {}
            TailEnd::Var(id) => {
                if !flat.atoms.is_empty() {
                    out.push_str(" | ");
                } else {
                    out.push_str("| ");
                }
                out.push_str(&format!("?e{id}"));
            }
            TailEnd::Param { name, .. } => {
                if !flat.atoms.is_empty() {
                    out.push_str(" | ");
                } else {
                    out.push_str("| ");
                }
                out.push_str(&program.symbols[name.index()]);
            }
            TailEnd::Cycle => out.push('…'),
        }
        out.push('}');
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn remy_leijen_unifies_disjoint_open_rows() {
        let mut rows = RowVars::default();
        let a = AtomId::new(0);
        let b = AtomId::new(1);
        let (r1, tail1) = rows.open(vec![a]);
        let (r2, tail2) = rows.open(vec![b]);
        assert!(rows.unify(r1, r2));
        assert_eq!(rows.known_atoms(r1), vec![a, b]);
        assert_eq!(rows.known_atoms(r2), vec![a, b]);
        // Both tails now point to a shared open tail variable after absorbing the missing atom.
        assert_eq!(rows.known_atoms(tail1), vec![b]);
        assert_eq!(rows.known_atoms(tail2), vec![a]);
    }

    #[test]
    fn closed_row_rejects_extra_label_from_open_row() {
        let mut rows = RowVars::default();
        let a = AtomId::new(0);
        let b = AtomId::new(1);
        let (open_b, _) = rows.open(vec![b]);
        let closed_a = rows.closed(vec![a]);
        assert!(!rows.unify(open_b, closed_a));
    }

    #[test]
    fn open_pure_row_absorbs_effectful_closed_row() {
        let mut rows = RowVars::default();
        let a = AtomId::new(0);
        let (open_empty, _) = rows.open(vec![]);
        let closed_a = rows.closed(vec![a]);
        assert!(rows.unify(open_empty, closed_a));
        assert_eq!(rows.known_atoms(open_empty), vec![a]);
        // Once unified with a closed row, the merged row is closed and rejects a second effect.
        let b = AtomId::new(1);
        let closed_b = rows.closed(vec![b]);
        assert!(!rows.unify(open_empty, closed_b));
    }

    #[test]
    fn trail_rolls_back_failed_row_unification() {
        let mut rows = RowVars::default();
        let a = AtomId::new(0);
        let b = AtomId::new(1);
        let (r1, _) = rows.open(vec![a]);
        let (r2, _) = rows.open(vec![b]);
        rows.begin_trail();
        assert!(rows.unify(r1, r2));
        assert_eq!(rows.known_atoms(r1), vec![a, b]);
        rows.rollback_trail();
        assert_eq!(rows.known_atoms(r1), vec![a]);
        assert_eq!(rows.known_atoms(r2), vec![b]);
    }

    #[test]
    fn duplicate_and_unsorted_atoms_canonicalize() {
        let mut rows = RowVars::default();
        let a = AtomId::new(0);
        let b = AtomId::new(1);
        let r1 = rows.closed(vec![b, a, b]);
        let r2 = rows.closed(vec![a, b]);
        assert!(rows.unify(r1, r2));
    }
}
