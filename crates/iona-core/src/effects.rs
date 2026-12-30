//! Effect rows: the host labels a definition may perform.
//!
//! An [`Atom`] is one label, `resource.op["index"]`, or `resource.*` for every operation of a
//! resource. Atoms are interned in [`crate::Program::atoms`], and a row is a sorted set of atom
//! ids. Each definition carries its [`Effects`]: what its source declares, and the row it may
//! perform. Infer computes the second from the bodies, and no other pass computes it.
//!
//! Covering is decided here and nowhere else: [`Atom::covered_by`] says when one label allows
//! another, and [`EffectRow::covers`] says when a declared row allows an atom.

use std::collections::{HashMap, HashSet};

use crate::ids::SymbolId;
use crate::index::{IndexKind, covers_index};

/// One host label. `op` is absent for `resource.*`, and `index` is absent when the label is not
/// restricted to one index: an absent index covers every index of the operation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Atom {
    pub resource: SymbolId,
    pub op: Option<SymbolId>,
    pub index: Option<String>,
}

impl Atom {
    /// Whether a label written as `other` allows this one using exact index equality.
    pub fn covered_by(&self, other: &Atom) -> bool {
        self.covered_by_domain(other, IndexKind::Exact)
    }

    /// Whether a label written as `other` allows this one under the resource's index domain.
    pub fn covered_by_domain(&self, other: &Atom, kind: IndexKind) -> bool {
        if self.resource != other.resource {
            return false;
        }
        if other.op.is_some() && other.op != self.op {
            return false;
        }
        match (&other.index, &self.index) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(granted), Some(requested)) => covers_index(kind, granted, requested),
        }
    }

    /// The label as written, for a message: `fs.read["/tmp"]`.
    pub fn show(&self, symbols: &[String]) -> String {
        let mut out = symbols[self.resource.index()].clone();
        out.push('.');
        match self.op {
            Some(op) => out.push_str(&symbols[op.index()]),
            None => out.push('*'),
        }
        if let Some(index) = &self.index {
            out.push_str("[\"");
            out.push_str(index);
            out.push_str("\"]");
        }
        out
    }
}

/// The id of an interned atom, an index into [`crate::Program::atoms`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct AtomId(u32);

impl AtomId {
    pub fn new(index: usize) -> Self {
        AtomId(u32::try_from(index).expect("atom index fits in u32"))
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The id of an interned effect row, an index into [`crate::Types`]'s row table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RowId(u32);

impl RowId {
    pub fn new(index: usize) -> Self {
        RowId(u32::try_from(index).expect("row index fits in u32"))
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// The tail of an effect row: closed (`{ ℓ̄ }`) or open with a row parameter (`{ ℓ̄ | e }`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RowTail {
    Closed,
    Param { index: u32, name: SymbolId },
}

/// An interned effect row: a sorted, deduplicated set of host atoms plus a tail.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct EffRow {
    /// Sorted, deduplicated host labels.
    pub atoms: Box<[AtomId]>,
    pub tail: RowTail,
}

impl EffRow {
    pub fn is_closed(&self) -> bool {
        matches!(self.tail, RowTail::Closed)
    }

    pub fn is_empty_closed(&self) -> bool {
        self.atoms.is_empty() && self.is_closed()
    }

    /// Formats the row for diagnostics, e.g. `{}` or `{fs.read, net.send | e}`.
    pub fn show(&self, atoms: &[Atom], symbols: &[String]) -> String {
        let mut out = String::from("{");
        for (k, &atom) in self.atoms.iter().enumerate() {
            if k > 0 {
                out.push_str(", ");
            }
            out.push_str(&atoms[atom.index()].show(symbols));
        }
        if let RowTail::Param { name, .. } = self.tail {
            if !self.atoms.is_empty() {
                out.push_str(" | ");
            } else {
                out.push_str("| ");
            }
            out.push_str(&symbols[name.index()]);
        }
        out.push('}');
        out
    }
}

/// A set of atoms, sorted and without repeats.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EffectRow(Vec<AtomId>);

impl EffectRow {
    /// The row of the given atoms. Sorts and removes repeats, so the order they are given in does
    /// not matter.
    pub fn from_atoms(mut atoms: Vec<AtomId>) -> Self {
        atoms.sort_unstable();
        atoms.dedup();
        EffectRow(atoms)
    }

    /// The atoms of the row, in increasing order.
    pub fn atoms(&self) -> &[AtomId] {
        &self.0
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    /// Whether some atom of `declared` allows the atom `id`, which is interned in `atoms`.
    pub fn covers(&self, atoms: &[Atom], id: AtomId) -> bool {
        covers_atom(&self.0, atoms, id)
    }

    /// Returns the sorted union of two effect rows without duplicates.
    pub fn union(&self, other: &EffectRow) -> EffectRow {
        let mut combined = Vec::with_capacity(self.0.len() + other.0.len());
        combined.extend_from_slice(&self.0);
        combined.extend_from_slice(&other.0);
        EffectRow::from_atoms(combined)
    }

    /// Whether every atom in `self` is allowed by `declared`.
    pub fn is_covered_by(&self, declared: &CoveredSet, atoms: &[Atom]) -> bool {
        self.0.iter().all(|&id| declared.covers(atoms, id))
    }
}

/// Indexed view of a declared row for O(1) amortized [`CoveredSet::covers`] queries on
/// unindexed/wildcard/exact atoms, plus per-`(resource, op)` domain matching for indexed atoms.
#[derive(Clone, Debug, Default)]
pub struct CoveredSet {
    exact: HashSet<AtomId>,
    any_index: HashSet<(SymbolId, SymbolId)>,
    any_op: HashSet<SymbolId>,
    indexed: HashMap<(SymbolId, Option<SymbolId>), Vec<AtomId>>,
}

impl CoveredSet {
    /// Builds an index from a declared row's atoms in O(|row|) time.
    pub fn from_row(row: &[AtomId], atoms: &[Atom]) -> Self {
        let mut set = CoveredSet {
            exact: HashSet::with_capacity(row.len()),
            any_index: HashSet::new(),
            any_op: HashSet::new(),
            indexed: HashMap::new(),
        };
        for &id in row {
            let atom = &atoms[id.index()];
            match (atom.op, &atom.index) {
                (None, None) => {
                    set.any_op.insert(atom.resource);
                }
                (Some(op), None) => {
                    set.any_index.insert((atom.resource, op));
                }
                _ => {
                    set.exact.insert(id);
                    set.indexed
                        .entry((atom.resource, atom.op))
                        .or_default()
                        .push(id);
                }
            }
        }
        set
    }

    /// Whether some atom in the indexed row allows `id` under exact index equality.
    #[inline]
    pub fn covers(&self, atoms: &[Atom], id: AtomId) -> bool {
        self.covers_with_domain(atoms, id, |_| IndexKind::Exact)
    }

    /// Whether some atom in the indexed row allows `id` under each resource's [`IndexKind`].
    #[inline]
    pub fn covers_with_domain(
        &self,
        atoms: &[Atom],
        id: AtomId,
        domain: impl Fn(SymbolId) -> IndexKind,
    ) -> bool {
        let atom = &atoms[id.index()];
        if self.any_op.contains(&atom.resource) {
            return true;
        }
        if let Some(op) = atom.op
            && self.any_index.contains(&(atom.resource, op))
        {
            return true;
        }
        if self.exact.contains(&id) {
            return true;
        }
        if atom.index.is_none() {
            return false;
        }
        let kind = domain(atom.resource);
        if kind == IndexKind::Exact {
            return false;
        }
        if let Some(cands) = self.indexed.get(&(atom.resource, atom.op))
            && cands
                .iter()
                .any(|&d| atom.covered_by_domain(&atoms[d.index()], kind))
        {
            return true;
        }
        if atom.op.is_some()
            && let Some(cands) = self.indexed.get(&(atom.resource, None))
        {
            return cands
                .iter()
                .any(|&d| atom.covered_by_domain(&atoms[d.index()], kind));
        }
        false
    }
}

/// Whether some atom of `row`, a sorted set of atom ids, allows the atom `id`, which is interned in
/// `atoms`. [`EffectRow::covers`] is this for a row's own atoms.
pub fn covers_atom(row: &[AtomId], atoms: &[Atom], id: AtomId) -> bool {
    let atom = &atoms[id.index()];
    row.iter().any(|&d| atom.covered_by(&atoms[d.index()]))
}

/// What a definition's source declares its row to be.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum Declared {
    /// No annotation: the definition performs nothing.
    #[default]
    Empty,
    /// `! {...}`: the definition may perform at most these.
    Written(EffectRow),
    /// `!!`: the row is whatever the body performs, and it is checked against nothing.
    Inferred,
}

/// A definition's effects. `declared` is the source's word for them. `row` is what the definition
/// may perform: for a definition without a body, its declared row (or none); for one with a body,
/// the row Infer computed from the body. Calls carry the callee's `row`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Effects {
    pub declared: Declared,
    pub row: EffectRow,
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn covered_set_matches_covers_atom_on_all_combinations() {
        let fs = SymbolId::new(0);
        let net = SymbolId::new(1);
        let read = SymbolId::new(2);
        let write = SymbolId::new(3);
        let atoms = vec![
            Atom {
                resource: fs,
                op: None,
                index: None,
            },
            Atom {
                resource: fs,
                op: Some(read),
                index: None,
            },
            Atom {
                resource: fs,
                op: Some(read),
                index: Some("/tmp".to_owned()),
            },
            Atom {
                resource: fs,
                op: Some(write),
                index: Some("/tmp".to_owned()),
            },
            Atom {
                resource: net,
                op: Some(read),
                index: None,
            },
            Atom {
                resource: net,
                op: None,
                index: Some("local".to_owned()),
            },
        ];
        let all_ids: Vec<AtomId> = (0..atoms.len()).map(AtomId::new).collect();
        for &d in &all_ids {
            let row = EffectRow::from_atoms(vec![d]);
            let set = CoveredSet::from_row(row.atoms(), &atoms);
            for &q in &all_ids {
                assert_eq!(
                    set.covers(&atoms, q),
                    covers_atom(row.atoms(), &atoms, q),
                    "declared={d:?} query={q:?}"
                );
            }
        }
        let u = EffectRow::from_atoms(vec![AtomId::new(1), AtomId::new(4)])
            .union(&EffectRow::from_atoms(vec![AtomId::new(2), AtomId::new(4)]));
        assert_eq!(u.atoms().len(), 3);
        let set_all = CoveredSet::from_row(&[AtomId::new(0), AtomId::new(4)], &atoms);
        assert!(u.is_covered_by(&set_all, &atoms));
    }
}
