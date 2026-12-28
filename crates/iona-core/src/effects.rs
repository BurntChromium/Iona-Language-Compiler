//! Effect rows: the host labels a definition may perform.
//!
//! An [`Atom`] is one label, `resource.op["index"]`, or `resource.*` for every operation of a
//! resource. Atoms are interned in [`crate::Program::atoms`], and a row is a sorted set of atom
//! ids. Each definition carries its [`Effects`]: what its source declares, and the row it may
//! perform. Infer computes the second from the bodies, and no other pass computes it.
//!
//! Covering is decided here and nowhere else: [`Atom::covered_by`] says when one label allows
//! another, and [`EffectRow::covers`] says when a declared row allows an atom.

use std::collections::HashSet;

use crate::ids::SymbolId;

/// One host label. `op` is absent for `resource.*`, and `index` is absent when the label is not
/// restricted to one index: an absent index covers every index of the operation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Atom {
    pub resource: SymbolId,
    pub op: Option<SymbolId>,
    pub index: Option<String>,
}

impl Atom {
    /// Whether a label written as `other` allows this one: the same resource, the same operation
    /// or any operation, and the same index or any index. Compared only by equality; index domains
    /// are not compared yet.
    pub fn covered_by(&self, other: &Atom) -> bool {
        self.resource == other.resource
            && (other.op.is_none() || other.op == self.op)
            && (other.index.is_none() || other.index == self.index)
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
}

/// Indexed view of a declared row for O(1) amortized [`CoveredSet::covers`] queries.
///
/// Matches [`Atom::covered_by`] identically: an atom `a` is covered when either
/// - its exact `AtomId` is present,
/// - `(a.resource, op)` is present with no index restriction, or
/// - `a.resource.*` is present with no op/index restriction.
#[derive(Clone, Debug, Default)]
pub struct CoveredSet {
    exact: HashSet<AtomId>,
    any_index: HashSet<(SymbolId, SymbolId)>,
    any_op: HashSet<SymbolId>,
}

impl CoveredSet {
    /// Builds an index from a declared row's atoms in O(|row|) time.
    pub fn from_row(row: &[AtomId], atoms: &[Atom]) -> Self {
        let mut set = CoveredSet {
            exact: HashSet::with_capacity(row.len()),
            any_index: HashSet::new(),
            any_op: HashSet::new(),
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
                }
            }
        }
        set
    }

    /// Whether some atom in the indexed row allows `id`.
    #[inline]
    pub fn covers(&self, atoms: &[Atom], id: AtomId) -> bool {
        let atom = &atoms[id.index()];
        if self.any_op.contains(&atom.resource) {
            return true;
        }
        if let Some(op) = atom.op
            && self.any_index.contains(&(atom.resource, op))
        {
            return true;
        }
        self.exact.contains(&id)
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
