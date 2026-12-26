//! The type interner. Types are built from `Int`, declared data types and references. The
//! table holds only fully built types, so a type is one `u32` and equal types share an id.
//!
//! The interner is single-threaded. Sharding comes with parallel compilation, which will
//! replace this table per worker; nothing outside this module depends on the representation.

use std::collections::HashMap;

use crate::ids::{DefId, TypeId};
use crate::program::Def;

/// Whether a reference may only be read or may also be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RefMode {
    View,
    Edit,
}

impl RefMode {
    pub fn word(self) -> &'static str {
        match self {
            RefMode::View => "view",
            RefMode::Edit => "edit",
        }
    }
}

/// One interned type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Int,
    /// A declared data type, by its definition.
    Data(DefId),
    /// `ref[mode] T`: a reference to a place of type `T`.
    Ref(RefMode, TypeId),
    /// The type of a node that no pass has decided yet. Desugaring leaves each node it cannot
    /// type for inference, which replaces it; no later pass may read it.
    Unknown,
}

/// The interning table. `get` is O(1); `intern` is one hash lookup.
#[derive(Debug, Default)]
pub struct Types {
    table: Vec<Ty>,
    map: HashMap<Ty, TypeId>,
}

impl Types {
    pub fn new() -> Self {
        Self::default()
    }

    /// The id of a type, adding it on first use.
    pub fn intern(&mut self, ty: Ty) -> TypeId {
        if let Some(&id) = self.map.get(&ty) {
            return id;
        }
        let id = TypeId::new(self.table.len());
        self.table.push(ty);
        self.map.insert(ty, id);
        id
    }

    pub fn get(&self, id: TypeId) -> Ty {
        self.table[id.index()]
    }

    /// Renders a type for a message, naming data types from `defs`.
    ///
    /// Renders iteratively, so a deeply nested reference type cannot overflow the stack.
    pub fn show(&self, id: TypeId, defs: &[Def]) -> String {
        let mut refs = Vec::new();
        let mut current = id;
        loop {
            match self.get(current) {
                Ty::Ref(mode, inner) => {
                    refs.push(mode);
                    current = inner;
                }
                leaf => {
                    let mut out = String::new();
                    for mode in &refs {
                        out.push_str("ref ");
                        out.push_str(mode.word());
                        out.push(' ');
                    }
                    match leaf {
                        Ty::Int => out.push_str("Int"),
                        Ty::Unknown => out.push('?'),
                        Ty::Data(def) => out.push_str(&defs[def.index()].name),
                        Ty::Ref(..) => unreachable!("references are unwound above"),
                    }
                    return out;
                }
            }
        }
    }
}
