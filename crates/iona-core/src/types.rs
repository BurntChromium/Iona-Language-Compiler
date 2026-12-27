//! The type interner. Types are built from `Int`, declared data types and references. The
//! table holds only fully built types, so a type is one `u32` and equal types share an id.
//!
//! The interner is single-threaded. Sharding comes with parallel compilation, which will
//! replace this table per worker; nothing outside this module depends on the representation.

use std::collections::HashMap;

use crate::ids::{DefId, SymbolId, TypeId};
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
    /// A type parameter of the declaration whose parameters are in scope, by its position in that
    /// declaration's list. Within a generic body it is rigid: it is equal only to itself.
    Param {
        index: u32,
        name: SymbolId,
    },
    /// The application of a type constructor to one argument. `List[Int]` is `Apply(List, Int)`,
    /// and `Result[Int, String]` is `Apply(Apply(Result, Int), String)`: a spine, so a partial
    /// application is a type of its own.
    Apply(TypeId, TypeId),
    /// `ref[mode] T`: a reference to a place of type `T`.
    Ref(RefMode, TypeId),
    /// The associated type at `slot` of `trait_def`, of the type `of`: `S.Item` is the projection of
    /// `S`. Once `of`'s head is a data type, [`crate::Program::normalize`] replaces it by the
    /// implementation's type; while `of` is a type parameter it is rigid, and equal only to itself.
    Proj {
        trait_def: DefId,
        slot: u32,
        name: SymbolId,
        of: TypeId,
    },
    /// An error union `A | B`: its members are data types, two or more, by index into
    /// [`Types::unions`]. Only [`Types::union`] builds one, so equal unions share an index.
    Union(u32),
    /// The type of a node that no pass has decided yet. Desugaring leaves each node it cannot
    /// type for inference, which replaces it; no later pass may read it.
    Unknown,
}

/// The interning table. `get` is O(1); `intern` is one hash lookup.
#[derive(Clone, Debug, Default)]
pub struct Types {
    table: Vec<Ty>,
    map: HashMap<Ty, TypeId>,
    /// The members of each union, sorted and without repeats, by [`Ty::Union`]'s index.
    unions: Vec<Box<[DefId]>>,
    union_map: HashMap<Box<[DefId]>, u32>,
    /// The tag of each union's first constructor for each member, with the total last: the tags of
    /// a union's constructors are its members' constructors in canonical member order, then in
    /// declaration order. Set by [`Types::number_unions`].
    union_tags: Vec<Box<[u32]>>,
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

    /// The type of an error union of the given data types. Identity is decided here and nowhere
    /// else: the members are sorted and deduplicated, so the order and repetition of the written
    /// members do not matter, and a single member is that data type itself. Sorting is by definition
    /// index, so the result does not depend on the order the front end reads the members in.
    pub fn union(&mut self, members: &mut Vec<DefId>) -> TypeId {
        members.sort_unstable();
        members.dedup();
        if let [only] = members.as_slice() {
            return self.intern(Ty::Data(*only));
        }
        let key: Box<[DefId]> = members.as_slice().into();
        let index = match self.union_map.get(&key) {
            Some(&index) => index,
            None => {
                let index = self.unions.len() as u32;
                self.unions.push(key.clone());
                self.union_map.insert(key, index);
                index
            }
        };
        self.intern(Ty::Union(index))
    }

    /// The members of a union, in canonical order.
    pub fn union_members(&self, index: u32) -> &[DefId] {
        &self.unions[index as usize]
    }

    /// Numbers the constructors of every union: a member's constructors take the tags after the
    /// previous members', so a value of a member is widened by adding the member's offset. Called
    /// once the data types' constructors are known, and again when unions are added after that.
    /// Linear in the members of all unions.
    pub fn number_unions(&mut self, ctor_count: impl Fn(DefId) -> usize) {
        self.union_tags = self
            .unions
            .iter()
            .map(|members| {
                let mut tags = Vec::with_capacity(members.len() + 1);
                let mut next = 0u32;
                for &member in members.iter() {
                    tags.push(next);
                    next += ctor_count(member) as u32;
                }
                tags.push(next);
                tags.into_boxed_slice()
            })
            .collect();
    }

    /// The tag of a member's first constructor in a union, which is the offset its values are
    /// widened by. `None` when the member is not a member of the union.
    pub fn union_offset(&self, index: u32, member: DefId) -> Option<u32> {
        let members = self.union_members(index);
        let at = members.binary_search(&member).ok()?;
        self.union_tags.get(index as usize).map(|tags| tags[at])
    }

    /// The number of constructors of a union, from [`Types::number_unions`].
    pub fn union_ctor_count(&self, index: u32) -> u32 {
        self.union_tags
            .get(index as usize)
            .and_then(|tags| tags.last().copied())
            .unwrap_or(0)
    }

    /// The number of unions built so far.
    pub fn union_count(&self) -> usize {
        self.unions.len()
    }

    /// The id of a type that is already interned, without interning it.
    pub fn lookup(&self, ty: &Ty) -> Option<TypeId> {
        self.map.get(ty).copied()
    }

    /// The number of interned types.
    pub fn len(&self) -> usize {
        self.table.len()
    }

    pub fn is_empty(&self) -> bool {
        self.table.is_empty()
    }

    /// Renders a type for a message, naming data types from `defs`.
    ///
    /// The reference chain and the spine of an application are walked by loops; only the arguments
    /// of an application recurse, and their depth is the nesting of the written type.
    pub fn show(&self, id: TypeId, defs: &[Def], symbols: &[String]) -> String {
        let mut out = String::new();
        self.show_into(id, defs, symbols, &mut out);
        out
    }

    fn show_into(&self, id: TypeId, defs: &[Def], symbols: &[String], out: &mut String) {
        let mut refs = Vec::new();
        let mut current = id;
        while let Ty::Ref(mode, inner) = self.get(current) {
            refs.push(mode);
            current = inner;
        }
        for mode in &refs {
            out.push_str("ref ");
            out.push_str(mode.word());
            out.push(' ');
        }
        if let Ty::Proj { name, of, .. } = self.get(current) {
            self.show_into(of, defs, symbols, out);
            out.push('.');
            out.push_str(&symbols[name.index()]);
            return;
        }
        // The spine of an application: its head, then its arguments from the left.
        let mut args = Vec::new();
        let mut head = current;
        while let Ty::Apply(f, arg) = self.get(head) {
            args.push(arg);
            head = f;
        }
        match self.get(head) {
            Ty::Int => out.push_str("Int"),
            Ty::Unknown => out.push('?'),
            Ty::Data(def) => out.push_str(&defs[def.index()].name),
            Ty::Union(index) => {
                for (k, member) in self.unions[index as usize].iter().enumerate() {
                    if k > 0 {
                        out.push_str(" | ");
                    }
                    out.push_str(&defs[member.index()].name);
                }
            }
            Ty::Param { name, .. } => out.push_str(&symbols[name.index()]),
            Ty::Apply(..) | Ty::Ref(..) | Ty::Proj { .. } => {
                unreachable!("the spine, the references and the projections are unwound")
            }
        }
        if !args.is_empty() {
            out.push('[');
            for (k, &arg) in args.iter().rev().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                self.show_into(arg, defs, symbols, out);
            }
            out.push(']');
        }
    }
}
