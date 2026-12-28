//! The type facts the ownership judgment needs: the fields of a constructor, the payload types
//! of a type (for the alias kill), and copyability. The payload and copy facts are memoized per
//! interned type, so each is computed once however many writes and copies mention it.

use std::cell::RefCell;
use std::collections::HashMap;

use super::store::{CONTENTS, ELEMENT, Step};
use iona_core::{DefId, DefKind, Lang, Named, Program, RefMode, Ty, TypeId};

/// Which references a type holds, as far as the reference rules need: whether any part of a value
/// of the type is a reference, and whether any such reference may be written.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct RefFacts {
    pub holds: bool,
    pub edit: bool,
}

pub struct Env<'a> {
    pub program: &'a Program,
    ref_facts: RefCell<HashMap<TypeId, RefFacts>>,
    /// The implementations of each trait method, by the method's definition. A call to a trait
    /// method runs one of them, which one is decided only when the call is instantiated, so its
    /// effects are those of all of them.
    implementations: HashMap<usize, Vec<usize>>,
    /// The trait methods each implementation method implements: the inverse of `implementations`.
    implements: HashMap<usize, Vec<usize>>,
}

impl<'a> Env<'a> {
    pub fn new(program: &'a Program) -> Self {
        let mut implementations: HashMap<usize, Vec<usize>> = HashMap::new();
        let mut implements: HashMap<usize, Vec<usize>> = HashMap::new();
        for def in &program.defs {
            let DefKind::Impl {
                trait_def, methods, ..
            } = &def.kind
            else {
                continue;
            };
            let DefKind::Trait { methods: required } = &program.defs[trait_def.index()].kind else {
                continue;
            };
            for (&required, implemented) in required.iter().zip(methods) {
                if let Some(implemented) = implemented {
                    implementations
                        .entry(required.index())
                        .or_default()
                        .push(implemented.index());
                    implements
                        .entry(implemented.index())
                        .or_default()
                        .push(required.index());
                }
            }
        }
        Env {
            program,
            ref_facts: RefCell::new(HashMap::new()),
            implementations,
            implements,
        }
    }

    /// The implementations of a trait method, or none when the definition is not one.
    pub fn implementations(&self, method: usize) -> &[usize] {
        self.implementations.get(&method).map_or(&[], Vec::as_slice)
    }

    /// Every trait method with implementations, with those implementations.
    pub fn trait_methods(&self) -> impl Iterator<Item = (usize, &[usize])> {
        self.implementations
            .iter()
            .map(|(&method, impls)| (method, impls.as_slice()))
    }

    /// The trait methods an implementation method implements, or none when it implements none.
    pub fn implemented_methods(&self, implementation: usize) -> &[usize] {
        self.implements
            .get(&implementation)
            .map_or(&[], Vec::as_slice)
    }

    pub fn ty(&self, ty: TypeId) -> Ty {
        self.program.types.get(ty)
    }

    /// The reference's mode and referent, when `ty` is a reference.
    pub fn deref(&self, ty: TypeId) -> Option<(RefMode, TypeId)> {
        match self.ty(ty) {
            Ty::Ref(mode, inner) => Some((mode, inner)),
            _ => None,
        }
    }

    /// The data type of a type, or of the head of an application.
    pub fn data_of(&self, ty: TypeId) -> Option<DefId> {
        let mut cur = ty;
        loop {
            match self.ty(cur) {
                Ty::Data(def) => return Some(def),
                Ty::Apply(head, _) => cur = head,
                _ => return None,
            }
        }
    }

    /// The type of a field of a record-like type (one constructor), at the type: the field's type
    /// with the type's arguments substituted.
    pub fn record_field(&self, parent: TypeId, field: u32) -> Option<TypeId> {
        let data = self.data_of(parent)?;
        let ctor = self.ctors(data).first().copied()?;
        self.program.field_type(parent, ctor, field as usize)
    }

    /// The name of a type parameter, when the type is one.
    pub fn param_name(&self, ty: TypeId) -> Option<&'a str> {
        match self.ty(ty) {
            Ty::Param { name, .. } => Some(self.program.symbols[name.index()].as_str()),
            _ => None,
        }
    }

    /// Whether a value of `ty` holds a reference inside it: a sum or record with a reference in a
    /// field, or an applied type with one as an argument. A reference itself is not one (a call that
    /// returns a reference is handled by the reference rules), so it is `false` here.
    pub fn holds_reference(&self, ty: TypeId) -> bool {
        !matches!(self.ty(ty), Ty::Ref(..)) && self.ref_facts(ty).holds
    }

    /// The mode of the references a value of `ty` holds: edit when any of them is an edit reference.
    pub fn sum_mode(&self, ty: TypeId) -> RefMode {
        if self.ref_facts(ty).edit {
            RefMode::Mut
        } else {
            RefMode::View
        }
    }

    /// The reference facts of a type, memoized per interned type. A type under evaluation has none:
    /// that is the least fixed point over a recursive type, so the walk ends at each type once.
    pub fn ref_facts(&self, ty: TypeId) -> RefFacts {
        if let Some(&facts) = self.ref_facts.borrow().get(&ty) {
            return facts;
        }
        self.ref_facts.borrow_mut().insert(ty, RefFacts::default());
        let mut facts = RefFacts::default();
        let mut join = |other: RefFacts| {
            facts.holds |= other.holds;
            facts.edit |= other.edit;
        };
        match self.ty(ty) {
            Ty::Ref(mode, inner) => {
                join(RefFacts {
                    holds: true,
                    edit: mode == RefMode::Mut || self.ref_facts(inner).edit,
                });
            }
            Ty::Apply(head, arg) => {
                join(self.ref_facts(head));
                join(self.ref_facts(arg));
                join(self.field_facts(ty));
            }
            Ty::Data(_) => join(self.field_facts(ty)),
            _ => {}
        }
        self.ref_facts.borrow_mut().insert(ty, facts);
        facts
    }

    /// The reference facts of the fields of a data type at `ty`, over every constructor.
    fn field_facts(&self, ty: TypeId) -> RefFacts {
        let mut out = RefFacts::default();
        let Some(data) = self.data_of(ty) else {
            return out;
        };
        for &ctor in self.ctors(data) {
            for field in self.field_types(ty, ctor) {
                let facts = self.ref_facts(field);
                out.holds |= facts.holds;
                out.edit |= facts.edit;
            }
        }
        out
    }

    /// The element type of a buffer, when `ty` (or the referent of a reference to it) is one. The one
    /// place that reads a buffer's element, so the element a step names, the contents a write frees
    /// and the element a call's result refers to all agree.
    pub fn buffer_element(&self, ty: TypeId) -> Option<TypeId> {
        let inner = self.deref(ty).map_or(ty, |(_, inner)| inner);
        match self.ty(inner) {
            Ty::Apply(_, elem)
                if matches!(self.data_of(inner), Some(d)
                    if Some(d) == self.program.lang.get(Lang::Buf)
                        || Some(d) == self.program.lang.get(Lang::Slice)
                        || Some(d) == self.program.lang.get(Lang::Frozen)) =>
            {
                Some(elem)
            }
            _ => None,
        }
    }

    /// The type of the place a step reaches from a place of type `parent`, read at that type. A
    /// step recorded in a callee's contract carries the callee's declared type, so an instance
    /// reads it again here: the field of the constructor at the actual type, or the element of an
    /// actual buffer. A type the step does not name keeps the step's own type.
    pub fn step_ty(&self, parent: TypeId, step: Step) -> TypeId {
        let inner = self.deref(parent).map_or(parent, |(_, inner)| inner);
        if step.ctor == CONTENTS {
            return inner;
        }
        let Some(data) = self.data_of(inner) else {
            return step.ty;
        };
        if step.ctor == ELEMENT {
            return self.buffer_element(inner).unwrap_or(step.ty);
        }
        let Some(&ctor) = self.ctors(data).get(step.ctor as usize) else {
            return step.ty;
        };
        self.program
            .field_type(inner, ctor, step.field as usize)
            .unwrap_or(step.ty)
    }

    /// The types of the fields of a constructor, at a parent type, in declaration order.
    fn field_types(&self, parent: TypeId, ctor: DefId) -> Vec<TypeId> {
        (0..self.ctor_fields(ctor).len())
            .filter_map(|field| self.program.field_type(parent, ctor, field))
            .collect()
    }

    /// The constructors of a data type, in declaration order.
    pub fn ctors(&self, data: DefId) -> &'a [DefId] {
        match &self.program.defs[data.index()].kind {
            DefKind::Data { ctors } => ctors,
            _ => &[],
        }
    }

    /// The position of a constructor in its data type.
    pub fn ctor_index(&self, ctor: DefId) -> u32 {
        match &self.program.defs[ctor.index()].kind {
            DefKind::Ctor { index, .. } => *index,
            _ => 0,
        }
    }

    /// The fields of a constructor, in declaration order.
    pub fn ctor_fields(&self, ctor: DefId) -> &'a [Named] {
        match &self.program.defs[ctor.index()].kind {
            DefKind::Ctor { fields, .. } => fields,
            _ => &[],
        }
    }

    /// Whether a value of `ty` can be copied. The capability of every type is decided once by the
    /// core, so this is a lookup: an owned type has no copy, and every other type is plain.
    pub fn copyable(&self, ty: TypeId) -> bool {
        iona_core::copyable_in(&self.program.cap_ty, ty)
    }
}
