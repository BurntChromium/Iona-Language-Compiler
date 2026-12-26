//! The type facts the ownership judgment needs: the fields of a constructor, the payload types
//! of a type (for the alias kill), and copyability. The payload and copy facts are memoized per
//! interned type, so each is computed once however many writes and copies mention it.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use iona_core::{DefId, DefKind, Named, Program, RefMode, Ty, TypeId};

pub struct Env<'a> {
    pub program: &'a Program,
    payloads: RefCell<HashMap<TypeId, Rc<[TypeId]>>>,
}

impl<'a> Env<'a> {
    pub fn new(program: &'a Program) -> Self {
        Env {
            program,
            payloads: RefCell::new(HashMap::new()),
        }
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

    pub fn data_of(&self, ty: TypeId) -> Option<DefId> {
        match self.ty(ty) {
            Ty::Data(def) => Some(def),
            _ => None,
        }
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

    /// The types a write of `tau` can change the variant of: every type reached from a payload of
    /// a sum that `tau` contains through products, at any depth. A reference of one of these
    /// types, under another root, may dangle after a write of `tau`
    /// (`Ty.inPayloadB` in the Lean model).
    pub fn payloads(&self, tau: TypeId) -> Rc<[TypeId]> {
        if let Some(found) = self.payloads.borrow().get(&tau) {
            return Rc::clone(found);
        }
        let found: Rc<[TypeId]> = self.compute_payloads(tau).into();
        self.payloads.borrow_mut().insert(tau, Rc::clone(&found));
        found
    }

    fn compute_payloads(&self, tau: TypeId) -> Vec<TypeId> {
        // The sums reached from `tau` through single-constructor data (products), `tau` included.
        let mut sums = Vec::new();
        let mut seen = HashSet::new();
        let mut work = vec![tau];
        while let Some(t) = work.pop() {
            if !seen.insert(t) {
                continue;
            }
            let Some(data) = self.data_of(t) else {
                continue;
            };
            let ctors = self.ctors(data);
            match ctors {
                [only] => {
                    for field in self.ctor_fields(*only) {
                        work.extend(field.ty);
                    }
                }
                [_, _, ..] => sums.push(data),
                [] => {}
            }
        }
        // Everything reached from a sum's payload, at any depth. The payload types themselves
        // are included, so a reference to a whole payload dies too.
        let mut out = Vec::new();
        let mut seen = HashSet::new();
        let mut work = Vec::new();
        for data in sums {
            for &ctor in self.ctors(data) {
                for field in self.ctor_fields(ctor) {
                    work.extend(field.ty);
                }
            }
        }
        while let Some(t) = work.pop() {
            if !seen.insert(t) {
                continue;
            }
            out.push(t);
            if let Some(data) = self.data_of(t) {
                for &ctor in self.ctors(data) {
                    for field in self.ctor_fields(ctor) {
                        work.extend(field.ty);
                    }
                }
            }
        }
        out
    }

    /// Whether a value of `ty` can be copied: every part of it must be plain. Integers and
    /// references are plain, and a data type is plain when all its fields are. Every type the
    /// language has today is plain, so this holds for all of them; a later owned leaf makes the
    /// copy check fail at the copy that needs it.
    pub fn copyable(&self, ty: TypeId) -> bool {
        let mut seen = HashSet::new();
        let mut work = vec![ty];
        while let Some(t) = work.pop() {
            if !seen.insert(t) {
                continue;
            }
            match self.ty(t) {
                Ty::Int | Ty::Ref(..) => {}
                Ty::Data(data) => {
                    for &ctor in self.ctors(data) {
                        for field in self.ctor_fields(ctor) {
                            work.extend(field.ty);
                        }
                    }
                }
            }
        }
        true
    }
}
