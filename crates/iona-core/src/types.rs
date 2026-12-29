//! The type interner. Types are built from `Int`, declared data types and references. The
//! table holds only fully built types, so a type is one `u32` and equal types share an id.
//!
//! The interner is single-threaded. Sharding comes with parallel compilation, which will
//! replace this table per worker; nothing outside this module depends on the representation.

use std::collections::HashMap;

use crate::effects::{Atom, AtomId, EffRow, RowId, RowTail};
use crate::ids::{DefId, SymbolId, TypeId};
use crate::program::Def;

/// The id of an interned function signature, an index into [`Types::fns`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FnSigId(u32);

impl FnSigId {
    pub fn new(index: usize) -> Self {
        FnSigId(u32::try_from(index).expect("function signature index fits in u32"))
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// A function value type signature: `(params) -> ret ! row`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FnSig {
    pub params: Box<[TypeId]>,
    pub ret: TypeId,
    pub row: RowId,
    pub once: bool,
    pub partial: bool,
}

/// Whether a reference may only be read or may also be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RefMode {
    View,
    Mut,
}

impl RefMode {
    pub fn word(self) -> &'static str {
        match self {
            RefMode::View => "view",
            RefMode::Mut => "mut",
        }
    }
}

/// The id of an interned binary session type, an index into [`Types::sessions`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SessionId(u32);

impl SessionId {
    pub fn new(index: usize) -> Self {
        SessionId(u32::try_from(index).expect("session index fits in u32"))
    }

    pub fn index(self) -> usize {
        self.0 as usize
    }
}

/// One interned binary session type (iso-recursive with de Bruijn indices).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SessionTy {
    /// `!T.S`: send a value of type `T`, then continue as `S`.
    Send(TypeId, SessionId),
    /// `?T.S`: receive a value of type `T`, then continue as `S`.
    Recv(TypeId, SessionId),
    /// `⊕E{c -> S_c}`: internal choice labelled by enum `E`'s constructor tags (sorted by tag).
    Choose(DefId, Box<[(u32, SessionId)]>),
    /// `&E{c -> S_c}`: external choice labelled by enum `E`'s constructor tags (sorted by tag).
    Offer(DefId, Box<[(u32, SessionId)]>),
    /// `end`: session termination.
    End,
    /// `rec X.S`: iso-recursive binder (referenced inside `S` via `Var(0)`).
    Rec(SessionId),
    /// De Bruijn index pointing to an enclosing `Rec`.
    Var(u32),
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
    /// A first-class function type `(T1) (T2) -> R ! row`, by index into [`Types::fns`].
    Fn(FnSigId),
    /// A session type of kind `Session`, by index into [`Types::sessions`].
    Session(SessionId),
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
    /// Interned effect rows (closed and open), indexed by [`RowId`].
    rows: Vec<EffRow>,
    row_map: HashMap<EffRow, RowId>,
    /// Interned function type signatures, indexed by [`FnSigId`].
    fns: Vec<FnSig>,
    fn_map: HashMap<FnSig, FnSigId>,
    /// Interned session types, indexed by [`SessionId`].
    sessions: Vec<SessionTy>,
    session_map: HashMap<SessionTy, SessionId>,
    /// Memoized `dual(s)` table indexed by `SessionId`.
    dual_cache: Vec<Option<SessionId>>,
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

    /// Interns an effect row (sorting and deduplicating `atoms` for canonical identity).
    pub fn intern_row(&mut self, mut atoms: Vec<AtomId>, tail: RowTail) -> RowId {
        atoms.sort_unstable();
        atoms.dedup();
        let row = EffRow {
            atoms: atoms.into_boxed_slice(),
            tail,
        };
        if let Some(&id) = self.row_map.get(&row) {
            return id;
        }
        let id = RowId::new(self.rows.len());
        self.rows.push(row.clone());
        self.row_map.insert(row, id);
        id
    }

    /// The interned effect row for `id`.
    pub fn row(&self, id: RowId) -> &EffRow {
        &self.rows[id.index()]
    }

    /// Interns a function signature and returns its [`TypeId`].
    pub fn intern_fn(&mut self, sig: FnSig) -> TypeId {
        let sig_id = if let Some(&id) = self.fn_map.get(&sig) {
            id
        } else {
            let id = FnSigId::new(self.fns.len());
            self.fns.push(sig.clone());
            self.fn_map.insert(sig, id);
            id
        };
        self.intern(Ty::Fn(sig_id))
    }

    /// The interned function signature for `id`.
    pub fn fn_sig(&self, id: FnSigId) -> &FnSig {
        &self.fns[id.index()]
    }

    /// Interns a session type (sorting choice arms by constructor tag for canonical identity).
    pub fn intern_session(&mut self, mut ty: SessionTy) -> SessionId {
        match &mut ty {
            SessionTy::Choose(_, arms) | SessionTy::Offer(_, arms) => {
                arms.sort_unstable_by_key(|&(tag, _)| tag);
            }
            _ => {}
        }
        if let Some(&id) = self.session_map.get(&ty) {
            return id;
        }
        let id = SessionId::new(self.sessions.len());
        self.sessions.push(ty.clone());
        self.session_map.insert(ty, id);
        self.dual_cache.push(None);
        id
    }

    /// The interned session type for `id`.
    pub fn session(&self, id: SessionId) -> &SessionTy {
        &self.sessions[id.index()]
    }

    /// Computes and memoizes the session dual (`!`↔`?`, `⊕`↔`&`).
    ///
    /// Preserves `End`, `Rec`, and de Bruijn `Var` indices, so `dual(dual(s)) == s`.
    pub fn dual(&mut self, id: SessionId) -> SessionId {
        if let Some(cached) = self.dual_cache[id.index()] {
            return cached;
        }
        let ty = self.sessions[id.index()].clone();
        let d = match ty {
            SessionTy::Send(t, next) => {
                let next_d = self.dual(next);
                self.intern_session(SessionTy::Recv(t, next_d))
            }
            SessionTy::Recv(t, next) => {
                let next_d = self.dual(next);
                self.intern_session(SessionTy::Send(t, next_d))
            }
            SessionTy::Choose(def, arms) => {
                let arms_d: Box<[(u32, SessionId)]> = arms
                    .iter()
                    .map(|&(tag, next)| (tag, self.dual(next)))
                    .collect();
                self.intern_session(SessionTy::Offer(def, arms_d))
            }
            SessionTy::Offer(def, arms) => {
                let arms_d: Box<[(u32, SessionId)]> = arms
                    .iter()
                    .map(|&(tag, next)| (tag, self.dual(next)))
                    .collect();
                self.intern_session(SessionTy::Choose(def, arms_d))
            }
            SessionTy::End => id,
            SessionTy::Rec(body) => {
                let body_d = self.dual(body);
                self.intern_session(SessionTy::Rec(body_d))
            }
            SessionTy::Var(_) => id,
        };
        self.dual_cache[id.index()] = Some(d);
        self.dual_cache[d.index()] = Some(id);
        d
    }

    /// Unfolds a top-level `SessionTy::Rec(body)` once (iso-recursive step).
    /// Non-recursive session types are returned unchanged.
    pub fn unfold_once(&mut self, id: SessionId) -> SessionId {
        match self.sessions[id.index()].clone() {
            SessionTy::Rec(body) => {
                let mut memo = HashMap::new();
                self.subst_session_var(body, 0, id, &mut memo)
            }
            _ => id,
        }
    }

    fn subst_session_var(
        &mut self,
        id: SessionId,
        depth: u32,
        repl: SessionId,
        memo: &mut HashMap<(SessionId, u32), SessionId>,
    ) -> SessionId {
        if let Some(&cached) = memo.get(&(id, depth)) {
            return cached;
        }
        let result = match self.sessions[id.index()].clone() {
            SessionTy::Var(idx) if idx == depth => repl,
            SessionTy::Var(_) | SessionTy::End => id,
            SessionTy::Rec(body) => {
                let new_body = self.subst_session_var(body, depth + 1, repl, memo);
                if new_body == body {
                    id
                } else {
                    self.intern_session(SessionTy::Rec(new_body))
                }
            }
            SessionTy::Send(t, next) => {
                let new_next = self.subst_session_var(next, depth, repl, memo);
                if new_next == next {
                    id
                } else {
                    self.intern_session(SessionTy::Send(t, new_next))
                }
            }
            SessionTy::Recv(t, next) => {
                let new_next = self.subst_session_var(next, depth, repl, memo);
                if new_next == next {
                    id
                } else {
                    self.intern_session(SessionTy::Recv(t, new_next))
                }
            }
            SessionTy::Choose(def, arms) => {
                let new_arms: Box<[(u32, SessionId)]> = arms
                    .iter()
                    .map(|&(tag, next)| (tag, self.subst_session_var(next, depth, repl, memo)))
                    .collect();
                if new_arms == arms {
                    id
                } else {
                    self.intern_session(SessionTy::Choose(def, new_arms))
                }
            }
            SessionTy::Offer(def, arms) => {
                let new_arms: Box<[(u32, SessionId)]> = arms
                    .iter()
                    .map(|&(tag, next)| (tag, self.subst_session_var(next, depth, repl, memo)))
                    .collect();
                if new_arms == arms {
                    id
                } else {
                    self.intern_session(SessionTy::Offer(def, new_arms))
                }
            }
        };
        memo.insert((id, depth), result);
        result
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
        self.show_into(id, defs, symbols, None, &mut out);
        out
    }

    /// Renders a type for a message, including effect-row atoms inside function types.
    pub fn show_with_atoms(
        &self,
        id: TypeId,
        defs: &[Def],
        symbols: &[String],
        atoms: &[Atom],
    ) -> String {
        let mut out = String::new();
        self.show_into(id, defs, symbols, Some(atoms), &mut out);
        out
    }

    fn show_into(
        &self,
        id: TypeId,
        defs: &[Def],
        symbols: &[String],
        atoms: Option<&[Atom]>,
        out: &mut String,
    ) {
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
            self.show_into(of, defs, symbols, atoms, out);
            out.push('.');
            out.push_str(&symbols[name.index()]);
            return;
        }
        if let Ty::Fn(sig_id) = self.get(current) {
            let sig = self.fn_sig(sig_id);
            if sig.once {
                out.push_str("once ");
            }
            if sig.partial {
                out.push_str("partial ");
            }
            out.push_str("fn ");
            if sig.params.is_empty() {
                out.push_str("()");
            } else {
                for (k, &param) in sig.params.iter().enumerate() {
                    if k > 0 {
                        out.push(' ');
                    }
                    out.push('(');
                    self.show_into(param, defs, symbols, atoms, out);
                    out.push(')');
                }
            }
            out.push_str(" -> ");
            self.show_into(sig.ret, defs, symbols, atoms, out);
            let row = self.row(sig.row);
            if !row.is_empty_closed()
                && let Some(atom_table) = atoms
            {
                out.push_str(" ! ");
                out.push_str(&row.show(atom_table, symbols));
            }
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
            Ty::Session(sid) => self.show_session_into(sid, defs, symbols, atoms, out),
            Ty::Apply(..) | Ty::Ref(..) | Ty::Proj { .. } | Ty::Fn(..) => {
                unreachable!("the spine, references, projections, and functions are unwound")
            }
        }
        if !args.is_empty() {
            out.push('[');
            for (k, &arg) in args.iter().rev().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                self.show_into(arg, defs, symbols, atoms, out);
            }
            out.push(']');
        }
    }

    fn show_session_into(
        &self,
        id: SessionId,
        defs: &[Def],
        symbols: &[String],
        atoms: Option<&[Atom]>,
        out: &mut String,
    ) {
        match self.session(id) {
            SessionTy::End => out.push_str("end"),
            SessionTy::Var(idx) => {
                out.push('#');
                out.push_str(&idx.to_string());
            }
            SessionTy::Rec(body) => {
                out.push_str("rec ");
                self.show_session_into(*body, defs, symbols, atoms, out);
            }
            SessionTy::Send(ty, next) => {
                out.push_str("send ");
                self.show_into(*ty, defs, symbols, atoms, out);
                out.push_str(" then ");
                self.show_session_into(*next, defs, symbols, atoms, out);
            }
            SessionTy::Recv(ty, next) => {
                out.push_str("recv ");
                self.show_into(*ty, defs, symbols, atoms, out);
                out.push_str(" then ");
                self.show_session_into(*next, defs, symbols, atoms, out);
            }
            SessionTy::Choose(def, arms) => {
                out.push_str("choose ");
                out.push_str(&defs[def.index()].name);
                out.push_str(" {");
                for (tag, next) in arms.iter() {
                    out.push_str(" | ");
                    out.push_str(&tag.to_string());
                    out.push_str(" -> ");
                    self.show_session_into(*next, defs, symbols, atoms, out);
                }
                out.push_str(" }");
            }
            SessionTy::Offer(def, arms) => {
                out.push_str("offer ");
                out.push_str(&defs[def.index()].name);
                out.push_str(" {");
                for (tag, next) in arms.iter() {
                    out.push_str(" | ");
                    out.push_str(&tag.to_string());
                    out.push_str(" -> ");
                    self.show_session_into(*next, defs, symbols, atoms, out);
                }
                out.push_str(" }");
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn session_dual_is_involutive_and_unfolds_once() {
        let mut types = Types::new();
        let int = types.intern(Ty::Int);
        let end = types.intern_session(SessionTy::End);
        let send_int = types.intern_session(SessionTy::Send(int, end));
        let recv_int = types.intern_session(SessionTy::Recv(int, end));

        assert_eq!(types.dual(end), end);
        assert_eq!(types.dual(send_int), recv_int);
        assert_eq!(types.dual(recv_int), send_int);

        let v0 = types.intern_session(SessionTy::Var(0));
        let body = types.intern_session(SessionTy::Send(int, v0));
        let rec = types.intern_session(SessionTy::Rec(body));
        let unfolded = types.unfold_once(rec);
        assert_eq!(unfolded, types.intern_session(SessionTy::Send(int, rec)));

        let rec_dual = types.dual(rec);
        assert_eq!(types.dual(rec_dual), rec);
        let dual_unfolded = types.unfold_once(rec_dual);
        assert_eq!(
            dual_unfolded,
            types.intern_session(SessionTy::Recv(int, rec_dual))
        );
    }
}
