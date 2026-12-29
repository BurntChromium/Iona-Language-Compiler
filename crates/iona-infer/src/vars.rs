//! Type variables: a union-find table over the types inference works with. A variable is either
//! unbound or bound to a [`Term`] whose children are variables, so declared types, inferred types
//! and the types of references share one representation. Binding a variable wakes the deferred
//! items waiting on it, which go to [`Vars::ready`]; a worklist of those items replaces any sweep
//! over the program.
//!
//! Terms are built by unification, which does not check that a variable's term does not contain
//! the variable itself. A cyclic term is an infinite type; every walk here terminates on one, and
//! [`Vars::freeze`] reports it, so the cost of the check is paid only where a type is read.

use std::collections::{HashMap, HashSet};

use iona_base::Span;
use iona_base::limits::MAX_SYNTAX_NESTING;
use iona_core::{DefId, FnSig, Program, RefMode, SymbolId, Ty, TypeId, Types};

use crate::rows::{FrozenRow, RowFreezeMemo, RowVar, RowVars};

/// Index into [`Vars::fns`], keeping [`Term`] small and `Copy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FnTermId(u32);

/// A function type inside inference: parameter vars, return var, effect row var, and flags.
#[derive(Clone, Debug)]
pub struct FnTerm {
    pub params: Vec<Var>,
    pub ret: Var,
    pub row: RowVar,
    pub once: bool,
    pub partial: bool,
}

/// The tag of a waiting item that is a projection, by its index in [`Vars::projs`]. A projection
/// waits on the variable of the type it projects from; the tag sits above the index of a field read
/// or a call, which are below `1 << 30`.
pub const PROJ_WAIT: u32 = 1 << 30;

/// A projection `of.Name` whose value is `result`. It is resolved once `of`'s head is known: a data
/// type's implementation gives the type, and a parameter makes it rigid.
#[derive(Clone, Copy, Debug)]
pub struct Projection {
    pub result: Var,
    pub trait_def: DefId,
    pub slot: u32,
    pub name: SymbolId,
    pub of: Var,
    /// Where the projection is written, when a span is known for it.
    pub span: Option<Span>,
    /// How many implementations deep this projection was found: a projection an implementation's
    /// type gives is one deeper, so an associated type that names itself is cut off.
    pub depth: u32,
    pub done: bool,
}

/// A type variable. Its representative is found by [`Vars::find`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Var(u32);

/// What a variable is bound to. The children of a reference or an application are variables, so
/// a term refers to other types only through the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    Int,
    Data(DefId),
    /// A type parameter of the declaration whose body is being checked. It is rigid: it unifies
    /// with itself, and with nothing else.
    Param {
        index: u32,
        name: SymbolId,
    },
    /// An error union, by its index in the interner. Its members are fixed, so it has no children.
    Union(u32),
    /// An application of a type constructor to one argument.
    Apply(Var, Var),
    /// A reference to a place of the variable's type.
    Ref(RefMode, Var),
    /// A rigid projection: the associated type `slot` of `trait_def` at `of`, which is a parameter.
    /// It is equal only to a projection of the same trait and slot at an equal `of`.
    Proj {
        trait_def: DefId,
        slot: u32,
        name: SymbolId,
        of: Var,
        span: Option<Span>,
    },
    /// A first-class function type `(params) -> ret ! row`, indexed into [`Vars::fns`].
    Fn(FnTermId),
    /// The type of something that already has an error. It unifies with everything, so one
    /// mistake gives one diagnostic.
    Err,
}

/// A type read from the table: interned, unknown, or not finite.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Frozen {
    /// The interned type, with its nesting.
    Ty(TypeId),
    /// A variable with no term, or with an error.
    Unknown,
    /// A term that contains itself.
    Cycle,
    /// A term nested deeper than the front end allows.
    TooDeep,
}

/// The state of a term in a freeze walk: entered and not yet read, or read.
#[derive(Clone, Copy)]
pub enum Walk {
    Open,
    Done(Frozen, u32),
}

/// The union-find table. Every operation is near constant time: finds use path halving, and
/// unions link one representative under another.
#[derive(Default)]
pub struct Vars {
    /// Whether the program is textual. Its types are written in full, so every comparison is exact:
    /// loose unification is off, and the mode of a reference is compared. Set once, before any
    /// unification.
    pub exact: bool,
    /// Effect row variables unified alongside type variables.
    pub rows: RowVars,
    /// Side table of function terms referenced by [`Term::Fn`].
    pub fns: Vec<FnTerm>,
    parent: Vec<u32>,
    term: Vec<Option<Term>>,
    /// The deferred items waiting for each representative to be bound, by item index.
    waiting: Vec<Vec<u32>>,
    /// Items whose variable was bound since they last looked, to be retried.
    pub ready: Vec<u32>,
    /// The pairs still to unify, kept here so that a unification allocates nothing. Each pair
    /// says whether a reference may be looked through.
    stack: Vec<(Var, Var, bool)>,
    /// Whether a unification is recording its changes in `trail`, so that a failed one can be
    /// undone for its message. Paths are not halved while it runs, so that undoing the links
    /// restores every representative.
    trailing: bool,
    trail: Vec<Undo>,
    /// The projections of this inference, by index: each is woken by [`PROJ_WAIT`].
    pub projs: Vec<Projection>,
    /// The depth given to the projections made next: set while an implementation's type is read.
    pub proj_depth: u32,
    /// The span given to the projections made next, when the caller knows where they are written.
    pub span_hint: Option<Span>,
}

/// A change a unification made to the table, which undoing it reverses.
#[derive(Clone, Copy, Debug)]
enum Undo {
    /// A root's parent was set to the variable: the variable was unbound before.
    Parent(u32),
    /// A representative was bound: it had no term before.
    Term(u32),
}

impl Vars {
    pub fn new_var(&mut self) -> Var {
        let index = self.parent.len() as u32;
        self.parent.push(index);
        self.term.push(None);
        self.waiting.push(Vec::new());
        Var(index)
    }

    /// A variable bound to a term.
    pub fn with_term(&mut self, term: Term) -> Var {
        let var = self.new_var();
        let root = var.0 as usize;
        self.term[root] = Some(term);
        var
    }

    /// The representative of a variable.
    pub fn find(&mut self, var: Var) -> u32 {
        let mut x = var.0;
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

    /// The term a variable is bound to, if it is bound.
    pub fn term(&mut self, var: Var) -> Option<Term> {
        let root = self.find(var);
        self.term[root as usize]
    }

    /// Records that the projection `result` = `of.name` is to be resolved, and resolves it once `of` is
    /// bound. The resolution is done by the caller, which takes the woken projections from `ready`.
    pub fn project(
        &mut self,
        result: Var,
        trait_def: DefId,
        slot: u32,
        name: SymbolId,
        of: Var,
        span: Option<Span>,
    ) {
        let index = self.projs.len() as u32;
        self.projs.push(Projection {
            result,
            trait_def,
            slot,
            name,
            of,
            span,
            depth: self.proj_depth,
            done: false,
        });
        let root = self.find(of);
        if self.term[root as usize].is_none() {
            self.wait(of, PROJ_WAIT | index);
        } else {
            self.ready.push(PROJ_WAIT | index);
        }
    }

    /// Records that `item` waits for the variable to be bound. It is retried once it is.
    pub fn wait(&mut self, var: Var, item: u32) {
        let root = self.find(var);
        self.waiting[root as usize].push(item);
    }

    /// Allocates a variable bound to a function term `(params) -> ret ! row`.
    pub fn fn_term(&mut self, sig: FnTerm) -> Var {
        let id = FnTermId(u32::try_from(self.fns.len()).expect("fn term index fits in u32"));
        self.fns.push(sig);
        self.with_term(Term::Fn(id))
    }

    /// Returns the function term for `id`.
    pub fn get_fn(&self, id: FnTermId) -> &FnTerm {
        &self.fns[id.0 as usize]
    }

    /// Binds every unbound variable reachable from `var` to `default`. A variable reached twice is
    /// read once, through `seen`, so the walk costs the size of the terms it reads.
    pub fn default_unbound(&mut self, var: Var, default: Term, seen: &mut HashSet<u32>) {
        let mut todo = vec![var];
        while let Some(next) = todo.pop() {
            let root = self.find(next);
            if !seen.insert(root) {
                continue;
            }
            match self.term[root as usize] {
                None => self.bind(root, default),
                Some(Term::Apply(a, b)) => todo.extend([a, b]),
                Some(Term::Ref(_, a) | Term::Proj { of: a, .. }) => todo.push(a),
                Some(Term::Fn(id)) => {
                    let sig = self.fns[id.0 as usize].clone();
                    todo.extend(sig.params);
                    todo.push(sig.ret);
                    self.rows.default_unbound(sig.row);
                }
                Some(_) => {}
            }
        }
    }

    /// Binds an unbound representative, and wakes the items waiting on it.
    fn bind(&mut self, root: u32, term: Term) {
        if self.trailing {
            self.trail.push(Undo::Term(root));
        }
        self.term[root as usize] = Some(term);
        let woken = std::mem::take(&mut self.waiting[root as usize]);
        self.ready.extend(woken);
    }

    /// Links two unbound representatives. The waiting lists are merged smaller into larger, so
    /// a list is moved a bounded number of times.
    fn link(&mut self, keep: u32, drop: u32) {
        self.set_parent(drop, keep);
        let mut moved = std::mem::take(&mut self.waiting[drop as usize]);
        if moved.len() > self.waiting[keep as usize].len() {
            std::mem::swap(&mut moved, &mut self.waiting[keep as usize]);
        }
        self.waiting[keep as usize].extend(moved);
    }

    /// Makes `parent` the parent of the root `root`, recording the change while a unification runs.
    fn set_parent(&mut self, root: u32, parent: u32) {
        if self.trailing {
            self.trail.push(Undo::Parent(root));
        }
        self.parent[root as usize] = parent;
    }

    /// Whether binding `root` to the reference `term` would make a type contain itself. The
    /// references form a chain, so the walk is a loop. A reference chain that loops through an
    /// application is caught when the type is read.
    fn occurs(&mut self, root: u32, term: Term) -> bool {
        let Term::Ref(_, mut cur) = term else {
            return false;
        };
        loop {
            let r = self.find(cur);
            if r == root {
                return true;
            }
            match self.term[r as usize] {
                Some(Term::Ref(_, next)) => cur = next,
                _ => return false,
            }
        }
    }

    /// Unifies two types. Returns false on a mismatch, leaving the rest of the unification done.
    ///
    /// A strict unification compares the types exactly. A loose one, used where a value meets a
    /// place and at boundaries that Own checks, looks through a reference on either side: the
    /// reference's mode is the later pass's to decide, so it is not compared at all. The arguments
    /// of an application are always compared strictly.
    ///
    /// Two bound representatives with the same constructor are linked before their children are
    /// compared, so a cyclic pair of terms is not compared forever.
    pub fn unify(&mut self, a: Var, b: Var, loose: bool) -> bool {
        let loose = loose && !self.exact;
        let mut ok = true;
        self.stack.clear();
        self.stack.push((a, b, loose));
        while let Some((x, y, lz)) = self.stack.pop() {
            let rx = self.find(x);
            let ry = self.find(y);
            if rx == ry {
                continue;
            }
            match (self.term[rx as usize], self.term[ry as usize]) {
                (None, None) => self.link(rx, ry),
                (None, Some(t)) => {
                    if self.occurs(rx, t) {
                        ok = false;
                    } else {
                        self.bind(rx, t);
                    }
                }
                (Some(t), None) => {
                    if self.occurs(ry, t) {
                        ok = false;
                    } else {
                        self.bind(ry, t);
                    }
                }
                (Some(s), Some(t)) => match (s, t) {
                    (Term::Err, _) | (_, Term::Err) => {}
                    (Term::Int, Term::Int) => {}
                    (Term::Data(d), Term::Data(e)) => ok &= d == e,
                    (Term::Union(i), Term::Union(j)) => ok &= i == j,
                    (Term::Param { index: i, .. }, Term::Param { index: j, .. }) => ok &= i == j,
                    (Term::Apply(f, p), Term::Apply(g, q)) => {
                        self.set_parent(rx, ry);
                        self.stack.push((f, g, false));
                        self.stack.push((p, q, false));
                    }
                    (
                        Term::Proj {
                            trait_def: t1,
                            slot: s1,
                            of: p,
                            ..
                        },
                        Term::Proj {
                            trait_def: t2,
                            slot: s2,
                            of: q,
                            ..
                        },
                    ) => {
                        ok &= t1 == t2 && s1 == s2;
                        self.set_parent(rx, ry);
                        self.stack.push((p, q, false));
                    }
                    (Term::Fn(a_id), Term::Fn(b_id)) => {
                        let fa = self.fns[a_id.0 as usize].clone();
                        let fb = self.fns[b_id.0 as usize].clone();
                        if fa.params.len() != fb.params.len() || fa.once != fb.once {
                            ok = false;
                        } else {
                            self.set_parent(rx, ry);
                            // Unify effect rows via Rémy–Leijen row rewriting.
                            ok &= self.rows.unify(fa.row, fb.row);
                            for (pa, pb) in fa.params.into_iter().zip(fb.params) {
                                self.stack.push((pa, pb, false));
                            }
                            self.stack.push((fa.ret, fb.ret, false));
                        }
                    }
                    (Term::Ref(m, p), Term::Ref(n, q)) => {
                        ok &= !self.exact || m == n;
                        self.set_parent(rx, ry);
                        self.stack.push((p, q, lz));
                    }
                    (Term::Ref(_, p), _) if lz => self.stack.push((p, y, lz)),
                    (_, Term::Ref(_, q)) if lz => self.stack.push((x, q, lz)),
                    _ => ok = false,
                },
            }
        }
        ok
    }

    /// Unifies an actual type with an expected one, as [`Vars::unify`] does. On a mismatch it
    /// returns both types rendered as they were before the attempt, `(expected, actual)`, so that
    /// a message shows the types that differ and not the partly unified ones. The unification is
    /// then done again, so the table is left as `unify` leaves it.
    pub fn unify_reporting(
        &mut self,
        actual: Var,
        expected: Var,
        loose: bool,
        program: &Program,
    ) -> Option<(String, String)> {
        self.trail.clear();
        self.trailing = true;
        self.rows.begin_trail();
        let ok = self.unify(actual, expected, loose);
        self.trailing = false;
        if ok {
            self.trail.clear();
            self.rows.commit_trail();
            return None;
        }
        let trail = std::mem::take(&mut self.trail);
        for undo in trail.into_iter().rev() {
            match undo {
                Undo::Parent(root) => self.parent[root as usize] = root,
                Undo::Term(root) => self.term[root as usize] = None,
            }
        }
        self.rows.rollback_trail();
        let shown = (self.show(expected, program), self.show(actual, program));
        self.unify(actual, expected, loose);
        Some(shown)
    }

    /// The head of an application spine and its arguments, from the left. `None` when the spine
    /// does not end, which only a cyclic term does: a finite spine has fewer links than there are
    /// variables.
    pub fn spine(&mut self, var: Var) -> Option<(Var, Vec<Var>)> {
        let limit = self.parent.len();
        let mut args = Vec::new();
        let mut cur = var;
        loop {
            let root = self.find(cur);
            match self.term[root as usize] {
                Some(Term::Apply(head, arg)) => {
                    if args.len() > limit {
                        return None;
                    }
                    args.push(arg);
                    cur = head;
                }
                _ => {
                    args.reverse();
                    return Some((Var(root), args));
                }
            }
        }
    }

    /// Renders a type for a message. Each walk is bounded by the nesting the front end allows, so a
    /// cyclic term shows as an ellipsis rather than looping. An unbound variable shows as `_`.
    pub fn show(&mut self, var: Var, program: &Program) -> String {
        let mut out = String::new();
        self.show_into(var, program, 0, &mut out);
        out
    }

    fn show_into(&mut self, var: Var, program: &Program, depth: usize, out: &mut String) {
        if depth > MAX_SYNTAX_NESTING {
            out.push('…');
            return;
        }
        let mut cur = var;
        let mut refs = Vec::new();
        loop {
            let root = self.find(cur);
            match self.term[root as usize] {
                Some(Term::Ref(mode, next)) => {
                    refs.push(mode);
                    cur = next;
                    if refs.len() > self.parent.len() {
                        out.push('…');
                        return;
                    }
                }
                _ => break,
            }
        }
        for mode in refs {
            out.push_str("ref ");
            out.push_str(mode.word());
            out.push(' ');
        }
        let Some((head, args)) = self.spine(cur) else {
            out.push('…');
            return;
        };
        match self.term[head.0 as usize] {
            Some(Term::Int) => out.push_str("Int"),
            Some(Term::Data(def)) => out.push_str(&program.defs[def.index()].name),
            Some(Term::Union(index)) => {
                out.push_str(&crate::check::call::union_name(program, index))
            }
            Some(Term::Param { name, .. } | Term::Proj { name, .. }) => {
                out.push_str(&program.symbols[name.index()])
            }
            Some(Term::Fn(id)) => {
                let sig = self.fns[id.0 as usize].clone();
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
                    for (k, param) in sig.params.into_iter().enumerate() {
                        if k > 0 {
                            out.push(' ');
                        }
                        out.push('(');
                        self.show_into(param, program, depth + 1, out);
                        out.push(')');
                    }
                }
                out.push_str(" -> ");
                self.show_into(sig.ret, program, depth + 1, out);
                let row_str = self.rows.show(sig.row, program);
                if row_str != "{}" {
                    out.push_str(" ! ");
                    out.push_str(&row_str);
                }
            }
            Some(Term::Err) => out.push('?'),
            Some(Term::Apply(..) | Term::Ref(..)) => out.push('…'),
            None => out.push('_'),
        }
        if !args.is_empty() {
            out.push('[');
            for (k, arg) in args.into_iter().enumerate() {
                if k > 0 {
                    out.push_str(", ");
                }
                self.show_into(arg, program, depth + 1, out);
            }
            out.push(']');
        }
    }

    /// A copy of a type with the arguments substituted for its parameters: each parameter `i` becomes
    /// `args[i]`. Bound constructors are copied, unbound variables and the concrete types are shared,
    /// and a term that is already copied is reused, so the copy costs what the type's distinct terms
    /// cost. The walk is an explicit stack, so the depth of a type does not reach the Rust stack.
    pub fn instantiate(&mut self, var: Var, args: &[Var]) -> Var {
        let root = self.find(var);
        let mut copies: HashMap<u32, Var> = HashMap::new();
        let mut stack = vec![(root, false)];
        while let Some((r, expanded)) = stack.pop() {
            if expanded {
                // Both children were entered, so each has its copy, and a cycle reads the copy
                // that is being built.
                let copy = copies[&r];
                // A projection of a copy is resolved again, since the copy's type may now be known.
                if let Some(Term::Proj {
                    trait_def,
                    slot,
                    name,
                    of,
                    span,
                }) = self.term[r as usize]
                {
                    let of = copies[&self.find(of)];
                    self.project(copy, trait_def, slot, name, of, span);
                    continue;
                }
                let built = match self.term[r as usize] {
                    Some(Term::Apply(f, a)) => {
                        let f = copies[&self.find(f)];
                        let a = copies[&self.find(a)];
                        Term::Apply(f, a)
                    }
                    Some(Term::Ref(mode, inner)) => Term::Ref(mode, copies[&self.find(inner)]),
                    Some(Term::Fn(id)) => {
                        let sig = self.fns[id.0 as usize].clone();
                        let params = sig.params.iter().map(|&p| copies[&self.find(p)]).collect();
                        let ret = copies[&self.find(sig.ret)];
                        let new_id =
                            FnTermId(u32::try_from(self.fns.len()).expect("fn term index fits"));
                        self.fns.push(FnTerm {
                            params,
                            ret,
                            row: sig.row,
                            once: sig.once,
                            partial: sig.partial,
                        });
                        Term::Fn(new_id)
                    }
                    _ => continue,
                };
                self.term[copy.0 as usize] = Some(built);
                continue;
            }
            if copies.contains_key(&r) {
                continue;
            }
            match self.term[r as usize] {
                None | Some(Term::Int | Term::Data(_) | Term::Union(_) | Term::Err) => {
                    copies.insert(r, Var(r));
                }
                Some(Term::Param { index, .. }) => {
                    let copy = args.get(index as usize).copied().unwrap_or(Var(r));
                    copies.insert(r, copy);
                }
                Some(Term::Ref(_, inner) | Term::Proj { of: inner, .. }) => {
                    let copy = self.new_var();
                    copies.insert(r, copy);
                    stack.push((r, true));
                    let inner = self.find(inner);
                    if !copies.contains_key(&inner) {
                        stack.push((inner, false));
                    }
                }
                Some(Term::Apply(f, a)) => {
                    let copy = self.new_var();
                    copies.insert(r, copy);
                    stack.push((r, true));
                    for child in [f, a] {
                        let child = self.find(child);
                        if !copies.contains_key(&child) {
                            stack.push((child, false));
                        }
                    }
                }
                Some(Term::Fn(id)) => {
                    let copy = self.new_var();
                    copies.insert(r, copy);
                    stack.push((r, true));
                    let sig = self.fns[id.0 as usize].clone();
                    for child in sig.params.into_iter().chain(std::iter::once(sig.ret)) {
                        let child = self.find(child);
                        if !copies.contains_key(&child) {
                            stack.push((child, false));
                        }
                    }
                }
            }
        }
        copies[&root]
    }

    /// The interned type of a variable, when it is known and finite, and its nesting. Each term
    /// is read once per `memo`, so a walk over all of a body's variables costs what their distinct
    /// terms cost. A reference chain and an application are read by an explicit stack.
    pub fn freeze(&mut self, var: Var, types: &mut Types, memo: &mut FreezeMemo) -> Frozen {
        let start = self.find(var);
        let mut stack = vec![(start, false)];
        while let Some((r, expanded)) = stack.pop() {
            if expanded {
                let (result, depth) = self.combine(r, types, memo);
                memo.insert(r, Walk::Done(result, depth));
                continue;
            }
            match memo.get(&r) {
                Some(Walk::Done(..)) => continue,
                Some(Walk::Open) => {
                    memo.insert(r, Walk::Done(Frozen::Cycle, 0));
                    continue;
                }
                None => {}
            }
            match self.term[r as usize] {
                None | Some(Term::Err) => {
                    memo.insert(r, Walk::Done(Frozen::Unknown, 0));
                }
                Some(Term::Int | Term::Data(_) | Term::Union(_) | Term::Param { .. }) => {
                    let (result, depth) = self.combine(r, types, memo);
                    memo.insert(r, Walk::Done(result, depth));
                }
                Some(Term::Ref(_, inner) | Term::Proj { of: inner, .. }) => {
                    memo.insert(r, Walk::Open);
                    stack.push((r, true));
                    let child = self.find(inner);
                    stack.push((child, false));
                }
                Some(Term::Apply(f, a)) => {
                    memo.insert(r, Walk::Open);
                    stack.push((r, true));
                    for child in [a, f] {
                        let child = self.find(child);
                        stack.push((child, false));
                    }
                }
                Some(Term::Fn(id)) => {
                    memo.insert(r, Walk::Open);
                    stack.push((r, true));
                    let sig = self.fns[id.0 as usize].clone();
                    stack.push((self.find(sig.ret), false));
                    for child in sig.params.into_iter().rev() {
                        stack.push((self.find(child), false));
                    }
                }
            }
        }
        match memo.get(&start) {
            Some(Walk::Done(result, _)) => *result,
            _ => Frozen::Unknown,
        }
    }

    /// The result of a term whose children have been read: interned from them, with its nesting.
    fn combine(&mut self, r: u32, types: &mut Types, memo: &FreezeMemo) -> (Frozen, u32) {
        let parts: Vec<Var> = match self.term[r as usize] {
            Some(Term::Ref(_, inner) | Term::Proj { of: inner, .. }) => vec![inner],
            Some(Term::Apply(f, a)) => vec![f, a],
            Some(Term::Fn(id)) => {
                let sig = &self.fns[id.0 as usize];
                let mut v = sig.params.clone();
                v.push(sig.ret);
                v
            }
            _ => Vec::new(),
        };
        let mut children = Vec::with_capacity(parts.len());
        let mut deepest = 0u32;
        for part in parts {
            let root = self.find(part);
            match memo.get(&root) {
                Some(Walk::Done(Frozen::Ty(t), depth)) => {
                    children.push(*t);
                    deepest = deepest.max(*depth);
                }
                Some(Walk::Done(other, _)) => return (*other, 0),
                _ => return (Frozen::Unknown, 0),
            }
        }
        let ty = match (self.term[r as usize], children.as_slice()) {
            (Some(Term::Int), _) => Ty::Int,
            (Some(Term::Data(def)), _) => Ty::Data(def),
            (Some(Term::Union(index)), _) => Ty::Union(index),
            (Some(Term::Param { index, name }), _) => Ty::Param { index, name },
            (Some(Term::Ref(mode, _)), [inner]) => Ty::Ref(mode, *inner),
            (Some(Term::Apply(..)), [head, arg]) => Ty::Apply(*head, *arg),
            (
                Some(Term::Proj {
                    trait_def,
                    slot,
                    name,
                    ..
                }),
                [of],
            ) => Ty::Proj {
                trait_def,
                slot,
                name,
                of: *of,
            },
            (Some(Term::Fn(id)), slice) => {
                let sig = self.fns[id.0 as usize].clone();
                let Some((&ret, params)) = slice.split_last() else {
                    return (Frozen::Unknown, 0);
                };
                let mut row_memo = RowFreezeMemo::new();
                let row = match self.rows.freeze(sig.row, types, &mut row_memo) {
                    FrozenRow::Row(row_id) => row_id,
                    FrozenRow::Cycle => return (Frozen::Cycle, 0),
                };
                let depth = deepest + 1;
                if depth as usize > MAX_SYNTAX_NESTING {
                    return (Frozen::TooDeep, depth);
                }
                let ty_id = types.intern_fn(FnSig {
                    params: params.into(),
                    ret,
                    row,
                    once: sig.once,
                    partial: sig.partial,
                });
                return (Frozen::Ty(ty_id), depth);
            }
            _ => return (Frozen::Unknown, 0),
        };
        let depth = deepest + 1;
        if depth as usize > MAX_SYNTAX_NESTING {
            return (Frozen::TooDeep, depth);
        }
        (Frozen::Ty(types.intern(ty)), depth)
    }

    /// Drains the worklist of woken items: takes them out, so the caller can retry each.
    pub fn take_ready(&mut self) -> Vec<u32> {
        std::mem::take(&mut self.ready)
    }
}

/// The memo of a freeze walk: each term's state, shared by the walks of one body.
pub type FreezeMemo = HashMap<u32, Walk>;

#[cfg(test)]
mod tests {
    use super::*;

    /// A rigid type named by a symbol, so that two of them differ unless they are the same parameter.
    fn named(vars: &mut Vars, index: u32) -> Var {
        vars.with_term(Term::Param {
            index,
            name: SymbolId::new(index as usize),
        })
    }

    #[test]
    fn a_failed_unification_shows_the_types_as_they_were() {
        let mut program = Program::default();
        program.symbols = vec!["List".into(), "Int".into(), "Bool".into()];
        let mut vars = Vars::default();
        let list = named(&mut vars, 0);
        let int = named(&mut vars, 1);
        let bool_ = named(&mut vars, 2);
        // The actual is `List[Bool]`, the expected `List[Int]`: the failing argument must not leave
        // the outer applications linked, or both would show as one of them.
        let actual = vars.with_term(Term::Apply(list, bool_));
        let expected = vars.with_term(Term::Apply(list, int));
        assert_eq!(
            vars.unify_reporting(actual, expected, false, &program),
            Some(("List[Int]".to_string(), "List[Bool]".to_string()))
        );
    }
}
