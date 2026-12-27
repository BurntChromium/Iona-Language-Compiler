//! Type variables: a union-find table over the types inference works with. A variable is either
//! unbound or bound to a [`Term`] whose children are variables, so declared types, inferred types
//! and the types of references share one representation. Binding a variable wakes the deferred
//! items waiting on it, which go to [`Vars::ready`]; a worklist of those items replaces any sweep
//! over the program.

use iona_core::{DefId, RefMode, Ty, TypeId, Types};

/// A type variable. Its representative is found by [`Vars::find`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Var(u32);

/// What a variable is bound to. The children of a reference are variables, so a term refers to
/// other types only through the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Term {
    Int,
    Data(DefId),
    /// A reference to a place of the variable's type.
    Ref(RefMode, Var),
    /// The type of something that already has an error. It unifies with everything, so one
    /// mistake gives one diagnostic.
    Err,
}

/// The union-find table. Every operation is near constant time: finds use path halving, and
/// unions link one representative under another.
#[derive(Default)]
pub struct Vars {
    /// Whether the program is textual. Its types are written in full, so every comparison is exact:
    /// loose unification is off, and the mode of a reference is compared. Set once, before any
    /// unification.
    pub exact: bool,
    parent: Vec<u32>,
    term: Vec<Option<Term>>,
    /// The deferred items waiting for each representative to be bound, by item index.
    waiting: Vec<Vec<u32>>,
    /// Items whose variable was bound since they last looked, to be retried.
    pub ready: Vec<u32>,
    /// The pairs still to unify, kept here so that a unification allocates nothing.
    stack: Vec<(Var, Var)>,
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

    /// Records that `item` waits for the variable to be bound. It is retried once it is.
    pub fn wait(&mut self, var: Var, item: u32) {
        let root = self.find(var);
        self.waiting[root as usize].push(item);
    }

    /// Binds an unbound representative, and wakes the items waiting on it.
    fn bind(&mut self, root: u32, term: Term) {
        self.term[root as usize] = Some(term);
        let woken = std::mem::take(&mut self.waiting[root as usize]);
        self.ready.extend(woken);
    }

    /// Links two unbound representatives. The waiting lists are merged smaller into larger, so
    /// a list is moved a bounded number of times.
    fn link(&mut self, keep: u32, drop: u32) {
        let mut moved = std::mem::take(&mut self.waiting[drop as usize]);
        if moved.len() > self.waiting[keep as usize].len() {
            std::mem::swap(&mut moved, &mut self.waiting[keep as usize]);
        }
        self.waiting[keep as usize].extend(moved);
        self.parent[drop as usize] = keep;
    }

    /// Whether binding `root` to the reference `term` would make a type contain itself. The
    /// references form a chain, so the walk is a loop.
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
    /// reference's mode is the later pass's to decide, so it is not compared at all.
    pub fn unify(&mut self, a: Var, b: Var, loose: bool) -> bool {
        let loose = loose && !self.exact;
        let mut ok = true;
        self.stack.clear();
        self.stack.push((a, b));
        while let Some((x, y)) = self.stack.pop() {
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
                    (Term::Ref(m, p), Term::Ref(n, q)) => {
                        ok &= !self.exact || m == n;
                        self.stack.push((p, q));
                    }
                    (Term::Ref(_, p), _) if loose => self.stack.push((p, y)),
                    (_, Term::Ref(_, q)) if loose => self.stack.push((x, q)),
                    _ => ok = false,
                },
            }
        }
        ok
    }

    /// Renders a type for a message. The chain of references is walked by a loop, and an unbound
    /// variable shows as `_`.
    pub fn show(&mut self, var: Var, names: &dyn Fn(DefId) -> String) -> String {
        let mut out = String::new();
        let mut cur = var;
        loop {
            let root = self.find(cur);
            match self.term[root as usize] {
                Some(Term::Ref(mode, next)) => {
                    out.push_str("ref ");
                    out.push_str(mode.word());
                    out.push(' ');
                    cur = next;
                }
                Some(Term::Int) => {
                    out.push_str("Int");
                    return out;
                }
                Some(Term::Data(def)) => {
                    out.push_str(&names(def));
                    return out;
                }
                Some(Term::Err) => {
                    out.push('?');
                    return out;
                }
                None => {
                    out.push('_');
                    return out;
                }
            }
        }
    }

    /// The interned type of a variable, when it is fully known and has no error. A reference
    /// chain is interned from the inside out, by a loop.
    pub fn freeze(&mut self, var: Var, types: &mut Types) -> Option<TypeId> {
        let mut modes = Vec::new();
        let mut cur = var;
        let base = loop {
            let root = self.find(cur);
            match self.term[root as usize]? {
                Term::Ref(mode, next) => {
                    modes.push(mode);
                    cur = next;
                }
                Term::Int => break Ty::Int,
                Term::Data(def) => break Ty::Data(def),
                Term::Err => return None,
            }
        };
        let mut id = types.intern(base);
        while let Some(mode) = modes.pop() {
            id = types.intern(Ty::Ref(mode, id));
        }
        Some(id)
    }

    /// Drains the worklist of woken items: takes them out, so the caller can retry each.
    pub fn take_ready(&mut self) -> Vec<u32> {
        std::mem::take(&mut self.ready)
    }
}
