//! The random generator of model programs. A program is a `Cmd` built from one seed, so a run is
//! reproducible. The generator is type-directed: every operand has the type its position needs,
//! so most programs are well typed and the rejections come from ownership. It tracks, with the
//! same environment the walk uses, which owners and references are alive, and on a small share of
//! operations it deliberately uses a dead one, so that rejections of every kind are generated.
//!
//! Each command constructor has a weight. A call takes two references, which may be the same
//! variable (so the callee's parameters alias) or two different ones, and an owned argument; the
//! callee's body is generated under its own parameters, and its result is either an owner or a
//! reference into one of its parameters.

use std::collections::BTreeSet;

use super::model::*;

/// A small xorshift generator: deterministic, and std only.
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    fn chance(&mut self, percent: u32) -> bool {
        self.below(100) < percent as usize
    }

    fn range(&mut self, lo: i64, hi: i64) -> i64 {
        lo + self.below((hi - lo) as usize) as i64
    }

    fn pick<T: Clone>(&mut self, xs: &[T]) -> Option<T> {
        if xs.is_empty() {
            None
        } else {
            Some(xs[self.below(xs.len())].clone())
        }
    }
}

/// The share of operations that use a dead owner or reference, in percent.
const MISUSE: u32 = 7;

/// The most nested constructors of a type the generator builds, so that types stay small.
const MAX_TYPE_DEPTH: usize = 3;

/// What is in scope at a point of a body: the environment, and which owners and references are
/// alive. An entry in the environment that is not alive has been consumed or killed.
#[derive(Clone, Default)]
struct State {
    env: Env,
    owners: BTreeSet<V>,
    alive: BTreeSet<V>,
}

pub struct Gen {
    rng: Rng,
    next: V,
    /// The types a sum's other payload is drawn from.
    pool: Vec<Ty>,
}

impl Gen {
    pub fn new(seed: u64) -> Gen {
        let int = || Ty::Int;
        let pair = Ty::prod(int(), int());
        let sum = Ty::sum(int(), int());
        Gen {
            rng: Rng::new(seed),
            next: 0,
            pool: vec![
                int(),
                pair.clone(),
                sum.clone(),
                Ty::prod(int(), sum.clone()),
                Ty::sum(pair, int()),
            ],
        }
    }

    fn fresh(&mut self) -> V {
        self.next += 1;
        self.next
    }

    /// A whole program: a block of commands in the empty context. Its calls' declared rows are
    /// filled from their bodies.
    pub fn program(&mut self) -> Cmd {
        let mut st = State::default();
        let n = 6 + self.rng.below(9);
        let mut cmd = self.block(&mut st, n, 0);
        fill_decls(&mut cmd);
        cmd
    }

    fn block(&mut self, st: &mut State, n: usize, depth: u32) -> Cmd {
        let mut acc = Cmd::Skip;
        for _ in 0..n {
            let c = self.op(st, depth);
            acc = match acc {
                Cmd::Skip => c,
                prev => Cmd::Seq(Box::new(prev), Box::new(c)),
            };
        }
        acc
    }

    /// One command, with the state updated to the state after it.
    fn op(&mut self, st: &mut State, depth: u32) -> Cmd {
        let nested = depth < 2;
        let weights: [(u32, &str); 20] = [
            (1, "skip"),
            (10, "lit"),
            (8, "move"),
            (5, "copy"),
            (6, "pair"),
            (3, "inl"),
            (3, "inr"),
            (4, "unpair"),
            (14, "borrow"),
            (5, "read"),
            (5, "assign"),
            (3, "drop"),
            (4, "reborrow"),
            (3, "refcopy"),
            (if nested { 5 } else { 0 }, "case"),
            (if nested { 4 } else { 0 }, "matchRef"),
            (if nested { 7 } else { 0 }, "call"),
            (if nested { 9 } else { 0 }, "alias_call"),
            (if nested { 4 } else { 0 }, "write_kill"),
            (if nested { 4 } else { 0 }, "scrut_write"),
        ];
        let total: usize = weights.iter().map(|(w, _)| *w as usize).sum();
        for _ in 0..8 {
            let mut k = self.rng.below(total);
            let mut choice = "lit";
            for (w, name) in weights {
                if k < w as usize {
                    choice = name;
                    break;
                }
                k -= w as usize;
            }
            let bad = self.rng.chance(MISUSE);
            let done = match choice {
                "skip" => Some(Cmd::Skip),
                "lit" => Some(self.lit(st)),
                "move" => self.move_or_copy(st, bad, true),
                "copy" => self.move_or_copy(st, bad, false),
                "pair" => self.pair(st, bad),
                "inl" => self.inj(st, bad, true),
                "inr" => self.inj(st, bad, false),
                "unpair" => self.unpair(st, bad),
                "borrow" => self.borrow(st, bad),
                "read" => self.read(st, bad),
                "assign" => self.assign(st, bad),
                "drop" => self.drop_op(st, bad),
                "reborrow" => self.reborrow(st, bad),
                "refcopy" => self.refcopy(st, bad),
                "case" => self.case(st, depth),
                "matchRef" => self.match_ref(st, depth),
                "call" => self.call(st, depth),
                "alias_call" => self.alias_call(st),
                "write_kill" => self.write_kill(st),
                "scrut_write" => self.scrut_write(st),
                _ => None,
            };
            if let Some(c) = done {
                return c;
            }
        }
        self.lit(st)
    }

    /// The owners that may be used: alive ones, or on a misuse, any owner.
    fn owner(&mut self, st: &State, bad: bool, pred: impl Fn(&Ty) -> bool) -> Option<V> {
        let typed = |v: &V| owned_ty(&st.env, *v).is_some_and(|t| pred(&t));
        let alive: Vec<V> = st.owners.iter().copied().filter(|v| typed(v)).collect();
        if bad {
            let dead: Vec<V> = st
                .env
                .keys()
                .copied()
                .filter(|v| !st.owners.contains(v) && typed(v))
                .collect();
            if let Some(v) = self.rng.pick(&dead) {
                return Some(v);
            }
        }
        self.rng.pick(&alive)
    }

    /// The references that may be used: alive ones, or on a misuse, any reference.
    fn reference(&mut self, st: &State, bad: bool, pred: impl Fn(Mode, &Ty) -> bool) -> Option<V> {
        let typed = |v: &V| match &st.env.get(v).map(|e| &e.kind) {
            Some(Kind::Ref(m, t)) => pred(*m, t),
            _ => false,
        };
        let alive: Vec<V> = st.alive.iter().copied().filter(|v| typed(v)).collect();
        if bad {
            let dead: Vec<V> = st
                .env
                .keys()
                .copied()
                .filter(|v| !st.alive.contains(v) && typed(v))
                .collect();
            if let Some(v) = self.rng.pick(&dead) {
                return Some(v);
            }
        }
        self.rng.pick(&alive)
    }

    /// Binds the command's result names and kills what it kills, then records the command. The
    /// walk does the binding, the logging and the declared rows; `consumed` are the owners the
    /// command consumes, which kill every reference into them.
    fn commit(&mut self, st: &mut State, mut c: Cmd, consumed: &[V], binders: &[V]) -> Cmd {
        let mut log = Log::default();
        walk(&mut c, &mut st.env, &mut log);
        for &v in consumed {
            st.owners.remove(&v);
            kill_into(st, |o| o.root == v);
        }
        for (p, _) in &log.writes {
            let p = p.clone();
            kill_into(st, move |o| {
                o.root == p.root && o.steps.len() > p.steps.len() && o.steps.starts_with(&p.steps)
            });
        }
        for &b in binders {
            match st.env.get(&b).map(|e| &e.kind) {
                Some(Kind::Owned(_)) => {
                    st.owners.insert(b);
                }
                Some(Kind::Ref(..)) => {
                    st.alive.insert(b);
                }
                None => {}
            }
        }
        c
    }

    fn lit(&mut self, st: &mut State) -> Cmd {
        let x = self.fresh();
        let n = self.rng.range(-3, 6);
        self.commit(st, Cmd::Lit(x, n), &[], &[x])
    }

    fn move_or_copy(&mut self, st: &mut State, bad: bool, moves: bool) -> Option<Cmd> {
        let y = self.owner(st, bad, |_| true)?;
        let x = self.fresh();
        let c = if moves {
            Cmd::Move(x, y)
        } else {
            Cmd::Copy(x, y)
        };
        let consumed: &[V] = if moves { &[y] } else { &[] };
        Some(self.commit(st, c, consumed, &[x]))
    }

    fn pair(&mut self, st: &mut State, bad: bool) -> Option<Cmd> {
        let a = self.owner(st, bad, |t| t.depth() < MAX_TYPE_DEPTH)?;
        let rest: Vec<V> = st.owners.iter().copied().filter(|v| *v != a).collect();
        let b = if rest.is_empty() {
            return None;
        } else {
            self.rng.pick(&rest)?
        };
        let x = self.fresh();
        let c = Cmd::Pair(x, a, b);
        Some(self.commit(st, c, &[a, b], &[x]))
    }

    fn inj(&mut self, st: &mut State, bad: bool, left: bool) -> Option<Cmd> {
        let a = self.owner(st, bad, |_| true)?;
        let t = self.rng.pick(&self.pool)?;
        let x = self.fresh();
        let c = if left {
            Cmd::Inl(x, a, t)
        } else {
            Cmd::Inr(x, a, t)
        };
        Some(self.commit(st, c, &[a], &[x]))
    }

    fn unpair(&mut self, st: &mut State, bad: bool) -> Option<Cmd> {
        let x = self.owner(st, bad, |t| matches!(t, Ty::Prod(..)))?;
        let (a, b) = (self.fresh(), self.fresh());
        Some(self.commit(st, Cmd::Unpair(a, b, x), &[x], &[a, b]))
    }

    /// A borrow of a path through pairs only: a reference to a place, not through a variant.
    fn borrow(&mut self, st: &mut State, bad: bool) -> Option<Cmd> {
        // Most borrows are of a pair or a sum, since a reference to a pair is what a reborrow
        // needs and a reference to a sum is what a match needs.
        let structured = self.rng.chance(70);
        let root = match structured {
            true => self.owner(st, bad, |t| matches!(t, Ty::Prod(..) | Ty::Sum(..))),
            false => None,
        }
        .or_else(|| self.owner(st, bad, |_| true))?;
        let mut t = owned_ty(&st.env, root)?;
        let mut steps = Vec::new();
        while let Ty::Prod(a, b) = t.clone() {
            if self.rng.chance(50) {
                break;
            }
            if self.rng.chance(50) {
                steps.push(Step::Fst);
                t = *a;
            } else {
                steps.push(Step::Snd);
                t = *b;
            }
        }
        let m = if self.rng.chance(50) {
            Mode::Edit
        } else {
            Mode::View
        };
        let r = self.fresh();
        Some(self.commit(st, Cmd::Borrow(r, m, Path { root, steps }), &[], &[r]))
    }

    fn read(&mut self, st: &mut State, bad: bool) -> Option<Cmd> {
        let r = self.reference(st, bad, |_, _| true)?;
        let x = self.fresh();
        Some(self.commit(st, Cmd::Read(x, r), &[], &[x]))
    }

    fn assign(&mut self, st: &mut State, bad: bool) -> Option<Cmd> {
        let r = self.reference(st, bad, |m, _| m == Mode::Edit)?;
        let target = match &st.env.get(&r)?.kind {
            Kind::Ref(_, t) => t.clone(),
            Kind::Owned(_) => return None,
        };
        // The owner written must not be the one the reference points into.
        let origins = st.env.get(&r)?.origins.clone();
        let y = self.owner(st, bad, |t| *t == target)?;
        if origins.iter().any(|p| p.root == y) {
            return None;
        }
        Some(self.commit(st, Cmd::Assign(r, y), &[y], &[]))
    }

    fn drop_op(&mut self, st: &mut State, bad: bool) -> Option<Cmd> {
        let x = self.owner(st, bad, |_| true)?;
        Some(self.commit(st, Cmd::Drop(x), &[x], &[]))
    }

    /// A borrow, made first when an operation needs a reference no alive one provides: an
    /// empty-path borrow of an owner whose type satisfies `pred`, avoiding the owners in `avoid`.
    fn borrow_for(
        &mut self,
        st: &mut State,
        pred: impl Fn(&Ty) -> bool,
        avoid: &[V],
    ) -> Option<(Cmd, V)> {
        let root = self.owner(st, false, pred)?;
        if avoid.contains(&root) {
            return None;
        }
        let m = if self.rng.chance(50) {
            Mode::Edit
        } else {
            Mode::View
        };
        let r = self.fresh();
        Some((
            self.commit(st, Cmd::Borrow(r, m, Path::var(root)), &[], &[r]),
            r,
        ))
    }

    fn reborrow(&mut self, st: &mut State, bad: bool) -> Option<Cmd> {
        let pred = |_: Mode, t: &Ty| matches!(t, Ty::Prod(..));
        let (prefix, s) = match self.reference(st, bad, pred) {
            Some(s) => (None, s),
            None => {
                let (b, _) = self.borrow_for(st, |t| matches!(t, Ty::Prod(..)), &[])?;
                let s = self.reference(st, false, pred)?;
                (Some(b), s)
            }
        };
        let step = if self.rng.chance(50) {
            Step::Fst
        } else {
            Step::Snd
        };
        let r = self.fresh();
        let c = self.commit(st, Cmd::Reborrow(r, s, step), &[], &[r]);
        Some(with_prefix(prefix, c))
    }

    fn refcopy(&mut self, st: &mut State, bad: bool) -> Option<Cmd> {
        let s = self.reference(st, bad, |_, _| true)?;
        let r = self.fresh();
        Some(self.commit(st, Cmd::Refcopy(r, s), &[], &[r]))
    }

    /// A `case` on an owned sum. The payload is an owner in each arm, of that arm's type.
    fn case(&mut self, st: &mut State, depth: u32) -> Option<Cmd> {
        let x = self.owner(st, false, |t| matches!(t, Ty::Sum(..)))?;
        let Ty::Sum(ta, tb) = owned_ty(&st.env, x)? else {
            return None;
        };
        let y = self.fresh();
        let mut pre = st.clone();
        pre.owners.remove(&x);
        kill_into(&mut pre, |o| o.root == x);
        let mut arms = Vec::new();
        let mut post = Vec::new();
        for payload in [*ta, *tb] {
            let mut arm = pre.clone();
            arm.env.insert(y, owned_entry(payload));
            arm.owners.insert(y);
            let n = 1 + self.rng.below(3);
            arms.push(self.block(&mut arm, n, depth + 1));
            post.push(arm);
        }
        let [a, b]: [Cmd; 2] = arms.try_into().ok()?;
        let pre_refs = alive_refs(st);
        join(st, &post);
        let c = Cmd::Case(x, y, Box::new(a), Box::new(b));
        Some(match self.probe_after(st, &pre_refs) {
            Some(p) => Cmd::Seq(Box::new(c), Box::new(p)),
            None => c,
        })
    }

    /// A `matchRef` on a reference to a sum. The payload is a reference in each arm.
    fn match_ref(&mut self, st: &mut State, depth: u32) -> Option<Cmd> {
        let pred = |_: Mode, t: &Ty| matches!(t, Ty::Sum(..));
        let (prefix, r) = match self.reference(st, false, pred) {
            Some(r) => (None, r),
            None => {
                let (b, _) = self.borrow_for(st, |t| matches!(t, Ty::Sum(..)), &[])?;
                let r = self.reference(st, false, pred)?;
                (Some(b), r)
            }
        };
        let (mode, origins, Ty::Sum(ta, tb)) = (
            st.env.get(&r)?.kind.clone(),
            st.env.get(&r)?.origins.clone(),
            match &st.env.get(&r)?.kind {
                Kind::Ref(_, t) => t.clone(),
                Kind::Owned(_) => return None,
            },
        ) else {
            return None;
        };
        let Kind::Ref(m, _) = mode else {
            return None;
        };
        let y = self.fresh();
        let mut arms = Vec::new();
        let mut post = Vec::new();
        for (payload, step) in [(*ta, Step::Inl), (*tb, Step::Inr)] {
            let mut arm = st.clone();
            arm.env.insert(
                y,
                Entry {
                    kind: Kind::Ref(m, payload),
                    origins: origins.iter().map(|p| p.extend(&[step])).collect(),
                },
            );
            arm.alive.insert(y);
            let n = 1 + self.rng.below(3);
            arms.push(self.block(&mut arm, n, depth + 1));
            post.push(arm);
        }
        let [a, b]: [Cmd; 2] = arms.try_into().ok()?;
        let pre_refs = alive_refs(st);
        join(st, &post);
        let c = Cmd::MatchRef(r, y, Box::new(a), Box::new(b));
        let c = match self.probe_after(st, &pre_refs) {
            Some(p) => Cmd::Seq(Box::new(c), Box::new(p)),
            None => c,
        };
        Some(with_prefix(prefix, c))
    }

    /// The reference of type `s` that a template passes, not into `avoid`: an alive one of the
    /// given mode if there is one, else a fresh borrow of an owner of that type, pushed to `prefix`.
    fn ref_of(
        &mut self,
        st: &mut State,
        s: &Ty,
        avoid: V,
        mode: Option<Mode>,
        prefix: &mut Vec<Cmd>,
    ) -> Option<V> {
        let alive: Vec<V> = st
            .alive
            .iter()
            .copied()
            .filter(|r| {
                st.env.get(r).is_some_and(|e| match &e.kind {
                    Kind::Ref(m, t) => {
                        t == s
                            && mode.is_none_or(|md| *m == md)
                            && e.origins.iter().all(|p| p.root != avoid)
                    }
                    Kind::Owned(_) => false,
                })
            })
            .collect();
        if let Some(r) = self.rng.pick(&alive) {
            return Some(r);
        }
        let owner = self.owner(st, false, |t| t == s)?;
        if owner == avoid {
            return None;
        }
        let m = match mode {
            Some(m) => m,
            None if self.rng.chance(50) => Mode::Edit,
            None => Mode::View,
        };
        let r = self.fresh();
        prefix.push(self.commit(st, Cmd::Borrow(r, m, Path::var(owner)), &[], &[r]));
        Some(r)
    }

    /// The write through a sum reference `a2` of an owned value `xp` of its type, either a direct
    /// assignment or a nested call that writes its own first parameter, which is `a2` (so the
    /// write reaches the caller through the callee's contract).
    fn write_through(&mut self, arm: &mut State, s: &Ty, a2: V, xp: V) -> Cmd {
        if self.rng.chance(50) {
            let (g1, g2, gx, grho1, grho2, out, dst) = (
                self.fresh(),
                self.fresh(),
                self.fresh(),
                self.fresh(),
                self.fresh(),
                self.fresh(),
                self.fresh(),
            );
            let mut g = State::default();
            g.env.insert(
                g1,
                Entry {
                    kind: Kind::Ref(Mode::Edit, s.clone()),
                    origins: vec![Path::var(grho1)],
                },
            );
            g.env.insert(
                g2,
                Entry {
                    kind: Kind::Ref(Mode::Edit, s.clone()),
                    origins: vec![Path::var(grho2)],
                },
            );
            g.env.insert(gx, owned_entry(s.clone()));
            g.owners.insert(gx);
            g.alive.insert(g1);
            g.alive.insert(g2);
            let assign = self.commit(&mut g, Cmd::Assign(g1, gx), &[gx], &[]);
            let lit = self.commit(&mut g, Cmd::Lit(out, 0), &[], &[out]);
            let call = Call {
                a1: g1,
                a2: g2,
                r1: a2,
                r2: a2,
                xp: gx,
                xa: xp,
                out,
                dst,
                rho1: grho1,
                rho2: grho2,
                decl: Decl {
                    disj: false,
                    ..Decl::default()
                },
                body: Cmd::Seq(Box::new(assign), Box::new(lit)),
            };
            return self.commit(arm, Cmd::Call(Box::new(call)), &[xp], &[dst]);
        }
        self.commit(arm, Cmd::Assign(a2, xp), &[xp], &[])
    }

    /// A template callee with two reference parameters of one sum type that may alias. A
    /// matchRef on the first borrows into a payload; each arm writes the sum through the second
    /// (directly or by a nested call) and reads the payload reference, in a random order. A write
    /// through one parameter kills the payload reference into the other, so the read after the
    /// write is the case the alias kill covers; the read before it is the accepted variant.
    fn alias_call(&mut self, st: &mut State) -> Option<Cmd> {
        let xa = self.owner(st, false, |t| matches!(t, Ty::Sum(..)))?;
        let s = owned_ty(&st.env, xa)?;
        let Ty::Sum(ta, tb) = s.clone() else {
            return None;
        };
        let mut prefix = Vec::new();
        let r2 = self.ref_of(st, &s, xa, Some(Mode::Edit), &mut prefix)?;
        let r1 = if self.rng.chance(30) {
            r2
        } else {
            self.ref_of(st, &s, xa, None, &mut prefix)?
        };
        let m1 = ref_kind(st, r1)?.0;
        let (a1, a2, xp, rho1, rho2) = (
            self.fresh(),
            self.fresh(),
            self.fresh(),
            self.fresh(),
            self.fresh(),
        );
        let mut callee = State::default();
        callee.env.insert(
            a1,
            Entry {
                kind: Kind::Ref(m1, s.clone()),
                origins: vec![Path::var(rho1)],
            },
        );
        callee.env.insert(
            a2,
            Entry {
                kind: Kind::Ref(Mode::Edit, s.clone()),
                origins: vec![Path::var(rho2)],
            },
        );
        callee.env.insert(xp, owned_entry(s.clone()));
        callee.owners.insert(xp);
        callee.alive.insert(a1);
        callee.alive.insert(a2);
        let y = self.fresh();
        let mut arms = Vec::new();
        let mut post = Vec::new();
        for (payload, step) in [((*ta).clone(), Step::Inl), ((*tb).clone(), Step::Inr)] {
            let mut arm = callee.clone();
            arm.env.insert(
                y,
                Entry {
                    kind: Kind::Ref(m1, payload.clone()),
                    origins: vec![Path::var(rho1).extend(&[step])],
                },
            );
            arm.alive.insert(y);
            let read_first = self.rng.chance(50);
            let mut parts = Vec::new();
            if payload == Ty::Int && read_first {
                let z = self.fresh();
                parts.push(self.commit(&mut arm, Cmd::Read(z, y), &[], &[z]));
            }
            parts.push(self.write_through(&mut arm, &s, a2, xp));
            if payload == Ty::Int && !read_first {
                let z = self.fresh();
                parts.push(self.commit(&mut arm, Cmd::Read(z, y), &[], &[z]));
            }
            let body = parts
                .into_iter()
                .reduce(|a, b| Cmd::Seq(Box::new(a), Box::new(b)))?;
            arms.push(body);
            post.push(arm);
        }
        let [a0, b0]: [Cmd; 2] = arms.try_into().ok()?;
        join(&mut callee, &post);
        callee.env.remove(&y);
        callee.alive.remove(&y);
        let out = self.fresh();
        let rc = self.commit(&mut callee, Cmd::Refcopy(out, a2), &[], &[out]);
        let body = Cmd::Seq(
            Box::new(Cmd::MatchRef(a1, y, Box::new(a0), Box::new(b0))),
            Box::new(rc),
        );
        let dst = self.fresh();
        let call = Call {
            a1,
            a2,
            r1,
            r2,
            xp,
            xa,
            out,
            dst,
            rho1,
            rho2,
            decl: Decl {
                disj: false,
                ..Decl::default()
            },
            body,
        };
        let c = self.commit(st, Cmd::Call(Box::new(call)), &[xa], &[dst]);
        Some(seq_all(prefix, c))
    }

    /// A field reference, then a write of the whole owner through another edit reference, then a
    /// read of the field reference. The write kills the field reference, so the read in one of
    /// the two orders is the misuse; the other order is accepted.
    fn write_kill(&mut self, st: &mut State) -> Option<Cmd> {
        let p = self.owner(st, false, |t| matches!(t, Ty::Prod(..)))?;
        let t = owned_ty(&st.env, p)?;
        let Ty::Prod(a, b) = t.clone() else {
            return None;
        };
        let y = self.owner(st, false, |u| *u == t)?;
        if y == p {
            return None;
        }
        let (step, field) = if self.rng.chance(50) {
            (Step::Fst, *a)
        } else {
            (Step::Snd, *b)
        };
        if field != Ty::Int {
            return None;
        }
        let (rf, rw) = (self.fresh(), self.fresh());
        let mut cmds = vec![
            self.commit(
                st,
                Cmd::Borrow(
                    rf,
                    Mode::View,
                    Path {
                        root: p,
                        steps: vec![step],
                    },
                ),
                &[],
                &[rf],
            ),
            self.commit(st, Cmd::Borrow(rw, Mode::Edit, Path::var(p)), &[], &[rw]),
        ];
        let read_first = self.rng.chance(50);
        if read_first {
            let z = self.fresh();
            cmds.push(self.commit(st, Cmd::Read(z, rf), &[], &[z]));
        }
        cmds.push(self.commit(st, Cmd::Assign(rw, y), &[y], &[]));
        if !read_first {
            let z = self.fresh();
            cmds.push(self.commit(st, Cmd::Read(z, rf), &[], &[z]));
        }
        Some(cmds_to_seq(cmds))
    }

    /// A matchRef on an edit reference to a sum owner, whose arms write the owner through the
    /// same reference, in a random order with the payload read. The write kills the payload
    /// reference of the scrutinee in the arm that reads it after the write.
    fn scrut_write(&mut self, st: &mut State) -> Option<Cmd> {
        let x = self.owner(st, false, |t| matches!(t, Ty::Sum(..)))?;
        let s = owned_ty(&st.env, x)?;
        let Ty::Sum(ta, tb) = s.clone() else {
            return None;
        };
        let z = self.owner(st, false, |u| *u == s)?;
        if z == x {
            return None;
        }
        let r = self.fresh();
        let prefix = self.commit(st, Cmd::Borrow(r, Mode::Edit, Path::var(x)), &[], &[r]);
        let y = self.fresh();
        let mut arms = Vec::new();
        let mut post = Vec::new();
        for (payload, step) in [((*ta).clone(), Step::Inl), ((*tb).clone(), Step::Inr)] {
            let mut arm = st.clone();
            arm.env.insert(
                y,
                Entry {
                    kind: Kind::Ref(Mode::Edit, payload.clone()),
                    origins: vec![Path::var(x).extend(&[step])],
                },
            );
            arm.alive.insert(y);
            let read_first = self.rng.chance(50);
            let mut parts = Vec::new();
            if payload == Ty::Int && read_first {
                let w = self.fresh();
                parts.push(self.commit(&mut arm, Cmd::Read(w, y), &[], &[w]));
            }
            parts.push(self.commit(&mut arm, Cmd::Assign(r, z), &[z], &[]));
            if payload == Ty::Int && !read_first {
                let w = self.fresh();
                parts.push(self.commit(&mut arm, Cmd::Read(w, y), &[], &[w]));
            }
            arms.push(cmds_to_seq(parts));
            post.push(arm);
        }
        let [a0, b0]: [Cmd; 2] = arms.try_into().ok()?;
        join(st, &post);
        st.env.remove(&y);
        st.alive.remove(&y);
        Some(Cmd::Seq(
            Box::new(prefix),
            Box::new(Cmd::MatchRef(r, y, Box::new(a0), Box::new(b0))),
        ))
    }

    /// After a join, with some probability, a read of a reference alive before the match, whether
    /// or not the arms kept it: the join's kills are what the read tests.
    fn probe_after(&mut self, st: &mut State, pre: &[V]) -> Option<Cmd> {
        if pre.is_empty() || !self.rng.chance(60) {
            return None;
        }
        let r = self.rng.pick(pre)?;
        let x = self.fresh();
        Some(self.commit(st, Cmd::Refcopy(x, r), &[], &[x]))
    }

    /// A call with two reference arguments (possibly the same reference) and an owned argument.
    /// The callee's body is generated under its own parameters, and its result is an owner or a
    /// reference rooted at one of its parameters.
    fn call(&mut self, st: &mut State, depth: u32) -> Option<Cmd> {
        // The owner moved into the call is often one a live reference points into, so that the
        // reference can be an argument that the move kills.
        let rooted: Vec<V> = st
            .alive
            .iter()
            .filter_map(|r| st.env.get(r))
            .flat_map(|e| e.origins.iter().map(|p| p.root))
            .filter(|v| st.owners.contains(v))
            .collect();
        let xa = match self.rng.pick(&rooted) {
            Some(v)
                if self.rng.chance(75)
                    && owned_ty(&st.env, v).is_some_and(|t| t.depth() < MAX_TYPE_DEPTH) =>
            {
                v
            }
            _ => self.owner(st, false, |t| t.depth() < MAX_TYPE_DEPTH)?,
        };
        let t = owned_ty(&st.env, xa)?;
        let avoids_xa = |st: &State, r: &V| {
            st.env
                .get(r)
                .is_some_and(|e| e.origins.iter().all(|p| p.root != xa))
        };
        let refs: Vec<V> = st
            .alive
            .iter()
            .copied()
            .filter(|r| avoids_xa(st, r))
            .collect();
        let r1 = self.rng.pick(&refs)?;
        // When the callee declares its parameters disjoint, the second reference is one whose
        // places are incomparable with the first's, so the call is well formed; otherwise the two
        // may alias (the same reference, or overlapping places).
        let disj = self.rng.chance(50);
        let into_xa: Vec<V> = st
            .alive
            .iter()
            .copied()
            .filter(|r| {
                st.env.get(r).is_some_and(|e| {
                    matches!(e.kind, Kind::Ref(..)) && e.origins.iter().any(|p| p.root == xa)
                })
            })
            .collect();
        let mut prefix: Option<Cmd> = None;
        let r2 = if disj {
            let origins1 = st.env.get(&r1)?.origins.clone();
            let apart: Vec<V> = refs
                .iter()
                .copied()
                .filter(|r| {
                    st.env.get(r).is_some_and(|e| {
                        origins1
                            .iter()
                            .all(|p| e.origins.iter().all(|q| !comparable(p, q)))
                    })
                })
                .collect();
            match self.rng.pick(&apart) {
                Some(r) => r,
                None => {
                    let avoid: Vec<V> = origins1.iter().map(|p| p.root).chain([xa]).collect();
                    match self.borrow_for(st, |_| true, &avoid) {
                        Some((b, r)) => {
                            prefix = Some(b);
                            r
                        }
                        None => r1,
                    }
                }
            }
        } else if self.rng.chance(10) {
            r1
        } else if self.rng.chance(85) && !into_xa.is_empty() {
            // A reference into the owner the call moves: the move kills it, after the argument
            // was made, which the later-argument check must see.
            self.rng.pick(&into_xa)?
        } else if self.rng.chance(50) {
            // Any alive reference, including one into the owner the call moves: the later owned
            // argument then kills the second reference, which the check must see.
            let all: Vec<V> = st
                .alive
                .iter()
                .copied()
                .filter(|r| matches!(st.env.get(r).map(|e| &e.kind), Some(Kind::Ref(..))))
                .collect();
            self.rng.pick(&all)?
        } else {
            self.rng.pick(&refs)?
        };
        let (m1, t1) = ref_kind(st, r1)?;
        let (m2, t2) = ref_kind(st, r2)?;
        let (a1, a2, xp, rho1, rho2) = (
            self.fresh(),
            self.fresh(),
            self.fresh(),
            self.fresh(),
            self.fresh(),
        );

        let mut callee = State::default();
        callee.env.insert(
            a1,
            Entry {
                kind: Kind::Ref(m1, t1),
                origins: vec![Path::var(rho1)],
            },
        );
        callee.env.insert(
            a2,
            Entry {
                kind: Kind::Ref(m2, t2),
                origins: vec![Path::var(rho2)],
            },
        );
        callee.env.insert(xp, owned_entry(t));
        callee.owners.insert(xp);
        callee.alive.insert(a1);
        callee.alive.insert(a2);
        let n = 1 + self.rng.below(4);
        let mut body = self.block(&mut callee, n, depth + 1);
        // Sometimes the callee returns a reference to a local it binds, which must be rejected.
        let escaped = if self.rng.chance(20) {
            let l = self.fresh();
            let c1 = self.commit(&mut callee, Cmd::Lit(l, 0), &[], &[l]);
            let r = self.fresh();
            let c2 = self.commit(
                &mut callee,
                Cmd::Borrow(r, Mode::View, Path::var(l)),
                &[],
                &[r],
            );
            body = Cmd::Seq(
                Box::new(body),
                Box::new(Cmd::Seq(Box::new(c1), Box::new(c2))),
            );
            Some(r)
        } else {
            None
        };

        let out_owners: Vec<V> = callee.owners.iter().copied().collect();
        let out_refs: Vec<V> = callee
            .alive
            .iter()
            .copied()
            .filter(|v| {
                callee.env.get(v).is_some_and(|e| {
                    matches!(e.kind, Kind::Ref(..))
                        && !e.origins.is_empty()
                        && e.origins.iter().all(|p| p.root == rho1 || p.root == rho2)
                })
            })
            .collect();
        // The result slot is a name of its own: the model needs it distinct from the parameters,
        // so a parameter returned is first copied into a fresh name (`refcopy` for a reference,
        // `move` for the owned argument).
        let out = if let Some(r) = escaped {
            r
        } else if !out_owners.is_empty() && self.rng.chance(60) {
            self.rng.pick(&out_owners)?
        } else if let Some(v) = self.rng.pick(&out_refs) {
            v
        } else {
            let v = self.fresh();
            body = Cmd::Seq(Box::new(body), Box::new(Cmd::Lit(v, 0)));
            v
        };
        let out = if [a1, a2, xp].contains(&out) {
            let fresh = self.fresh();
            let copy = if out == xp {
                Cmd::Move(fresh, xp)
            } else {
                Cmd::Refcopy(fresh, out)
            };
            body = Cmd::Seq(Box::new(body), Box::new(copy));
            fresh
        } else {
            out
        };

        let dst = self.fresh();
        let call = Call {
            a1,
            a2,
            r1,
            r2,
            xp,
            xa,
            out,
            dst,
            rho1,
            rho2,
            decl: Decl {
                disj,
                ..Decl::default()
            },
            body,
        };
        let c = self.commit(st, Cmd::Call(Box::new(call)), &[xa], &[dst]);
        Some(with_prefix(prefix, c))
    }
}

/// Two places overlap when one is a prefix of the other (the model's `Path.Comparable`).
fn comparable(p: &Path, q: &Path) -> bool {
    p.root == q.root && (p.steps.starts_with(&q.steps) || q.steps.starts_with(&p.steps))
}

/// A command preceded by a prerequisite, if there is one.
fn with_prefix(prefix: Option<Cmd>, c: Cmd) -> Cmd {
    match prefix {
        Some(p) => Cmd::Seq(Box::new(p), Box::new(c)),
        None => c,
    }
}

/// The commands in order, as one sequence (`skip` for none).
fn cmds_to_seq(cmds: Vec<Cmd>) -> Cmd {
    cmds.into_iter()
        .reduce(|a, b| Cmd::Seq(Box::new(a), Box::new(b)))
        .unwrap_or(Cmd::Skip)
}

/// `prefix` then `c`, as one sequence.
fn seq_all(prefix: Vec<Cmd>, c: Cmd) -> Cmd {
    cmds_to_seq(prefix.into_iter().chain(std::iter::once(c)).collect())
}

/// The alive references, for the probe after a join.
fn alive_refs(st: &State) -> Vec<V> {
    st.alive
        .iter()
        .copied()
        .filter(|r| matches!(st.env.get(r).map(|e| &e.kind), Some(Kind::Ref(..))))
        .collect()
}

fn owned_entry(t: Ty) -> Entry {
    Entry {
        kind: Kind::Owned(t),
        origins: Vec::new(),
    }
}

fn ref_kind(st: &State, r: V) -> Option<(Mode, Ty)> {
    match &st.env.get(&r)?.kind {
        Kind::Ref(m, t) => Some((*m, t.clone())),
        Kind::Owned(_) => None,
    }
}

/// Kills every alive reference with an origin the predicate holds for.
fn kill_into(st: &mut State, pred: impl Fn(&Path) -> bool) {
    let dead: Vec<V> = st
        .alive
        .iter()
        .copied()
        .filter(|r| st.env.get(r).is_some_and(|e| e.origins.iter().any(&pred)))
        .collect();
    for r in dead {
        st.alive.remove(&r);
    }
}

/// The state after a `case` or `matchRef`: an owner is alive only if every arm leaves it alive,
/// and a reference likewise. The arms' own bindings are not in the outer environment.
fn join(st: &mut State, arms: &[State]) {
    st.owners
        .retain(|v| arms.iter().all(|arm| arm.owners.contains(v)));
    st.alive
        .retain(|v| arms.iter().all(|arm| arm.alive.contains(v)));
}
