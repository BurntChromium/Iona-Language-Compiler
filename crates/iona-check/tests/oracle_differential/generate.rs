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
        let weights: [(u32, &str); 17] = [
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
        join(st, &post);
        Some(Cmd::Case(x, y, Box::new(a), Box::new(b)))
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
        join(st, &post);
        Some(with_prefix(
            prefix,
            Cmd::MatchRef(r, y, Box::new(a), Box::new(b)),
        ))
    }

    /// A call with two reference arguments (possibly the same reference) and an owned argument.
    /// The callee's body is generated under its own parameters, and its result is an owner or a
    /// reference rooted at one of its parameters.
    fn call(&mut self, st: &mut State, depth: u32) -> Option<Cmd> {
        let xa = self.owner(st, false, |t| t.depth() < MAX_TYPE_DEPTH)?;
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
        } else if self.rng.chance(25) {
            r1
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
        let out = if !out_owners.is_empty() && self.rng.chance(60) {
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
