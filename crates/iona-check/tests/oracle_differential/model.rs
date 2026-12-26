//! The model's commands, as the differential test builds them: a mirror of `Cmd` in
//! `formalization/Iona/Core/Syntax.lean`, with one variant per constructor and the same
//! argument order. The mirror is what the generator writes, what the oracle is given (in the
//! text form of `formalization/Iona/Oracle/Text.lean`), and what the translation to textual core
//! (`translate.rs`) is made from.
//!
//! Three passes work on the mirror, and each one is a mapping between the model and the Rust
//! checker, written down here because the checker's surface does not state these facts:
//!
//! * [`fill_decls`] computes each call's declared writes and reads from its body. The model
//!   declares them in the call's signature and checks the body against them (`callRow`); the Rust
//!   checker infers them from the body (`Contract`). Deriving them from the body makes the two
//!   agree by construction, so the declared row is exact: it lists every write and read the body
//!   performs through a parameter, and nothing else.
//! * [`elaborate`] makes implicit drops explicit. The Rust checker releases an owner when its
//!   scope ends (a `let` or a match arm) and, at a join, releases an owner that one arm consumed
//!   and another left alone. The model has no implicit drops: `drop` is a command, and an owner
//!   that differs between the arms of a `case` or `matchRef` is a `joinConflict`. Elaboration adds
//!   the `drop` commands the checker would have inferred, at the end of each arm and each callee
//!   body, so both sides see the same program.
//! * The rest of the mapping (pairs and sums as data, the disjoint clause, the references) is in
//!   `translate.rs`.

use std::collections::{BTreeMap, BTreeSet};

/// A variable. The model numbers them from zero; the generator makes every name fresh.
pub type V = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Mode {
    View,
    Edit,
}

impl Mode {
    /// The mode's keyword in both the oracle form and the textual core.
    pub fn word(self) -> &'static str {
        match self {
            Mode::View => "view",
            Mode::Edit => "edit",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Step {
    Fst,
    Snd,
    Inl,
    Inr,
}

impl Step {
    pub fn word(self) -> &'static str {
        match self {
            Step::Fst => "fst",
            Step::Snd => "snd",
            Step::Inl => "inl",
            Step::Inr => "inr",
        }
    }
}

/// The model's types: `int`, a pair, or a sum.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Ty {
    Int,
    Prod(Box<Ty>, Box<Ty>),
    Sum(Box<Ty>, Box<Ty>),
}

impl Ty {
    pub fn prod(a: Ty, b: Ty) -> Ty {
        Ty::Prod(Box::new(a), Box::new(b))
    }

    pub fn sum(a: Ty, b: Ty) -> Ty {
        Ty::Sum(Box::new(a), Box::new(b))
    }

    /// `Ty.at`: the type reached by a path of steps, if the steps fit the type.
    pub fn at(&self, steps: &[Step]) -> Option<Ty> {
        let mut t = self;
        for step in steps {
            t = match (t, step) {
                (Ty::Prod(a, _), Step::Fst) => a,
                (Ty::Prod(_, b), Step::Snd) => b,
                (Ty::Sum(a, _), Step::Inl) => a,
                (Ty::Sum(_, b), Step::Inr) => b,
                _ => return None,
            };
        }
        Some(t.clone())
    }

    /// The nesting depth of the type, for keeping generated types small.
    pub fn depth(&self) -> usize {
        match self {
            Ty::Int => 0,
            Ty::Prod(a, b) | Ty::Sum(a, b) => 1 + a.depth().max(b.depth()),
        }
    }

    /// The oracle form of a type.
    pub fn oracle(&self) -> String {
        match self {
            Ty::Int => "int".to_string(),
            Ty::Prod(a, b) => format!("(prod {} {})", a.oracle(), b.oracle()),
            Ty::Sum(a, b) => format!("(sum {} {})", a.oracle(), b.oracle()),
        }
    }
}

/// A path: a variable and the steps into it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Path {
    pub root: V,
    pub steps: Vec<Step>,
}

impl Path {
    pub fn var(root: V) -> Path {
        Path {
            root,
            steps: Vec::new(),
        }
    }

    pub fn extend(&self, steps: &[Step]) -> Path {
        let mut out = self.clone();
        out.steps.extend_from_slice(steps);
        out
    }

    pub fn oracle(&self) -> String {
        let mut s = format!("(path {}", self.root);
        for step in &self.steps {
            s.push(' ');
            s.push_str(step.word());
        }
        s.push(')');
        s
    }
}

/// What a variable holds: an owner of a type, or a reference to a place of a type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Kind {
    Owned(Ty),
    Ref(Mode, Ty),
}

/// What is known about a bound variable at a point of a body: its kind, and for a reference the
/// places it may denote (origins). Origins are paths rooted at owned variables of the caller, and
/// at the abstract roots of a callee's parameters inside a callee. The environment is lexically
/// scoped: an arm of a `case` sees its own payload, which has a different type in the other arm.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Entry {
    pub kind: Kind,
    pub origins: Vec<Path>,
}

pub type Env = BTreeMap<V, Entry>;

/// The type of an owned variable, if it is one.
pub fn owned_ty(env: &Env, v: V) -> Option<Ty> {
    match &env.get(&v)?.kind {
        Kind::Owned(t) => Some(t.clone()),
        Kind::Ref(..) => None,
    }
}

/// A callee's declared row: whether its two reference parameters are declared disjoint, and the
/// paths (rooted at its abstract roots) it writes, with the type written, and reads.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Decl {
    pub disj: bool,
    pub writes: Vec<(Path, Ty)>,
    pub reads: Vec<Path>,
}

/// A call: the callee's parameter names, the caller's references and owned argument, the result
/// slots, the abstract roots, the declared row and the callee's body.
#[derive(Clone, Debug)]
pub struct Call {
    pub a1: V,
    pub a2: V,
    pub r1: V,
    pub r2: V,
    pub xp: V,
    pub xa: V,
    pub out: V,
    pub dst: V,
    pub rho1: V,
    pub rho2: V,
    pub decl: Decl,
    pub body: Cmd,
}

/// A command of the model, one variant per constructor of `Cmd`.
#[derive(Clone, Debug)]
pub enum Cmd {
    Skip,
    Seq(Box<Cmd>, Box<Cmd>),
    Lit(V, i64),
    Move(V, V),
    Copy(V, V),
    Pair(V, V, V),
    Inl(V, V, Ty),
    Inr(V, V, Ty),
    Unpair(V, V, V),
    Case(V, V, Box<Cmd>, Box<Cmd>),
    Borrow(V, Mode, Path),
    Read(V, V),
    Assign(V, V),
    Drop(V),
    MatchRef(V, V, Box<Cmd>, Box<Cmd>),
    Reborrow(V, V, Step),
    Refcopy(V, V),
    Call(Box<Call>),
}

impl Cmd {
    /// The constructor's name, for the coverage counts.
    pub fn name(&self) -> &'static str {
        match self {
            Cmd::Skip => "skip",
            Cmd::Seq(..) => "seq",
            Cmd::Lit(..) => "lit",
            Cmd::Move(..) => "move",
            Cmd::Copy(..) => "copy",
            Cmd::Pair(..) => "pair",
            Cmd::Inl(..) => "inl",
            Cmd::Inr(..) => "inr",
            Cmd::Unpair(..) => "unpair",
            Cmd::Case(..) => "case",
            Cmd::Borrow(..) => "borrow",
            Cmd::Read(..) => "read",
            Cmd::Assign(..) => "assign",
            Cmd::Drop(..) => "drop",
            Cmd::MatchRef(..) => "matchRef",
            Cmd::Reborrow(..) => "reborrow",
            Cmd::Refcopy(..) => "refcopy",
            Cmd::Call(..) => "call",
        }
    }

    /// Every constructor name occurring in the command, including inside callee bodies.
    pub fn constructors(&self, out: &mut BTreeSet<&'static str>) {
        out.insert(self.name());
        match self {
            Cmd::Seq(a, b) => {
                a.constructors(out);
                b.constructors(out);
            }
            Cmd::Case(_, _, a, b) | Cmd::MatchRef(_, _, a, b) => {
                a.constructors(out);
                b.constructors(out);
            }
            Cmd::Call(call) => call.body.constructors(out),
            _ => {}
        }
    }

    /// Whether some call in the command passes two references that are the same variable, or
    /// declares its parameters disjoint, or returns a reference. Used for the coverage counts.
    pub fn call_shapes(&self, out: &mut BTreeSet<&'static str>) {
        match self {
            Cmd::Seq(a, b) | Cmd::Case(_, _, a, b) | Cmd::MatchRef(_, _, a, b) => {
                a.call_shapes(out);
                b.call_shapes(out);
            }
            Cmd::Call(call) => {
                out.insert(if call.r1 == call.r2 {
                    "call: same reference twice"
                } else {
                    "call: two references"
                });
                out.insert(if call.decl.disj {
                    "call: declared disjoint"
                } else {
                    "call: not declared disjoint"
                });
                call.body.call_shapes(out);
            }
            _ => {}
        }
    }

    /// The number of nodes, a rough size for the shrinker and for the report.
    pub fn size(&self) -> usize {
        match self {
            Cmd::Skip => 0,
            Cmd::Seq(a, b) => a.size() + b.size(),
            Cmd::Case(_, _, a, b) | Cmd::MatchRef(_, _, a, b) => 1 + a.size() + b.size(),
            Cmd::Call(call) => 1 + call.body.size(),
            _ => 1,
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The oracle's text form (formalization/Iona/Oracle/Text.lean).

/// One program in the oracle's text form, on one line.
pub fn oracle_text(c: &Cmd) -> String {
    let mut s = String::new();
    write_oracle(c, &mut s);
    s
}

fn write_oracle(c: &Cmd, s: &mut String) {
    match c {
        Cmd::Skip => s.push_str("skip"),
        Cmd::Seq(a, b) => {
            s.push_str("(seq ");
            write_oracle(a, s);
            s.push(' ');
            write_oracle(b, s);
            s.push(')');
        }
        Cmd::Lit(x, n) => s.push_str(&format!("(lit {x} {n})")),
        Cmd::Move(x, y) => s.push_str(&format!("(move {x} {y})")),
        Cmd::Copy(x, y) => s.push_str(&format!("(copy {x} {y})")),
        Cmd::Pair(x, a, b) => s.push_str(&format!("(pair {x} {a} {b})")),
        Cmd::Inl(x, a, t) => s.push_str(&format!("(inl {x} {a} {})", t.oracle())),
        Cmd::Inr(x, b, t) => s.push_str(&format!("(inr {x} {b} {})", t.oracle())),
        Cmd::Unpair(a, b, x) => s.push_str(&format!("(unpair {a} {b} {x})")),
        Cmd::Case(x, y, a, b) => {
            s.push_str(&format!("(case {x} {y} "));
            write_oracle(a, s);
            s.push(' ');
            write_oracle(b, s);
            s.push(')');
        }
        Cmd::Borrow(r, m, p) => s.push_str(&format!("(borrow {r} {} {})", m.word(), p.oracle())),
        Cmd::Read(x, r) => s.push_str(&format!("(read {x} {r})")),
        Cmd::Assign(r, y) => s.push_str(&format!("(assign {r} {y})")),
        Cmd::Drop(x) => s.push_str(&format!("(drop {x})")),
        Cmd::MatchRef(r, y, a, b) => {
            s.push_str(&format!("(matchRef {r} {y} "));
            write_oracle(a, s);
            s.push(' ');
            write_oracle(b, s);
            s.push(')');
        }
        Cmd::Reborrow(r, x, step) => s.push_str(&format!("(reborrow {r} {x} {})", step.word())),
        Cmd::Refcopy(r, x) => s.push_str(&format!("(refcopy {r} {x})")),
        Cmd::Call(call) => {
            s.push_str(&format!(
                "(call {} {} {} {} {} {} {} {} {} {} (decl {}",
                call.a1,
                call.a2,
                call.r1,
                call.r2,
                call.xp,
                call.xa,
                call.out,
                call.dst,
                call.rho1,
                call.rho2,
                if call.decl.disj { "disj" } else { "nodisj" },
            ));
            for (p, t) in &call.decl.writes {
                s.push_str(&format!(" (w {} {})", p.oracle(), t.oracle()));
            }
            for p in &call.decl.reads {
                s.push_str(&format!(" (r {})", p.oracle()));
            }
            s.push_str(") ");
            write_oracle(&call.body, s);
            s.push(')');
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The walk: the environment's binders, the references' origins, and each call's declared row.

/// The accesses a body makes through its references, as caller-visible paths, and the shapes of
/// the body the coverage counts.
#[derive(Default)]
pub struct Log {
    pub writes: Vec<(Path, Ty)>,
    pub reads: Vec<Path>,
    pub features: BTreeSet<&'static str>,
}

/// Whether `t` occurs in a sum payload of `tw`: the situation in which a write of `tw` may kill a
/// reference of type `t` into another parameter (`Ty.inPayloadB` in the model).
fn in_payload(t: &Ty, tw: &Ty) -> bool {
    fn reaches(t: &Ty, s: &Ty) -> bool {
        s == t
            || match s {
                Ty::Int => false,
                Ty::Prod(a, b) | Ty::Sum(a, b) => reaches(t, a) || reaches(t, b),
            }
    }
    match tw {
        Ty::Int => false,
        Ty::Prod(a, b) => in_payload(t, a) || in_payload(t, b),
        Ty::Sum(a, b) => reaches(t, a) || reaches(t, b),
    }
}

fn sorted_dedup<T: Ord>(mut xs: Vec<T>) -> Vec<T> {
    xs.sort();
    xs.dedup();
    xs
}

/// Whether a path is rooted at one of the two abstract roots.
fn is_root(p: &Path, rho1: V, rho2: V) -> bool {
    p.root == rho1 || p.root == rho2
}

/// The payload types of the sum held by `v`, if `v` is an owned sum.
fn sum_of(env: &Env, v: V) -> Option<(Ty, Ty)> {
    match owned_ty(env, v)? {
        Ty::Sum(a, b) => Some((*a, *b)),
        _ => None,
    }
}

/// The payload types of the pair held by `v`, if `v` is an owned pair.
fn prod_of(env: &Env, v: V) -> Option<(Ty, Ty)> {
    match owned_ty(env, v)? {
        Ty::Prod(a, b) => Some((*a, *b)),
        _ => None,
    }
}

/// The reference `r` as (mode, target type, origins), if it is a reference.
fn ref_of(env: &Env, r: V) -> Option<(Mode, Ty, Vec<Path>)> {
    let e = env.get(&r)?;
    match &e.kind {
        Kind::Ref(m, t) => Some((*m, t.clone(), e.origins.clone())),
        Kind::Owned(_) => None,
    }
}

/// Walks a command: binds each variable it introduces in `env`, records every reference's
/// origins, logs every access through a reference, and fills in the declared row of each call.
pub fn walk(c: &mut Cmd, env: &mut Env, log: &mut Log) {
    match c {
        Cmd::Skip | Cmd::Drop(_) => {}
        Cmd::Seq(a, b) => {
            walk(a, env, log);
            walk(b, env, log);
        }
        Cmd::Lit(x, _) => {
            env.insert(*x, owned(Ty::Int));
        }
        Cmd::Move(x, y) | Cmd::Copy(x, y) => {
            if let Some(t) = owned_ty(env, *y) {
                env.insert(*x, owned(t));
            }
        }
        Cmd::Pair(x, a, b) => {
            if let (Some(ta), Some(tb)) = (owned_ty(env, *a), owned_ty(env, *b)) {
                env.insert(*x, owned(Ty::prod(ta, tb)));
            }
        }
        Cmd::Inl(x, a, t) => {
            if let Some(ta) = owned_ty(env, *a) {
                env.insert(*x, owned(Ty::sum(ta, t.clone())));
            }
        }
        Cmd::Inr(x, b, s) => {
            if let Some(tb) = owned_ty(env, *b) {
                env.insert(*x, owned(Ty::sum(s.clone(), tb)));
            }
        }
        Cmd::Unpair(a, b, x) => {
            if let Some((ta, tb)) = prod_of(env, *x) {
                env.insert(*a, owned(ta));
                env.insert(*b, owned(tb));
            }
        }
        Cmd::Case(x, y, a, b) => {
            if let Some((ta, tb)) = sum_of(env, *x) {
                walk_arm(a, env, log, *y, owned(ta));
                walk_arm(b, env, log, *y, owned(tb));
            }
        }
        Cmd::Borrow(r, m, p) => {
            if let Some(t) = owned_ty(env, p.root).and_then(|t| t.at(&p.steps)) {
                env.insert(
                    *r,
                    Entry {
                        kind: Kind::Ref(*m, t),
                        origins: vec![p.clone()],
                    },
                );
            }
        }
        Cmd::Read(x, r) => {
            if let Some((_, t, origins)) = ref_of(env, *r) {
                for p in &origins {
                    log.reads.push(p.clone());
                }
                env.insert(*x, owned(t));
            }
        }
        Cmd::Assign(r, _) => {
            if let Some((_, t, origins)) = ref_of(env, *r) {
                for p in origins {
                    log.writes.push((p, t.clone()));
                }
            }
        }
        Cmd::MatchRef(r, y, a, b) => {
            let Some((m, t, origins)) = ref_of(env, *r) else {
                return;
            };
            for p in &origins {
                log.reads.push(p.clone());
            }
            if let Ty::Sum(ta, tb) = t {
                let payload = |t: Ty, step: Step| Entry {
                    kind: Kind::Ref(m, t),
                    origins: origins.iter().map(|p| p.extend(&[step])).collect(),
                };
                let (ea, eb) = (payload(*ta, Step::Inl), payload(*tb, Step::Inr));
                walk_arm(a, env, log, *y, ea.clone());
                walk_arm(b, env, log, *y, eb.clone());
            }
        }
        Cmd::Reborrow(r, s, step) => {
            if let Some((m, t, origins)) = ref_of(env, *s)
                && let Some(child) = t.at(&[*step])
            {
                env.insert(
                    *r,
                    Entry {
                        kind: Kind::Ref(m, child),
                        origins: origins.iter().map(|p| p.extend(&[*step])).collect(),
                    },
                );
            }
        }
        Cmd::Refcopy(r, s) => {
            if let Some(e) = env.get(s).cloned() {
                env.insert(*r, e);
            }
        }
        Cmd::Call(call) => walk_call(call, env, log),
    }
}

fn owned(t: Ty) -> Entry {
    Entry {
        kind: Kind::Owned(t),
        origins: Vec::new(),
    }
}

/// One arm: its payload is bound in the arm only, and the arm's bindings do not leak out.
fn walk_arm(arm: &mut Cmd, env: &Env, log: &mut Log, y: V, payload: Entry) {
    let mut arm_env = env.clone();
    arm_env.insert(y, payload);
    walk(arm, &mut arm_env, log);
}

/// A call: the callee body is walked with its parameters bound to its abstract roots and its
/// owned argument bound. Its accesses through those roots become the declared row; the same
/// accesses, rebased on the caller's origins, become accesses of the caller. The result is bound
/// in the caller with the callee's output's kind, its origins rebased the same way.
fn walk_call(call: &mut Call, env: &mut Env, log: &mut Log) {
    let (Some((m1, t1, _)), Some((m2, t2, _)), Some(t)) = (
        ref_of(env, call.r1),
        ref_of(env, call.r2),
        owned_ty(env, call.xa),
    ) else {
        return;
    };
    let mut callee_env = Env::new();
    callee_env.insert(
        call.a1,
        Entry {
            kind: Kind::Ref(m1, t1.clone()),
            origins: vec![Path::var(call.rho1)],
        },
    );
    callee_env.insert(
        call.a2,
        Entry {
            kind: Kind::Ref(m2, t2.clone()),
            origins: vec![Path::var(call.rho2)],
        },
    );
    callee_env.insert(call.xp, owned(t));
    let mut callee_log = Log::default();
    walk(&mut call.body, &mut callee_env, &mut callee_log);

    let (rho1, rho2) = (call.rho1, call.rho2);
    if callee_log.features.contains("call") {
        log.features.insert("nested call");
    }
    let writes = sorted_dedup(
        callee_log
            .writes
            .into_iter()
            .filter(|(p, _)| is_root(p, rho1, rho2))
            .collect(),
    );
    let reads = sorted_dedup(
        callee_log
            .reads
            .into_iter()
            .filter(|p| is_root(p, rho1, rho2))
            .collect(),
    );
    call.decl.writes = writes.clone();
    call.decl.reads = reads.clone();
    // A write through one parameter may kill a reference into the other, when the two are not
    // declared disjoint and the other's type is in a payload of the written type.
    let other = |p: &Path| {
        if p.root == rho1 {
            t2.clone()
        } else {
            t1.clone()
        }
    };
    if !call.decl.disj && writes.iter().any(|(p, tw)| in_payload(&other(p), tw)) {
        log.features.insert("alias kill candidate");
    }
    log.features.extend(callee_log.features.iter().copied());

    let caller_origins = |p: &Path| -> Vec<Path> {
        let origins = if p.root == rho1 {
            ref_origins(env, call.r1)
        } else {
            ref_origins(env, call.r2)
        };
        origins.iter().map(|q| q.extend(&p.steps)).collect()
    };
    for (p, t) in &writes {
        for q in caller_origins(p) {
            log.writes.push((q, t.clone()));
        }
    }
    for p in &reads {
        for q in caller_origins(p) {
            log.reads.push(q);
        }
    }

    log.features.insert("call");
    let Some(out) = callee_env.get(&call.out).cloned() else {
        return;
    };
    if matches!(out.kind, Kind::Ref(..)) {
        log.features.insert("call returns a reference");
    }
    let origins: Vec<Path> = out
        .origins
        .iter()
        .filter(|p| is_root(p, rho1, rho2))
        .flat_map(caller_origins)
        .collect();
    let origins = if matches!(out.kind, Kind::Ref(..)) {
        origins
    } else {
        Vec::new()
    };
    env.insert(
        call.dst,
        Entry {
            kind: out.kind,
            origins,
        },
    );
}

/// The origins of a reference variable, or none.
fn ref_origins(env: &Env, r: V) -> Vec<Path> {
    env.get(&r).map(|e| e.origins.clone()).unwrap_or_default()
}

/// Fills in the declared row of every call in a whole program, and returns the shapes the program
/// contains.
pub fn fill_decls(c: &mut Cmd) -> BTreeSet<&'static str> {
    let mut env = Env::new();
    let mut log = Log::default();
    walk(c, &mut env, &mut log);
    log.features
}

// ---------------------------------------------------------------------------------------------
// Elaboration: the implicit drops made explicit.

/// The set of owners a command leaves, given the owners before it, with the drops the Rust
/// checker would make implicitly added. Each call is elaborated under the owners of its callee.
pub fn elaborate(c: &Cmd, own: &mut BTreeSet<V>) -> Cmd {
    match c {
        Cmd::Skip => Cmd::Skip,
        Cmd::Seq(a, b) => {
            let a = elaborate(a, own);
            let b = elaborate(b, own);
            Cmd::Seq(Box::new(a), Box::new(b))
        }
        Cmd::Lit(x, n) => {
            own.insert(*x);
            Cmd::Lit(*x, *n)
        }
        Cmd::Move(x, y) => {
            own.remove(y);
            own.insert(*x);
            Cmd::Move(*x, *y)
        }
        Cmd::Copy(x, y) => {
            own.insert(*x);
            Cmd::Copy(*x, *y)
        }
        Cmd::Pair(x, a, b) => {
            own.remove(a);
            own.remove(b);
            own.insert(*x);
            Cmd::Pair(*x, *a, *b)
        }
        Cmd::Inl(x, a, t) => {
            own.remove(a);
            own.insert(*x);
            Cmd::Inl(*x, *a, t.clone())
        }
        Cmd::Inr(x, b, t) => {
            own.remove(b);
            own.insert(*x);
            Cmd::Inr(*x, *b, t.clone())
        }
        Cmd::Unpair(a, b, x) => {
            own.remove(x);
            own.insert(*a);
            own.insert(*b);
            Cmd::Unpair(*a, *b, *x)
        }
        Cmd::Case(x, y, a, b) => {
            own.remove(x);
            let pre = own.clone();
            let (a, b) = elaborate_arms(a, b, &pre, Some(*y), own);
            Cmd::Case(*x, *y, Box::new(a), Box::new(b))
        }
        Cmd::Borrow(r, m, p) => Cmd::Borrow(*r, *m, p.clone()),
        Cmd::Read(x, r) => {
            own.insert(*x);
            Cmd::Read(*x, *r)
        }
        Cmd::Assign(r, y) => {
            own.remove(y);
            Cmd::Assign(*r, *y)
        }
        Cmd::Drop(x) => {
            own.remove(x);
            Cmd::Drop(*x)
        }
        Cmd::MatchRef(r, y, a, b) => {
            let pre = own.clone();
            let (a, b) = elaborate_arms(a, b, &pre, None, own);
            Cmd::MatchRef(*r, *y, Box::new(a), Box::new(b))
        }
        Cmd::Reborrow(r, s, step) => Cmd::Reborrow(*r, *s, *step),
        Cmd::Refcopy(r, s) => Cmd::Refcopy(*r, *s),
        Cmd::Call(call) => {
            own.remove(&call.xa);
            let mut body_own = BTreeSet::from([call.xp]);
            let mut body = elaborate(&call.body, &mut body_own);
            for v in body_own.iter().filter(|v| **v != call.out) {
                body = Cmd::Seq(Box::new(body), Box::new(Cmd::Drop(*v)));
            }
            let mut call = (**call).clone();
            call.body = body;
            // The result is owned exactly when the callee's output is an owner, and the
            // callee's output is the only owner it leaves.
            if body_own.contains(&call.out) {
                own.insert(call.dst);
            }
            Cmd::Call(Box::new(call))
        }
    }
}

/// Two arms of a `case` or `matchRef`, elaborated from the same owners `pre`. Each arm drops the
/// owners that are its own (its payload and its locals) and the outer owners the other arm
/// consumed, so both arms leave the same owners; `own` is set to what both arms leave.
fn elaborate_arms(
    a: &Cmd,
    b: &Cmd,
    pre: &BTreeSet<V>,
    payload: Option<V>,
    own: &mut BTreeSet<V>,
) -> (Cmd, Cmd) {
    let mut own_a = pre.clone();
    let mut own_b = pre.clone();
    if let Some(y) = payload {
        own_a.insert(y);
        own_b.insert(y);
    }
    let a = elaborate(a, &mut own_a);
    let b = elaborate(b, &mut own_b);
    let drops_a: Vec<V> = own_a
        .iter()
        .filter(|v| !pre.contains(v) || (pre.contains(v) && !own_b.contains(v)))
        .copied()
        .collect();
    let drops_b: Vec<V> = own_b
        .iter()
        .filter(|v| !pre.contains(v) || (pre.contains(v) && !own_a.contains(v)))
        .copied()
        .collect();
    let mut a = a;
    for v in drops_a {
        a = Cmd::Seq(Box::new(a), Box::new(Cmd::Drop(v)));
    }
    let mut b = b;
    for v in drops_b {
        b = Cmd::Seq(Box::new(b), Box::new(Cmd::Drop(v)));
    }
    *own = pre
        .iter()
        .filter(|v| own_a.contains(v) && own_b.contains(v))
        .copied()
        .collect();
    (a, b)
}
