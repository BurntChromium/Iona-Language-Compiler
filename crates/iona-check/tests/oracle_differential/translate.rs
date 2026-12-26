//! The translation of a model program to textual core (`crates/iona-core`, the form of
//! `tests/corpus/*.core`). The checker reads this form, so the translation is the only place
//! where the model's program becomes the compiler's program. Each mapping below is one place
//! where the two differ in form, and the translation makes them agree.
//!
//! * **Variables are lexical.** A model variable is a `let`-bound name (`v<n>`), in scope to the
//!   end of its block. A `case` or `matchRef` arm is a `match` arm, and a callee body is a
//!   separate function, so a variable bound in one scope is not visible in another. The
//!   generator never uses a name outside its scope, so the model's and the compiler's scopes agree.
//! * **Pairs and sums are data.** The model's `prod a b` and `sum a b` are structural types. The
//!   compiler's types are named, so each structural pair type becomes `(data P<k> (P<k> (fst a)
//!   (snd b)))` and each sum becomes `(data S<k> (L<k> (v a)) (R<k> (v b)))`, with `k` numbering
//!   the distinct types. `pair x a b` is `(new P<k> (move a) (move b))`; `inl x a t` is
//!   `(new L<k> (move a))`; `unpair a b x` is a `let` on the pattern `(P<k> (bind a _) (bind b _))`;
//!   `case` and `matchRef` are a `match` on the sum's constructors.
//! * **Implicit drops are explicit.** The compiler releases an owner when its scope ends, and at
//!   a join releases an owner that one arm consumed. The model has only explicit `drop`. The
//!   elaboration pass (`model::elaborate`) puts an explicit `drop` where the compiler would
//!   release, and `drop x` is `(let _ (move x) ...)`, which consumes `x` and kills its references.
//!   The checker's text leaves these drops out, so the checker's own release is what is tested
//!   against the oracle's explicit ones.
//! * **Declared disjointness is a clause.** A call whose declaration says `disj` names the two
//!   parameters in `(disjoint a1 a2)` on the callee; otherwise the callee has no such clause.
//! * **Declared rows are inferred, not written.** The model writes a call's declared writes and
//!   reads in the call, and checks the body against them. The compiler has no such clause; it
//!   infers the same contract from the body. `model::fill_decls` makes the declaration exact, so
//!   the two contracts are the same, and the translation writes nothing for them.
//! * **References are views and edits.** `borrow r m p` is `(let (bind r (ref m T)) (m p) ...)`,
//!   a reference to a field path of an owner. `reborrow r s step` is the same through a reference
//!   root, `(m s.fst)`. `refcopy r s` is `(m s)`, a bare reference root, which denotes the same
//!   place. `read x r` is `(copy r)`, a copy of the target. `assign r y` is an assignment through
//!   the reference. A reference argument of a call is `(m r)`, the mode the parameter has.
//! * **Results and units.** A callee's result is its output: `(move out)` for an owner or a
//!   reference (a bare reference root moves the reference itself). A command with no result binds
//!   `_` to `Unit`. Arms return `(new Unit)`.
//! * **Paths are fields only.** The model's `plainS` restriction (a borrow goes through pairs,
//!   not variants) is a property of the surface: the compiler's path syntax reads fields, so a
//!   path through a variant is written with a `match`. The generator emits only pair paths, so
//!   the translation never needs the variant form.
//!
//! The translation keeps the model's environment as it goes (`model::walk`), so a binder's type
//! comes from the program's own types, not from a table.

use super::model::*;

/// A structural type's name in the compiler: `Int`, or a data type registered for a pair or sum.
struct Registry {
    /// Each registered type with its index: the `k` in `P<k>` and `S<k>`.
    types: Vec<Ty>,
    /// The data declarations, in dependency order.
    data: Vec<String>,
}

impl Registry {
    fn index(&mut self, t: &Ty) -> usize {
        if let Some(k) = self.types.iter().position(|u| u == t) {
            return k;
        }
        match t {
            Ty::Int => unreachable!("Int is not registered"),
            Ty::Prod(a, b) => {
                let (na, nb) = (self.name(a), self.name(b));
                let k = self.types.len();
                self.types.push(t.clone());
                self.data
                    .push(format!("(data P{k} (P{k} (fst {na}) (snd {nb})))"));
            }
            Ty::Sum(a, b) => {
                let (na, nb) = (self.name(a), self.name(b));
                let k = self.types.len();
                self.types.push(t.clone());
                self.data
                    .push(format!("(data S{k} (L{k} (v {na})) (R{k} (v {nb})))"));
            }
        }
        self.types.len() - 1
    }

    /// The compiler's name of a type.
    fn name(&mut self, t: &Ty) -> String {
        match t {
            Ty::Int => "Int".to_string(),
            Ty::Prod(..) => format!("P{}", self.index(t)),
            Ty::Sum(..) => format!("S{}", self.index(t)),
        }
    }

    /// The constructor names of a pair (one) or a sum (two).
    fn ctors(&mut self, t: &Ty) -> (String, String) {
        let k = self.index(t);
        match t {
            Ty::Sum(..) => (format!("L{k}"), format!("R{k}")),
            _ => (format!("P{k}"), String::new()),
        }
    }
}

/// A statement of a block, before the rest of the block is known.
enum Stmt {
    /// `(let pattern value rest)`.
    Let(String, String),
    /// `(let _ value rest)`: a command with no result, whose value is `Unit`.
    Unit(String),
    /// `(let _ (match scrutinee arms...) rest)`, each arm a pattern and a block.
    Match(String, Vec<(String, Vec<Stmt>)>),
}

struct Tr {
    reg: Registry,
    /// The callee functions, each a complete `(fn ...)` form.
    fns: Vec<String>,
}

fn path_text(p: &Path) -> String {
    let mut s = format!("v{}", p.root);
    for step in &p.steps {
        s.push('.');
        s.push_str(step.word());
    }
    s
}

impl Tr {
    /// The statements of a command, in order, with `env` updated as the walk binds names.
    fn stmts(&mut self, c: &Cmd, env: &mut Env, out: &mut Vec<Stmt>) {
        match c {
            Cmd::Skip => {}
            Cmd::Seq(a, b) => {
                self.stmts(a, env, out);
                self.stmts(b, env, out);
            }
            Cmd::Case(x, y, a, b) => {
                let (ta, tb) = match owned_ty(env, *x) {
                    Some(Ty::Sum(ta, tb)) => (*ta, *tb),
                    _ => (Ty::Int, Ty::Int),
                };
                let (l, r) = self.reg.ctors(&Ty::sum(ta.clone(), tb.clone()));
                let arm_a = self.arm(a, env, *y, owned(ta.clone()));
                let arm_b = self.arm(b, env, *y, owned(tb.clone()));
                let pat_a = format!("({l} (bind v{y} {}))", self.reg.name(&ta));
                let pat_b = format!("({r} (bind v{y} {}))", self.reg.name(&tb));
                out.push(Stmt::Match(
                    format!("(move v{x})"),
                    vec![(pat_a, arm_a), (pat_b, arm_b)],
                ));
            }
            Cmd::MatchRef(r, y, a, b) => {
                let (mode, target) = match env.get(r).map(|e| e.kind.clone()) {
                    Some(Kind::Ref(m, Ty::Sum(ta, tb))) => (m, (*ta, *tb)),
                    _ => (Mode::View, (Ty::Int, Ty::Int)),
                };
                let sum = Ty::sum(target.0.clone(), target.1.clone());
                let (l, rc) = self.reg.ctors(&sum);
                let (ta, tb) = target;
                let origins = env.get(r).map(|e| e.origins.clone()).unwrap_or_default();
                let payload = |t: &Ty, step: Step| Entry {
                    kind: Kind::Ref(mode, t.clone()),
                    origins: origins.iter().map(|p| p.extend(&[step])).collect(),
                };
                let arm_a = self.arm(a, env, *y, payload(&ta, Step::Inl));
                let arm_b = self.arm(b, env, *y, payload(&tb, Step::Inr));
                let pat_a = format!(
                    "({l} (bind v{y} (ref {} {})))",
                    mode.word(),
                    self.reg.name(&ta)
                );
                let pat_b = format!(
                    "({rc} (bind v{y} (ref {} {})))",
                    mode.word(),
                    self.reg.name(&tb)
                );
                out.push(Stmt::Match(
                    format!("({} v{r})", mode.word()),
                    vec![(pat_a, arm_a), (pat_b, arm_b)],
                ));
            }
            Cmd::Call(call) => self.call(call, env, out),
            leaf => self.leaf(leaf, env, out),
        }
    }

    /// A block for one arm: its payload is bound in the arm only.
    fn arm(&mut self, c: &Cmd, env: &Env, y: V, payload: Entry) -> Vec<Stmt> {
        let mut arm_env = env.clone();
        arm_env.insert(y, payload);
        let mut out = Vec::new();
        self.stmts(c, &mut arm_env, &mut out);
        out
    }

    /// A command with no body: its statement, and its binders in the environment.
    fn leaf(&mut self, c: &Cmd, env: &mut Env, out: &mut Vec<Stmt>) {
        // The kind of a binder, read from the environment after the walk has bound it.
        let bound = |env: &Env, v: V| env.get(&v).map(|e| e.kind.clone());
        let before = env.clone();
        let mut log = Log::default();
        walk(&mut c.clone(), env, &mut log);
        let ty_of = |reg: &mut Registry, k: &Kind| match k {
            Kind::Owned(t) => reg.name(t),
            Kind::Ref(m, t) => format!("(ref {} {})", m.word(), reg.name(t)),
        };
        match c {
            Cmd::Lit(x, n) => {
                let t = ty_of(
                    &mut self.reg,
                    &bound(env, *x).unwrap_or(Kind::Owned(Ty::Int)),
                );
                out.push(Stmt::Let(format!("(bind v{x} {t})"), format!("{n}")));
            }
            Cmd::Move(x, y) | Cmd::Copy(x, y) => {
                let kind = bound(env, *x).unwrap_or(Kind::Owned(Ty::Int));
                let t = ty_of(&mut self.reg, &kind);
                let how = if matches!(c, Cmd::Move(..)) {
                    "move"
                } else {
                    "copy"
                };
                out.push(Stmt::Let(
                    format!("(bind v{x} {t})"),
                    format!("({how} v{y})"),
                ));
            }
            Cmd::Pair(x, a, b) => {
                let kind = bound(env, *x).unwrap_or(Kind::Owned(Ty::Int));
                let t = ty_of(&mut self.reg, &kind);
                let (ctor, _) = match &kind {
                    Kind::Owned(p @ Ty::Prod(..)) => self.reg.ctors(p),
                    _ => ("P0".to_string(), String::new()),
                };
                out.push(Stmt::Let(
                    format!("(bind v{x} {t})"),
                    format!("(new {ctor} (move v{a}) (move v{b}))"),
                ));
            }
            Cmd::Inl(x, a, _) | Cmd::Inr(x, a, _) => {
                let kind = bound(env, *x).unwrap_or(Kind::Owned(Ty::Int));
                let t = ty_of(&mut self.reg, &kind);
                let (l, r) = match &kind {
                    Kind::Owned(s @ Ty::Sum(..)) => self.reg.ctors(s),
                    _ => ("L0".to_string(), "R0".to_string()),
                };
                let ctor = if matches!(c, Cmd::Inl(..)) { l } else { r };
                out.push(Stmt::Let(
                    format!("(bind v{x} {t})"),
                    format!("(new {ctor} (move v{a}))"),
                ));
            }
            Cmd::Unpair(a, b, x) => {
                let pair = owned_ty(&before, *x).unwrap_or(Ty::prod(Ty::Int, Ty::Int));
                let (ctor, _) = self.reg.ctors(&pair);
                let (ta, tb) = match pair {
                    Ty::Prod(ta, tb) => (*ta, *tb),
                    _ => (Ty::Int, Ty::Int),
                };
                let (na, nb) = (self.reg.name(&ta), self.reg.name(&tb));
                out.push(Stmt::Let(
                    format!("({ctor} (bind v{a} {na}) (bind v{b} {nb}))"),
                    format!("(move v{x})"),
                ));
            }
            Cmd::Borrow(r, m, p) => {
                let kind = bound(env, *r).unwrap_or(Kind::Ref(*m, Ty::Int));
                let t = ty_of(&mut self.reg, &kind);
                out.push(Stmt::Let(
                    format!("(bind v{r} {t})"),
                    format!("({} {})", m.word(), path_text(p)),
                ));
            }
            Cmd::Read(x, r) => {
                let kind = bound(env, *x).unwrap_or(Kind::Owned(Ty::Int));
                let t = ty_of(&mut self.reg, &kind);
                out.push(Stmt::Let(
                    format!("(bind v{x} {t})"),
                    format!("(copy v{r})"),
                ));
            }
            Cmd::Assign(r, y) => {
                out.push(Stmt::Unit(format!("(assign v{r} (move v{y}))")));
            }
            Cmd::Drop(x) => {
                out.push(Stmt::Unit(format!("(move v{x})")));
            }
            Cmd::Reborrow(r, s, step) => {
                let kind = bound(env, *r).unwrap_or(Kind::Ref(Mode::View, Ty::Int));
                let (m, t) = match &kind {
                    Kind::Ref(m, t) => (*m, t),
                    Kind::Owned(_) => (Mode::View, &Ty::Int),
                };
                let tname = ty_of(&mut self.reg, &Kind::Ref(m, t.clone()));
                out.push(Stmt::Let(
                    format!("(bind v{r} {tname})"),
                    format!("({} v{s}.{})", m.word(), step.word()),
                ));
            }
            Cmd::Refcopy(r, s) => {
                let kind = bound(env, *r).unwrap_or(Kind::Ref(Mode::View, Ty::Int));
                let t = ty_of(&mut self.reg, &kind);
                let m = match bound(env, *s) {
                    Some(Kind::Ref(m, _)) => m,
                    _ => Mode::View,
                };
                out.push(Stmt::Let(
                    format!("(bind v{r} {t})"),
                    format!("({} v{s})", m.word()),
                ));
            }
            Cmd::Skip | Cmd::Seq(..) | Cmd::Case(..) | Cmd::MatchRef(..) | Cmd::Call(..) => {}
        }
    }

    /// A call: the callee becomes a function of its own, and the call binds its result.
    fn call(&mut self, call: &Call, env: &mut Env, out: &mut Vec<Stmt>) {
        let (Some(e1), Some(e2), Some(xa)) = (
            env.get(&call.r1).cloned(),
            env.get(&call.r2).cloned(),
            owned_ty(env, call.xa),
        ) else {
            return;
        };
        let (Kind::Ref(m1, t1), Kind::Ref(m2, t2)) = (e1.kind.clone(), e2.kind.clone()) else {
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
        callee_env.insert(call.xp, owned(xa.clone()));
        let mut body_stmts = Vec::new();
        self.stmts(&call.body, &mut callee_env, &mut body_stmts);
        let result = callee_env.get(&call.out).map(|e| e.kind.clone());
        let ret = match &result {
            Some(Kind::Owned(t)) => self.reg.name(t),
            Some(Kind::Ref(m, t)) => format!("(ref {} {})", m.word(), self.reg.name(t)),
            None => "Int".to_string(),
        };
        let body = emit(body_stmts, &format!("(move v{})", call.out));
        let f = self.fns.len();
        let disj = if call.decl.disj {
            format!(" (disjoint v{} v{})", call.a1, call.a2)
        } else {
            String::new()
        };
        let params = format!(
            "((v{} (ref {} {})) (v{} (ref {} {})) (v{} {}))",
            call.a1,
            m1.word(),
            self.reg.name(&t1),
            call.a2,
            m2.word(),
            self.reg.name(&t2),
            call.xp,
            self.reg.name(&xa),
        );
        self.fns
            .push(format!("(fn f{f} {params} {ret}{disj} {body})"));
        let value = format!(
            "(call f{f} ({} v{}) ({} v{}) (move v{}))",
            m1.word(),
            call.r1,
            m2.word(),
            call.r2,
            call.xa
        );
        // The caller binds the result: an owner, or a reference of the callee's mode and type.
        let mut bound = env.clone();
        let mut log = Log::default();
        walk(&mut Cmd::Call(Box::new(call.clone())), &mut bound, &mut log);
        if let Some(entry) = bound.get(&call.dst) {
            env.insert(call.dst, entry.clone());
        }
        let t = match &result {
            Some(Kind::Owned(t)) => self.reg.name(t),
            Some(Kind::Ref(m, t)) => format!("(ref {} {})", m.word(), self.reg.name(t)),
            None => "Int".to_string(),
        };
        out.push(Stmt::Let(format!("(bind v{} {t})", call.dst), value));
    }
}

fn owned(t: Ty) -> Entry {
    Entry {
        kind: Kind::Owned(t),
        origins: Vec::new(),
    }
}

/// The block of statements, with `tail` as its value.
fn emit(stmts: Vec<Stmt>, tail: &str) -> String {
    let mut acc = tail.to_string();
    for stmt in stmts.into_iter().rev() {
        acc = match stmt {
            Stmt::Let(pat, value) => format!("(let {pat} {value} {acc})"),
            Stmt::Unit(value) => format!("(let _ {value} {acc})"),
            Stmt::Match(scrut, arms) => {
                let mut m = format!("(match {scrut}");
                for (pat, body) in arms {
                    m.push_str(&format!(" ({pat} {})", emit(body, "(new Unit)")));
                }
                m.push(')');
                format!("(let _ {m} {acc})")
            }
        };
    }
    acc
}

/// The textual core of a whole program: its data declarations, its callee functions, and
/// `main`, whose value is `0`. The text is the input of the reader in `iona-core`.
pub fn to_textual(c: &Cmd) -> String {
    let mut tr = Tr {
        reg: Registry {
            types: Vec::new(),
            data: Vec::new(),
        },
        fns: Vec::new(),
    };
    let mut env = Env::new();
    let mut stmts = Vec::new();
    tr.stmts(c, &mut env, &mut stmts);
    let main = emit(stmts, "0");
    let mut out = String::new();
    for d in &tr.reg.data {
        out.push_str(d);
        out.push('\n');
    }
    for f in &tr.fns {
        out.push_str(f);
        out.push('\n');
    }
    out.push_str(&format!("(fn main () Int {main})\n"));
    out
}
