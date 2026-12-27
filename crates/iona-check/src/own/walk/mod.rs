//! The check of one function body. The body is a postorder array, so one forward scan sees every
//! node after its children. A value stack carries the result of each expression; patterns are
//! bound from an explicit stack; a match keeps one frame open while its arms run.
//!
//! A match checks each arm from the state before the match, then rolls the state back. The
//! joined state keeps what every arm did: a local whose entries disagree is dead, a reference
//! whose arms agree keeps the union of their origins, and each arm's kills are applied again at
//! their own times, so every arm's effects reach the code after the match.

use std::rc::Rc;

use iona_base::{Diagnostic, Span};
use iona_core::{
    Body, DefId, DefKind, Disjoint, ExitDrop, FUNCTION_SCOPE, Kind, MatchDrop, MoveWhy, Named,
    NodeRoots, RefMode, RefRoots, ScopeDrop, Ty, TypeId, UseMode,
};

use super::diag;
use super::env::Env;
use super::store::{ANY, Cause, CauseKind, Entry, Event, Origin, Step, Store};

mod calls;
mod matches;
mod patterns;
mod places;
mod scopes;

/// What the check leaves for the layers after it: Own's residue of one body.
#[derive(Debug, Default)]
pub struct Residue {
    pub drops: Vec<MatchDrop>,
    pub scope_drops: Vec<ScopeDrop>,
    pub exit_drops: Vec<ExitDrop>,
    pub node_roots: Vec<NodeRoots>,
    pub returns: Vec<u32>,
    pub assigns_full: Vec<u32>,
}

/// What a function does to its reference parameters, as seen from a call. Writes are recorded
/// with the path into the parameter and the type written; reads are recorded for the contract
/// but do not kill anything; returns say which parameter's places the result refers to.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Contract {
    pub writes: Vec<(u32, Vec<Step>)>,
    pub reads: Vec<(u32, Vec<Step>)>,
    pub returns: Vec<(u32, Vec<Step>, bool)>,
}

impl Contract {
    /// The union of two contracts, in a fixed order so that equal contracts compare equal.
    pub fn union(&self, other: &Contract) -> Contract {
        let mut out = Contract {
            writes: self.writes.iter().chain(&other.writes).cloned().collect(),
            reads: self.reads.iter().chain(&other.reads).cloned().collect(),
            returns: self.returns.iter().chain(&other.returns).cloned().collect(),
        };
        out.writes.sort();
        out.writes.dedup();
        out.reads.sort();
        out.reads.dedup();
        out.returns.sort();
        out.returns.dedup();
        out
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Role {
    Plain,
    /// Inside a pattern, or the marker of an arm: nothing to do on its own.
    Skip,
    /// The top of a `let` pattern: binds the value on the stack.
    LetPattern,
    /// The top of an arm pattern: binds the scrutinee of the open match.
    ArmPattern,
    /// The marker of a match's first arm: opens the match.
    FirstArm,
}

/// The value of an expression, as far as the checks need it.
#[derive(Clone, Debug)]
enum Val {
    /// An integer or an owned value.
    Value,
    /// A reference. `local` is the local it was read from, when it was read from one.
    Ref {
        mode: RefMode,
        origins: Rc<[Origin]>,
        span: Span,
        local: Option<u32>,
    },
    /// The expression failed and its error was reported; nothing after it is checked.
    Error,
}

struct ArmOutcome {
    deltas: Vec<(u32, Option<Entry>)>,
    events: Vec<Event>,
    result: Val,
    /// Whether the arm's path left by an early exit.
    exited: bool,
}

struct MatchFrame {
    scrut: Val,
    mark: usize,
    events_start: usize,
    arms: Vec<ArmOutcome>,
}

/// A path occurrence, split into its root local and its fields.
struct Chain {
    root: u32,
    /// Each field: its index, its type, and the span of its name.
    fields: Vec<(u32, TypeId, Span)>,
    /// The span of the whole path.
    span: Span,
}

pub struct Walker<'a, 'e> {
    env: &'e Env<'a>,
    body: &'a Body,
    params: &'a [Named],
    store: Store,
    roles: Vec<Role>,
    local_ty: Vec<Option<TypeId>>,
    contracts: &'e [Contract],
    contract: Contract,
    diags: Vec<Diagnostic>,
    /// The releases after matches, which the residue lists.
    drops: Vec<MatchDrop>,
    /// The locals each scope drops at its end, and the roots of each reference-valued node. Both
    /// are kept only when the diagnostics are reported, since only that pass leaves residue.
    scope_drops: Vec<ScopeDrop>,
    /// The locals each early exit may still hold, which the exit releases.
    exit_drops: Vec<ExitDrop>,
    node_roots: Vec<NodeRoots>,
    /// The assignments whose target held a value, so that the old value is dropped.
    assigns_full: Vec<u32>,
    report: bool,
    frames: Vec<MatchFrame>,
    /// Whether the path being checked has left by an early exit since its arm began. Such a path
    /// ends there: its arm contributes nothing to the state after its match.
    exited: bool,
    vals: Vec<Val>,
    /// The moves of the body, in the order they happen, with what moved and why: the reason a
    /// use-after-move diagnostic gives.
    move_reasons: Vec<MoveReason>,
}

/// A move: when it happened, why the body moves the value there, and the type moved.
pub(super) struct MoveReason {
    time: u32,
    why: MoveWhy,
    ty: TypeId,
}

/// Checks one function body under the contracts of the functions it calls. Diagnostics and
/// residue are produced only when `report` is set; the contract is produced either way.
pub fn check_body(
    env: &Env<'_>,
    params: &[Named],
    disjoint: &[Disjoint],
    body: &Body,
    contracts: &[Contract],
    report: bool,
) -> (Contract, Vec<Diagnostic>, Residue) {
    let mut walker = Walker::new(env, params, disjoint, body, contracts, report);
    walker.run();
    let mut drops = walker.drops;
    drops.sort_unstable_by_key(|d| (d.matched, d.local));
    let mut scope_drops = walker.scope_drops;
    scope_drops.sort_unstable_by_key(|d| (d.scope, std::cmp::Reverse(d.local)));
    let mut exit_drops = walker.exit_drops;
    exit_drops.sort_unstable_by_key(|d| (d.exit, std::cmp::Reverse(d.local)));
    let mut node_roots = walker.node_roots;
    node_roots.sort_unstable_by_key(|r| r.node);
    let mut assigns_full = walker.assigns_full;
    assigns_full.sort_unstable();
    let returns: Vec<u32> = walker
        .contract
        .returns
        .iter()
        .map(|r| r.0)
        .collect::<std::collections::BTreeSet<u32>>()
        .into_iter()
        .collect();
    let residue = Residue {
        drops,
        scope_drops,
        exit_drops,
        node_roots,
        returns,
        assigns_full,
    };
    (walker.contract, walker.diags, residue)
}

impl<'a, 'e> Walker<'a, 'e> {
    fn new(
        env: &'e Env<'a>,
        params: &'a [Named],
        disjoint: &[Disjoint],
        body: &'a Body,
        contracts: &'e [Contract],
        report: bool,
    ) -> Self {
        let local_count = body.local_count;
        let pairs = disjoint
            .iter()
            .map(|d| {
                let a = local_count + d.first;
                let b = local_count + d.second;
                (a.min(b), a.max(b))
            })
            .collect();
        let mut walker = Walker {
            env,
            body,
            params,
            store: Store::new(local_count, body.param_count, pairs),
            roles: roles(body),
            local_ty: vec![None; local_count as usize],
            contracts,
            contract: Contract::default(),
            diags: Vec::new(),
            drops: Vec::new(),
            report,
            scope_drops: Vec::new(),
            exit_drops: Vec::new(),
            node_roots: Vec::new(),
            assigns_full: Vec::new(),
            frames: Vec::new(),
            exited: false,
            vals: Vec::new(),
            move_reasons: Vec::new(),
        };
        walker.enter_params();
        walker
    }

    /// Each parameter starts owned, or as a reference to its own abstract root.
    fn enter_params(&mut self) {
        for (i, param) in self
            .params
            .iter()
            .enumerate()
            .take(self.body.param_count as usize)
        {
            let Some(ty) = param.ty else { continue };
            self.local_ty[i] = Some(ty);
            match self.env.deref(ty) {
                Some((mode, inner)) => {
                    let root = self.store.param_root(i as u32);
                    let node = self.store.root_node(root, inner);
                    let origin = Origin {
                        node,
                        time: 0,
                        summary: false,
                    };
                    self.store.set_local(
                        i as u32,
                        Entry::Ref {
                            mode,
                            origins: Rc::from([origin]),
                            span: param.span,
                        },
                    );
                }
                None => self.store.set_local(i as u32, Entry::Owned),
            }
        }
    }

    fn run(&mut self) {
        for i in 0..self.body.len() {
            match self.roles[i] {
                Role::Skip => {}
                Role::FirstArm => self.open_match(),
                Role::LetPattern => {
                    let value = self.pop();
                    self.bind(i, value);
                }
                Role::ArmPattern => {
                    let scrut = self.frames.last().map_or(Val::Error, |f| f.scrut.clone());
                    self.bind(i, scrut);
                }
                Role::Plain => self.node(i),
            }
        }
        let result = self.pop();
        self.check_return(result);
        // The parameters the body still holds are dropped when it ends, after its result is taken.
        for p in 0..self.body.param_count {
            if matches!(
                self.store.locals[p as usize],
                Some(Entry::Owned | Entry::Ref { .. })
            ) {
                self.scope_drops.push(ScopeDrop {
                    scope: FUNCTION_SCOPE,
                    local: p,
                });
            }
        }
    }

    fn node(&mut self, i: usize) {
        let body = self.body;
        // A node that leaves a value on the stack has its roots recorded, when it is a reference.
        let leaves_value = match body.kind[i] {
            Kind::Local | Kind::Field => body.mode[i].is_some(),
            Kind::Call | Kind::Let | Kind::Seq | Kind::Match => true,
            _ => false,
        };
        self.node_step(i);
        if leaves_value
            && self.report
            && let Some(Val::Ref { origins, .. }) = self.vals.last()
        {
            let roots = self.roots_of(origins);
            self.node_roots.push(NodeRoots {
                node: i as u32,
                roots,
            });
        }
    }

    /// The roots of a reference's origins: the root locals, sorted and without repeats, or
    /// unknown when the origins include the summary that every kill reaches.
    fn roots_of(&self, origins: &[Origin]) -> RefRoots {
        let mut locals = Vec::with_capacity(origins.len());
        for origin in origins {
            if origin.node == ANY {
                return RefRoots::Unknown;
            }
            let root = self.store.root_of(origin.node);
            // An abstract root is a parameter's place: parameters are the first locals.
            let local = if root >= self.body.local_count {
                root - self.body.local_count
            } else {
                root
            };
            locals.push(local);
        }
        locals.sort_unstable();
        locals.dedup();
        RefRoots::Locals(locals)
    }

    fn node_step(&mut self, i: usize) {
        let body = self.body;
        match body.kind[i] {
            Kind::Lit => self.vals.push(Val::Value),
            Kind::Local | Kind::Field => {
                if body.mode[i].is_some() {
                    self.occurrence(i);
                }
            }
            Kind::Call => self.call(i),
            Kind::Construct => {
                let n = self.body.children(i).len();
                self.pop_n(n);
                self.vals.push(Val::Value);
            }
            Kind::LetIntro | Kind::ArmIntro | Kind::PVar | Kind::PLit | Kind::PCtor => {}
            Kind::Let => self.scope_end(i),
            Kind::Assign => self.assign(i),
            Kind::Seq => {
                let second = self.pop();
                self.pop();
                self.vals.push(second);
            }
            Kind::Exit => {
                // The value is the function's result, and the path ends here. The placeholder
                // stands for the value that no path after the exit ever uses.
                self.pop();
                if self.report {
                    self.record_exit_drops(i);
                }
                self.exited = true;
                self.vals.push(Val::Value);
            }
            Kind::Arm => self.arm_end(i),
            Kind::Match => self.match_end(i),
            // Only desugared programs contain these, and inference replaces each before Own runs.
            Kind::Member | Kind::Method | Kind::PipeName | Kind::CtorChoice | Kind::PCtorChoice => {
                unreachable!("a selector reached Own before inference resolved it")
            }
        }
    }

    /// The locals an exit at `node` may still hold: every bound local that is not a reference, in
    /// scope on this path. The path is ended by the exit, so a local that it has moved is released
    /// as a no-op by the back end; a local that another path moved is released there.
    fn record_exit_drops(&mut self, node: usize) {
        for id in 0..self.body.local_count {
            if let Some(entry) = &self.store.locals[id as usize]
                && !matches!(entry, Entry::Ref { .. })
            {
                self.exit_drops.push(ExitDrop {
                    exit: node as u32,
                    local: id,
                });
            }
        }
    }

    fn pop(&mut self) -> Val {
        self.vals.pop().unwrap_or(Val::Error)
    }

    fn pop_n(&mut self, n: usize) -> Vec<Val> {
        let at = self.vals.len().saturating_sub(n);
        let mut out = self.vals.split_off(at);
        while out.len() < n {
            out.insert(0, Val::Error);
        }
        out
    }

    fn error(&mut self, diagnostic: Diagnostic) {
        if self.report {
            self.diags.push(diagnostic);
        }
    }

    /// A local as a message shows it: its name in backticks, or a temporary value.
    fn shown_local(&self, id: u32) -> String {
        diag::local_subject(&self.local_name(id), self.body.is_temporary(id as usize))
    }

    fn local_name(&self, id: u32) -> String {
        if let Some(param) = self
            .params
            .get(id as usize)
            .filter(|_| id < self.body.param_count)
        {
            return param.name.clone();
        }
        self.body
            .local_names
            .get(id as usize)
            .cloned()
            .unwrap_or_else(|| "value".to_string())
    }
}

/// The roles of the nodes: which are patterns, which are arm markers, and where a match opens.
fn roles(body: &Body) -> Vec<Role> {
    let n = body.len();
    let mut roles = vec![Role::Plain; n];
    let size = |j: usize| body.size[j] as usize;
    let mark_pattern = |roles: &mut Vec<Role>, top: usize, role: Role| {
        let start = top + 1 - size(top);
        for r in roles.iter_mut().take(top).skip(start) {
            *r = Role::Skip;
        }
        roles[top] = role;
    };
    for (i, kind) in body.kind.iter().enumerate() {
        match kind {
            Kind::Let => {
                let body_top = i - 1;
                let pat_top = body_top - size(body_top);
                mark_pattern(&mut roles, pat_top, Role::LetPattern);
            }
            Kind::Arm => {
                let body_top = i - 1;
                let pat_top = body_top - size(body_top);
                mark_pattern(&mut roles, pat_top, Role::ArmPattern);
                let marker = pat_top + 1 - size(pat_top) - 1;
                roles[marker] = Role::Skip;
            }
            _ => {}
        }
    }
    for i in 0..n {
        if body.kind[i] == Kind::Match {
            let arms = body.payload[i] as usize;
            let mut top = i - 1;
            for _ in 1..arms {
                top -= size(top);
            }
            let marker = top + 1 - size(top);
            roles[marker] = Role::FirstArm;
        }
    }
    roles
}

impl<'a, 'e> Walker<'a, 'e> {
    /// The reason the body moves the value at `node`, if the body gives one.
    pub(super) fn move_why(&self, node: usize) -> Option<MoveWhy> {
        let at = self
            .body
            .move_why
            .binary_search_by_key(&(node as u32), |&(n, _)| n)
            .ok()?;
        Some(self.body.move_why[at].1)
    }

    /// Records a move of a value of type `ty` at `time`, for the diagnostic of a later use.
    pub(super) fn note_move(&mut self, time: u32, why: Option<MoveWhy>, ty: TypeId) {
        if let Some(why) = why {
            self.move_reasons.push(MoveReason { time, why, ty });
        }
    }

    /// The label text of a move: why it happened, and why the value cannot be copied instead.
    pub(super) fn move_reason_text(&self, time: u32) -> Option<String> {
        let at = self
            .move_reasons
            .binary_search_by_key(&time, |reason| reason.time)
            .ok()?;
        let reason = &self.move_reasons[at];
        let program = self.env.program;
        let name = |def: DefId| program.defs[def.index()].name.as_str();
        let how = match reason.why {
            MoveWhy::Argument { callee } => format!("passed by value to `{}`", name(callee)),
            MoveWhy::Field { ctor } => format!("stored in a field of `{}`", name(ctor)),
            MoveWhy::LetValue => "bound by `let`".to_string(),
            MoveWhy::Result => "returned from the function".to_string(),
            MoveWhy::Assigned => "assigned to a place".to_string(),
            MoveWhy::Discarded => "discarded".to_string(),
            MoveWhy::Scrutinee => "matched by value".to_string(),
        };
        let ty = program
            .types
            .show(reason.ty, &program.defs, &program.symbols);
        Some(format!("{how}, and `{ty}` is not copyable"))
    }
}
