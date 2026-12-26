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
    Body, DefId, DefKind, Disjoint, FUNCTION_SCOPE, Kind, MatchDrop, Named, NodeRoots, RefMode,
    RefRoots, ScopeDrop, Ty, TypeId, UseMode,
};

use super::diag;
use super::env::Env;
use super::store::{ANY, Cause, CauseKind, Entry, Event, Origin, Step, Store};

/// What the check leaves for the layers after it: Own's residue of one body.
#[derive(Debug, Default)]
pub struct Residue {
    pub drops: Vec<MatchDrop>,
    pub scope_drops: Vec<ScopeDrop>,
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
    node_roots: Vec<NodeRoots>,
    /// The assignments whose target held a value, so that the old value is dropped.
    assigns_full: Vec<u32>,
    report: bool,
    frames: Vec<MatchFrame>,
    vals: Vec<Val>,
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
            node_roots: Vec::new(),
            assigns_full: Vec::new(),
            frames: Vec::new(),
            vals: Vec::new(),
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
                let n = self.children(i).len();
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
            Kind::Arm => self.arm_end(i),
            Kind::Match => self.match_end(i),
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

    /// The top nodes of the children of `i`, in order.
    fn children(&self, i: usize) -> Vec<usize> {
        let start = i + 1 - self.body.size[i] as usize;
        let mut out = Vec::new();
        let mut cursor = i;
        while cursor > start {
            let child = cursor - 1;
            out.push(child);
            cursor = child + 1 - self.body.size[child] as usize;
        }
        out.reverse();
        out
    }

    fn chain(&self, top: usize) -> Chain {
        let body = self.body;
        let start = top + 1 - body.size[top] as usize;
        let fields = (start + 1..=top)
            .map(|j| (body.payload[j], body.ty[j], body.origin[j]))
            .collect();
        let origin = body.origin[start];
        let span = Span {
            file: origin.file,
            start: origin.start,
            end: body.origin[top].end,
        };
        Chain {
            root: body.payload[start],
            fields,
            span,
        }
    }

    /// The steps of a chain's fields, each with the field's declared type. A node's recorded
    /// type is the occurrence's result, which for a reference is a reference, so the declared
    /// type is the one an alias check can compare against. Records have one constructor, which
    /// is constructor 0.
    fn chain_steps(&self, chain: &Chain) -> Vec<Step> {
        let mut parent = self.local_ty[chain.root as usize].map(|ty| match self.env.deref(ty) {
            Some((_, inner)) => inner,
            None => ty,
        });
        let mut out = Vec::with_capacity(chain.fields.len());
        for &(field, _, _) in &chain.fields {
            let ty = parent
                .and_then(|p| self.env.data_of(p))
                .and_then(|data| self.env.ctors(data).first().copied())
                .and_then(|ctor| self.env.ctor_fields(ctor).get(field as usize))
                .and_then(|named| named.ty)
                .expect("a checked field has a declared type");
            out.push(Step { ctor: 0, field, ty });
            parent = Some(ty);
        }
        out
    }

    /// The path of a chain as the source writes it, such as `p.left.x`.
    fn path_text(&self, chain: &Chain) -> String {
        let mut text = self.local_name(chain.root);
        let mut parent = self.local_ty[chain.root as usize];
        if let Some((_, inner)) = parent.and_then(|ty| self.env.deref(ty)) {
            parent = Some(inner);
        }
        for &(field, ty, _) in &chain.fields {
            let name = parent
                .and_then(|p| self.env.data_of(p))
                .and_then(|data| self.env.ctors(data).first().copied())
                .and_then(|ctor| self.env.ctor_fields(ctor).get(field as usize))
                .map_or_else(|| field.to_string(), |named| named.name.clone());
            text.push('.');
            text.push_str(&name);
            parent = Some(ty);
        }
        text
    }

    /// Where a path's value is, when it is read from a local: the root's own node and the place.
    fn root_origin(&mut self, root: u32, time: u32) -> Origin {
        let ty = self.local_ty[root as usize].expect("a bound local has a type");
        let node = self.store.root_node(root, ty);
        Origin {
            node,
            time,
            summary: false,
        }
    }

    fn occurrence(&mut self, top: usize) {
        let chain = self.chain(top);
        let mode = self.body.mode[top].expect("an occurrence has a mode");
        let result = self.body.ty[top];
        match self.store.locals[chain.root as usize].clone() {
            None | Some(Entry::Dead(None)) => self.vals.push(Val::Error),
            Some(Entry::Dead(Some(cause))) => {
                let name = self.path_text(&chain);
                let local = self.local_name(chain.root);
                let diagnostic = if cause.kind == CauseKind::Moved {
                    diag::use_after_move(&name, &local, chain.span, cause)
                } else {
                    diag::use_after_kill(&quoted(&name), chain.span, cause, cause.span, false)
                };
                self.error(diagnostic);
                self.store.set_local(chain.root, Entry::Dead(None));
                self.vals.push(Val::Error);
            }
            Some(Entry::Owned) => self.owned_use(&chain, mode, result),
            Some(Entry::Ref {
                mode: borrow_mode,
                origins,
                span,
            }) => self.ref_use(&chain, mode, result, borrow_mode, &origins, span),
        }
    }

    fn owned_use(&mut self, chain: &Chain, mode: UseMode, result: TypeId) {
        let name = self.path_text(chain);
        match mode {
            UseMode::Move if !chain.fields.is_empty() => {
                self.error(diag::partial_move(&name, chain.span));
                self.store.set_local(chain.root, Entry::Dead(None));
                self.vals.push(Val::Error);
            }
            UseMode::Move => {
                let time = self.store.tick();
                let node = self.root_origin(chain.root, time).node;
                self.store.apply(Event::Consume {
                    node,
                    time,
                    span: chain.span,
                    kind: CauseKind::Moved,
                });
                let cause = Cause {
                    time,
                    span: chain.span,
                    kind: CauseKind::Moved,
                };
                self.store.set_local(chain.root, Entry::Dead(Some(cause)));
                self.vals.push(Val::Value);
            }
            UseMode::Copy => {
                if !self.env.copyable(result) {
                    self.error(diag::not_copyable(&name, chain.span));
                }
                self.vals.push(Val::Value);
            }
            UseMode::View | UseMode::Edit => {
                let now = self.store.tick();
                let root = self.root_origin(chain.root, now);
                let steps = self.chain_steps(chain);
                let origins = self.derive(&[root], &steps, now);
                let mode = if mode == UseMode::View {
                    RefMode::View
                } else {
                    RefMode::Edit
                };
                self.vals.push(Val::Ref {
                    mode,
                    origins,
                    span: chain.span,
                    local: None,
                });
            }
        }
    }

    fn ref_use(
        &mut self,
        chain: &Chain,
        mode: UseMode,
        result: TypeId,
        borrow_mode: RefMode,
        origins: &[Origin],
        borrow: Span,
    ) {
        let name = self.path_text(chain);
        if let Some((origin, cause)) = origins
            .iter()
            .find_map(|&o| self.store.dead(o).map(|c| (o, c)))
        {
            self.error(diag::use_after_kill(
                &quoted(&name),
                chain.span,
                cause,
                borrow,
                origin.summary,
            ));
            self.store.set_local(chain.root, Entry::Dead(None));
            self.vals.push(Val::Error);
            return;
        }
        match mode {
            UseMode::Move if !chain.fields.is_empty() => {
                self.error(diag::move_out_of_reference(&name, chain.span, borrow));
                self.store.set_local(chain.root, Entry::Dead(None));
                self.vals.push(Val::Error);
            }
            UseMode::Move => {
                // Moving a reference moves the reference: its places stay as they were.
                let time = self.store.tick();
                self.store.set_local(
                    chain.root,
                    Entry::Dead(Some(Cause {
                        time,
                        span: chain.span,
                        kind: CauseKind::Moved,
                    })),
                );
                self.vals.push(Val::Ref {
                    mode: borrow_mode,
                    origins: Rc::from(origins),
                    span: borrow,
                    local: Some(chain.root),
                });
            }
            UseMode::Copy => {
                // Copying a reference reads its place.
                if !self.env.copyable(result) {
                    self.error(diag::not_copyable(&name, chain.span));
                }
                let steps = self.chain_steps(chain);
                let reads: Vec<(u32, Vec<Step>)> = origins
                    .iter()
                    .filter(|o| o.node != super::store::ANY)
                    .filter_map(|o| self.abstract_param_of(o.node))
                    .map(|p| (p, steps.clone()))
                    .collect();
                self.contract.reads.extend(reads);
                self.vals.push(Val::Value);
            }
            UseMode::View | UseMode::Edit => {
                if mode == UseMode::Edit && borrow_mode == RefMode::View {
                    let view = self.local_name(chain.root);
                    self.error(diag::edit_through_view(&name, &view, chain.span, borrow));
                    self.store.set_local(chain.root, Entry::Dead(None));
                    self.vals.push(Val::Error);
                    return;
                }
                let now = self.store.tick();
                let steps = self.chain_steps(chain);
                let derived = self.derive(origins, &steps, now);
                let new_mode = if mode == UseMode::View {
                    RefMode::View
                } else {
                    RefMode::Edit
                };
                self.vals.push(Val::Ref {
                    mode: new_mode,
                    origins: derived,
                    span: chain.span,
                    local: None,
                });
            }
        }
    }

    /// The parameter index of an abstract root, if `node` is under one.
    fn abstract_param_of(&self, node: u32) -> Option<u32> {
        let root = self.store.root_of(node);
        self.store
            .is_abstract(root)
            .then(|| root - self.body.local_count)
    }

    /// The origins reached by `steps` from `origins`, at `now`. With no steps the origins are
    /// re-timed: a derived reference is created when it is derived.
    fn derive(&mut self, origins: &[Origin], steps: &[Step], now: u32) -> Rc<[Origin]> {
        let extended = self.store.extend_all(origins, steps, now);
        Rc::from(self.store.cap(extended))
    }

    /// Applies a write to each target, and records it in the contract when the target is under
    /// a parameter.
    fn write_targets(&mut self, targets: &[Origin], span: Span, now: u32) {
        for &target in targets {
            let payloads = if target.node == super::store::ANY {
                None
            } else if self.store.is_abstract(self.store.root_of(target.node)) {
                let param = self.store.root_of(target.node) - self.body.local_count;
                let steps = self.store.steps_of(target.node);
                self.contract.writes.push((param, steps));
                Some(self.env.payloads(self.store.ty_of(target.node)))
            } else {
                None
            };
            self.store.apply(Event::Write {
                node: target.node,
                time: now,
                span,
                payloads,
            });
        }
    }

    fn assign(&mut self, i: usize) {
        let value_top = i - 1;
        let target_top = value_top - self.body.size[value_top] as usize;
        let _value = self.pop();
        let chain = self.chain(target_top);
        let name = self.path_text(&chain);
        let now = self.store.tick();
        let steps = self.chain_steps(&chain);
        match self.store.locals[chain.root as usize].clone() {
            // `Dead(None)` is only set after a diagnostic has been reported for this local (the
            // error paths set it to stop cascades), so the program is already rejected here.
            None | Some(Entry::Dead(None)) => {}
            Some(Entry::Dead(Some(cause))) => {
                let local = self.local_name(chain.root);
                self.error(diag::use_after_move(&name, &local, chain.span, cause));
                self.store.set_local(chain.root, Entry::Dead(None));
            }
            Some(Entry::Owned) => {
                if self.report {
                    self.assigns_full.push(i as u32);
                }
                let root = self.root_origin(chain.root, now);
                let targets = self.derive(&[root], &steps, now);
                self.write_targets(&targets, chain.span, now);
            }
            Some(Entry::Ref {
                mode,
                origins,
                span: borrow,
            }) => {
                if self.report {
                    // A place behind a reference is full: it is not moved out of.
                    self.assigns_full.push(i as u32);
                }
                if mode == RefMode::View {
                    let view = self.local_name(chain.root);
                    self.error(diag::edit_through_view(&name, &view, chain.span, borrow));
                    self.store.set_local(chain.root, Entry::Dead(None));
                } else if let Some((_, cause)) = origins
                    .iter()
                    .find_map(|&o| self.store.dead(o).map(|c| (o, c)))
                {
                    self.error(diag::use_after_kill(
                        &quoted(&name),
                        chain.span,
                        cause,
                        borrow,
                        false,
                    ));
                    self.store.set_local(chain.root, Entry::Dead(None));
                } else {
                    let targets = self.derive(&origins, &steps, now);
                    self.write_targets(&targets, chain.span, now);
                }
            }
        }
        self.vals.push(Val::Value);
    }

    fn call(&mut self, i: usize) {
        let body = self.body;
        let def_index = body.payload[i] as usize;
        let arg_tops = self.children(i);
        let args = self.pop_n(arg_tops.len());
        let spans: Vec<Span> = arg_tops.iter().map(|&t| body.origin[t]).collect();
        let call_span = body.origin[i];
        let def = &self.env.program.defs[def_index];
        let (name, ret, disjoint, contract) = match &def.kind {
            DefKind::Fn { ret, disjoint, .. } => (
                def.name.clone(),
                *ret,
                disjoint.clone(),
                self.contracts[def_index].clone(),
            ),
            DefKind::Intrinsic { params, ret, .. } => {
                let contract = intrinsic_contract(self.env, params);
                let none: Rc<[iona_core::Disjoint]> = Rc::from(Vec::new());
                (def.name.clone(), *ret, none, contract)
            }
            _ => {
                self.vals.push(Val::Error);
                return;
            }
        };
        if args.iter().any(|a| matches!(a, Val::Error)) {
            self.vals.push(Val::Error);
            return;
        }
        // Every reference argument must be live once all the arguments are evaluated.
        for (j, arg) in args.iter().enumerate() {
            let Val::Ref {
                origins,
                span: borrow,
                local,
                ..
            } = arg
            else {
                continue;
            };
            let dead = origins
                .iter()
                .find_map(|&o| self.store.dead(o).map(|c| (o, c)));
            if let Some((origin, cause)) = dead {
                let shown = local.map_or_else(
                    || "the argument".to_string(),
                    |id| quoted(&self.local_name(id)),
                );
                self.error(diag::use_after_kill(
                    &shown,
                    spans[j],
                    cause,
                    *borrow,
                    origin.summary,
                ));
                if let Some(id) = local {
                    self.store.set_local(*id, Entry::Dead(None));
                }
                self.vals.push(Val::Error);
                return;
            }
        }
        // Arguments the callee requires to be disjoint must not overlap.
        for d in disjoint.iter() {
            let (a, b) = (d.first as usize, d.second as usize);
            if let (
                Some(Val::Ref {
                    origins: oa,
                    span: sa,
                    ..
                }),
                Some(Val::Ref { origins: ob, .. }),
            ) = (args.get(a), args.get(b))
            {
                let overlapping = oa
                    .iter()
                    .any(|&x| ob.iter().any(|&y| self.store.overlap(x, y)));
                if overlapping {
                    let callee = name.clone();
                    self.error(diag::not_disjoint(&callee, *sa, spans[b]));
                    self.vals.push(Val::Error);
                    return;
                }
            }
        }
        // The writes the callee makes, then the references it returns.
        let now = self.store.tick();
        for (p, steps) in contract.writes.iter() {
            if let Some(Val::Ref { origins, .. }) = args.get(*p as usize) {
                let targets = self.store.extend_all(origins, steps, now);
                self.write_targets(&targets, call_span, now);
            }
        }
        let ret_now = self.store.tick();
        match ret.map(|t| self.env.ty(t)) {
            Some(Ty::Ref(mode, _)) => {
                let mut origins = Vec::new();
                for (p, steps, summary) in contract.returns.iter() {
                    if let Some(Val::Ref { origins: from, .. }) = args.get(*p as usize) {
                        for mut o in self.store.extend_all(from, steps, ret_now) {
                            if *summary {
                                o.summary = true;
                            }
                            origins.push(o);
                        }
                    }
                }
                // A reference with no origins refers to nothing. That is the value of a callee
                // whose contract is still empty, as in a recursive component's first iteration:
                // the component's contracts grow from there, so this is not an error.
                self.vals.push(Val::Ref {
                    mode,
                    origins: Rc::from(self.store.cap(origins)),
                    span: call_span,
                    local: None,
                });
            }
            _ => self.vals.push(Val::Value),
        }
    }

    /// Binds the pattern whose top node is `top` to `value`.
    fn bind(&mut self, top: usize, value: Val) {
        let value = self.derive_val(&value, None);
        let mut work = vec![(top, value)];
        while let Some((n, v)) = work.pop() {
            match self.body.kind[n] {
                Kind::PVar => {
                    let local = self.body.payload[n];
                    let ty = self.body.ty[n];
                    self.local_ty[local as usize] = Some(ty);
                    if let (true, Val::Ref { origins, .. }) = (self.report, &v) {
                        let roots = self.roots_of(origins);
                        self.node_roots.push(NodeRoots {
                            node: n as u32,
                            roots,
                        });
                    }
                    let entry = match v {
                        Val::Value => Entry::Owned,
                        Val::Ref {
                            mode,
                            origins,
                            span,
                            ..
                        } => Entry::Ref {
                            mode,
                            origins,
                            span,
                        },
                        Val::Error => Entry::Dead(None),
                    };
                    self.store.bind_local(local, entry);
                }
                Kind::PCtor => {
                    let ctor = DefId::new(self.body.payload[n] as usize);
                    let index = self.env.ctor_index(ctor);
                    let fields = self.env.ctor_fields(ctor);
                    for (field, child) in self.children(n).into_iter().enumerate() {
                        let ty = fields
                            .get(field)
                            .and_then(|named| named.ty)
                            .expect("a checked constructor field has a declared type");
                        let step = Step {
                            ctor: index,
                            field: field as u32,
                            ty,
                        };
                        let derived = self.derive_val(&v, Some(step));
                        work.push((child, derived));
                    }
                }
                _ => {}
            }
        }
    }

    /// A value as a binder or part of one: a reference keeps its registrations, extended by
    /// `step` when there is one, and keeps their times.
    fn derive_val(&mut self, value: &Val, step: Option<Step>) -> Val {
        match value {
            Val::Ref {
                mode,
                origins,
                span,
                ..
            } => {
                let steps: Vec<Step> = step.into_iter().collect();
                let origins = self.store.extend_kept(origins, &steps);
                let origins = Rc::from(self.store.cap(origins));
                Val::Ref {
                    mode: *mode,
                    origins,
                    span: *span,
                    local: None,
                }
            }
            other => other.clone(),
        }
    }

    fn open_match(&mut self) {
        let scrut = self.pop();
        self.store.logging = true;
        let mark = self.store.mark();
        let events_start = self.store.events.len();
        self.frames.push(MatchFrame {
            scrut,
            mark,
            events_start,
            arms: Vec::new(),
        });
    }

    /// The end of one arm: the escape check and the ends of its locals, then the arm's changes
    /// are recorded and rolled back so the next arm starts from the state before the match.
    fn arm_end(&mut self, i: usize) {
        let body_top = i - 1;
        let mut result = self.pop();
        self.check_escape(&mut result, body_top, body_top_bound(self.body, i));
        self.end_locals(i, body_top_bound(self.body, i), body_top);
        let Some(frame) = self.frames.last_mut() else {
            return;
        };
        let mark = frame.mark;
        let events_start = frame.events_start;
        let touched = self.store.touched_since(mark);
        let deltas = touched
            .into_iter()
            .map(|id| (id, self.store.locals[id as usize].clone()))
            .collect();
        let events = self.store.events.split_off(events_start);
        self.store.rollback(mark);
        if let Some(frame) = self.frames.last_mut() {
            frame.arms.push(ArmOutcome {
                deltas,
                events,
                result,
            });
        }
    }

    /// The locals the arms of a match bind, sorted. Each arm node lists its binders in the body's
    /// extra payload, and a match's children are its scrutinee and its arms.
    fn arm_binders(&self, node: usize) -> Vec<u32> {
        let body = self.body;
        let start = node + 1 - body.size[node] as usize;
        let mut out = Vec::new();
        let mut end = node;
        while end > start {
            let child = end - 1;
            if body.kind[child] == Kind::Arm {
                out.extend_from_slice(body.list(body.payload[child]));
            }
            end = child + 1 - body.size[child] as usize;
        }
        out.sort_unstable();
        out
    }

    fn match_end(&mut self, node: usize) {
        let Some(frame) = self.frames.pop() else {
            self.vals.push(Val::Error);
            return;
        };
        self.store.logging = !self.frames.is_empty();
        // Every (local, entry) an arm touched, grouped by local. A local's join then costs the
        // arms that touched it; an arm that did not touch it holds the entry from before the match.
        let arms = frame.arms.len();
        let mut rows: Vec<(u32, Option<Entry>)> = frame
            .arms
            .iter()
            .flat_map(|a| a.deltas.iter().map(|(id, e)| (*id, e.clone())))
            .collect();
        rows.sort_unstable_by_key(|r| r.0);
        let arm_binders = self.arm_binders(node);
        let mut released = Vec::new();
        let mut start = 0;
        while start < rows.len() {
            let id = rows[start].0;
            let end = start + rows[start..].iter().take_while(|r| r.0 == id).count();
            let mut entries: Vec<Option<Entry>> =
                rows[start..end].iter().map(|r| r.1.clone()).collect();
            if arm_binders.binary_search(&id).is_ok() {
                // A binder of one of the arms is out of scope after the match: the join and the
                // release leave it alone.
                start = end;
                continue;
            }
            let pre = self.store.locals[id as usize].clone();
            if end - start < arms {
                entries.push(pre);
            }
            // A local that one arm moved or dropped and another left owned is dropped after the
            // join: that drop kills what refers into it, so a result that refers to it is dead.
            let gone = entries.iter().any(|e| matches!(e, Some(Entry::Dead(_))));
            let owned = entries.iter().any(|e| matches!(e, Some(Entry::Owned)));
            if gone && owned {
                released.push(id);
            }
            if let Some(merged) = merge_entries(entries, &self.store) {
                self.store.set_local(id, merged);
            }
            start = end;
        }
        self.store.events.truncate(frame.events_start);
        // Kill slots are maxima, so an event repeated on one target with one payload set adds
        // nothing once the latest of them is applied. Coalescing keeps a nest of matches from
        // copying every inner kill to every level above it.
        let mut latest: std::collections::HashMap<(u32, u8, usize), Event> =
            std::collections::HashMap::new();
        for event in frame.arms.iter().flat_map(|a| a.events.iter()) {
            let (key, time) = match event {
                Event::Consume {
                    node, time, kind, ..
                } => ((*node, 0u8, *kind as usize), *time),
                Event::Write {
                    node,
                    time,
                    payloads,
                    ..
                } => {
                    let tag = payloads
                        .as_ref()
                        .map_or(0, |p| Rc::as_ptr(p) as *const u8 as usize);
                    ((*node, 1u8, tag), *time)
                }
            };
            let keep = match latest.get(&key) {
                Some(old) => event_time(old) < time,
                None => true,
            };
            if keep {
                latest.insert(key, event.clone());
            }
        }
        let mut applied: Vec<Event> = latest.into_values().collect();
        applied.sort_by_key(event_time);
        for event in applied {
            self.store.apply(event);
        }
        // One drop per released local, after the arms' kills: each is an event at the end of
        // the match, so it kills every reference into the local, including the arms' results.
        let time = self.store.tick();
        let span = self.body.origin[node];
        for id in released {
            let ty = self.local_ty[id as usize].expect("a bound local has a type");
            let root = self.store.root_node(id, ty);
            self.store.apply(Event::Consume {
                node: root,
                time,
                span,
                kind: CauseKind::Dropped,
            });
            self.drops.push(MatchDrop {
                matched: node as u32,
                local: id,
            });
        }
        let result = merge_vals(
            frame.arms.iter().map(|a| a.result.clone()).collect(),
            &mut self.store,
        );
        self.vals.push(result);
    }

    /// The end of a `let`: its value is the body's result, which stays on the stack.
    fn scope_end(&mut self, i: usize) {
        let body_top = i - 1;
        let offset = self.body.payload[i];
        let mut result = self.pop();
        self.check_escape(&mut result, body_top, offset_bound(self.body, offset));
        self.end_locals(i, offset_bound(self.body, offset), body_top);
        self.vals.push(result);
    }

    /// Ends the locals a scope bound. Owned ones are dropped, which kills the references into
    /// them; references simply end. Each local still holding a value is recorded as dropped at
    /// this scope, which is the residue lowering reads.
    // Escape checking makes this kill unobservable: no reference outlives its local's scope.
    // It is kept because the Lean rule has it.
    fn end_locals(&mut self, scope: usize, bound: Vec<u32>, body_top: usize) {
        for id in bound {
            let Some(ty) = self.local_ty[id as usize] else {
                continue;
            };
            if self.report
                && matches!(
                    self.store.locals[id as usize],
                    Some(Entry::Owned | Entry::Ref { .. })
                )
            {
                self.scope_drops.push(ScopeDrop {
                    scope: scope as u32,
                    local: id,
                });
            }
            if self.env.deref(ty).is_none() {
                let time = self.store.tick();
                let node = self.root_origin(id, time).node;
                let span = self.body.origin[body_top];
                self.store.apply(Event::Consume {
                    node,
                    time,
                    span,
                    kind: CauseKind::Dropped,
                });
            }
            // The local is no longer bound. Recorded as a change, so an enclosing match's join
            // sees it leave the scope in the arm that bound it and does not drop it after.
            self.store.end_local(id);
        }
    }

    /// A result that refers to a local the scope binds has nothing to refer to once the scope
    /// ends. The result is replaced by an error so the same mistake is not reported again.
    fn check_escape(&mut self, result: &mut Val, body_top: usize, bound: Vec<u32>) {
        let Val::Ref {
            origins,
            span: borrow,
            ..
        } = result.clone()
        else {
            return;
        };
        let owned: Vec<u32> = bound
            .into_iter()
            .filter(|id| self.local_ty[*id as usize].is_some_and(|ty| self.env.deref(ty).is_none()))
            .collect();
        let hit = origins
            .iter()
            .find(|o| o.node == super::store::ANY || owned.contains(&self.store.root_of(o.node)));
        if let Some(origin) = hit {
            let name = if origin.node == super::store::ANY {
                "a value".to_string()
            } else {
                let root = self.store.root_of(origin.node);
                self.local_name(root)
            };
            let span = self.body.origin[body_top];
            self.error(diag::reference_escapes(&name, span, borrow));
            *result = Val::Error;
        }
    }

    /// The function's result: a reference must refer to a reference parameter, and must still
    /// be live. Its places become the contract's returns.
    fn check_return(&mut self, result: Val) {
        let Val::Ref {
            origins,
            span: borrow,
            ..
        } = result
        else {
            return;
        };
        let root_span = self.body.origin[self.body.len().saturating_sub(1)];
        for origin in origins.iter() {
            if let Some(cause) = self.store.dead(*origin) {
                self.error(diag::use_after_kill(
                    "the result",
                    root_span,
                    cause,
                    borrow,
                    origin.summary,
                ));
                return;
            }
        }
        for origin in origins.iter() {
            if origin.node == super::store::ANY {
                self.error(diag::reference_escapes("a value", root_span, borrow));
                return;
            }
            match self.abstract_param_of(origin.node) {
                Some(param) => {
                    let steps = self.store.steps_of(origin.node);
                    self.contract.returns.push((param, steps, origin.summary));
                }
                None => {
                    let root = self.store.root_of(origin.node);
                    let name = self.local_name(root);
                    self.error(diag::reference_escapes(&name, root_span, borrow));
                    return;
                }
            }
        }
        self.contract.writes.sort();
        self.contract.writes.dedup();
        self.contract.returns.sort();
        self.contract.returns.dedup();
    }
}

/// The locals a `let` or an arm binds: the list in the body's extra table.
/// A name as a message shows it.
fn quoted(name: &str) -> String {
    format!("`{name}`")
}

fn offset_bound(body: &Body, offset: u32) -> Vec<u32> {
    body.list(offset).to_vec()
}

fn body_top_bound(body: &Body, arm: usize) -> Vec<u32> {
    offset_bound(body, body.payload[arm])
}

/// The contract of an intrinsic: it writes through each edit parameter at its root, and its
/// result, when it is a reference, refers to every reference parameter.
fn intrinsic_contract(env: &Env<'_>, params: &[Named]) -> Contract {
    let mut contract = Contract::default();
    for (i, param) in params.iter().enumerate() {
        let Some(ty) = param.ty else { continue };
        if let Some((mode, _)) = env.deref(ty) {
            if mode == RefMode::Edit {
                contract.writes.push((i as u32, Vec::new()));
            }
            contract.returns.push((i as u32, Vec::new(), false));
        }
    }
    contract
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

/// The entry two arms leave a local in. Agreeing entries stay; a dead one wins over a live
/// one; references of one mode keep the union of their origins.
fn merge_entries(entries: Vec<Option<Entry>>, store: &Store) -> Option<Entry> {
    let present: Vec<Entry> = entries.into_iter().flatten().collect();
    let first = present.first()?.clone();
    if present.iter().all(|e| *e == first) {
        return Some(first);
    }
    if let Some(dead) = present.iter().find(|e| matches!(e, Entry::Dead(Some(_)))) {
        return Some(dead.clone());
    }
    if present.iter().any(|e| matches!(e, Entry::Dead(_))) {
        return Some(Entry::Dead(None));
    }
    if present.iter().all(|e| matches!(e, Entry::Owned)) {
        return Some(Entry::Owned);
    }
    let refs: Vec<(RefMode, Rc<[Origin]>, Span)> = present
        .iter()
        .filter_map(|e| match e {
            Entry::Ref {
                mode,
                origins,
                span,
            } => Some((*mode, origins.clone(), *span)),
            _ => None,
        })
        .collect();
    if refs.len() == present.len() && refs.iter().all(|r| r.0 == refs[0].0) {
        let union: Vec<Origin> = refs.iter().flat_map(|r| r.1.iter().copied()).collect();
        let origins: Rc<[Origin]> = Rc::from(store.cap(union));
        return Some(Entry::Ref {
            mode: refs[0].0,
            origins,
            span: refs[0].2,
        });
    }
    Some(Entry::Dead(None))
}

fn event_time(event: &Event) -> u32 {
    match event {
        Event::Consume { time, .. } | Event::Write { time, .. } => *time,
    }
}

/// The value two arms leave an expression with.
fn merge_vals(values: Vec<Val>, store: &mut Store) -> Val {
    if values.iter().any(|v| matches!(v, Val::Error)) || values.is_empty() {
        return Val::Error;
    }
    let refs: Vec<(RefMode, Rc<[Origin]>, Span)> = values
        .iter()
        .filter_map(|v| match v {
            Val::Ref {
                mode,
                origins,
                span,
                ..
            } => Some((*mode, origins.clone(), *span)),
            _ => None,
        })
        .collect();
    if refs.is_empty() {
        return Val::Value;
    }
    if refs.len() != values.len() || refs.iter().any(|r| r.0 != refs[0].0) {
        return Val::Error;
    }
    let union: Vec<Origin> = refs.iter().flat_map(|r| r.1.iter().copied()).collect();
    Val::Ref {
        mode: refs[0].0,
        origins: Rc::from(store.cap(union)),
        span: refs[0].2,
        local: None,
    }
}
