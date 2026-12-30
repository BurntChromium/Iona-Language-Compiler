//! Bodies: expressions, blocks, patterns, and the sugar that becomes calls and matches.
//!
//! Each parse node is expanded once, by a task. An expansion either emits its node directly, or
//! pushes the tasks of its operands in evaluation order followed by a task that emits the node
//! over them. A node's subtree in the core is the run of nodes just before it, so a task only
//! needs the number of its operands: the operands are the subtrees that end where it starts
//! ([`Ds::subtree_start`]). Nothing is copied and nothing is reordered.

use iona_base::{Code, Diagnostic, Span};

use iona_core::call;

use iona_core::{Body, DefId, DefKind, Kind, NO_CANDIDATE, PIPED_SEQ, SymbolId, TypeId};

use iona_resolve::{DefId as RDefId, DefKind as RKind, Lang, LocalId as RLocal, Res};

use iona_syntax::{NodeKind, TokenKind};

use crate::Ds;

use crate::types::translate;

mod access;
mod application;
mod control;
mod operators;
mod pattern;
mod pipe;
mod record;
mod string;

use access::*;
use application::*;
use control::*;
use operators::*;
use pattern::*;
use pipe::*;
use record::*;

/// A unit of work. Tasks run last-in, first-out, so each expansion pushes its tasks in reverse.
pub(crate) enum Task {
    /// Desugar a parse node in expression position.
    Expr(usize),
    /// Desugar a parse node in pattern position. The type, when there is one, is the written
    /// annotation of a binder.
    Pat(usize, Option<TypeId>),
    /// Emit a node with no operands.
    Leaf {
        kind: Kind,
        payload: u32,
        span: Span,
    },
    /// Emit a node over its last `children` subtrees.
    Node {
        kind: Kind,
        payload: u32,
        span: Span,
        children: usize,
    },
    /// Emit a `Let` or an `Arm` over its last `children` subtrees. Its payload is the binders of
    /// its pattern, the child at `pattern`.
    Scoped {
        kind: Kind,
        span: Span,
        children: usize,
        pattern: usize,
    },
    /// The comparison that ends a test's block, over its two operands, which are desugared here
    /// after the block's other items.
    Compare { node: usize },
    /// Emit a pipe stage whose name may be a method, over its last `children` subtrees.
    Pipe {
        symbol: SymbolId,
        candidate: u32,
        span: Span,
        children: usize,
        /// Whether the last child is the candidate's call, which takes no argument.
        trailing: bool,
    },
}

/// What a path's head names.
#[derive(Clone, Copy)]
enum Head {
    Local(RLocal),
    Def(RDefId),
    /// A constructor name that several sum types share: the candidate set, by resolver index.
    Cands(u32),
    Nothing,
}

/// A path split into its head and the field or method names read from the head's value.
struct PathInfo {
    head: Head,
    /// The name nodes after the head, in order.
    members: Vec<usize>,
    /// Whether the path writes type arguments, which generic declarations would need.
    generic: bool,
}

/// A function or constructor a name denotes, with its core id.
#[derive(Clone, Copy)]
enum Callee {
    Fun(DefId),
    Ctor(DefId),
}

/// Desugars the body of a function. Its parameters are its first locals, in order.
pub(crate) fn function(ds: &mut Ds<'_>, decl: usize, expr: usize) -> Option<Body> {
    ds.body = Body::default();
    ds.body.module = ds.module.0;
    let mut count = 0u32;
    if let Some(list) = ds.child(decl, NodeKind::Params) {
        for param in ds.kids(list) {
            if ds.kind(param) != NodeKind::Param {
                continue;
            }
            let Some(name) = ds.child(param, NodeKind::Name) else {
                continue;
            };
            let text = ds.text(name);
            if let Res::Local(local) = ds.res_of(name) {
                ds.bind_local(local, text);
            } else {
                ds.new_local(text);
            }
            count += 1;
        }
    }
    ds.body.param_count = count;
    let name = ds.child(decl, NodeKind::Name);
    let span = name.map(|n| ds.span(n)).unwrap_or_else(|| ds.span(decl));
    let text = name.map(|n| ds.text(n)).unwrap_or("");
    if let Some(diagnostic) = call::too_many_parameters(text, count as usize, span) {
        ds.diags.push(diagnostic);
    }
    ds.tasks.clear();
    ds.tasks.push(Task::Expr(expr));
    run(ds);
    ds.body.local_count = ds.body.local_names.len() as u32;
    Some(std::mem::take(&mut ds.body))
}

/// Runs the tasks until none is left.
fn run(ds: &mut Ds<'_>) {
    while let Some(task) = ds.tasks.pop() {
        match task {
            Task::Expr(node) => expr(ds, node),
            Task::Pat(node, ann) => pat(ds, node, ann),
            Task::Leaf {
                kind,
                payload,
                span,
            } => ds.push_node(kind, payload, span, 0),
            Task::Node {
                kind,
                payload,
                span,
                children,
            } => ds.push_node(kind, payload, span, children),
            Task::Scoped {
                kind,
                span,
                children,
                pattern,
            } => scoped(ds, kind, span, children, pattern),
            Task::Compare { node } => compare_tail(ds, node),
            Task::Pipe {
                symbol,
                candidate,
                span,
                children,
                trailing,
            } => {
                // Three entries, the symbol, the candidate and whether the candidate's call trails,
                // at an offset of the extra entries.
                let offset = ds.body.extra.len() as u32;
                ds.body.extra.push(symbol.raw());
                ds.body.extra.push(candidate);
                ds.body.extra.push(u32::from(trailing));
                ds.push_node(Kind::PipeName, offset, span, children);
            }
        }
    }
}

impl Ds<'_> {
    /// The start of the subtree made of the last `children` nodes.
    fn subtree_start(&self, children: usize) -> usize {
        let mut end = self.body.len();
        for _ in 0..children {
            if end == 0 {
                break;
            }
            let last = end - 1;
            end = last + 1 - self.body.size[last] as usize;
        }
        end
    }

    /// Appends a node over its last `children` subtrees, typed as unknown.
    pub(crate) fn push_node(&mut self, kind: Kind, payload: u32, span: Span, children: usize) {
        let start = self.subtree_start(children);
        let ty = self.k().unknown;
        self.body.push(kind, payload, span, ty, None, start);
    }

    /// Pushes tasks so that they run in the order given.
    pub(crate) fn push_seq(&mut self, tasks: Vec<Task>) {
        self.tasks.extend(tasks.into_iter().rev());
    }

    /// The ranges of the last `children` subtrees, left to right.
    fn child_ranges(&self, children: usize) -> Vec<(usize, usize)> {
        let mut ranges = Vec::with_capacity(children);
        let mut end = self.body.len();
        for _ in 0..children {
            if end == 0 {
                break;
            }
            let last = end - 1;
            let start = last + 1 - self.body.size[last] as usize;
            ranges.push((start, end));
            end = start;
        }
        ranges.reverse();
        ranges
    }

    /// A placeholder for an expression that is not desugared: an error has been reported.
    fn placeholder(&mut self, span: Span) {
        let index = self.body.literals.len() as u32;
        self.body.literals.push(0);
        self.push_node(Kind::Lit, index, span, 0);
    }

    /// A placeholder node, as a task, for an expression that cannot be desugared.
    fn placeholder_task(&mut self, span: Span) -> Task {
        let index = self.body.literals.len() as u32;
        self.body.literals.push(0);
        Task::Leaf {
            kind: Kind::Lit,
            payload: index,
            span,
        }
    }

    /// An integer literal, as a task.
    fn literal_task(&mut self, value: i64, span: Span) -> Task {
        let index = self.body.literals.len() as u32;
        self.body.literals.push(value);
        Task::Leaf {
            kind: Kind::Lit,
            payload: index,
            span,
        }
    }

    /// An integer literal.
    fn literal(&mut self, value: i64, span: Span) {
        let index = self.body.literals.len() as u32;
        self.body.literals.push(value);
        self.push_node(Kind::Lit, index, span, 0);
    }

    /// The unit value.
    fn unit(&mut self, span: Span) {
        let ctor = self.k().unit_ctor;
        self.push_node(Kind::Construct, ctor.raw(), span, 0);
    }

    /// Reports an arity mismatch between a call and its declaration. Returns whether the arity
    /// matches.
    fn arity_check(&mut self, def: DefId, given: usize, span: Span) -> bool {
        let expected = self.arity_of(def);
        if expected == given {
            return true;
        }
        let declared = &self.program.defs[def.index()];
        let listed = match declared.kind {
            DefKind::Ctor { .. } => call::Listed::Constructor,
            _ => call::Listed::Function,
        };
        let diagnostic =
            call::arity_mismatch(listed, &declared.name, expected, given, span, declared.span);
        self.diags.push(diagnostic);
        false
    }

    /// Reports a call of a function whose arguments do not fit the frame of the function it is in.
    fn frame_check(&mut self, given: usize, span: Span) {
        let caller = self.body.param_count as usize;
        if let Some(diagnostic) = call::frame_overflow(caller, given, span) {
            self.diags.push(diagnostic);
        }
    }

    /// The function or constructor a resolver definition is, if it is one this stage supports.
    fn callee(&mut self, def: RDefId, span: Span) -> Option<Callee> {
        let Some(core) = self.core_of(def) else {
            let rdef = self.res.def(def);
            let owner_kind = rdef.parent.map(|p| self.res.def(p).kind);
            match (rdef.kind, owner_kind) {
                (_, Some(RKind::Trait | RKind::Impl)) => {
                    self.unsupported(span, "a trait method", "15")
                }
                (RKind::Constructor, _) => self.unsupported(span, "a generic constructor", "14"),
                _ => self.unsupported(span, "a generic function", "14"),
            }
            return None;
        };
        match &self.program.defs[core.index()].kind {
            DefKind::Fn { .. } | DefKind::Intrinsic { .. } => Some(Callee::Fun(core)),
            DefKind::Ctor { .. } => Some(Callee::Ctor(core)),
            DefKind::Trait { .. } | DefKind::Impl { .. } => {
                self.bug(
                    "a value names a trait or an implementation",
                    "resolution gives a trait's name only in type positions",
                );
                None
            }
            DefKind::Data { .. } => {
                self.bug(
                    "a value names a data type",
                    "resolution gives a type's name only in type positions",
                );
                None
            }
        }
    }

    /// The core definition of a method of an operator's trait family, the family being a lang item.
    /// Desugar is the one place that chooses a family for an operator; the method is then a call of
    /// the trait's method, which Infer resolves at the operands' type.
    fn family_method(&mut self, family: Lang, method: &str) -> Option<DefId> {
        let found = self
            .res
            .lang(family)
            .and_then(|rdef| self.core_of(rdef))
            .and_then(|trait_def| {
                let name = self.symbol(method);
                self.program.trait_methods.get(&(trait_def, name)).copied()
            });
        if found.is_none() {
            self.bug(
                "an operator family",
                "the standard library marks no trait of this operator's family",
            );
        }
        found
    }

    /// The tasks of `match scrutinee { True -> then, False -> otherwise }`.
    fn bool_match(
        &mut self,
        span: Span,
        scrutinee: Vec<Task>,
        on_true: Vec<Task>,
        on_false: Vec<Task>,
    ) -> Vec<Task> {
        let k = self.k();
        let mut seq = scrutinee;
        seq.push(Task::Leaf {
            kind: Kind::ArmIntro,
            payload: 0,
            span,
        });
        seq.push(Task::Leaf {
            kind: Kind::PCtor,
            payload: k.true_ctor.raw(),
            span,
        });
        seq.extend(on_true);
        seq.push(Task::Scoped {
            kind: Kind::Arm,
            span,
            children: 3,
            pattern: 1,
        });
        seq.push(Task::Leaf {
            kind: Kind::ArmIntro,
            payload: 0,
            span,
        });
        seq.push(Task::Leaf {
            kind: Kind::PCtor,
            payload: k.false_ctor.raw(),
            span,
        });
        seq.extend(on_false);
        seq.push(Task::Scoped {
            kind: Kind::Arm,
            span,
            children: 3,
            pattern: 1,
        });
        seq.push(Task::Node {
            kind: Kind::Match,
            payload: 2,
            span,
            children: 3,
        });
        seq
    }

    /// The constant `True` or `False` as a task.
    fn bool_value(&self, value: bool, span: Span) -> Task {
        let k = self.k();
        let ctor = if value { k.true_ctor } else { k.false_ctor };
        Task::Leaf {
            kind: Kind::Construct,
            payload: ctor.raw(),
            span,
        }
    }
}

/// The binary comparison that ends a test's block, if the block ends in one.
pub(crate) fn comparison_of(ds: &Ds<'_>, block: usize) -> Option<usize> {
    let &last = ds.kids(block).last()?;
    (ds.kind(last) == NodeKind::Binary && operators::is_comparison(ds.token_kind(last)))
        .then_some(last)
}

/// Desugars the body of a test, whose block is `block`. A block that ends in the comparison
/// `comparison` returns `Pass`, or `Fail` over both operands, so that the runner can show them. Any
/// other block is an ordinary body returning `Bool`.
pub(crate) fn test_function(
    ds: &mut Ds<'_>,
    decl: usize,
    block: usize,
    comparison: Option<usize>,
) -> Option<Body> {
    ds.test_tail = comparison;
    let body = function(ds, decl, block);
    ds.test_tail = None;
    body
}

/// The tail of a test's block: a comparison over its operands, each bound once. The operands are
/// bound as `let`s in the block's scope, so they may use the block's earlier items; the comparison
/// returns `Pass`, or `Fail` over both operands.
fn compare_tail(ds: &mut Ds<'_>, binary: usize) {
    let span = ds.span(binary);
    let kids = ds.kids(binary);
    let (&[left, right], op) = (kids.as_slice(), ds.token_kind(binary)) else {
        ds.bug("a comparison without two operands", "the parser builds two");
        ds.placeholder(span);
        return;
    };
    let outcome = ds.outcome(span);
    let left_temp = ds.new_local("left");
    let right_temp = ds.new_local("right");
    let mut seq = Vec::new();
    let mut closes = Vec::new();
    for (temp, value) in [(left_temp, left), (right_temp, right)] {
        seq.push(Task::Leaf {
            kind: Kind::LetIntro,
            payload: 0,
            span,
        });
        seq.push(Task::Expr(value));
        seq.push(Task::Leaf {
            kind: Kind::PVar,
            payload: temp,
            span,
        });
        closes.push(Task::Scoped {
            kind: Kind::Let,
            span,
            children: 4,
            pattern: 2,
        });
    }
    let local = |temp: u32| Task::Leaf {
        kind: Kind::Local,
        payload: temp,
        span,
    };
    let test = operators::comparison(
        ds,
        op,
        span,
        vec![local(left_temp)],
        vec![local(right_temp)],
    );
    let on_true = vec![Task::Leaf {
        kind: Kind::Construct,
        payload: outcome.pass.raw(),
        span,
    }];
    let on_false = vec![
        local(left_temp),
        local(right_temp),
        Task::Node {
            kind: Kind::Construct,
            payload: outcome.fail.raw(),
            span,
            children: 2,
        },
    ];
    seq.extend(ds.bool_match(span, test, on_true, on_false));
    closes.reverse();
    seq.extend(closes);
    ds.push_seq(seq);
}

/// Emits a `Let` or an `Arm`, whose payload lists the binders of the pattern child.
fn scoped(ds: &mut Ds<'_>, kind: Kind, span: Span, children: usize, pattern: usize) {
    let ranges = ds.child_ranges(children);
    let binders: Vec<u32> = match ranges.get(pattern) {
        Some(&(start, end)) => (start..end)
            .filter(|&i| ds.body.kind[i] == Kind::PVar)
            .map(|i| ds.body.payload[i])
            .collect(),
        None => Vec::new(),
    };
    let list = ds.push_list(&binders);
    ds.push_node(kind, list, span, children);
}

/// Expands an expression.
fn expr(ds: &mut Ds<'_>, node: usize) {
    let span = ds.span(node);
    match ds.kind(node) {
        NodeKind::Int => {
            let value = ds.int_value(node, false);
            ds.literal(value, span);
        }
        NodeKind::Unit => ds.unit(span),
        NodeKind::Float => {
            ds.unsupported(span, "a float", "14 and 15a");
            ds.placeholder(span);
        }
        NodeKind::Str => string::string_literal(ds, node),
        NodeKind::Path => path_value(ds, node),
        NodeKind::App => app(ds, node),
        NodeKind::Access => access(ds, node),
        NodeKind::Index => index(ds, node),
        NodeKind::Binary => binary(ds, node),
        NodeKind::Neg => neg(ds, node),
        NodeKind::Not => {
            let operand = ds.kids(node)[0];
            let scrutinee = vec![Task::Expr(operand)];
            let on_true = vec![ds.bool_value(false, span)];
            let on_false = vec![ds.bool_value(true, span)];
            let seq = ds.bool_match(span, scrutinee, on_true, on_false);
            ds.push_seq(seq);
        }
        NodeKind::Pipe => pipe(ds, node),
        NodeKind::Try => {
            let operand = ds.kids(node).first().copied();
            match operand {
                Some(operand) => {
                    let seq = try_match(ds, span, vec![Task::Expr(operand)]);
                    ds.push_seq(seq);
                }
                None => ds.placeholder(span),
            }
        }
        NodeKind::Record => record(ds, node),
        NodeKind::Block => block(ds, node),
        NodeKind::Tuple => {
            let kids = ds.kids(node);
            let (_, ctor) = ds.tuple_def(kids.len(), span);
            let mut seq: Vec<Task> = kids.iter().map(|&k| Task::Expr(k)).collect();
            seq.push(Task::Node {
                kind: Kind::Construct,
                payload: ctor.raw(),
                span,
                children: kids.len(),
            });
            ds.push_seq(seq);
        }
        NodeKind::Lambda => lambda(ds, node),
        NodeKind::Match => match_expr(ds, node),
        NodeKind::Select => {
            ds.unsupported(span, "a `select` expression", "18");
            ds.placeholder(span);
        }
        NodeKind::If => if_expr(ds, node),
        NodeKind::For => for_expr(ds, node),
        NodeKind::With => with_expr(ds, node),
        NodeKind::Write => {
            let kids = ds.kids(node);
            let mut seq: Vec<Task> = kids.iter().map(|&k| Task::Expr(k)).collect();
            seq.push(Task::Node {
                kind: Kind::Assign,
                payload: 0,
                span,
                children: 2,
            });
            ds.push_seq(seq);
        }
        _ => {
            ds.bug(
                "an expression of an unknown kind reached desugaring",
                "the parser builds no such expression",
            );
            ds.placeholder(span);
        }
    }
}

/// Lifts a lambda `fn p1 p2 -> body` into a synthetic `DefKind::Fn` with `Declared::Inferred`
/// effects and emits `Kind::Local(cap)...` followed by `Kind::Closure`.
///
/// Explicit parameters occupy local slots `0..p`; captured outer locals occupy `p..p+c` (remapped
/// in a single linear pass after desugaring the lambda body).
fn lambda(ds: &mut Ds<'_>, node: usize) {
    let span = ds.span(node);
    let kids = ds.kids(node);
    let Some((&body_expr, rest)) = kids.split_last() else {
        ds.placeholder(span);
        return;
    };
    let param_nodes: Vec<usize> = rest
        .iter()
        .copied()
        .filter(|&k| ds.kind(k) == NodeKind::LParam)
        .collect();

    let saved_body = std::mem::take(&mut ds.body);
    let saved_tasks = std::mem::take(&mut ds.tasks);

    ds.body = Body::default();
    ds.body.module = ds.module.0;
    ds.capture_frames.push(crate::CaptureFrame::default());
    let mut fn_params = Vec::with_capacity(param_nodes.len());
    for lp in param_nodes {
        let lp_kids = ds.kids(lp);
        let lp_span = ds.span(lp);
        let mut p_name = "_".to_string();
        let mut p_ty = None;
        let mut bound = false;
        for k in lp_kids {
            match ds.kind(k) {
                NodeKind::Bind => {
                    p_name = ds.text(k).to_string();
                    if let Res::Local(local) = ds.res_of(k) {
                        ds.bind_local(local, &p_name);
                        bound = true;
                    }
                }
                NodeKind::Ann => {
                    if let Some(ty_node) = ds.kids(k).first().copied() {
                        p_ty = translate(ds, ty_node);
                    }
                }
                _ => {}
            }
        }
        if !bound {
            ds.new_local(&p_name);
        }
        fn_params.push(iona_core::Named {
            name: p_name,
            ty: p_ty,
            span: lp_span,
            qual: iona_core::BoundaryQual::None,
            hidden: None,
        });
    }
    let explicit_count = fn_params.len() as u32;

    ds.tasks.push(Task::Expr(body_expr));
    run(ds);
    let frame = ds.capture_frames.pop().expect("capture frame exists");
    let mut lambda_body = std::mem::replace(&mut ds.body, saved_body);
    ds.tasks = saved_tasks;

    // Move captured locals into contiguous parameter slots `explicit_count..explicit_count+c`
    // in a single linear pass so `param_count = explicit_count + captures.len()`.
    let cap_count = frame.captures.len() as u32;
    let total_params = explicit_count + cap_count;
    if cap_count > 0 {
        let nlocals = lambda_body.local_names.len();
        let mut perm: Vec<u32> = vec![u32::MAX; nlocals];
        for (i, slot) in perm.iter_mut().enumerate().take(explicit_count as usize) {
            *slot = i as u32;
        }
        for (idx, &(_, inner_core)) in frame.captures.iter().enumerate() {
            perm[inner_core as usize] = explicit_count + idx as u32;
        }
        let mut next = total_params;
        for slot in &mut perm {
            if *slot == u32::MAX {
                *slot = next;
                next += 1;
            }
        }
        let old_names = std::mem::take(&mut lambda_body.local_names);
        let mut new_names = vec![String::new(); old_names.len()];
        for (old, name) in old_names.into_iter().enumerate() {
            new_names[perm[old] as usize] = name;
        }
        lambda_body.local_names = new_names;
        for i in 0..lambda_body.len() {
            match lambda_body.kind[i] {
                Kind::Local | Kind::PVar | Kind::For => {
                    let old = lambda_body.payload[i] as usize;
                    if old < perm.len() {
                        lambda_body.payload[i] = perm[old];
                    }
                }
                Kind::Let | Kind::Arm => {
                    let off = lambda_body.payload[i] as usize;
                    if off < lambda_body.extra.len() {
                        let count = lambda_body.extra[off] as usize;
                        for j in 0..count {
                            let idx = off + 1 + j;
                            if idx < lambda_body.extra.len() {
                                let old = lambda_body.extra[idx] as usize;
                                if old < perm.len() {
                                    lambda_body.extra[idx] = perm[old];
                                }
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    lambda_body.param_count = total_params;
    lambda_body.local_count = lambda_body.local_names.len() as u32;

    for cap_idx in 0..frame.captures.len() {
        fn_params.push(iona_core::Named {
            name: format!("cap_{cap_idx}"),
            ty: None,
            span,
            qual: iona_core::BoundaryQual::None,
            hidden: None,
        });
    }

    let closure_id = DefId::new(ds.program.defs.len());
    ds.program.defs.push(iona_core::Def {
        name: format!("$closure_{}", closure_id.index()),
        span,
        kind: DefKind::Fn {
            params: fn_params.into(),
            ret: None,
            ret_span: span,
            body: Some(Box::new(lambda_body)),
        },
        params: Vec::new(),
        test_only: false,
        owner: Some(iona_core::Owner::Closure {
            parent: DefId::new(0),
        }),
        bounds: Vec::new(),
        cap_bounds: Vec::new(),
        effects: iona_core::Effects {
            declared: iona_core::Declared::Inferred,
            row: iona_core::EffectRow::default(),
        },
        partial: false,
    });

    for &(outer_cap, _) in &frame.captures {
        ds.push_node(Kind::Local, outer_cap, span, 0);
    }
    ds.push_node(Kind::Closure, closure_id.raw(), span, frame.captures.len());
}

impl Ds<'_> {
    /// The core constructors a shared name denotes, in binding order, as a list in the extra
    /// entries. `None` when one of them is generic, which is not supported yet.
    fn choice_list(&mut self, index: u32, span: Span) -> Option<u32> {
        let res = self.res;
        let mut cores = Vec::new();
        for &def in res.candidates_of(index) {
            match self.core_of(def) {
                Some(core) => cores.push(core.raw()),
                None => {
                    self.unsupported(span, "a generic constructor", "14");
                    return None;
                }
            }
        }
        Some(self.push_list(&cores))
    }
}

/// The candidate set of a path's last name, when constructors share that name.
fn shared_name(ds: &Ds<'_>, path: usize) -> Option<u32> {
    let last = ds
        .kids(path)
        .into_iter()
        .rev()
        .find(|&k| ds.kind(k) == NodeKind::Name)?;
    match ds.res_of(last) {
        Res::Candidates(index) => Some(index),
        _ => None,
    }
}

/// Where each written field of a constructor goes. `filled` holds, for each declared slot, the
/// written field that fills it; `slot_of` holds, for each written field, the slot it names.
pub(super) struct FieldSlots {
    pub filled: Vec<Option<usize>>,
    pub slot_of: Vec<Option<usize>>,
}

/// Matches the written fields of a record literal or pattern against the constructor's declared
/// fields. `names` gives each written field's name node, `None` for a field with no name. An
/// unknown, a repeated or a missing field is reported here, the one way for both forms; `what`
/// names the form in the missing-field label, and `span` is the whole form.
pub(super) fn field_slots(
    ds: &mut Ds<'_>,
    ctor: DefId,
    names: &[Option<usize>],
    what: &str,
    span: Span,
) -> FieldSlots {
    let (count, index) = match &ds.program.defs[ctor.index()].kind {
        DefKind::Ctor {
            fields,
            field_index,
            ..
        } => (fields.len(), field_index.clone()),
        _ => (0, Default::default()),
    };
    let mut filled: Vec<Option<usize>> = vec![None; count];
    let mut slot_of = Vec::with_capacity(names.len());
    for (w, name) in names.iter().enumerate() {
        let Some(name) = *name else {
            slot_of.push(None);
            continue;
        };
        let text = ds.text(name);
        let at = ds.span(name);
        let slot = ds
            .program
            .find_symbol(text)
            .and_then(|symbol| index.get(&symbol))
            .map(|&i| i as usize);
        match slot {
            None => {
                ds.diags.push(
                    Diagnostic::new(
                        Code::UnknownName,
                        format!("this constructor has no field named `{text}`"),
                    )
                    .with_primary(at, "not a field of this constructor"),
                );
                slot_of.push(None);
            }
            Some(i) if filled[i].is_some() => {
                ds.diags.push(
                    Diagnostic::new(
                        Code::DuplicateName,
                        format!("field `{text}` is named twice"),
                    )
                    .with_primary(at, "named again here"),
                );
                slot_of.push(None);
            }
            Some(i) => {
                filled[i] = Some(w);
                slot_of.push(Some(i));
            }
        }
    }
    if let Some(missing) = filled.iter().position(Option::is_none) {
        let name = match &ds.program.defs[ctor.index()].kind {
            DefKind::Ctor { fields, .. } => fields[missing].name.clone(),
            _ => String::new(),
        };
        ds.diags.push(
            Diagnostic::new(
                Code::MissingField,
                format!("the field `{name}` is not named"),
            )
            .with_primary(span, format!("this {what} leaves a field out")),
        );
    }
    FieldSlots { filled, slot_of }
}

/// Splits a path into its head and the names read from the head's value.
fn path_info(ds: &Ds<'_>, path: usize) -> PathInfo {
    let generic = ds.has_child(path, NodeKind::TypeArgs);
    let names: Vec<usize> = ds
        .kids(path)
        .into_iter()
        .filter(|&k| ds.kind(k) == NodeKind::Name)
        .collect();
    let mut head = Head::Nothing;
    let mut at = names.len();
    for (i, &name) in names.iter().enumerate() {
        match ds.res_of(name) {
            Res::Local(local) if i == 0 => {
                head = Head::Local(local);
                at = 0;
                break;
            }
            Res::Def(def) => match ds.rdef_kind(def) {
                // A module, a type, a trait or a resource qualifies the name after it.
                RKind::Module
                | RKind::Type
                | RKind::DistinctType
                | RKind::Resource
                | RKind::Trait => continue,
                _ => {
                    head = Head::Def(def);
                    at = i;
                    break;
                }
            },
            Res::Candidates(index) => {
                head = Head::Cands(index);
                at = i;
                break;
            }
            _ => {
                at = i;
                break;
            }
        }
    }
    let members = names.get(at + 1..).unwrap_or(&[]).to_vec();
    PathInfo {
        head,
        members,
        generic,
    }
}
