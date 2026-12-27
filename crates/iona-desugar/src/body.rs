//! Bodies: expressions, blocks, patterns, and the sugar that becomes calls and matches.
//!
//! Each parse node is expanded once, by a task. An expansion either emits its node directly, or
//! pushes the tasks of its operands in evaluation order followed by a task that emits the node
//! over them. A node's subtree in the core is the run of nodes just before it, so a task only
//! needs the number of its operands: the operands are the subtrees that end where it starts
//! ([`Ds::subtree_start`]). Nothing is copied and nothing is reordered.

use iona_base::{Code, Diagnostic, Span};
use iona_core::call;
use iona_core::{Body, DefId, DefKind, Kind, NO_CANDIDATE, PIPED_SEQ, Primitive, SymbolId, TypeId};
use iona_resolve::{DefId as RDefId, DefKind as RKind, LocalId as RLocal, Res};
use iona_syntax::{NodeKind, TokenKind};

use crate::Ds;
use crate::types::translate;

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
    /// Emit a pipe stage whose name may be a method, over its last `children` subtrees.
    Pipe {
        symbol: SymbolId,
        candidate: u32,
        span: Span,
        children: usize,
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
            Task::Pipe {
                symbol,
                candidate,
                span,
                children,
            } => {
                // Two entries, the symbol then the candidate, at an offset of the extra entries.
                let offset = ds.body.extra.len() as u32;
                ds.body.extra.push(symbol.raw());
                ds.body.extra.push(candidate);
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
            DefKind::Data { .. } => {
                self.bug(
                    "a value names a data type",
                    "resolution gives a type's name only in type positions",
                );
                None
            }
        }
    }

    /// The core definition of a primitive operator, created the first time it is used.
    fn prim(&mut self, prim: Primitive, span: Span) -> DefId {
        if let Some(&def) = self.prims.get(&prim) {
            return def;
        }
        let k = self.k();
        let row = prim.row();
        let params: Vec<iona_core::Named> = row
            .params
            .iter()
            .enumerate()
            .map(|(i, scalar)| {
                let ty = match scalar {
                    iona_core::Scalar::Int => k.int,
                    iona_core::Scalar::Bool => k.boolean,
                };
                crate::Ds::named(if i == 0 { "a" } else { "b" }, Some(ty), span)
            })
            .collect();
        let ret = match row.ret {
            iona_core::Scalar::Int => k.int,
            iona_core::Scalar::Bool => k.boolean,
        };
        let def = self.new_def(
            row.name,
            span,
            DefKind::Intrinsic {
                prim: Some(prim),
                params: params.into(),
                ret: Some(ret),
                ret_span: span,
            },
        );
        self.prims.insert(prim, def);
        def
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
        NodeKind::Str => {
            ds.unsupported(span, "a string", "14 and 15a");
            ds.placeholder(span);
        }
        NodeKind::Path => path_value(ds, node),
        NodeKind::App => app(ds, node),
        NodeKind::Access => access(ds, node),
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
            ds.unsupported(span, "`?`", "14");
            ds.placeholder(span);
        }
        NodeKind::Record => record(ds, node),
        NodeKind::Block => block(ds, node),
        NodeKind::Tuple => {
            ds.unsupported(span, "a tuple", "14");
            ds.placeholder(span);
        }
        NodeKind::Lambda => {
            ds.unsupported(span, "a lambda", "10f");
            ds.placeholder(span);
        }
        NodeKind::Speculate => {
            ds.unsupported(span, "`speculate`", "10f");
            ds.placeholder(span);
        }
        NodeKind::Match => match_expr(ds, node),
        NodeKind::If => if_expr(ds, node),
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
                // A module or a type qualifies the name after it.
                RKind::Module | RKind::Type | RKind::DistinctType => continue,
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

/// A path read as a value: its head, then a field or method read for each name after it.
fn path_value(ds: &mut Ds<'_>, path: usize) {
    let info = path_info(ds, path);
    let span = ds.span(path);
    if info.generic {
        ds.unsupported(span, "a generic value", "14");
        ds.placeholder(span);
        return;
    }
    match info.head {
        Head::Local(local) => match ds.local_of(local) {
            Some(core) => ds.push_node(Kind::Local, core, span, 0),
            None => ds.placeholder(span),
        },
        Head::Def(def) => match ds.callee(def, span) {
            Some(Callee::Fun(f)) => {
                if ds.arity_check(f, 0, span) {
                    ds.frame_check(0, span);
                }
                ds.push_node(Kind::Call, f.raw(), span, 0);
            }
            Some(Callee::Ctor(c)) => {
                ds.arity_check(c, 0, span);
                ds.push_node(Kind::Construct, c.raw(), span, 0);
            }
            None => ds.placeholder(span),
        },
        Head::Cands(index) => match ds.choice_list(index, span) {
            Some(offset) => ds.push_node(Kind::CtorChoice, offset, span, 0),
            None => ds.placeholder(span),
        },
        Head::Nothing => {
            ds.bug(
                "a value path has no head",
                "resolution reports every unknown name",
            );
            ds.placeholder(span);
        }
    }
    for member in info.members {
        let name_span = ds.span(member);
        let symbol = ds.symbol(ds.text(member));
        ds.push_node(Kind::Member, symbol.raw(), name_span, 1);
    }
}

/// A call `f args`, a constructor application, or a method call `x.name args`.
fn app(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let Some((&callee, args)) = kids.split_first() else {
        return;
    };
    let span = ds.span(node);
    let arg_tasks: Vec<Task> = args.iter().map(|&a| Task::Expr(a)).collect();
    match ds.kind(callee) {
        NodeKind::Path => {
            let info = path_info(ds, callee);
            let callee_span = ds.span(callee);
            if info.generic {
                ds.unsupported(callee_span, "a generic function", "14");
                ds.placeholder(span);
                return;
            }
            match info.head {
                Head::Local(local) => {
                    if info.members.is_empty() {
                        ds.unsupported(callee_span, "calling a function value", "10f");
                        ds.placeholder(span);
                        return;
                    }
                    match ds.local_of(local) {
                        Some(core) => ds.push_node(Kind::Local, core, callee_span, 0),
                        None => {
                            ds.placeholder(span);
                            return;
                        }
                    }
                    let (last, middle) = info.members.split_last().expect("members are not empty");
                    emit_members(ds, middle);
                    method(ds, *last, arg_tasks, span);
                }
                Head::Def(def) => {
                    let Some(callee) = ds.callee(def, callee_span) else {
                        ds.placeholder(span);
                        return;
                    };
                    let (target, kind) = match callee {
                        Callee::Fun(f) => (f, Kind::Call),
                        Callee::Ctor(c) => (c, Kind::Construct),
                    };
                    if info.members.is_empty() {
                        let kept = if passes_no_argument(ds, Some(ds.arity_of(target)), args) {
                            &[]
                        } else {
                            args
                        };
                        if ds.arity_check(target, kept.len(), span) && kind == Kind::Call {
                            ds.frame_check(kept.len(), span);
                        }
                        let mut seq: Vec<Task> = kept.iter().map(|&a| Task::Expr(a)).collect();
                        seq.push(Task::Node {
                            kind,
                            payload: target.raw(),
                            span,
                            children: kept.len(),
                        });
                        ds.push_seq(seq);
                    } else {
                        ds.arity_check(target, 0, callee_span);
                        ds.push_node(kind, target.raw(), callee_span, 0);
                        let (last, middle) =
                            info.members.split_last().expect("members are not empty");
                        emit_members(ds, middle);
                        method(ds, *last, arg_tasks, span);
                    }
                }
                Head::Cands(index) => {
                    let Some(offset) = ds.choice_list(index, callee_span) else {
                        ds.placeholder(span);
                        return;
                    };
                    if info.members.is_empty() {
                        let kept = if passes_no_argument(ds, choice_arity(ds, index), args) {
                            &[]
                        } else {
                            args
                        };
                        let mut seq: Vec<Task> = kept.iter().map(|&a| Task::Expr(a)).collect();
                        seq.push(Task::Node {
                            kind: Kind::CtorChoice,
                            payload: offset,
                            span,
                            children: kept.len(),
                        });
                        ds.push_seq(seq);
                    } else {
                        ds.push_node(Kind::CtorChoice, offset, callee_span, 0);
                        let (last, middle) =
                            info.members.split_last().expect("members are not empty");
                        emit_members(ds, middle);
                        method(ds, *last, arg_tasks, span);
                    }
                }
                Head::Nothing => {
                    ds.bug(
                        "a call has no callee",
                        "resolution reports every unknown name",
                    );
                    ds.placeholder(span);
                }
            }
        }
        NodeKind::Access => {
            let access_kids = ds.kids(callee);
            let Some(&base) = access_kids.first() else {
                return;
            };
            let Some(&name) = access_kids.iter().find(|&&k| ds.kind(k) == NodeKind::Name) else {
                return;
            };
            if ds.has_child(callee, NodeKind::TypeArgs) {
                let at = ds.span(callee);
                ds.unsupported(at, "a generic method", "14");
                ds.placeholder(span);
                return;
            }
            let mut seq = vec![Task::Expr(base)];
            seq.extend(arg_tasks);
            let symbol = ds.symbol(ds.text(name));
            seq.push(Task::Node {
                kind: Kind::Method,
                payload: symbol.raw(),
                span,
                children: 1 + args.len(),
            });
            ds.push_seq(seq);
        }
        _ => {
            ds.unsupported(span, "applying a value that is not a function name", "10f");
            ds.placeholder(span);
        }
    }
}

/// Emits a field or method read for each name, over the value before it.
fn emit_members(ds: &mut Ds<'_>, names: &[usize]) {
    for &name in names {
        let span = ds.span(name);
        let symbol = ds.symbol(ds.text(name));
        ds.push_node(Kind::Member, symbol.raw(), span, 1);
    }
}

/// Queues a method call over the receiver already emitted: the arguments, then the call.
fn method(ds: &mut Ds<'_>, name: usize, args: Vec<Task>, span: Span) {
    let count = args.len();
    let symbol = ds.symbol(ds.text(name));
    let mut seq = args;
    seq.push(Task::Node {
        kind: Kind::Method,
        payload: symbol.raw(),
        span,
        children: 1 + count,
    });
    ds.push_seq(seq);
}

/// `base.name`, a field or method read without arguments.
fn access(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some(&base) = kids.first() else { return };
    let Some(&name) = kids.iter().find(|&&k| ds.kind(k) == NodeKind::Name) else {
        return;
    };
    if ds.has_child(node, NodeKind::TypeArgs) {
        ds.unsupported(span, "a generic method", "14");
        ds.placeholder(span);
        return;
    }
    let symbol = ds.symbol(ds.text(name));
    let name_span = ds.span(name);
    ds.push_seq(vec![
        Task::Expr(base),
        Task::Node {
            kind: Kind::Member,
            payload: symbol.raw(),
            span: name_span,
            children: 1,
        },
    ]);
}

/// Binary operators: integer intrinsics, and the boolean ones as matches.
fn binary(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let (&[left, right], op) = (kids.as_slice(), ds.token_kind(node)) else {
        ds.bug(
            "a binary operator without two operands",
            "the parser builds two",
        );
        ds.placeholder(span);
        return;
    };
    match op {
        TokenKind::And => {
            let seq = ds.bool_match(
                span,
                vec![Task::Expr(left)],
                vec![Task::Expr(right)],
                vec![ds.bool_value(false, span)],
            );
            ds.push_seq(seq);
        }
        TokenKind::Or => {
            let seq = ds.bool_match(
                span,
                vec![Task::Expr(left)],
                vec![ds.bool_value(true, span)],
                vec![Task::Expr(right)],
            );
            ds.push_seq(seq);
        }
        TokenKind::EqEq
        | TokenKind::NotEq
        | TokenKind::Lt
        | TokenKind::Le
        | TokenKind::Gt
        | TokenKind::Ge => {
            // `a > b` is `not (a <= b)`, and so on: the operands keep their order.
            let (prim, negate) = match op {
                TokenKind::EqEq => (Primitive::Eq, false),
                TokenKind::NotEq => (Primitive::Eq, true),
                TokenKind::Lt => (Primitive::Lt, false),
                TokenKind::Le => (Primitive::Le, false),
                TokenKind::Gt => (Primitive::Le, true),
                _ => (Primitive::Lt, true),
            };
            let target = ds.prim(prim, span);
            let call = vec![
                Task::Expr(left),
                Task::Expr(right),
                Task::Node {
                    kind: Kind::Call,
                    payload: target.raw(),
                    span,
                    children: 2,
                },
            ];
            if negate {
                let seq = ds.bool_match(
                    span,
                    call,
                    vec![ds.bool_value(false, span)],
                    vec![ds.bool_value(true, span)],
                );
                ds.push_seq(seq);
            } else {
                ds.push_seq(call);
            }
        }
        TokenKind::Plus
        | TokenKind::Minus
        | TokenKind::Star
        | TokenKind::Slash
        | TokenKind::Percent => {
            let prim = match op {
                TokenKind::Plus => Primitive::Add,
                TokenKind::Minus => Primitive::Sub,
                TokenKind::Star => Primitive::Mul,
                TokenKind::Slash => Primitive::Div,
                _ => Primitive::Rem,
            };
            let target = ds.prim(prim, span);
            ds.push_seq(vec![
                Task::Expr(left),
                Task::Expr(right),
                Task::Node {
                    kind: Kind::Call,
                    payload: target.raw(),
                    span,
                    children: 2,
                },
            ]);
        }
        _ => {
            ds.bug(
                "a binary operator of an unknown kind",
                "the parser builds no such operator",
            );
            ds.placeholder(span);
        }
    }
}

/// Prefix minus: a negative literal, or the negation intrinsic.
fn neg(ds: &mut Ds<'_>, node: usize) {
    let span = ds.span(node);
    let Some(&operand) = ds.kids(node).first() else {
        return;
    };
    if ds.kind(operand) == NodeKind::Int {
        let value = ds.int_value(operand, true);
        ds.literal(value, span);
        return;
    }
    let target = ds.prim(Primitive::Neg, span);
    ds.push_seq(vec![
        Task::Expr(operand),
        Task::Node {
            kind: Kind::Call,
            payload: target.raw(),
            span,
            children: 1,
        },
    ]);
}

/// `lhs |> stage |> ...`: each stage calls its function, or its method, with the value so far.
fn pipe(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let Some((&first, stages)) = kids.split_first() else {
        return;
    };
    if stages.is_empty() {
        ds.push_seq(vec![Task::Expr(first)]);
        return;
    }
    let mut seq = Vec::new();
    for (k, &stage) in stages.iter().enumerate() {
        // Only the first stage's value is written here; later stages take the value before them.
        seq.extend(stage_tasks(ds, stage, (k == 0).then_some(first)));
    }
    ds.push_seq(seq);
}

/// What a pipe stage calls, decided once its name is resolved.
enum Stage {
    /// A function or constructor of known definition. `arity` is its number of parameters.
    Known {
        kind: Kind,
        callee: DefId,
        arity: usize,
    },
    /// A shared constructor name, whose candidates Infer chooses between. `arity` is the one all
    /// candidates share, when they share one.
    Choice { offset: u32, arity: Option<usize> },
    /// A name that may be a method of the value, which Infer decides: the candidate function, or
    /// [`NO_CANDIDATE`] when the name is only a method.
    Pipe { candidate: u32 },
}

/// The tasks of one pipe stage, over the value before it. `value` is the piped value when this is
/// the first stage: its expression is written here, so that the stage can pass it or drop it. A
/// later stage's value is on the stack already.
fn stage_tasks(ds: &mut Ds<'_>, node: usize, value: Option<usize>) -> Vec<Task> {
    let mut stage = node;
    if ds.kind(stage) == NodeKind::Try {
        let span = ds.span(stage);
        ds.unsupported(span, "`?` after a pipe stage", "14");
        match ds.kids(stage).first() {
            Some(&inner) => stage = inner,
            None => return Vec::new(),
        }
    }
    let kids = ds.kids(stage);
    let Some((&path, args)) = kids.split_first() else {
        return Vec::new();
    };
    let span = ds.span(stage);
    let info = path_info(ds, path);
    let names: Vec<usize> = ds
        .kids(path)
        .into_iter()
        .filter(|&k| ds.kind(k) == NodeKind::Name)
        .collect();
    let Some(&last) = names.last() else {
        return Vec::new();
    };
    let text = ds.text(last);
    let name_span = ds.span(last);
    let symbol = ds.symbol(text);
    let stage_target = if info.generic {
        ds.unsupported(span, "a generic function", "14");
        Stage::Pipe {
            candidate: NO_CANDIDATE,
        }
    } else if let Head::Cands(index) = info.head
        && info.members.is_empty()
    {
        match ds.choice_list(index, span) {
            Some(offset) => Stage::Choice {
                offset,
                arity: choice_arity(ds, index),
            },
            None => Stage::Pipe {
                candidate: NO_CANDIDATE,
            },
        }
    } else {
        let bare = names.len() == 1;
        let resolved = match info.head {
            Head::Def(def) if info.members.is_empty() => Some(def),
            _ if bare => match ds.res_of(last) {
                Res::Def(def) => Some(def),
                _ => None,
            },
            _ => None,
        };
        match resolved {
            Some(def)
                if bare && ds.rdef_kind(def) == RKind::Function && ds.is_method_name(text) =>
            {
                let candidate = match ds.core_of(def) {
                    Some(core) => core.raw(),
                    None => NO_CANDIDATE,
                };
                Stage::Pipe { candidate }
            }
            Some(def) => match ds.callee(def, name_span) {
                Some(Callee::Fun(f)) => Stage::Known {
                    kind: Kind::Call,
                    callee: f,
                    arity: ds.arity_of(f),
                },
                Some(Callee::Ctor(c)) => Stage::Known {
                    kind: Kind::Construct,
                    callee: c,
                    arity: ds.arity_of(c),
                },
                None => Stage::Pipe {
                    candidate: NO_CANDIDATE,
                },
            },
            None => {
                if bare {
                    if matches!(ds.res_of(last), Res::Local(_)) {
                        ds.unsupported(name_span, "piping into a function value", "10f");
                    } else if !ds.is_method_name(text) {
                        ds.diags.push(
                            Diagnostic::new(
                                Code::UnknownName,
                                format!("cannot find a function or method named `{text}`"),
                            )
                            .with_primary(name_span, "not found in this scope"),
                        );
                    }
                } else {
                    ds.diags.push(
                        Diagnostic::new(
                            Code::UnknownName,
                            format!("`{text}` is not a function in a pipe"),
                        )
                        .with_primary(name_span, "a qualified name in a pipe must name a function"),
                    );
                }
                Stage::Pipe {
                    candidate: NO_CANDIDATE,
                }
            }
        }
    };
    let rule_arity = match stage_target {
        Stage::Known { arity, .. } => Some(arity),
        Stage::Choice { arity, .. } => arity,
        Stage::Pipe { .. } => None,
    };
    // A callee with no parameters takes no argument. A piped value that is its only input is
    // evaluated before the call, as a `seq` does, and is passed on only if it is `()`: infer
    // checks the type of that first expression.
    let sequenced = rule_arity == Some(0) && args.is_empty();
    let mut seq = Vec::new();
    if let Some(value) = value {
        seq.push(Task::Expr(value));
    }
    seq.extend(args.iter().map(|&a| Task::Expr(a)));
    // The value is on the stack unless the stage took none: a later stage always has one.
    let children = if sequenced { 0 } else { args.len() + 1 };
    match stage_target {
        Stage::Known { kind, callee, .. } => {
            if kind == Kind::Call {
                if ds.arity_check(callee, children, span) {
                    ds.frame_check(children, span);
                }
            } else {
                ds.arity_check(callee, children, span);
            }
            seq.push(Task::Node {
                kind,
                payload: callee.raw(),
                span,
                children,
            });
        }
        Stage::Choice { offset, .. } => seq.push(Task::Node {
            kind: Kind::CtorChoice,
            payload: offset,
            span,
            children,
        }),
        Stage::Pipe { candidate } => seq.push(Task::Pipe {
            symbol,
            candidate,
            span,
            children,
        }),
    }
    if sequenced {
        seq.push(Task::Node {
            kind: Kind::Seq,
            payload: if value.is_some() { PIPED_SEQ } else { 0 },
            span,
            children: 2,
        });
    }
    seq
}

/// The one rule for `()`, decided here and nowhere else: a function or constructor with no
/// parameters, given the single argument `()`, is called with no argument. `arity` is the
/// callee's number of parameters, or `None` when it is not known. `args` are the argument nodes in
/// order, the piped value first.
fn passes_no_argument(ds: &Ds<'_>, arity: Option<usize>, args: &[usize]) -> bool {
    arity == Some(0) && matches!(args, [only] if ds.kind(*only) == NodeKind::Unit)
}

/// The arity all candidates of a shared constructor name have, or `None` when they differ.
fn choice_arity(ds: &Ds<'_>, index: u32) -> Option<usize> {
    let mut arities = ds
        .res
        .candidates_of(index)
        .iter()
        .map(|&def| ds.core_of(def).map(|core| ds.arity_of(core)));
    let first = arities.next()??;
    arities.all(|a| a == Some(first)).then_some(first)
}

/// `Name { field = value, ... }`: a constructor over its fields in declared order. Values are
/// evaluated in the order written; when that differs from the declared order, each is bound to
/// a temporary first.
fn record(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some((&path, inits)) = kids.split_first() else {
        return;
    };
    let info = path_info(ds, path);
    if shared_name(ds, path).is_some() {
        ds.unsupported(
            ds.span(path),
            "a record literal of a constructor name that several types share",
            "14",
        );
        ds.placeholder(span);
        return;
    }
    let ctor = match info.head {
        Head::Def(def) if info.members.is_empty() => match ds.callee(def, ds.span(path)) {
            Some(Callee::Ctor(c)) => Some(c),
            Some(Callee::Fun(_)) => {
                ds.diags.push(
                    Diagnostic::new(Code::UnknownName, "a function is not a constructor")
                        .with_primary(ds.span(path), "a record literal names a constructor"),
                );
                None
            }
            None => None,
        },
        _ => None,
    };
    let Some(ctor) = ctor else {
        ds.placeholder(span);
        return;
    };
    let (count, index) = match &ds.program.defs[ctor.index()].kind {
        DefKind::Ctor {
            fields,
            field_index,
            ..
        } => (fields.len(), field_index.clone()),
        _ => (0, Default::default()),
    };
    // The written fields: the declared slot each names, and the slots filled.
    let mut slots: Vec<Option<usize>> = vec![None; count];
    let mut written_slot: Vec<Option<usize>> = Vec::with_capacity(inits.len());
    let mut values: Vec<usize> = Vec::with_capacity(inits.len());
    for (w, &init) in inits.iter().enumerate() {
        let init_kids = ds.kids(init);
        let name = init_kids
            .iter()
            .copied()
            .find(|&k| ds.kind(k) == NodeKind::Name);
        let value = init_kids.last().copied();
        let (Some(name), Some(value)) = (name, value) else {
            written_slot.push(None);
            values.push(value.unwrap_or(init));
            continue;
        };
        values.push(value);
        let text = ds.text(name);
        match index.get(text).map(|&i| i as usize) {
            None => {
                let at = ds.span(name);
                ds.diags.push(
                    Diagnostic::new(
                        Code::UnknownName,
                        format!("this constructor has no field named `{text}`"),
                    )
                    .with_primary(at, "not a field of this constructor"),
                );
                written_slot.push(None);
            }
            Some(i) if slots[i].is_some() => {
                let at = ds.span(name);
                ds.diags.push(
                    Diagnostic::new(
                        Code::DuplicateName,
                        format!("field `{text}` is given twice"),
                    )
                    .with_primary(at, "given again here"),
                );
                written_slot.push(None);
            }
            Some(i) => {
                slots[i] = Some(w);
                written_slot.push(Some(i));
            }
        }
    }
    if let Some(missing) = slots.iter().position(Option::is_none) {
        let name = match &ds.program.defs[ctor.index()].kind {
            DefKind::Ctor { fields, .. } => fields[missing].name.clone(),
            _ => String::new(),
        };
        ds.diags.push(
            Diagnostic::new(
                Code::MissingField,
                format!("the field `{name}` is not given"),
            )
            .with_primary(span, "this record literal leaves a field out"),
        );
    }
    let in_order =
        inits.len() == count && written_slot.iter().enumerate().all(|(w, s)| *s == Some(w));
    if in_order {
        let mut seq: Vec<Task> = values.iter().map(|&v| Task::Expr(v)).collect();
        seq.push(Task::Node {
            kind: Kind::Construct,
            payload: ctor.raw(),
            span,
            children: count,
        });
        ds.push_seq(seq);
        return;
    }
    // Bind each value to a temporary, in the order written.
    let mut seq = Vec::new();
    let mut closes = Vec::new();
    let mut temporary: Vec<u32> = Vec::with_capacity(values.len());
    for (w, &value) in values.iter().enumerate() {
        let init_span = ds.span(inits[w]);
        let temp = ds.new_local("");
        temporary.push(temp);
        seq.push(Task::Leaf {
            kind: Kind::LetIntro,
            payload: 0,
            span: init_span,
        });
        seq.push(Task::Expr(value));
        seq.push(Task::Leaf {
            kind: Kind::PVar,
            payload: temp,
            span: init_span,
        });
        closes.push(Task::Scoped {
            kind: Kind::Let,
            span: init_span,
            children: 4,
            pattern: 2,
        });
    }
    let unit = ds.k().unit_ctor;
    for slot in &slots {
        match slot {
            Some(w) => seq.push(Task::Leaf {
                kind: Kind::Local,
                payload: temporary[*w],
                span,
            }),
            None => seq.push(Task::Leaf {
                kind: Kind::Construct,
                payload: unit.raw(),
                span,
            }),
        }
    }
    seq.push(Task::Node {
        kind: Kind::Construct,
        payload: ctor.raw(),
        span,
        children: count,
    });
    closes.reverse();
    seq.extend(closes);
    ds.push_seq(seq);
}

/// A block: `let` items bind their pattern over the rest, and an expression item before more
/// items is a sequence.
fn block(ds: &mut Ds<'_>, node: usize) {
    let items = ds.kids(node);
    let count = items.len();
    if count == 0 {
        ds.bug("an empty block", "the parser requires an item in a block");
        let span = ds.span(node);
        ds.placeholder(span);
        return;
    }
    let mut seq = Vec::new();
    let mut closes = Vec::new();
    for (j, &item) in items.iter().enumerate() {
        let last = j + 1 == count;
        let span = ds.span(item);
        if ds.kind(item) == NodeKind::Let {
            seq.extend(let_head(ds, item));
            if last {
                // A block whose last item is a `let` has the value `()`.
                seq.push(Task::Leaf {
                    kind: Kind::Construct,
                    payload: ds.k().unit_ctor.raw(),
                    span,
                });
            }
            closes.push(Task::Scoped {
                kind: Kind::Let,
                span,
                children: 4,
                pattern: 2,
            });
        } else if last {
            seq.push(Task::Expr(item));
        } else {
            seq.push(Task::Expr(item));
            closes.push(Task::Node {
                kind: Kind::Seq,
                payload: 0,
                span,
                children: 2,
            });
        }
    }
    closes.reverse();
    seq.extend(closes);
    ds.push_seq(seq);
}

/// The tasks that open a `let`: its marker, its value, and its pattern.
fn let_head(ds: &mut Ds<'_>, item: usize) -> Vec<Task> {
    let kids = ds.kids(item);
    let span = ds.span(item);
    let (Some(&pattern), Some(&value)) = (kids.get(1), kids.last()) else {
        return Vec::new();
    };
    // Whether the pattern can fail is decided by inference's exhaustiveness check, which has the
    // types of the constructors it names.
    let mut ann = None;
    if kids.len() == 4 {
        let annotation = kids[2];
        let ty_node = ds.kids(annotation).first().copied();
        if ds.kind(pattern) == NodeKind::Bind {
            ann = ty_node.and_then(|t| translate(ds, t));
        } else {
            let at = ds.span(annotation);
            ds.unsupported(
                at,
                "a type annotation on a pattern that is not a name",
                "14",
            );
        }
    }
    vec![
        Task::Leaf {
            kind: Kind::LetIntro,
            payload: 0,
            span,
        },
        Task::Expr(value),
        Task::Pat(pattern, ann),
    ]
}

/// A `match` expression: the scrutinee, then each arm over its pattern and body.
fn match_expr(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some((&scrutinee, arms)) = kids.get(1..).and_then(|rest| rest.split_first()) else {
        return;
    };
    let mut seq = vec![Task::Expr(scrutinee)];
    let mut count = 0usize;
    for &arm in arms {
        if ds.kind(arm) != NodeKind::Arm {
            continue;
        }
        count += 1;
        let parts = ds.kids(arm);
        let arm_span = ds.span(arm);
        let (Some(&pattern), Some(&body)) = (parts.get(1), parts.get(2)) else {
            continue;
        };
        seq.push(Task::Leaf {
            kind: Kind::ArmIntro,
            payload: 0,
            span: arm_span,
        });
        seq.push(Task::Pat(pattern, None));
        seq.push(Task::Expr(body));
        seq.push(Task::Scoped {
            kind: Kind::Arm,
            span: arm_span,
            children: 3,
            pattern: 1,
        });
    }
    seq.push(Task::Node {
        kind: Kind::Match,
        payload: count as u32,
        span,
        children: 1 + count,
    });
    ds.push_seq(seq);
}

/// `if c { a } else { b }`: a match on `c`. Without `else`, the second branch is `()`.
fn if_expr(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let (Some(&cond), Some(&then)) = (kids.get(1), kids.get(2)) else {
        return;
    };
    let on_false = match kids.get(3) {
        Some(&otherwise) => vec![Task::Expr(otherwise)],
        None => vec![Task::Leaf {
            kind: Kind::Construct,
            payload: ds.k().unit_ctor.raw(),
            span,
        }],
    };
    let seq = ds.bool_match(
        span,
        vec![Task::Expr(cond)],
        vec![Task::Expr(then)],
        on_false,
    );
    ds.push_seq(seq);
}

/// A pattern. A binder takes its annotation, when it has one.
fn pat(ds: &mut Ds<'_>, node: usize, ann: Option<TypeId>) {
    let span = ds.span(node);
    match ds.kind(node) {
        NodeKind::Wild => {
            let local = ds.new_local("_");
            push_pvar(ds, local, span, ann);
        }
        NodeKind::Bind => match ds.res_of(node) {
            Res::Local(local) => {
                let name = ds.text(node);
                let core = ds.bind_local(local, name);
                push_pvar(ds, core, span, ann);
            }
            _ => {
                ds.bug(
                    "a binder without a local",
                    "resolution declares every binder",
                );
                let local = ds.new_local("_");
                push_pvar(ds, local, span, None);
            }
        },
        NodeKind::Int => {
            let value = ds.int_value(node, false);
            push_plit(ds, value, span);
        }
        NodeKind::Neg => match ds.kids(node).first().copied() {
            Some(int) if ds.kind(int) == NodeKind::Int => {
                let value = ds.int_value(int, true);
                push_plit(ds, value, span);
            }
            _ => {
                ds.unsupported(span, "a negative float pattern", "14 and 15a");
                let local = ds.new_local("_");
                push_pvar(ds, local, span, None);
            }
        },
        NodeKind::Unit => {
            let ctor = ds.k().unit_ctor;
            ds.push_node(Kind::PCtor, ctor.raw(), span, 0);
        }
        NodeKind::PatCtor => pat_ctor(ds, node),
        NodeKind::PatRecord => pat_record(ds, node),
        NodeKind::Float | NodeKind::Str => {
            ds.unsupported(span, "a literal pattern of this type", "14 and 15a");
            let local = ds.new_local("_");
            push_pvar(ds, local, span, None);
        }
        NodeKind::PatTuple => {
            ds.unsupported(span, "a tuple pattern", "14");
            let local = ds.new_local("_");
            push_pvar(ds, local, span, None);
        }
        _ => {
            ds.bug(
                "a pattern of an unknown kind reached desugaring",
                "the parser builds no such pattern",
            );
            let local = ds.new_local("_");
            push_pvar(ds, local, span, None);
        }
    }
}

fn push_pvar(ds: &mut Ds<'_>, local: u32, span: Span, ann: Option<TypeId>) {
    let start = ds.body.len();
    let ty = ann.unwrap_or(ds.k().unknown);
    ds.body.push(Kind::PVar, local, span, ty, None, start);
}

fn push_plit(ds: &mut Ds<'_>, value: i64, span: Span) {
    let index = ds.body.literals.len() as u32;
    ds.body.literals.push(value);
    ds.push_node(Kind::PLit, index, span, 0);
}

/// A constructor pattern: its arguments in order.
fn pat_ctor(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some((&path, args)) = kids.split_first() else {
        return;
    };
    if let Some(index) = shared_name(ds, path) {
        match ds.choice_list(index, span) {
            Some(offset) => {
                let mut seq: Vec<Task> = args.iter().map(|&a| Task::Pat(a, None)).collect();
                seq.push(Task::Node {
                    kind: Kind::PCtorChoice,
                    payload: offset,
                    span,
                    children: args.len(),
                });
                ds.push_seq(seq);
            }
            None => {
                let local = ds.new_local("_");
                push_pvar(ds, local, span, None);
            }
        }
        return;
    }
    let Some(ctor) = named_ctor(ds, path) else {
        let local = ds.new_local("_");
        push_pvar(ds, local, span, None);
        return;
    };
    let expected = ds.arity_of(ctor);
    if expected != args.len() {
        let name = ds.program.defs[ctor.index()].name.clone();
        ds.diags.push(
            Diagnostic::new(
                Code::WrongArgumentCount,
                format!("`{name}` has {expected} fields, not {}", args.len()),
            )
            .with_primary(span, format!("matched with {} patterns", args.len())),
        );
    }
    let mut seq: Vec<Task> = args.iter().map(|&a| Task::Pat(a, None)).collect();
    seq.push(Task::Node {
        kind: Kind::PCtor,
        payload: ctor.raw(),
        span,
        children: args.len(),
    });
    ds.push_seq(seq);
}

/// A record pattern: its fields by name, in the declared order. Each field must be named once.
fn pat_record(ds: &mut Ds<'_>, node: usize) {
    let kids = ds.kids(node);
    let span = ds.span(node);
    let Some((&path, fields)) = kids.split_first() else {
        return;
    };
    if shared_name(ds, path).is_some() {
        ds.unsupported(
            span,
            "a record pattern of a constructor name that several types share",
            "14",
        );
        let local = ds.new_local("_");
        push_pvar(ds, local, span, None);
        return;
    }
    let Some(ctor) = named_ctor(ds, path) else {
        let local = ds.new_local("_");
        push_pvar(ds, local, span, None);
        return;
    };
    let (count, index) = match &ds.program.defs[ctor.index()].kind {
        DefKind::Ctor {
            fields,
            field_index,
            ..
        } => (fields.len(), field_index.clone()),
        _ => (0, Default::default()),
    };
    let mut slots: Vec<Option<usize>> = vec![None; count];
    for &field in fields {
        let parts = ds.kids(field);
        let (Some(&name), Some(&pattern)) = (
            parts.iter().find(|&&k| ds.kind(k) == NodeKind::Name),
            parts.last(),
        ) else {
            continue;
        };
        let text = ds.text(name);
        let at = ds.span(name);
        match index.get(text).map(|&i| i as usize) {
            None => ds.diags.push(
                Diagnostic::new(
                    Code::UnknownName,
                    format!("this constructor has no field named `{text}`"),
                )
                .with_primary(at, "not a field of this constructor"),
            ),
            Some(i) if slots[i].is_some() => ds.diags.push(
                Diagnostic::new(
                    Code::DuplicateName,
                    format!("field `{text}` is matched twice"),
                )
                .with_primary(at, "matched again here"),
            ),
            Some(i) => slots[i] = Some(pattern),
        }
    }
    let mut seq = Vec::with_capacity(count + 1);
    for slot in &slots {
        match slot {
            Some(pattern) => seq.push(Task::Pat(*pattern, None)),
            None => {
                let local = ds.new_local("_");
                seq.push(Task::Leaf {
                    kind: Kind::PVar,
                    payload: local,
                    span,
                });
            }
        }
    }
    if let Some(missing) = slots.iter().position(Option::is_none) {
        let name = match &ds.program.defs[ctor.index()].kind {
            DefKind::Ctor { fields, .. } => fields[missing].name.clone(),
            _ => String::new(),
        };
        ds.diags.push(
            Diagnostic::new(
                Code::MissingField,
                format!("the field `{name}` is not matched"),
            )
            .with_primary(span, "this record pattern leaves a field out"),
        );
    }
    seq.push(Task::Node {
        kind: Kind::PCtor,
        payload: ctor.raw(),
        span,
        children: count,
    });
    ds.push_seq(seq);
}

/// The constructor a pattern names, reporting a name that is not one. A name that is not in
/// scope is an error union's member, which needs the expected type: not supported yet.
fn named_ctor(ds: &mut Ds<'_>, path: usize) -> Option<DefId> {
    let last = ds
        .kids(path)
        .into_iter()
        .rev()
        .find(|&k| ds.kind(k) == NodeKind::Name)?;
    let span = ds.span(path);
    match ds.res_of(last) {
        Res::Def(def) => match ds.core_of(def) {
            Some(core) if matches!(ds.program.defs[core.index()].kind, DefKind::Ctor { .. }) => {
                Some(core)
            }
            Some(_) => {
                let text = ds.text(last);
                ds.diags.push(
                    Diagnostic::new(Code::UnknownName, format!("`{text}` is not a constructor"))
                        .with_primary(span, "a constructor is expected in a pattern"),
                );
                None
            }
            None => {
                ds.unsupported(span, "a pattern on a generic constructor", "14");
                None
            }
        },
        _ => {
            ds.unsupported(
                span,
                "a constructor of an error union, which needs its expected type,",
                "14",
            );
            None
        }
    }
}
