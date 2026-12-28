//! The body reader. Each function body is read with an explicit stack of tasks, so the depth of
//! the input never reaches the Rust stack. A task either expands into subtasks or finishes a node.
//! Children finish before their parent, and each finished node is appended to the body at once,
//! so the arrays come out in postorder with no reordering.
//!
//! The reader derives no type. It resolves names to ids, checks the syntax of each form and the
//! arity of each call and constructor, and writes what the textual form states: each path
//! occurrence's use mode, each binder's annotation, and each field read by its name, for
//! inference to resolve to a field index. Every node's type is left for `Infer`.
//!
//! A body with any error is not kept, so no later pass sees a body the reader could not make.

use std::collections::HashMap;

use iona_base::{Code, Diagnostic, Span};

use super::Names;
use super::items::Ctx;
use crate::call;
use crate::ids::{DefId, LocalId, TypeId};
use crate::program::{Body, DefKind, Kind, UseMode};
use crate::types::Ty;

/// The reader stopped for a file: a syntax error was reported, and nothing more of the file is
/// read.
#[derive(Debug)]
pub(super) struct Stop;

/// The state of a match while its arms are read one by one.
#[derive(Clone, Copy)]
pub(super) struct MatchState {
    pub sx: u32,
    pub start: usize,
    pub next: u32,
}

#[derive(Clone, Copy)]
pub(super) enum Task {
    /// Read the expression at a node.
    Expr(u32),
    /// Emits a sequence after both of its expressions.
    SeqEnd { start: usize, origin: Span },
    /// Emits an early exit after its value.
    ExitEnd { start: usize, origin: Span },
    /// Reads the pattern of a `let`, whose value is read.
    LetBind { pat: u32 },
    /// Emits a `let` after its body, and closes its scope.
    LetEnd {
        start: usize,
        mark: usize,
        origin: Span,
    },
    /// Reads a pattern, binding its locals. `levels` is its nesting.
    Pat {
        sx: u32,
        first_local: u32,
        levels: usize,
    },
    /// Emits a constructor pattern after its sub-patterns.
    PatCtor {
        start: usize,
        ctor: DefId,
        origin: Span,
    },
    /// Emits a call after its arguments.
    Call {
        start: usize,
        def: DefId,
        origin: Span,
    },
    /// Emits a constructor application after its fields.
    Construct {
        start: usize,
        ctor: DefId,
        origin: Span,
    },
    /// Emits an assignment after its value.
    AssignEnd { start: usize, origin: Span },
    /// Reads the next arm of a match, or emits the match when none is left.
    Arms(MatchState),
    /// Closes an arm after its body.
    ArmEnd {
        arm_start: usize,
        mark: usize,
        state: MatchState,
        origin: Span,
    },
}

pub(super) struct Checker<'c, 't, 'a> {
    pub ctx: &'c mut Ctx<'t, 'a>,
    pub names: &'c Names<'a>,
    pub body: Body,
    /// The span of each local, for the duplicate check of a pattern's binders.
    pub local_span: Vec<Span>,
    /// Each name's visible locals, innermost last.
    pub locals: HashMap<String, Vec<LocalId>>,
    /// Every binding, in order, so a scope can be closed by popping to its mark.
    pub undo: Vec<(String, LocalId)>,
    pub tasks: Vec<Task>,
    /// Set by the first error. A body with an error is not kept.
    pub failed: bool,
    /// The type every node is written with until inference types it.
    pub unknown: TypeId,
}

/// Reads the body of the function `def`, whose parameters are its first locals. Returns `None`
/// when the body has an error, which is reported.
pub(super) fn check_fn<'a>(
    ctx: &mut Ctx<'_, 'a>,
    names: &Names<'a>,
    def: DefId,
    body_sx: u32,
) -> Result<Option<Body>, Stop> {
    let params = match &ctx.program.defs[def.index()].kind {
        DefKind::Fn { params, .. } => params.clone(),
        _ => unreachable!("only functions have bodies"),
    };
    let mut checker = Checker::new(ctx, names);
    for param in params.iter() {
        checker.bind(&param.name, param.span);
    }
    checker.body.param_count = params.len() as u32;
    let declared = &checker.ctx.program.defs[def.index()];
    if let Some(diagnostic) = call::too_many_parameters(&declared.name, params.len(), declared.span)
    {
        checker.fail(diagnostic);
    }
    checker.tasks.push(Task::Expr(body_sx));
    checker.run()?;
    if checker.failed {
        return Ok(None);
    }
    checker.body.local_count = checker.local_span.len() as u32;
    Ok(Some(checker.body))
}

/// Whether a token is an integer: an optional minus sign and decimal digits.
fn is_integer(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

impl<'c, 't, 'a> Checker<'c, 't, 'a> {
    fn new(ctx: &'c mut Ctx<'t, 'a>, names: &'c Names<'a>) -> Self {
        let unknown = ctx.program.types.intern(Ty::Unknown);
        Checker {
            ctx,
            names,
            body: Body::default(),
            local_span: Vec::new(),
            locals: HashMap::new(),
            undo: Vec::new(),
            tasks: Vec::new(),
            failed: false,
            unknown,
        }
    }

    /// Adds a local with the given name, visible until its scope is closed. Its type is what the
    /// binder writes, if anything; a parameter's is in its definition.
    pub fn bind(&mut self, name: &str, span: Span) -> LocalId {
        let id = self.bind_anonymous(name, span);
        self.locals.entry(name.to_string()).or_default().push(id);
        self.undo.push((name.to_string(), id));
        id
    }

    /// A local that no name refers to: the binder of a `_` pattern. The caller records it in the
    /// undo log with an empty name, so it closes with its scope like any binder, and Own drops it
    /// when its value is still owned there.
    pub fn bind_anonymous(&mut self, name: &str, span: Span) -> LocalId {
        let id = LocalId::new(self.local_span.len());
        self.local_span.push(span);
        self.body.local_names.push(name.to_string());
        id
    }

    /// Closes every scope opened since `mark`, returning the locals they bound, in order.
    pub fn close_scope(&mut self, mark: usize) -> Vec<u32> {
        let mut bound = Vec::with_capacity(self.undo.len() - mark);
        while self.undo.len() > mark {
            let (name, id) = self.undo.pop().expect("undo entry");
            if !name.is_empty()
                && let Some(stack) = self.locals.get_mut(&name)
            {
                stack.pop();
            }
            bound.push(id.raw());
        }
        bound.reverse();
        bound
    }

    /// Appends a list payload to `extra` and returns its offset.
    pub fn push_list(&mut self, items: &[u32]) -> u32 {
        crate::push_list(&mut self.body.extra, items)
    }

    pub fn fail(&mut self, diagnostic: Diagnostic) {
        self.failed = true;
        self.ctx.diags.push(diagnostic);
    }

    /// A syntax error. The reader stops for the file.
    pub fn syntax(&mut self, span: Span, label: &str) -> Stop {
        self.ctx.diags.push(
            Diagnostic::new(Code::SyntaxError, "the source is not well formed")
                .with_primary(span, label),
        );
        Stop
    }

    /// Appends a node whose subtree began at `start`.
    pub fn emit(
        &mut self,
        kind: Kind,
        payload: u32,
        origin: Span,
        mode: Option<UseMode>,
        start: usize,
    ) {
        self.body
            .push(kind, payload, origin, self.unknown, mode, start);
    }

    /// Runs the tasks until none is left.
    pub fn run(&mut self) -> Result<(), Stop> {
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Expr(sx) => self.expr(sx)?,
                Task::SeqEnd { start, origin } => self.emit(Kind::Seq, 0, origin, None, start),
                Task::ExitEnd { start, origin } => self.emit(Kind::Exit, 0, origin, None, start),
                Task::LetBind { pat } => {
                    let first_local = self.local_span.len() as u32;
                    self.tasks.push(Task::Pat {
                        sx: pat,
                        first_local,
                        levels: 1,
                    });
                }
                Task::LetEnd {
                    start,
                    mark,
                    origin,
                } => {
                    let bound = self.close_scope(mark);
                    let offset = self.push_list(&bound);
                    self.emit(Kind::Let, offset, origin, None, start);
                }
                Task::Pat {
                    sx,
                    first_local,
                    levels,
                } => self.pat(sx, first_local, levels)?,
                Task::PatCtor {
                    start,
                    ctor,
                    origin,
                } => {
                    self.emit(Kind::PCtor, ctor.raw(), origin, None, start);
                }
                Task::Call { start, def, origin } => {
                    self.emit(Kind::Call, def.raw(), origin, None, start);
                }
                Task::Construct {
                    start,
                    ctor,
                    origin,
                } => {
                    self.emit(Kind::Construct, ctor.raw(), origin, None, start);
                }
                Task::AssignEnd { start, origin } => {
                    self.emit(Kind::Assign, 0, origin, None, start)
                }
                Task::Arms(state) => self.arms(state)?,
                Task::ArmEnd {
                    arm_start,
                    mark,
                    state,
                    origin,
                } => {
                    let bound = self.close_scope(mark);
                    let offset = self.push_list(&bound);
                    self.emit(Kind::Arm, offset, origin, None, arm_start);
                    self.tasks.push(Task::Arms(MatchState {
                        next: state.next + 1,
                        ..state
                    }));
                }
            }
        }
        Ok(())
    }

    /// Starts the next arm of a match, or emits the match when every arm is read.
    fn arms(&mut self, state: MatchState) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        let kids = tree.children(state.sx);
        if state.next as usize == kids.len() {
            self.emit(
                Kind::Match,
                (kids.len() - 2) as u32,
                tree.span(state.sx),
                None,
                state.start,
            );
            return Ok(());
        }
        let arm = kids[state.next as usize];
        let parts = tree.children(arm);
        let arm_start = self.body.len();
        self.emit(Kind::ArmIntro, 0, tree.span(arm), None, arm_start);
        let mark = self.undo.len();
        let first_local = self.local_span.len() as u32;
        self.tasks.push(Task::ArmEnd {
            arm_start,
            mark,
            state,
            origin: tree.span(arm),
        });
        self.tasks.push(Task::Expr(parts[1]));
        self.tasks.push(Task::Pat {
            sx: parts[0],
            first_local,
            levels: 1,
        });
        Ok(())
    }

    /// Reads one expression: pushes subtasks, or emits it when it has no children.
    fn expr(&mut self, sx: u32) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        let start = self.body.len();
        let origin = tree.span(sx);
        if !tree.nodes[sx as usize].is_list {
            let text = tree.atom(sx).expect("an atom");
            if !is_integer(text) {
                return Err(self.syntax(origin, "an expression is an integer or a form"));
            }
            let value: i64 = match text.parse() {
                Ok(value) => value,
                Err(_) => {
                    return Err(self.syntax(origin, "this integer does not fit in `Int`"));
                }
            };
            let index = self.body.literals.len() as u32;
            self.body.literals.push(value);
            self.emit(Kind::Lit, index, origin, None, start);
            return Ok(());
        }
        let kids = tree.children(sx);
        let head = kids.first().and_then(|&k| tree.atom(k));
        match head {
            Some("move") => self.occurrence(sx, kids, UseMode::Move, start)?,
            Some("copy") => self.occurrence(sx, kids, UseMode::Copy, start)?,
            Some("view") => self.occurrence(sx, kids, UseMode::View, start)?,
            Some("mut" | "edit") => self.occurrence(sx, kids, UseMode::Mut, start)?,
            Some("call") => self.call(sx, kids, start)?,
            Some("new") => self.new_value(sx, kids, start)?,
            Some("let") => {
                if kids.len() != 4 {
                    return Err(self.syntax(origin, "a `let` is `(let pattern value body)`"));
                }
                // The marker is the first child; the pattern is read after the value.
                self.emit(Kind::LetIntro, 0, tree.span(kids[0]), None, start);
                let mark = self.undo.len();
                self.tasks.push(Task::LetEnd {
                    start,
                    mark,
                    origin,
                });
                self.tasks.push(Task::Expr(kids[3]));
                self.tasks.push(Task::LetBind { pat: kids[1] });
                self.tasks.push(Task::Expr(kids[2]));
            }
            Some("assign") => self.assign(sx, kids, start)?,
            Some("seq") => {
                if kids.len() != 3 {
                    return Err(self.syntax(origin, "a `seq` is `(seq first second)`"));
                }
                self.tasks.push(Task::SeqEnd { start, origin });
                self.tasks.push(Task::Expr(kids[2]));
                self.tasks.push(Task::Expr(kids[1]));
            }
            Some("exit") => {
                if kids.len() != 2 {
                    return Err(self.syntax(origin, "an `exit` is `(exit value)`"));
                }
                self.tasks.push(Task::ExitEnd { start, origin });
                self.tasks.push(Task::Expr(kids[1]));
            }
            Some("match") => {
                if kids.len() < 3 {
                    return Err(self.syntax(origin, "a `match` needs at least one arm"));
                }
                for &arm in &kids[2..] {
                    if tree.children(arm).len() != 2 || !tree.nodes[arm as usize].is_list {
                        return Err(self.syntax(tree.span(arm), "an arm is `(pattern expression)`"));
                    }
                }
                let state = MatchState { sx, start, next: 2 };
                self.tasks.push(Task::Arms(state));
                self.tasks.push(Task::Expr(kids[1]));
            }
            _ => {
                return Err(self.syntax(
                    origin,
                    "this is not an expression: an expression is an integer or a form such as `(move x)`",
                ));
            }
        }
        Ok(())
    }

    /// Emits the nodes of a path atom such as `p.left.x`: its root local, then one field read for
    /// each name after it. The mode, when there is one, is written on the top node. Returns
    /// `false` when the root is not a local in scope, which is reported.
    pub fn path(&mut self, node: u32, mode: Option<UseMode>, start: usize) -> Result<bool, Stop> {
        let segments = self.segments(node)?;
        let (root_name, root_span) = segments[0];
        let Some(&local) = self.locals.get(root_name).and_then(|stack| stack.last()) else {
            self.fail(
                Diagnostic::new(
                    Code::UnknownName,
                    format!("no local named `{root_name}` is in scope"),
                )
                .with_primary(root_span, "this name is not bound here"),
            );
            return Ok(false);
        };
        let fields = &segments[1..];
        let root_mode = if fields.is_empty() { mode } else { None };
        self.emit(Kind::Local, local.raw(), root_span, root_mode, start);
        let count = fields.len();
        for (i, &(name, span)) in fields.iter().enumerate() {
            let symbol = self.ctx.program.symbol(name);
            let top = i + 1 == count;
            self.emit(
                Kind::Member,
                symbol.raw(),
                span,
                if top { mode } else { None },
                start,
            );
        }
        Ok(true)
    }

    /// Splits a path atom such as `p.left.x` into its root and fields, with their spans.
    fn segments(&mut self, node: u32) -> Result<Vec<(&'a str, Span)>, Stop> {
        let tree = self.ctx.tree;
        let text = tree.atom(node).expect("a path is an atom");
        let base = tree.span(node).start;
        let mut out = Vec::new();
        let mut offset = 0usize;
        for part in text.split('.') {
            let span = Span {
                file: tree.span(node).file,
                start: base + offset as u32,
                end: base + (offset + part.len()) as u32,
            };
            if part.is_empty() {
                return Err(self.syntax(tree.span(node), "a path has an empty part"));
            }
            out.push((part, span));
            offset += part.len() + 1;
        }
        Ok(out)
    }

    /// `(move path)`, `(copy path)`, `(view path)` and `(edit path)`.
    fn occurrence(
        &mut self,
        sx: u32,
        kids: &[u32],
        mode: UseMode,
        start: usize,
    ) -> Result<(), Stop> {
        if kids.len() != 2 || self.ctx.tree.atom(kids[1]).is_none() {
            return Err(self.syntax(self.ctx.tree.span(sx), "an occurrence is `(mode path)`"));
        }
        self.path(kids[1], Some(mode), start)?;
        Ok(())
    }

    /// `(call name arg*)`.
    fn call(&mut self, sx: u32, kids: &[u32], start: usize) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        if kids.len() < 2 {
            return Err(self.syntax(tree.span(sx), "a call is `(call name argument*)`"));
        }
        let name_node = kids[1];
        let name = self.simple(name_node)?;
        let callee = self.names.values.get(name).copied();
        // The callee's parameter count, copied out so that the diagnostics below can borrow the
        // checker.
        let signature = match callee.map(|d| (d, &self.ctx.program.defs[d.index()])) {
            Some((_, def)) => match &def.kind {
                DefKind::Fn { params, .. } | DefKind::Intrinsic { params, .. } => {
                    Some((params.len(), def.span))
                }
                DefKind::Ctor { .. } | DefKind::Data { .. } => None,
                DefKind::Trait { .. } | DefKind::Impl { .. } => None,
            },
            None => None,
        };
        let args = &kids[2..];
        match (callee, signature) {
            (Some(def), Some((count, decl_span))) => {
                if count == args.len() {
                    if let Some(diagnostic) = call::frame_overflow(
                        self.body.param_count as usize,
                        args.len(),
                        tree.span(sx),
                    ) {
                        self.fail(diagnostic);
                    }
                } else {
                    self.fail(call::arity_mismatch(
                        call::Listed::Function,
                        name,
                        count,
                        args.len(),
                        tree.span(sx),
                        decl_span,
                    ));
                }
                self.tasks.push(Task::Call {
                    start,
                    def,
                    origin: tree.span(sx),
                });
            }
            _ => {
                let mut diagnostic =
                    Diagnostic::new(Code::UnknownName, format!("no function named `{name}`"))
                        .with_primary(tree.span(name_node), "this function is not declared");
                if callee.is_some() {
                    diagnostic =
                        diagnostic.with_help(format!("to build a value, write `(new {name} ...)`"));
                }
                self.fail(diagnostic);
            }
        }
        for &arg in args.iter().rev() {
            self.tasks.push(Task::Expr(arg));
        }
        Ok(())
    }

    /// `(new Ctor field*)`.
    fn new_value(&mut self, sx: u32, kids: &[u32], start: usize) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        if kids.len() < 2 {
            return Err(self.syntax(
                tree.span(sx),
                "a constructor application is `(new Ctor field*)`",
            ));
        }
        let ctor_name = self.simple(kids[1])?;
        let args = &kids[2..];
        match self.ctor_info(ctor_name) {
            Some((def, count, decl_span)) => {
                if count != args.len() {
                    self.fail(call::arity_mismatch(
                        call::Listed::Constructor,
                        ctor_name,
                        count,
                        args.len(),
                        tree.span(sx),
                        decl_span,
                    ));
                }
                self.tasks.push(Task::Construct {
                    start,
                    ctor: def,
                    origin: tree.span(sx),
                });
            }
            None => self.fail(
                Diagnostic::new(
                    Code::UnknownName,
                    format!("no constructor named `{ctor_name}`"),
                )
                .with_primary(tree.span(kids[1]), "this constructor is not declared"),
            ),
        }
        for &arg in args.iter().rev() {
            self.tasks.push(Task::Expr(arg));
        }
        Ok(())
    }

    /// `(assign path value)`: writes the place named by the path.
    fn assign(&mut self, sx: u32, kids: &[u32], start: usize) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        if kids.len() != 3 || tree.atom(kids[1]).is_none() {
            return Err(self.syntax(tree.span(sx), "an assignment is `(assign path value)`"));
        }
        let origin = tree.span(sx);
        self.path(kids[1], None, start)?;
        self.tasks.push(Task::AssignEnd { start, origin });
        self.tasks.push(Task::Expr(kids[2]));
        Ok(())
    }

    /// The constructor with this name: its id, its field count and its declaration's span.
    pub fn ctor_info(&self, name: &str) -> Option<(DefId, usize, Span)> {
        let def = *self.names.values.get(name)?;
        let definition = &self.ctx.program.defs[def.index()];
        match &definition.kind {
            DefKind::Ctor { fields, .. } => Some((def, fields.len(), definition.span)),
            _ => None,
        }
    }

    /// A simple name, or a syntax error.
    pub fn simple(&mut self, node: u32) -> Result<&'a str, Stop> {
        let tree = self.ctx.tree;
        match tree.atom(node) {
            Some(text) if !text.is_empty() && !text.contains('.') => Ok(text),
            _ => Err(self.syntax(tree.span(node), "expected a name")),
        }
    }
}
