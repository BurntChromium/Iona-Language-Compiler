//! The body checker. Each function body is checked with an explicit stack of tasks, so the
//! depth of the input never reaches the Rust stack. A task either expands into subtasks or
//! finishes a node. Children finish before their parent, and each finished node is appended to
//! the body at once, so the arrays come out in postorder with no reordering.
//!
//! A result is `Option<TypeId>`: `None` is the error type. A parent of an error child reports
//! nothing further, and a function with any error is not kept.

use std::collections::HashMap;
use std::rc::Rc;

use iona_base::{Code, Diagnostic, Span};

use super::Names;
use super::items::Ctx;
use crate::ids::{DefId, LocalId, TypeId};
use crate::lang::Lang;
use crate::program::{Body, DefKind, Kind, UseMode};
use crate::types::{RefMode, Ty};

/// The reader stopped for a file: a syntax error was reported, and nothing more of the file is
/// read.
#[derive(Debug)]
pub(super) struct Stop;

/// The state of a match while its arms are checked one by one.
#[derive(Clone, Copy)]
pub(super) struct MatchState {
    pub sx: u32,
    pub start: usize,
    pub next: u32,
    pub scrut_ty: Option<TypeId>,
    /// The first arm's type and where it was written, which the other arms must agree with.
    pub first: Option<(TypeId, Span)>,
    pub failed: bool,
}

#[derive(Clone, Copy)]
pub(super) enum Task {
    /// Check the expression at a node.
    Expr(u32),
    /// Compare the result on top of the stack with an expected type.
    Check {
        sx: u32,
        expected: Option<TypeId>,
        decl: Option<(Span, &'static str)>,
    },
    /// Require that the result on top of the stack is unit: the first of a sequence.
    RequireUnit(u32),
    /// Pops the value of a `let` and checks its pattern against it.
    LetBind { pat: u32 },
    /// Pops the body of a `let`, emits it and closes its scope.
    LetEnd {
        start: usize,
        mark: usize,
        origin: Span,
    },
    /// Checks a pattern against an expected type, binding its locals. `levels` is its nesting.
    Pat {
        sx: u32,
        expected: Option<TypeId>,
        first_local: u32,
        levels: usize,
    },
    /// Emits a constructor pattern after its sub-patterns.
    PatCtor {
        start: usize,
        ctor: DefId,
        ty: TypeId,
        origin: Span,
    },
    /// Drops the results of `count` checked subexpressions and yields the error type. Used for
    /// a construction whose constructor is unknown: its arguments are still checked.
    Abandon { count: usize },
    /// Emits a call after its arguments, which are on the stack.
    Call {
        start: usize,
        def: DefId,
        count: usize,
        origin: Span,
        ret: Option<TypeId>,
    },
    /// Emits a constructor application after its fields.
    Construct {
        start: usize,
        ctor: DefId,
        count: usize,
        origin: Span,
        ty: TypeId,
    },
    /// Emits a sequence after both of its expressions.
    SeqEnd { start: usize, origin: Span },
    /// Emits an assignment after its value.
    AssignEnd {
        start: usize,
        origin: Span,
        place: Option<TypeId>,
    },
    /// Pops the scrutinee of a match and starts its arms.
    MatchScrut(MatchState),
    /// Checks the next arm of a match, or emits the match when none is left.
    Arms(MatchState),
    /// Closes an arm after its body.
    ArmEnd {
        arm_start: usize,
        mark: usize,
        body: u32,
        state: MatchState,
        origin: Span,
    },
}

/// One occurrence's path after its root and fields are looked up.
pub(super) struct Chain {
    pub local: LocalId,
    pub root_span: Span,
    /// The declared type of the root local, with any reference.
    pub decl_ty: Option<TypeId>,
    /// The mode of the root reference, if the root is one.
    pub ref_mode: Option<RefMode>,
    /// The type of the root's place: the declared type, or what the reference points at.
    pub root_place: Option<TypeId>,
    /// Each field: its index in the record, the span of its name, and the place it reaches.
    pub fields: Vec<(u32, Span, Option<TypeId>)>,
}

pub(super) struct Checker<'c, 't, 'a> {
    pub ctx: &'c mut Ctx<'t, 'a>,
    pub names: &'c Names<'a>,
    pub body: Body,
    pub local_ty: Vec<Option<TypeId>>,
    pub local_span: Vec<Span>,
    /// Each name's visible locals, innermost last.
    pub locals: HashMap<String, Vec<LocalId>>,
    /// Every binding, in order, so a scope can be closed by popping to its mark.
    pub undo: Vec<(String, LocalId)>,
    pub tasks: Vec<Task>,
    pub results: Vec<Option<TypeId>>,
    pub failed: bool,
    /// A pattern of this body is nested past the limit, so the body is not checked for
    /// exhaustiveness: the reader has already reported it as too complex.
    pub too_deep: bool,
    pub unit: TypeId,
}

/// Checks the body of the function `def`, whose parameters are its first locals.
pub(super) fn check_fn<'a>(
    ctx: &mut Ctx<'_, 'a>,
    names: &Names<'a>,
    def: DefId,
    body_sx: u32,
) -> Result<Option<Body>, Stop> {
    let (params, ret, ret_span) = match &ctx.program.defs[def.index()].kind {
        DefKind::Fn {
            params,
            ret,
            ret_span,
            ..
        } => (params.clone(), *ret, *ret_span),
        _ => unreachable!("only functions have bodies"),
    };
    let mut checker = Checker::new(ctx, names);
    for param in params.iter() {
        checker.bind(&param.name, param.ty, param.span);
    }
    checker.body.param_count = params.len() as u32;
    if !iona_base::limits::frame_fits(params.len(), 0) {
        let name = checker.ctx.program.defs[def.index()].name.clone();
        let span = checker.ctx.program.defs[def.index()].span;
        checker.fail(
            Diagnostic::new(
                Code::Frame,
                format!(
                    "`{name}` has {} parameters, and a function has at most {}",
                    params.len(),
                    iona_base::limits::MAX_PARAMS
                ),
            )
            .with_primary(span, "this function has too many parameters for one frame"),
        );
    }
    checker.tasks.push(Task::Check {
        sx: body_sx,
        expected: ret,
        decl: Some((ret_span, "the result type is declared here")),
    });
    checker.tasks.push(Task::Expr(body_sx));
    checker.run()?;
    if !checker.too_deep {
        for diagnostic in super::exhaust::check_body(checker.ctx.program, &checker.body) {
            checker.fail(diagnostic);
        }
    }
    if checker.failed {
        return Ok(None);
    }
    checker.body.local_count = checker.local_ty.len() as u32;
    checker.body.decide_routes();
    Ok(Some(checker.body))
}

/// Whether a token is an integer: an optional minus sign and decimal digits.
fn is_integer(text: &str) -> bool {
    let digits = text.strip_prefix('-').unwrap_or(text);
    !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit())
}

impl<'c, 't, 'a> Checker<'c, 't, 'a> {
    fn new(ctx: &'c mut Ctx<'t, 'a>, names: &'c Names<'a>) -> Self {
        let unit_def = ctx
            .program
            .lang
            .get(Lang::Unit)
            .expect("the reader checks bodies only when the prelude marks Unit");
        let unit = ctx.program.types.intern(Ty::Data(unit_def));
        Checker {
            ctx,
            names,
            body: Body::default(),
            local_ty: Vec::new(),
            local_span: Vec::new(),
            locals: HashMap::new(),
            undo: Vec::new(),
            tasks: Vec::new(),
            results: Vec::new(),
            failed: false,
            too_deep: false,
            unit,
        }
    }

    /// Adds a local with the given name and type, visible until its scope is closed.
    pub fn bind(&mut self, name: &str, ty: Option<TypeId>, span: Span) -> LocalId {
        let id = self.bind_anonymous(name, ty, span);
        self.locals.entry(name.to_string()).or_default().push(id);
        self.undo.push((name.to_string(), id));
        id
    }

    /// A local that no name refers to: the binder of a `_` pattern. The caller records it in the
    /// undo log with an empty name, so it closes with its scope like any binder, and Own drops it
    /// when its value is still owned there.
    pub fn bind_anonymous(&mut self, name: &str, ty: Option<TypeId>, span: Span) -> LocalId {
        let id = LocalId::new(self.local_ty.len());
        self.local_ty.push(ty);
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
        let offset = self.body.extra.len() as u32;
        self.body.extra.push(items.len() as u32);
        self.body.extra.extend_from_slice(items);
        offset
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

    pub fn intern_ref(&mut self, mode: RefMode, ty: TypeId) -> TypeId {
        self.ctx.program.types.intern(Ty::Ref(mode, ty))
    }

    pub fn show(&self, ty: TypeId) -> String {
        self.ctx.program.types.show(ty, &self.ctx.program.defs)
    }

    /// Appends a node. A node with no type gets unit as a placeholder: the body is then dropped.
    pub fn emit(
        &mut self,
        kind: Kind,
        payload: u32,
        origin: Span,
        ty: Option<TypeId>,
        mode: Option<UseMode>,
        start: usize,
    ) -> usize {
        let ty = ty.unwrap_or(self.unit);
        self.body.push(kind, payload, origin, ty, mode, start)
    }

    /// The type a value of `ty` has after one reference is looked through, with the mode.
    pub fn deref_once(&self, ty: TypeId) -> (Option<RefMode>, TypeId) {
        match self.ctx.program.types.get(ty) {
            Ty::Ref(mode, inner) => (Some(mode), inner),
            _ => (None, ty),
        }
    }

    /// Compares a result with an expected type. A missing side is not checked.
    fn check_result(
        &mut self,
        sx: u32,
        got: Option<TypeId>,
        expected: Option<TypeId>,
        decl: Option<(Span, &'static str)>,
    ) -> Option<TypeId> {
        let (got, expected) = match (got, expected) {
            (Some(got), Some(expected)) => (got, expected),
            (got, _) => return got,
        };
        if got == expected {
            return Some(got);
        }
        let at = self.ctx.tree.span(sx);
        let mut diagnostic = Diagnostic::new(
            Code::TypeMismatch,
            format!(
                "expected `{}`, found `{}`",
                self.show(expected),
                self.show(got)
            ),
        )
        .with_primary(at, format!("this has type `{}`", self.show(got)));
        if let Some((span, label)) = decl {
            diagnostic = diagnostic.with_secondary(span, label);
        }
        self.fail(diagnostic);
        None
    }

    /// Runs the tasks until none is left.
    pub fn run(&mut self) -> Result<(), Stop> {
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Expr(sx) => self.expr(sx)?,
                Task::Check { sx, expected, decl } => {
                    let got = self.results.pop().flatten();
                    let result = self.check_result(sx, got, expected, decl);
                    self.results.push(result);
                }
                Task::RequireUnit(sx) => {
                    let got = self.results.pop().flatten();
                    let result = match got {
                        Some(ty) if ty != self.unit => {
                            let shown = self.show(ty);
                            self.fail(
                                Diagnostic::new(
                                    Code::TypeMismatch,
                                    format!("expected `Unit`, found `{shown}`"),
                                )
                                .with_primary(
                                    self.ctx.tree.span(sx),
                                    format!("this has type `{shown}`"),
                                )
                                .with_help(
                                    "only a `Unit` value can come before the second expression of a `seq`; bind the value with `let` instead",
                                ),
                            );
                            None
                        }
                        other => other.map(|_| self.unit),
                    };
                    self.results.push(result);
                }
                Task::LetBind { pat } => {
                    let value = self.results.pop().flatten();
                    let first_local = self.local_ty.len() as u32;
                    self.tasks.push(Task::Pat {
                        sx: pat,
                        expected: value,
                        first_local,
                        levels: 1,
                    });
                }
                Task::LetEnd {
                    start,
                    mark,
                    origin,
                } => {
                    let body_ty = self.results.pop().flatten();
                    let bound = self.close_scope(mark);
                    let offset = self.push_list(&bound);
                    self.emit(Kind::Let, offset, origin, body_ty, None, start);
                    self.results.push(body_ty);
                }
                Task::Pat {
                    sx,
                    expected,
                    first_local,
                    levels,
                } => self.pat(sx, expected, first_local, levels)?,
                Task::PatCtor {
                    start,
                    ctor,
                    ty,
                    origin,
                } => {
                    self.emit(Kind::PCtor, ctor.raw(), origin, Some(ty), None, start);
                }
                Task::Abandon { count } => {
                    let len = self.results.len();
                    self.results.truncate(len - count);
                    self.results.push(None);
                }
                Task::Call {
                    start,
                    def,
                    count,
                    origin,
                    ret,
                } => {
                    let len = self.results.len();
                    let all_ok = self.results[len - count..].iter().all(Option::is_some);
                    self.results.truncate(len - count);
                    let result = match ret {
                        Some(ty) if all_ok => {
                            self.emit(Kind::Call, def.raw(), origin, Some(ty), None, start);
                            Some(ty)
                        }
                        _ => {
                            self.emit(Kind::Call, def.raw(), origin, None, None, start);
                            None
                        }
                    };
                    self.results.push(result);
                }
                Task::Construct {
                    start,
                    ctor,
                    count,
                    origin,
                    ty,
                } => {
                    let len = self.results.len();
                    let all_ok = self.results[len - count..].iter().all(Option::is_some);
                    self.results.truncate(len - count);
                    let result = all_ok.then_some(ty);
                    self.emit(Kind::Construct, ctor.raw(), origin, Some(ty), None, start);
                    self.results.push(result);
                }
                Task::SeqEnd { start, origin } => {
                    let second = self.results.pop().flatten();
                    let first = self.results.pop().flatten();
                    let result = first.and(second);
                    self.emit(Kind::Seq, 0, origin, result, None, start);
                    self.results.push(result);
                }
                Task::AssignEnd {
                    start,
                    origin,
                    place,
                } => {
                    let value = self.results.pop().flatten();
                    let result = place.and(value).map(|_| self.unit);
                    self.emit(Kind::Assign, 0, origin, Some(self.unit), None, start);
                    self.results.push(result);
                }
                Task::MatchScrut(mut state) => {
                    state.scrut_ty = self.results.pop().flatten();
                    self.tasks.push(Task::Arms(state));
                }
                Task::Arms(state) => self.arms(state)?,
                Task::ArmEnd {
                    arm_start,
                    mark,
                    body,
                    mut state,
                    origin,
                } => {
                    let body_ty = self.results.pop().flatten();
                    let bound = self.close_scope(mark);
                    let offset = self.push_list(&bound);
                    self.emit(Kind::Arm, offset, origin, body_ty, None, arm_start);
                    let body_span = self.ctx.tree.span(body);
                    match (body_ty, state.first) {
                        (None, _) => state.failed = true,
                        (Some(ty), None) => state.first = Some((ty, body_span)),
                        (Some(ty), Some((first_ty, first_span))) => {
                            if ty != first_ty {
                                state.failed = true;
                                let shown = self.show(first_ty);
                                let got = self.show(ty);
                                self.fail(
                                    Diagnostic::new(
                                        Code::TypeMismatch,
                                        format!(
                                            "this arm has type `{got}`, but the first has `{shown}`"
                                        ),
                                    )
                                    .with_primary(body_span, format!("this has type `{got}`"))
                                    .with_secondary(
                                        first_span,
                                        format!("the first arm has type `{shown}`"),
                                    ),
                                );
                            }
                        }
                    }
                    state.next += 1;
                    self.tasks.push(Task::Arms(state));
                }
            }
        }
        Ok(())
    }

    /// Starts the next arm of a match, or finishes the match when every arm is checked.
    fn arms(&mut self, state: MatchState) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        let kids = tree.children(state.sx);
        if state.next as usize == kids.len() {
            let result = match state.first {
                Some((ty, _)) if !state.failed => Some(ty),
                _ => None,
            };
            let arms = (kids.len() - 2) as u32;
            self.emit(
                Kind::Match,
                arms,
                tree.span(state.sx),
                result,
                None,
                state.start,
            );
            self.results.push(result);
            return Ok(());
        }
        let arm = kids[state.next as usize];
        let parts = tree.children(arm);
        let arm_start = self.body.len();
        self.emit(Kind::ArmIntro, 0, tree.span(arm), None, None, arm_start);
        let mark = self.undo.len();
        let first_local = self.local_ty.len() as u32;
        self.tasks.push(Task::ArmEnd {
            arm_start,
            mark,
            body: parts[1],
            state,
            origin: tree.span(arm),
        });
        self.tasks.push(Task::Expr(parts[1]));
        self.tasks.push(Task::Pat {
            sx: parts[0],
            expected: state.scrut_ty,
            first_local,
            levels: 1,
        });
        Ok(())
    }

    /// Checks one expression: pushes subtasks, or finishes it when it has no children.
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
            let int = self.ctx.program.types.intern(Ty::Int);
            self.emit(Kind::Lit, index, origin, Some(int), None, start);
            self.results.push(Some(int));
            return Ok(());
        }
        let kids = tree.children(sx);
        let head = kids.first().and_then(|&k| tree.atom(k));
        match head {
            Some("move") => self.occurrence(sx, kids, UseMode::Move, start)?,
            Some("copy") => self.occurrence(sx, kids, UseMode::Copy, start)?,
            Some("view") => self.occurrence(sx, kids, UseMode::View, start)?,
            Some("edit") => self.occurrence(sx, kids, UseMode::Edit, start)?,
            Some("call") => self.call(sx, kids, start)?,
            Some("new") => self.new_value(sx, kids, start)?,
            Some("let") => {
                if kids.len() != 4 {
                    return Err(self.syntax(origin, "a `let` is `(let pattern value body)`"));
                }
                // The marker is the first child; the pattern is checked after the value.
                self.emit(Kind::LetIntro, 0, tree.span(kids[0]), None, None, start);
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
                self.tasks.push(Task::RequireUnit(kids[1]));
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
                let state = MatchState {
                    sx,
                    start,
                    next: 2,
                    scrut_ty: None,
                    first: None,
                    failed: false,
                };
                self.tasks.push(Task::MatchScrut(state));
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

    /// Looks up the root and fields of a path atom, and computes the types of its places.
    /// Errors are reported here; `None` means one was reported and nothing is emitted.
    pub fn chain(&mut self, node: u32) -> Result<Option<Chain>, Stop> {
        let segments = self.segments(node)?;
        let (root_name, root_span) = segments[0];
        let local = match self.locals.get(root_name).and_then(|stack| stack.last()) {
            Some(&local) => local,
            None => {
                self.fail(
                    Diagnostic::new(
                        Code::UnknownName,
                        format!("no local named `{root_name}` is in scope"),
                    )
                    .with_primary(root_span, "this name is not bound here"),
                );
                return Ok(None);
            }
        };
        let decl_ty = self.local_ty[local.index()];
        let (ref_mode, root_place) = match decl_ty {
            Some(ty) => {
                let (mode, inner) = self.deref_once(ty);
                (mode, Some(inner))
            }
            None => (None, None),
        };
        let mut fields = Vec::with_capacity(segments.len() - 1);
        let mut place = root_place;
        for &(name, span) in &segments[1..] {
            let next = match place.map(|ty| self.ctx.program.types.get(ty)) {
                None => None,
                Some(Ty::Data(def)) => {
                    let (index, field_ty) = match self.single_ctor_field(def, name) {
                        Ok(found) => found,
                        Err(diagnostic) => {
                            self.fail(diagnostic.with_primary(span, "this field is read here"));
                            return Ok(None);
                        }
                    };
                    fields.push((index, span, field_ty));
                    field_ty
                }
                Some(_) => {
                    let shown = self.show(place.expect("a place"));
                    self.fail(
                        Diagnostic::new(Code::TypeMismatch, format!("`{shown}` has no fields"))
                            .with_primary(span, format!("`{name}` is read from a `{shown}` here")),
                    );
                    return Ok(None);
                }
            };
            place = next;
        }
        Ok(Some(Chain {
            local,
            root_span,
            decl_ty,
            ref_mode,
            root_place,
            fields,
        }))
    }

    /// The field `name` of a data type with one constructor: its index and type.
    fn single_ctor_field(
        &self,
        data: DefId,
        name: &str,
    ) -> Result<(u32, Option<TypeId>), Box<Diagnostic>> {
        let defs = &self.ctx.program.defs;
        let ctors = match &defs[data.index()].kind {
            DefKind::Data { ctors } => ctors,
            _ => unreachable!("a data type's type names a data definition"),
        };
        let ctor = match ctors.as_slice() {
            [only] => *only,
            _ => {
                return Err(Box::new(
                    Diagnostic::new(
                        Code::TypeMismatch,
                        format!(
                            "`{}` has more than one constructor, so its fields cannot be read directly",
                            defs[data.index()].name
                        ),
                    )
                    .with_help("match on the value to reach the fields of one constructor"),
                ));
            }
        };
        match &defs[ctor.index()].kind {
            DefKind::Ctor {
                fields,
                field_index,
                ..
            } => match field_index.get(name) {
                Some(&index) => Ok((index, fields[index as usize].ty)),
                None => Err(Box::new(Diagnostic::new(
                    Code::UnknownName,
                    format!("`{}` has no field named `{name}`", defs[data.index()].name),
                ))),
            },
            _ => unreachable!("a data type's constructors are constructors"),
        }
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
        let chain = match self.chain(kids[1])? {
            Some(chain) => chain,
            None => {
                self.results.push(None);
                return Ok(());
            }
        };
        let result = self.occurrence_type(&chain, mode);
        let decl = chain.decl_ty;
        let has_fields = !chain.fields.is_empty();
        self.emit(
            Kind::Local,
            chain.local.raw(),
            chain.root_span,
            if has_fields { decl } else { result },
            if has_fields { None } else { Some(mode) },
            start,
        );
        let count = chain.fields.len();
        for (i, &(index, span, place)) in chain.fields.iter().enumerate() {
            let last = i + 1 == count;
            self.emit(
                Kind::Field,
                index,
                span,
                if last { result } else { place },
                if last { Some(mode) } else { None },
                start,
            );
        }
        self.results.push(result);
        Ok(())
    }

    /// The type an occurrence produces, from the mode and the place it names.
    fn occurrence_type(&mut self, chain: &Chain, mode: UseMode) -> Option<TypeId> {
        let has_fields = !chain.fields.is_empty();
        let place = match chain.fields.last() {
            Some(&(_, _, place)) => place,
            None => chain.root_place,
        }?;
        match (chain.ref_mode, has_fields) {
            // A field moved out of a reference has the field's type. Ownership rejects the
            // move, so that its one diagnostic comes from the ownership checker.
            (Some(_), true) if mode == UseMode::Move => Some(place),
            (Some(_), false) if mode == UseMode::Move => chain.decl_ty,
            (Some(_), _) if mode == UseMode::Copy => Some(place),
            (None, _) if matches!(mode, UseMode::Move | UseMode::Copy) => Some(place),
            _ => {
                let rm = match mode {
                    UseMode::View => RefMode::View,
                    _ => RefMode::Edit,
                };
                Some(self.intern_ref(rm, place))
            }
        }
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
        // The callee's parameters and result, copied out so that the diagnostics below can
        // borrow the checker.
        let signature = match callee.map(|d| (d, &self.ctx.program.defs[d.index()])) {
            Some((_, def)) => match &def.kind {
                DefKind::Fn { params, ret, .. } | DefKind::Intrinsic { params, ret, .. } => {
                    Some((params.clone(), *ret, def.span))
                }
                DefKind::Ctor { .. } | DefKind::Data { .. } => None,
            },
            None => None,
        };
        let known = signature.is_some();
        let (params, ret, decl_span) = match signature {
            Some(found) => found,
            None => {
                let mut diagnostic =
                    Diagnostic::new(Code::UnknownName, format!("no function named `{name}`"))
                        .with_primary(tree.span(name_node), "this function is not declared");
                if callee.is_some() {
                    diagnostic =
                        diagnostic.with_help(format!("to build a value, write `(new {name} ...)`"));
                }
                self.fail(diagnostic);
                (Rc::from(Vec::new()), None, tree.span(name_node))
            }
        };
        let args = &kids[2..];
        let arity_ok = known && params.len() == args.len();
        if arity_ok && !iona_base::limits::frame_fits(self.body.param_count as usize, args.len()) {
            self.fail(
                Diagnostic::new(
                    Code::Frame,
                    format!(
                        "this call passes {} arguments, which the frame cannot hold",
                        args.len()
                    ),
                )
                .with_primary(
                    tree.span(sx),
                    format!(
                        "the caller has {} parameters, so at most {} arguments fit",
                        self.body.param_count,
                        iona_base::limits::FRAME_REGISTERS
                            - iona_base::limits::SCRATCH_REGISTERS
                            - self.body.param_count as usize
                    ),
                ),
            );
        }
        if known && !arity_ok {
            self.fail(
                Diagnostic::new(
                    Code::WrongArgumentCount,
                    format!(
                        "`{name}` takes {} argument{}, but {} {} given",
                        params.len(),
                        plural(params.len()),
                        args.len(),
                        if args.len() == 1 { "was" } else { "were" }
                    ),
                )
                .with_primary(
                    tree.span(sx),
                    format!("{} argument{} here", args.len(), plural(args.len())),
                )
                .with_secondary(
                    decl_span,
                    format!(
                        "`{name}` is declared with {} parameter{}",
                        params.len(),
                        plural(params.len())
                    ),
                ),
            );
        }
        // A callee that is not a function is not called: its arguments are only checked.
        match callee {
            Some(def) if known => self.tasks.push(Task::Call {
                start,
                def,
                count: args.len(),
                origin: tree.span(sx),
                ret: if arity_ok { ret } else { None },
            }),
            _ => self.tasks.push(Task::Abandon { count: args.len() }),
        }
        for (i, &arg) in args.iter().enumerate().rev() {
            let (expected, decl) = match params.get(i) {
                Some(param) if arity_ok => (
                    param.ty,
                    Some((param.span, "the parameter type is declared here")),
                ),
                _ => (None, None),
            };
            self.tasks.push(Task::Check {
                sx: arg,
                expected,
                decl,
            });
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
        let found = self.ctor_fields(ctor_name);
        let args = &kids[2..];
        let info = match found {
            Some(info) => info,
            None => {
                self.fail(
                    Diagnostic::new(
                        Code::UnknownName,
                        format!("no constructor named `{ctor_name}`"),
                    )
                    .with_primary(tree.span(kids[1]), "this constructor is not declared"),
                );
                self.tasks.push(Task::Abandon { count: args.len() });
                for &arg in args.iter().rev() {
                    self.tasks.push(Task::Check {
                        sx: arg,
                        expected: None,
                        decl: None,
                    });
                    self.tasks.push(Task::Expr(arg));
                }
                return Ok(());
            }
        };
        let arity_ok = info.fields.len() == args.len();
        if !arity_ok {
            self.fail(
                Diagnostic::new(
                    Code::WrongArgumentCount,
                    format!(
                        "`{ctor_name}` takes {} field{}, but {} {} given",
                        info.fields.len(),
                        plural(info.fields.len()),
                        args.len(),
                        if args.len() == 1 { "was" } else { "were" }
                    ),
                )
                .with_primary(
                    tree.span(sx),
                    format!("{} field{} here", args.len(), plural(args.len())),
                )
                .with_secondary(
                    info.span,
                    format!(
                        "`{ctor_name}` is declared with {} field{}",
                        info.fields.len(),
                        plural(info.fields.len())
                    ),
                ),
            );
        }
        let ty = self.ctx.program.types.intern(Ty::Data(info.data));
        self.tasks.push(Task::Construct {
            start,
            ctor: info.def,
            count: args.len(),
            origin: tree.span(sx),
            ty,
        });
        for (i, &arg) in args.iter().enumerate().rev() {
            let (expected, decl) = match info.fields.get(i) {
                Some(field) if arity_ok => (
                    field.ty,
                    Some((field.span, "the field type is declared here")),
                ),
                _ => (None, None),
            };
            self.tasks.push(Task::Check {
                sx: arg,
                expected,
                decl,
            });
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
        let place = match self.chain(kids[1])? {
            Some(chain) => {
                let place = match chain.fields.last() {
                    Some(&(_, _, place)) => place,
                    None => chain.root_place,
                };
                let has_fields = !chain.fields.is_empty();
                self.emit(
                    Kind::Local,
                    chain.local.raw(),
                    chain.root_span,
                    if has_fields { chain.decl_ty } else { place },
                    None,
                    start,
                );
                for &(index, span, field_place) in &chain.fields {
                    self.emit(Kind::Field, index, span, field_place, None, start);
                }
                place
            }
            None => None,
        };
        self.tasks.push(Task::AssignEnd {
            start,
            origin,
            place,
        });
        self.tasks.push(Task::Check {
            sx: kids[2],
            expected: place,
            decl: None,
        });
        self.tasks.push(Task::Expr(kids[2]));
        Ok(())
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

pub(super) fn plural(count: usize) -> &'static str {
    if count == 1 { "" } else { "s" }
}
