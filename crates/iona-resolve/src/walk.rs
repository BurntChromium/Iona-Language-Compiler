//! Bodies. The walk visits every node of the module once, in source order, with an explicit stack
//! of tasks, so a chain of a thousand binary operators costs no more stack than one. Scopes are
//! marks on the local stacks: a block, arm, lambda, function or declaration takes a mark and a
//! task that pops back to it. A pattern's binders are declared as the pattern is visited, after
//! the value it matches is resolved, so `let x = x + 1` reads the old `x`.
//!
//! What is decided here:
//! - a name in an expression: a local (which shadows everything), a definition in the module or
//!   the prelude, a qualifier's member, or a type's constructor or function (`Type.member`);
//! - a name in a type: a type parameter, `Self` inside a type, trait or impl, a module member, or
//!   a type of the module or the prelude;
//! - a constructor in a pattern: a qualified one must exist; an unqualified one that is not in
//!   scope is left for inference, which knows the expected type (a member of an error union);
//! - the names of effect rows: resources, their operations, and row variables or aliases;
//! - the names of `from` and `disjoint`, which are parameters.
//!
//! What is left for later, with `Res::Nothing`: the fields and methods after the head of a dotted
//! path (`x.f.g`, where `x` is a local or a value), a bare pipe stage that is not a function in
//! scope (it may be a method, and Infer decides), the names of record fields and of labels in
//! session types, and a type's projections (`T.Item`, `Self.Item`).

use std::collections::HashMap;

use iona_base::{Applicability, Code, Diagnostic, Fix, Span};
use iona_syntax::NodeKind as N;

use crate::ids::{DefId, DefKind, LocalId, ModId, Ns, Res, Slots, Sym, closest};
use crate::{Mx, New};

/// How a node is read, which decides how a path in it is resolved.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Role {
    /// An expression: a value, a constructor, a function.
    Expr,
    /// The function of a pipeline stage.
    Stage,
    /// A type.
    Type,
    /// The name of a trait, in a bound or an implementation.
    Trait,
    /// A constructor named in a pattern.
    Ctor,
    /// A pattern.
    Pattern,
}

/// The state of the scopes at a point, to pop back to.
#[derive(Clone, Copy)]
struct Mark {
    values: usize,
    types: usize,
    owners: usize,
}

enum Task {
    Visit(usize, Role),
    Pop(Mark),
    /// Starts a new group of binders, so duplicates are found within one pattern (or one list of
    /// parameters or type parameters) only.
    GroupStart,
    SetTests(Option<usize>),
    PushOwner(DefId),
}

/// One segment of a path: its name node, text and whether it starts with an uppercase letter.
#[derive(Clone, Copy)]
struct Seg {
    node: usize,
    sym: Sym,
    span: Span,
    upper: bool,
}

/// Where a path's next segment is looked up.
#[derive(Clone, Copy)]
enum Cur {
    Module(ModId),
    Type(DefId),
    Stop,
}

enum Found {
    Local(LocalId),
    Def(DefId),
    /// Constructors of sum types that share the name, in binding order.
    Ctors(Vec<DefId>),
}

/// What a value binding of a scope denotes: one definition, or the candidates when constructors
/// share the name.
fn found_value(slots: &Slots) -> Option<Found> {
    if slots.ctors.len() >= 2 {
        return Some(Found::Ctors(slots.ctors.iter().map(|b| b.def).collect()));
    }
    match slots.ctors.first() {
        Some(only) => Some(Found::Def(only.def)),
        None => slots.value.map(|b| Found::Def(b.def)),
    }
}

enum Missing {
    Private(DefId),
    Absent,
}

pub(crate) struct Walker<'x, 'w, 'a> {
    mx: &'x mut Mx<'w, 'a>,
    tests: Option<usize>,
    value_log: Vec<Sym>,
    value_map: HashMap<Sym, Vec<LocalId>>,
    type_log: Vec<Sym>,
    type_map: HashMap<Sym, Vec<DefId>>,
    owners: Vec<DefId>,
    group: HashMap<(bool, Sym), Span>,
    tasks: Vec<Task>,
    /// Whether the type path being resolved names a trait, so that a name not in scope is an unknown trait.
    naming_trait: bool,
}

/// Walks the bodies of the module, setting the res of every name it decides.
pub(crate) fn walk_module(mx: &mut Mx<'_, '_>) {
    let mut walker = Walker {
        mx,
        tests: None,
        value_log: Vec::new(),
        value_map: HashMap::new(),
        type_log: Vec::new(),
        type_map: HashMap::new(),
        owners: Vec::new(),
        group: HashMap::new(),
        tasks: Vec::new(),
        naming_trait: false,
    };
    let info = walker.mx.info;
    if let Some(root) = info.parsed.tree.root() {
        walker.tasks.push(Task::Visit(root, Role::Type));
    }
    walker.run();
}

impl Walker<'_, '_, '_> {
    fn run(&mut self) {
        while let Some(task) = self.tasks.pop() {
            match task {
                Task::Visit(node, role) => self.visit(node, role),
                Task::Pop(mark) => self.pop(mark),
                Task::GroupStart => self.group.clear(),
                Task::SetTests(tests) => self.tests = tests,
                Task::PushOwner(owner) => self.owners.push(owner),
            }
        }
    }

    fn mark(&self) -> Mark {
        Mark {
            values: self.value_log.len(),
            types: self.type_log.len(),
            owners: self.owners.len(),
        }
    }

    fn pop(&mut self, mark: Mark) {
        while self.value_log.len() > mark.values {
            if let Some(name) = self.value_log.pop()
                && let Some(stack) = self.value_map.get_mut(&name)
            {
                stack.pop();
            }
        }
        while self.type_log.len() > mark.types {
            if let Some(name) = self.type_log.pop()
                && let Some(stack) = self.type_map.get_mut(&name)
            {
                stack.pop();
            }
        }
        self.owners.truncate(mark.owners);
    }

    /// Schedules the children of a node, in source order, each read in `role`.
    fn push_children(&mut self, node: usize, role: Role) {
        let info = self.mx.info;
        for child in info.parsed.tree.children(node).into_iter().rev() {
            self.tasks.push(Task::Visit(child, role));
        }
    }

    /// Schedules the children with the first read in `first` and the rest in `rest`.
    fn push_mixed(&mut self, node: usize, first: Role, rest: Role) {
        let info = self.mx.info;
        let kids = info.parsed.tree.children(node);
        for (i, &child) in kids.iter().enumerate().rev() {
            let role = if i == 0 { first } else { rest };
            self.tasks.push(Task::Visit(child, role));
        }
    }

    /// Schedules a scope: the children, then the pop to the mark taken now. An owner, if given,
    /// is pushed before the children.
    fn scoped(&mut self, node: usize, role: Role, owner: Option<DefId>) {
        let mark = self.mark();
        self.tasks.push(Task::Pop(mark));
        self.push_children(node, role);
        if let Some(owner) = owner {
            self.tasks.push(Task::PushOwner(owner));
        }
    }

    fn set(&mut self, node: usize, res: Res) {
        self.mx.set(node, res);
    }

    fn seg(&mut self, node: usize) -> Seg {
        let text = self.mx.text(node);
        Seg {
            node,
            sym: self.mx.intern(text),
            span: self.mx.span(node),
            upper: text.starts_with(|c: char| c.is_ascii_uppercase()),
        }
    }

    fn visit(&mut self, node: usize, role: Role) {
        let info = self.mx.info;
        let tree = &info.parsed.tree;
        match tree.kinds[node] {
            N::Module
            | N::Item
            | N::Derives
            | N::Where
            | N::ConstraintEq
            | N::Effects
            | N::Member
            | N::Field
            | N::Ctor
            | N::CtorRecord
            | N::Result
            | N::TypeArgs
            | N::TyRef
            | N::TyUnion
            | N::TyFn
            | N::TyTuple
            | N::TyDual
            | N::SStep
            | N::SChoice
            | N::SArm
            | N::SDual
            | N::Ann => {
                self.push_children(node, Role::Type);
            }
            N::Import
            | N::Error
            | N::Kw
            | N::Name
            | N::Wild
            | N::Unit
            | N::Int
            | N::Float
            | N::Str
            | N::LangItem
            | N::Renamed
            | N::ImportAs
            | N::ImportWith
            | N::KindArrow => {}
            N::Tests => {
                let index = self.mx.st.tests_of.get(&(node as u32)).copied();
                self.tasks.push(Task::SetTests(None));
                self.push_children(node, Role::Type);
                self.tasks.push(Task::SetTests(index));
            }
            N::Test => self.push_children(node, Role::Expr),
            N::Fn => self.scoped(node, Role::Type, None),
            N::Generics | N::Params => {
                self.push_children(node, Role::Type);
                self.tasks.push(Task::GroupStart);
            }
            N::GParam => self.gparam(node),
            N::Param => self.param(node),

            N::Row => {
                for k in tree.children(node) {
                    match tree.kinds[k] {
                        N::RowOp => self.row_op(k),
                        N::RowAll => self.row_all(k),
                        N::Path => self.path(k, Role::Type),
                        _ => {}
                    }
                }
            }
            N::TypeDecl | N::Newtype => {
                let owner = self.mx.st.node_defs.get(&(node as u32)).copied();
                self.scoped(node, Role::Type, owner);
            }
            N::Alias | N::Session | N::AssocType | N::ResOp => self.scoped(node, Role::Type, None),
            N::TraitRef => self.push_children(node, Role::Trait),
            N::ConstraintBound => {
                let kids = info_kids(self, node);
                for (at, &kid) in kids.iter().enumerate().rev() {
                    let role = if at == 0 { Role::Type } else { Role::Trait };
                    self.tasks.push(Task::Visit(kid, role));
                }
            }
            N::Trait => {
                let owner = self
                    .mx
                    .st
                    .node_defs
                    .get(&(node as u32))
                    .copied()
                    .and_then(|t| {
                        let self_sym = self.mx.cx.self_sym;
                        self.mx.cx.members.get(&(t, self_sym)).copied()
                    });
                self.scoped(node, Role::Type, owner);
            }
            N::Impl => {
                let owner = self
                    .mx
                    .st
                    .node_defs
                    .get(&(node as u32))
                    .copied()
                    .and_then(|t| {
                        let self_sym = self.mx.cx.self_sym;
                        self.mx.cx.members.get(&(t, self_sym)).copied()
                    });
                self.scoped(node, Role::Type, owner);
            }
            N::Resource => {
                let owner = self.mx.st.node_defs.get(&(node as u32)).copied();
                self.scoped(node, Role::Type, owner);
            }
            N::ResIndex => {
                self.group.clear();
                if let Some(name) = tree
                    .children(node)
                    .into_iter()
                    .find(|&k| tree.kinds[k] == N::Name)
                {
                    let text = self.mx.text(name);
                    let sym = self.mx.intern(text);
                    let span = self.mx.span(name);
                    self.declare_local(name, sym, span);
                }
                self.push_children(node, Role::Type);
            }
            N::Commute => self.commute(node),
            N::Stage => self.push_mixed(node, Role::Stage, Role::Expr),
            N::Path => self.path(node, role),
            N::Body
            | N::Binary
            | N::Write
            | N::Neg
            | N::Not
            | N::App
            | N::Tuple
            | N::Pipe
            | N::Try
            | N::Access
            | N::Index
            | N::Record
            | N::FieldInit
            | N::Range
            | N::If
            | N::Match => {
                self.push_children(node, Role::Expr);
            }
            N::For => {
                let kids = tree.children(node);
                let mark = self.mark();
                self.tasks.push(Task::Pop(mark));
                if let Some(&block) = kids.get(3) {
                    self.tasks.push(Task::Visit(block, Role::Expr));
                }
                if let Some(&pattern) = kids.get(1) {
                    self.tasks.push(Task::Visit(pattern, Role::Pattern));
                }
                self.tasks.push(Task::GroupStart);
                if let Some(&iter) = kids.get(2) {
                    self.tasks.push(Task::Visit(iter, Role::Expr));
                }
            }
            N::With => {
                let kids = tree.children(node);
                if let Some(&name) = kids.get(1) {
                    let text = self.mx.text(name);
                    let sym = self.mx.cx.names.intern(text);
                    let span = self.mx.span(name);
                    match self.lookup_type(sym) {
                        Some(def) if self.mx.cx.defs[def.0 as usize].kind == DefKind::Resource => {
                            self.set(name, Res::Def(def));
                        }
                        _ => {
                            self.report_missing(
                                Seg {
                                    node: name,
                                    sym,
                                    span,
                                    upper: false,
                                },
                                Ns::Type,
                                None,
                            );
                        }
                    }
                }
                if let Some(&block) = kids.get(3) {
                    self.tasks.push(Task::Visit(block, Role::Expr));
                }
                if let Some(&provider) = kids.get(2) {
                    self.tasks.push(Task::Visit(provider, Role::Expr));
                }
            }
            N::Block => self.scoped(node, Role::Expr, None),
            N::Let => {
                let kids = tree.children(node);
                let rest = kids.get(2..).unwrap_or(&[]);
                let (ann, value) = match rest.first() {
                    Some(&k) if tree.kinds[k] == N::Ann => (Some(k), rest.get(1).copied()),
                    first => (None, first.copied()),
                };
                if let Some(&pattern) = kids.get(1) {
                    self.tasks.push(Task::Visit(pattern, Role::Pattern));
                }
                self.tasks.push(Task::GroupStart);
                if let Some(value) = value {
                    self.tasks.push(Task::Visit(value, Role::Expr));
                }
                if let Some(ann) = ann {
                    self.tasks.push(Task::Visit(ann, Role::Type));
                }
            }
            N::Lambda => {
                let kids = tree.children(node);
                let mark = self.mark();
                self.tasks.push(Task::Pop(mark));
                if let Some(&body) = kids
                    .iter()
                    .rev()
                    .find(|&&k| !matches!(tree.kinds[k], N::LParam | N::Kw))
                {
                    self.tasks.push(Task::Visit(body, Role::Expr));
                }
                for &param in kids.iter().rev() {
                    if tree.kinds[param] == N::LParam {
                        self.tasks.push(Task::Visit(param, Role::Pattern));
                    }
                }
                self.tasks.push(Task::GroupStart);
            }
            N::LParam => {
                for k in tree.children(node).into_iter().rev() {
                    let role = if tree.kinds[k] == N::Ann {
                        Role::Type
                    } else {
                        Role::Pattern
                    };
                    self.tasks.push(Task::Visit(k, role));
                }
            }
            N::Arm => {
                let kids = tree.children(node);
                let mark = self.mark();
                self.tasks.push(Task::Pop(mark));
                if let Some(&body) = kids.get(2) {
                    self.tasks.push(Task::Visit(body, Role::Expr));
                }
                if let Some(&pattern) = kids.get(1) {
                    self.tasks.push(Task::Visit(pattern, Role::Pattern));
                }
                self.tasks.push(Task::GroupStart);
            }
            N::Select => self.push_children(node, Role::Expr),
            N::SelectArm => {
                let kids = tree.children(node);
                let mark = self.mark();
                self.tasks.push(Task::Pop(mark));
                // Timeout arm: `[Kw(|), Kw(timeout), dur_expr, body]`
                // Recv/Offer arm: `[Kw(|), pattern, Kw(receive|offer), chan_expr, body]`
                let is_timeout = kids
                    .get(1)
                    .is_some_and(|&k| tree.kinds[k] == N::Kw && self.mx.text(k) == "timeout");
                if is_timeout {
                    if let Some(&body) = kids.get(3) {
                        self.tasks.push(Task::Visit(body, Role::Expr));
                    }
                    if let Some(&dur) = kids.get(2) {
                        self.tasks.push(Task::Visit(dur, Role::Expr));
                    }
                } else {
                    if let Some(&body) = kids.get(4) {
                        self.tasks.push(Task::Visit(body, Role::Expr));
                    }
                    if let Some(&pattern) = kids.get(1) {
                        self.tasks.push(Task::Visit(pattern, Role::Pattern));
                    }
                    self.tasks.push(Task::GroupStart);
                    // Channel expression is resolved BEFORE the arm's pattern binders are in scope.
                    if let Some(&chan_expr) = kids.get(3) {
                        self.tasks.push(Task::Visit(chan_expr, Role::Expr));
                    }
                }
            }
            N::PatCtor | N::PatRecord => self.push_mixed(node, Role::Ctor, Role::Pattern),
            N::PatField | N::PatTuple => self.push_children(node, Role::Pattern),
            N::Bind => {
                let sym = self.mx.intern(self.mx.text(node));
                let span = self.mx.span(node);
                self.declare_local(node, sym, span);
            }
            _ => {}
        }
    }

    // ----- Binders -----

    /// Declares a local in the value scope, and reports a second binder of the name in the same
    /// group.
    fn declare_local(&mut self, node: usize, sym: Sym, span: Span) {
        self.check_group(true, sym, span);
        let id = LocalId(self.mx.st.locals.len() as u32);
        self.mx
            .st
            .locals
            .push(crate::ids::Local { name: sym, span });
        self.set(node, Res::Local(id));
        self.value_log.push(sym);
        self.value_map.entry(sym).or_default().push(id);
    }

    fn check_group(&mut self, values: bool, sym: Sym, span: Span) {
        if let Some(first) = self.group.get(&(values, sym)).copied() {
            let text = self.mx.name_of(sym).to_string();
            self.mx.cx.diags.push(
                Diagnostic::new(
                    Code::DuplicateName,
                    format!("`{text}` is bound more than once here"),
                )
                .with_primary(span, format!("`{text}` is bound again"))
                .with_secondary(first, "first bound here"),
            );
        } else {
            self.group.insert((values, sym), span);
        }
    }

    /// A type parameter, declared in the type scope.
    fn gparam(&mut self, node: usize) {
        let Some(name) = self.mx.child(node, N::Name) else {
            return;
        };
        let sym = self.mx.intern(self.mx.text(name));
        let span = self.mx.span(name);
        self.check_group(false, sym, span);
        let def = self.mx.add_def(New {
            kind: DefKind::TypeParam,
            name: sym,
            span,
            public: false,
            opaque: false,
            parent: None,
        });
        self.set(name, Res::Def(def));
        self.type_log.push(sym);
        self.type_map.entry(sym).or_default().push(def);
    }

    /// A parameter: its name is a local, and its type is read.
    fn param(&mut self, node: usize) {
        let info = self.mx.info;
        let tree = &info.parsed.tree;
        let kids = tree.children(node);
        if let Some(&name) = kids.iter().find(|&&k| tree.kinds[k] == N::Name) {
            let sym = self.mx.intern(self.mx.text(name));
            let span = self.mx.span(name);
            self.declare_local(name, sym, span);
        }
        if let Some(&ty) = kids.iter().find(|&&k| tree.kinds[k] != N::Name) {
            self.tasks.push(Task::Visit(ty, Role::Type));
        }
    }

    /// `commute a, b`: operations of the resource that is being declared.
    fn commute(&mut self, node: usize) {
        let Some(&owner) = self.owners.last() else {
            return;
        };
        for k in self.mx.kids(node) {
            if self.mx.kind(k) != N::Name {
                continue;
            }
            let seg = self.seg(k);
            match self.mx.cx.members.get(&(owner, seg.sym)).copied() {
                Some(op) if self.mx.cx.defs[op.0 as usize].kind == DefKind::ResourceOp => {
                    self.set(k, Res::Def(op))
                }
                _ => {
                    let name = self.mx.name_of(seg.sym).to_string();
                    self.report_member_missing(seg, owner, &name);
                }
            }
        }
    }

    // ----- Lookups -----

    fn lookup_local(&self, sym: Sym) -> Option<LocalId> {
        self.value_map
            .get(&sym)
            .and_then(|stack| stack.last().copied())
    }

    fn lookup_value(&self, sym: Sym) -> Option<Found> {
        if let Some(local) = self.lookup_local(sym) {
            return Some(Found::Local(local));
        }
        self.scoped_found(sym, Ns::Value)
    }

    /// The binding of a candidate set's result, interned in the compiler-wide table.
    fn candidates_res(&mut self, defs: Vec<DefId>) -> Res {
        Res::Candidates(self.mx.cx.intern_candidates(defs))
    }

    /// What a found value resolves a name node to.
    fn res_of_found(&mut self, found: Found) -> Res {
        match found {
            Found::Def(def) => Res::Def(def),
            Found::Local(local) => Res::Local(local),
            Found::Ctors(defs) => self.candidates_res(defs),
        }
    }

    fn lookup_type(&self, sym: Sym) -> Option<DefId> {
        if sym == self.mx.cx.self_sym
            && let Some(&owner) = self.owners.last()
        {
            return Some(owner);
        }
        if let Some(def) = self
            .type_map
            .get(&sym)
            .and_then(|stack| stack.last().copied())
        {
            return Some(def);
        }
        match self.scoped_found(sym, Ns::Type)? {
            Found::Def(def) => Some(def),
            _ => None,
        }
    }

    /// A module-level name: the test block's scope, then the module's, then the prelude's, which
    /// a module of the standard library does not see. A value name that constructors share is
    /// [`Found::Ctors`].
    fn scoped_found(&self, sym: Sym, ns: Ns) -> Option<Found> {
        let pick = |slots: &Slots| match ns {
            Ns::Value => found_value(slots),
            Ns::Type => slots.ty.map(|b| Found::Def(b.def)),
        };
        let cx = &*self.mx.cx;
        if let Some(index) = self.tests
            && let Some(found) = self
                .mx
                .st
                .tests
                .get(index)
                .and_then(|t| t.get(&sym))
                .and_then(pick)
        {
            return Some(found);
        }
        let own = &self.mx.st.scope;
        if let Some(found) = own.get(&sym).and_then(pick) {
            return Some(found);
        }
        if !self.mx.info.std
            && let Some(prelude) = cx.prelude
            && let Some(found) = cx.states[prelude.index()].exports.get(&sym).and_then(pick)
        {
            return Some(found);
        }
        if ns == Ns::Type && sym == cx.int_sym {
            return cx.int.map(Found::Def);
        }
        None
    }

    /// The meaning of a definition as the head of a path: a module, a type, or a value.
    fn cur_of(&self, def: DefId) -> Cur {
        let d = self.mx.cx.defs[def.0 as usize];
        match d.kind {
            DefKind::Module => Cur::Module(d.module),
            DefKind::Error | DefKind::TypeParam | DefKind::AssocType => Cur::Stop,
            kind if kind.is_type() => Cur::Type(def),
            _ => Cur::Stop,
        }
    }

    /// A name a module exports, in a namespace. A name the module declares but does not export is
    /// `Private`.
    fn module_member(&self, module: ModId, sym: Sym, ns: Ns) -> Result<Found, Missing> {
        let state = &self.mx.cx.states[module.index()];
        let pick = |slots: &Slots| match ns {
            Ns::Value => found_value(slots),
            Ns::Type => slots.ty.map(|b| Found::Def(b.def)),
        };
        if let Some(found) = state.exports.get(&sym).and_then(pick) {
            return Ok(found);
        }
        if let Some(bound) = state.scope.get(&sym).and_then(|slots| match ns {
            Ns::Value => slots.value,
            Ns::Type => slots.ty,
        }) {
            return Err(Missing::Private(bound.def));
        }
        Err(Missing::Absent)
    }

    // ----- Paths -----

    /// A path: its names, and the type arguments after them, which are read as types.
    fn path(&mut self, node: usize, role: Role) {
        let info = self.mx.info;
        let tree = &info.parsed.tree;
        let mut segs = Vec::new();
        let mut targs = Vec::new();
        for k in tree.children(node) {
            match tree.kinds[k] {
                N::Name => segs.push(self.seg(k)),
                N::TypeArgs => targs.push(k),
                _ => {}
            }
        }
        for t in targs.into_iter().rev() {
            self.tasks.push(Task::Visit(t, Role::Type));
        }
        if segs.is_empty() {
            return;
        }
        if role == Role::Type || role == Role::Trait {
            self.naming_trait = role == Role::Trait;
            self.type_path(&segs);
            self.naming_trait = false;
        } else {
            self.value_path(&segs, role);
        }
    }

    fn value_path(&mut self, segs: &[Seg], role: Role) {
        let head = segs[0];
        let k = segs.len() - 1;
        if k == 0 {
            self.single_value(head, role);
            return;
        }
        let mut cur = if head.upper {
            if let Some(def) = self.lookup_type(head.sym) {
                self.set(head.node, Res::Def(def));
                self.cur_of(def)
            } else if let Some(found @ (Found::Def(_) | Found::Ctors(_))) =
                self.lookup_value(head.sym)
            {
                // A constructor followed by a method or field: the rest is left for inference.
                let res = self.res_of_found(found);
                self.set(head.node, res);
                return;
            } else {
                self.report_missing(head, Ns::Type, None);
                return;
            }
        } else {
            match self.lookup_value(head.sym) {
                Some(Found::Local(local)) => {
                    self.set(head.node, Res::Local(local));
                    return;
                }
                Some(Found::Def(def)) => {
                    self.set(head.node, Res::Def(def));
                    match self.cur_of(def) {
                        cur @ Cur::Module(_) => cur,
                        _ => return,
                    }
                }
                Some(found @ Found::Ctors(_)) => {
                    let res = self.res_of_found(found);
                    self.set(head.node, res);
                    return;
                }
                // A resource's name is lowercase and lives in the type namespace: `file.read`
                // names one of its operations.
                None => match self.lookup_type(head.sym) {
                    Some(def) if self.mx.cx.defs[def.0 as usize].kind == DefKind::Resource => {
                        self.set(head.node, Res::Def(def));
                        Cur::Type(def)
                    }
                    _ => {
                        self.report_missing(head, Ns::Value, None);
                        return;
                    }
                },
            }
        };
        for i in 1..=k {
            let seg = segs[i];
            let last = i == k;
            match cur {
                Cur::Stop => return,
                Cur::Module(module) => {
                    let ns = if !last && seg.upper {
                        Ns::Type
                    } else {
                        Ns::Value
                    };
                    match self.module_member(module, seg.sym, ns) {
                        Ok(Found::Def(def)) => {
                            self.set(seg.node, Res::Def(def));
                            if last {
                                return;
                            }
                            cur = self.cur_of(def);
                        }
                        Ok(found) => {
                            let res = self.res_of_found(found);
                            self.set(seg.node, res);
                            return;
                        }
                        Err(Missing::Private(def)) => {
                            let text = self.mx.name_of(seg.sym).to_string();
                            self.mx.private(seg.span, &text, def);
                            return;
                        }
                        Err(Missing::Absent) => {
                            if i == 1
                                && let Some(res_def) = self.lookup_type(segs[0].sym)
                                && self.mx.cx.defs[res_def.0 as usize].kind == DefKind::Resource
                                && let Some(&op_def) = self.mx.cx.members.get(&(res_def, seg.sym))
                                && self.mx.cx.defs[op_def.0 as usize].kind == DefKind::ResourceOp
                            {
                                self.set(segs[0].node, Res::Def(res_def));
                                self.set(seg.node, Res::Def(op_def));
                                if last {
                                    return;
                                }
                                cur = self.cur_of(op_def);
                                continue;
                            }
                            let qualifier = segs[i - 1].sym;
                            self.report_module_missing(seg, qualifier, module, ns);
                            return;
                        }
                    }
                }
                Cur::Type(owner) => match self.mx.cx.members.get(&(owner, seg.sym)).copied() {
                    Some(def)
                        if matches!(
                            self.mx.cx.defs[def.0 as usize].kind,
                            DefKind::Constructor | DefKind::Function | DefKind::ResourceOp
                        ) =>
                    {
                        if !self.mx.visible(def) {
                            let text = self.mx.name_of(seg.sym).to_string();
                            self.mx.private(seg.span, &text, def);
                            return;
                        }
                        self.set(seg.node, Res::Def(def));
                        cur = Cur::Stop;
                    }
                    _ => {
                        let name = self.mx.name_of(seg.sym).to_string();
                        self.report_member_missing(seg, owner, &name);
                        return;
                    }
                },
            }
        }
    }

    /// A single name in an expression or a pattern.
    /// A constructor named like a type that `opaque` hides from this module: reported at the name,
    /// and whether it was. A constructor that is not hidden is not reported here.
    fn hidden_constructor(&mut self, sym: Sym, span: Span) -> bool {
        let Some(owner) = self.lookup_type(sym) else {
            return false;
        };
        let Some(&ctor) = self.mx.cx.members.get(&(owner, sym)) else {
            return false;
        };
        if self.mx.cx.defs[ctor.0 as usize].kind != DefKind::Constructor || self.mx.visible(ctor) {
            return false;
        }
        let text = self.mx.name_of(sym).to_string();
        self.mx.private(span, &text, ctor);
        true
    }

    fn single_value(&mut self, head: Seg, role: Role) {
        if head.upper {
            match self.lookup_value(head.sym) {
                Some(Found::Def(def)) => self.set(head.node, Res::Def(def)),
                Some(found @ Found::Ctors(_)) => {
                    let res = self.res_of_found(found);
                    self.set(head.node, res);
                }
                _ => {
                    if self.hidden_constructor(head.sym, head.span) {
                        return;
                    }
                    if role == Role::Ctor {
                        // A constructor of an error union's member, which inference finds by the
                        // expected type.
                        return;
                    }
                    if self.lookup_type(head.sym).is_some() {
                        let text = self.mx.name_of(head.sym).to_string();
                        self.mx.cx.diags.push(
                            Diagnostic::new(
                                Code::UnknownName,
                                format!("`{text}` is a type, not a value"),
                            )
                            .with_primary(head.span, "a type cannot be used as a value")
                            .with_help(
                                "a type's constructor has the same name when it is a record",
                            ),
                        );
                    } else {
                        self.report_missing(head, Ns::Value, None);
                    }
                }
            }
            return;
        }
        match self.lookup_value(head.sym) {
            Some(Found::Local(local)) => self.set(head.node, Res::Local(local)),
            Some(found @ Found::Ctors(_)) => {
                let res = self.res_of_found(found);
                self.set(head.node, res);
            }
            Some(Found::Def(def)) => {
                if self.mx.cx.defs[def.0 as usize].kind == DefKind::Module {
                    let text = self.mx.name_of(head.sym).to_string();
                    self.mx.cx.diags.push(
                        Diagnostic::new(
                            Code::UnknownName,
                            format!("`{text}` is a module, not a value"),
                        )
                        .with_primary(head.span, "a module cannot be used as a value")
                        .with_help("use a name inside the module, such as `module.name`"),
                    );
                } else {
                    self.set(head.node, Res::Def(def));
                }
            }
            None => {
                // A bare name in a pipe may be a method of the value, which inference finds.
                if role != Role::Stage {
                    self.report_missing(head, Ns::Value, None);
                }
            }
        }
    }

    fn type_path(&mut self, segs: &[Seg]) {
        let head = segs[0];
        let k = segs.len() - 1;
        let mut cur = if !head.upper && k >= 1 {
            match self.lookup_value(head.sym) {
                Some(Found::Def(def))
                    if self.mx.cx.defs[def.0 as usize].kind == DefKind::Module =>
                {
                    self.set(head.node, Res::Def(def));
                    self.cur_of(def)
                }
                _ => {
                    let text = self.mx.name_of(head.sym).to_string();
                    self.mx.cx.diags.push(
                        Diagnostic::new(Code::UnknownName, format!("cannot find module `{text}`"))
                            .with_primary(head.span, "not a module of this program"),
                    );
                    return;
                }
            }
        } else {
            match self.lookup_type(head.sym) {
                Some(def) => {
                    self.set(head.node, Res::Def(def));
                    self.cur_of(def)
                }
                None => {
                    self.report_missing(head, Ns::Type, None);
                    return;
                }
            }
        };
        for i in 1..=k {
            let seg = segs[i];
            match cur {
                Cur::Stop | Cur::Type(_) => return,
                Cur::Module(module) => match self.module_member(module, seg.sym, Ns::Type) {
                    Ok(Found::Def(def)) => {
                        self.set(seg.node, Res::Def(def));
                        cur = self.cur_of(def);
                    }
                    Ok(_) => return,
                    Err(Missing::Private(def)) => {
                        let text = self.mx.name_of(seg.sym).to_string();
                        self.mx.private(seg.span, &text, def);
                        return;
                    }
                    Err(Missing::Absent) => {
                        let qualifier = segs[i - 1].sym;
                        self.report_module_missing(seg, qualifier, module, Ns::Type);
                        return;
                    }
                },
            }
        }
    }

    /// A resource named in an effect row, and its operation.
    fn row_op(&mut self, node: usize) {
        let names: Vec<usize> = self
            .mx
            .kids(node)
            .into_iter()
            .filter(|&k| self.mx.kind(k) == N::Name)
            .collect();
        let Some(&resource) = names.first() else {
            return;
        };
        let Some(owner) = self.resource_name(resource) else {
            return;
        };
        let Some(&op) = names.get(1) else { return };
        let seg = self.seg(op);
        match self.mx.cx.members.get(&(owner, seg.sym)).copied() {
            Some(def) if self.mx.cx.defs[def.0 as usize].kind == DefKind::ResourceOp => {
                if self.mx.visible(def) {
                    self.set(op, Res::Def(def));
                } else {
                    let text = self.mx.name_of(seg.sym).to_string();
                    self.mx.private(seg.span, &text, def);
                }
            }
            _ => {
                let name = self.mx.name_of(seg.sym).to_string();
                self.report_member_missing(seg, owner, &name);
            }
        }
    }

    fn row_all(&mut self, node: usize) {
        if let Some(resource) = self.mx.child(node, N::Name) {
            self.resource_name(resource);
        }
    }

    /// The resource a name refers to, reporting it if there is none.
    fn resource_name(&mut self, node: usize) -> Option<DefId> {
        let seg = self.seg(node);
        match self.lookup_type(seg.sym) {
            Some(def) => {
                let kind = self.mx.cx.defs[def.0 as usize].kind;
                if kind == DefKind::Resource {
                    self.set(node, Res::Def(def));
                    Some(def)
                } else if kind == DefKind::Error {
                    None
                } else {
                    let text = self.mx.name_of(seg.sym).to_string();
                    self.mx.cx.diags.push(
                        Diagnostic::new(Code::UnknownName, format!("`{text}` is not a resource"))
                            .with_primary(seg.span, "an effect row names resources")
                            .with_help("the operations of a resource are written `resource.op`"),
                    );
                    None
                }
            }
            None => {
                self.report_missing(seg, Ns::Type, None);
                None
            }
        }
    }

    // ----- Reports -----

    /// Reports a name that is not in scope, with a close name if one is in scope and the
    /// suggestion budget allows.
    fn report_missing(&mut self, seg: Seg, ns: Ns, scope: Option<ModId>) {
        let text = self.mx.name_of(seg.sym).to_string();
        let message = match ns {
            Ns::Value => format!("cannot find value `{text}` in this scope"),
            Ns::Type => format!("cannot find type `{text}` in this scope"),
        };
        if ns == Ns::Type && self.naming_trait {
            if matches!(text.as_str(), "Plain" | "Strict" | "Send" | "Wire") {
                return;
            }
            let diagnostic = Diagnostic::new(
                Code::UnknownTrait,
                format!("`{text}` is not a trait in scope"),
            )
            .with_primary(seg.span, "no trait of this name is in scope");
            self.mx.cx.diags.push(diagnostic);
            return;
        }
        // A name that is a method of some type is called on a value, not as a function.
        let method_of = (ns == Ns::Value && scope.is_none())
            .then(|| self.method_owner(seg.sym))
            .flatten();
        let suggestion = self.suggest(&text, ns, scope);
        let mut diagnostic = Diagnostic::new(Code::UnknownName, message)
            .with_primary(seg.span, "not found in this scope");
        if let Some(owner) = method_of {
            let owner = self
                .mx
                .name_of(self.mx.cx.defs[owner.0 as usize].name)
                .to_string();
            diagnostic = diagnostic.with_help(format!(
                "`{text}` is a method of `{owner}`: call it on a value as `value.{text} ()`, or through the type as `{owner}.{text}`"
            ));
        } else if let Some(s) = suggestion {
            diagnostic = diagnostic
                .with_help(format!("did you mean `{s}`?"))
                .with_fix(
                    Fix::new(format!("change to `{s}`"), Applicability::Unsure)
                        .with_edit(seg.span, s),
                );
        }
        self.mx.cx.diags.push(diagnostic);
    }

    /// The type that declares a method of this name, the first one in definition order.
    fn method_owner(&self, sym: Sym) -> Option<DefId> {
        self.mx
            .cx
            .members
            .iter()
            .filter(|((_, member), def)| {
                *member == sym && self.mx.cx.defs[def.0 as usize].kind == DefKind::Function
            })
            .map(|((owner, _), _)| *owner)
            .min_by_key(|owner| owner.0)
    }

    fn report_module_missing(&mut self, seg: Seg, qualifier: Sym, module: ModId, ns: Ns) {
        let text = self.mx.name_of(seg.sym).to_string();
        let qualifier = self.mx.name_of(qualifier).to_string();
        let suggestion = self.suggest(&text, ns, Some(module));
        let mut diagnostic = Diagnostic::new(
            Code::UnknownName,
            format!("module `{qualifier}` has no name `{text}`"),
        )
        .with_primary(seg.span, format!("not exported by `{qualifier}`"));
        if let Some(s) = suggestion {
            diagnostic = diagnostic
                .with_help(format!("did you mean `{s}`?"))
                .with_fix(
                    Fix::new(format!("change to `{s}`"), Applicability::Unsure)
                        .with_edit(seg.span, s),
                );
        }
        self.mx.cx.diags.push(diagnostic);
    }

    fn report_member_missing(&mut self, seg: Seg, owner: DefId, text: &str) {
        let owner_name = self
            .mx
            .name_of(self.mx.cx.defs[owner.0 as usize].name)
            .to_string();
        self.mx.cx.diags.push(
            Diagnostic::new(
                Code::UnknownName,
                format!("`{owner_name}` has no constructor, function or operation named `{text}`"),
            )
            .with_primary(seg.span, "not found"),
        );
    }

    /// The name in scope closest to `text`. The candidates are the names visible at the point
    /// (or the exports of a module), and the work is bounded by the budget.
    fn suggest(&mut self, text: &str, ns: Ns, scope: Option<ModId>) -> Option<String> {
        if self.mx.cx.budget == 0 {
            return None;
        }
        self.mx.cx.budget -= 1;
        let cx = &*self.mx.cx;
        let mut candidates: Vec<Sym> = Vec::new();
        let keep = |slots: &Slots| match ns {
            Ns::Value => slots.value.is_some(),
            Ns::Type => slots.ty.is_some(),
        };
        match scope {
            Some(module) => {
                candidates.extend(
                    cx.states[module.index()]
                        .exports
                        .iter()
                        .filter(|(_, s)| keep(s))
                        .map(|(sym, _)| *sym),
                );
            }
            None => {
                match ns {
                    Ns::Value => candidates.extend(
                        self.value_map
                            .iter()
                            .filter(|(_, v)| !v.is_empty())
                            .map(|(sym, _)| *sym),
                    ),
                    Ns::Type => candidates.extend(self.type_map.keys().copied()),
                }
                let mut tables: Vec<&HashMap<Sym, Slots>> = vec![&self.mx.st.scope];
                if let Some(index) = self.tests
                    && let Some(table) = self.mx.st.tests.get(index)
                {
                    tables.push(table);
                }
                if !self.mx.info.std
                    && let Some(prelude) = cx.prelude
                {
                    tables.push(&cx.states[prelude.index()].exports);
                }
                for table in tables {
                    candidates.extend(table.iter().filter(|(_, s)| keep(s)).map(|(sym, _)| *sym));
                }
            }
        }
        candidates.sort_unstable();
        candidates.dedup();
        let names: Vec<&str> = candidates.iter().map(|&sym| cx.names.get(sym)).collect();
        closest(text, names.into_iter()).map(str::to_string)
    }
}

/// The children of a node in the walker\x27s tree.
fn info_kids(walker: &Walker<'_, '_, '_>, node: usize) -> Vec<usize> {
    walker.mx.info.parsed.tree.children(node)
}
