//! Patterns. A pattern is checked against the type of the value it matches, top down. Its
//! sub-patterns are checked before the pattern node is emitted, so the nodes come out in
//! postorder like the expressions do.
//!
//! A match on a reference is a match by reference: each binder beneath it gets a reference to
//! its field, so the reference is written into the pattern's type, not into the binder's name.

use iona_base::{Code, Diagnostic, Span};

use super::expr::{Checker, Stop, Task};
use crate::ids::{DefId, TypeId};
use crate::program::{DefKind, Kind, Named};
use crate::types::Ty;
use std::rc::Rc;

/// What a checker needs from a constructor: its data type, and its fields' types and spans.
pub(super) struct CtorInfo {
    pub def: DefId,
    pub data: DefId,
    pub span: Span,
    pub fields: Rc<[Named]>,
}

impl<'c, 't, 'a> Checker<'c, 't, 'a> {
    /// The constructor with this name, if there is one.
    pub fn ctor_fields(&self, name: &str) -> Option<CtorInfo> {
        let def = *self.names.values.get(name)?;
        let definition = &self.ctx.program.defs[def.index()];
        match &definition.kind {
            DefKind::Ctor { data, fields, .. } => Some(CtorInfo {
                def,
                data: *data,
                span: definition.span,
                fields: Rc::clone(fields),
            }),
            _ => None,
        }
    }

    /// Checks one pattern against `expected` (`None` when the value had an error), binding
    /// its locals. Binders in one pattern must have distinct names. `levels` is the pattern's
    /// nesting: the top pattern of an arm or a `let` is one level.
    pub fn pat(
        &mut self,
        sx: u32,
        expected: Option<TypeId>,
        first_local: u32,
        levels: usize,
    ) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        let origin = tree.span(sx);
        if !tree.nodes[sx as usize].is_list {
            let text = tree.atom(sx).expect("an atom");
            if text == "_" {
                self.wildcard(origin, expected);
                return Ok(());
            }
            if text.parse::<i64>().is_ok() {
                let value: i64 = text.parse().expect("checked above");
                self.check_literal_pattern(origin, expected);
                let index = self.body.literals.len() as u32;
                self.body.literals.push(value);
                let ty = expected.unwrap_or_else(|| self.int_type());
                self.emit(Kind::PLit, index, origin, Some(ty), None, self.body.len());
                return Ok(());
            }
            return Err(self.syntax(
                origin,
                "a pattern is `_`, an integer, `(bind name type)` or `(Ctor pattern*)`",
            ));
        }
        let kids = tree.children(sx);
        match kids.first().and_then(|&k| tree.atom(k)) {
            Some("bind") => {
                if kids.len() != 3 {
                    return Err(self.syntax(origin, "a binder is `(bind name type)`"));
                }
                let name = self.simple(kids[1])?;
                let annotated = self.resolve_ty(kids[2])?;
                let ty = match (expected, annotated) {
                    (Some(want), Some(got)) if want != got => {
                        let (want_s, got_s) = (self.show(want), self.show(got));
                        self.fail(
                            Diagnostic::new(
                                Code::TypeMismatch,
                                format!("expected `{want_s}`, found `{got_s}`"),
                            )
                            .with_primary(origin, format!("this binds a `{got_s}`")),
                        );
                        annotated
                    }
                    (_, Some(got)) => Some(got),
                    (want, None) => want,
                };
                let previous = self
                    .locals
                    .get(name)
                    .and_then(|stack| stack.last())
                    .copied();
                if let Some(previous) = previous.filter(|p| p.raw() >= first_local) {
                    let first = self.local_span[previous.index()];
                    self.fail(
                        Diagnostic::new(
                            Code::DuplicateName,
                            format!("`{name}` is bound twice in one pattern"),
                        )
                        .with_primary(origin, "bound again here")
                        .with_secondary(first, "first bound here"),
                    );
                }
                let local = self.bind(name, ty, origin);
                self.emit(Kind::PVar, local.raw(), origin, ty, None, self.body.len());
                Ok(())
            }
            Some(_) if tree.nodes[sx as usize].is_list => {
                self.ctor_pattern(sx, kids, expected, first_local, levels)
            }
            _ => Err(self.syntax(
                origin,
                "a pattern is `_`, an integer, `(bind name type)` or `(Ctor pattern*)`",
            )),
        }
    }

    /// A wildcard: a local no name refers to, so Own sees the value it takes and drops it at the
    /// end of its scope.
    fn wildcard(&mut self, origin: Span, expected: Option<TypeId>) {
        let local = self.bind_anonymous("_", expected, origin);
        self.undo.push((String::new(), local));
        self.emit(
            Kind::PVar,
            local.raw(),
            origin,
            expected,
            None,
            self.body.len(),
        );
    }

    fn ctor_pattern(
        &mut self,
        sx: u32,
        kids: &[u32],
        expected: Option<TypeId>,
        first_local: u32,
        levels: usize,
    ) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        let origin = tree.span(sx);
        if levels > iona_base::limits::MAX_PATTERN_DEPTH {
            // The pattern is too deep to read. It is reported once, and the subtree is replaced
            // by a wildcard, so no later pass sees a pattern past the limit. The body is not kept.
            self.fail(
                Diagnostic::new(
                    Code::MatchTooComplex,
                    "this pattern is nested too deeply to check",
                )
                .with_primary(origin, "add a catch-all `_` arm, or split the pattern"),
            );
            self.too_deep = true;
            self.wildcard(origin, expected);
            return Ok(());
        }
        let name = self.simple(kids[0])?;
        let subs = &kids[1..];
        let info = match self.ctor_fields(name) {
            Some(info) => info,
            None => {
                self.fail(
                    Diagnostic::new(Code::UnknownName, format!("no constructor named `{name}`"))
                        .with_primary(tree.span(kids[0]), "this constructor is not declared"),
                );
                // Still check the sub-patterns, so that their binders are in scope.
                for &sub in subs.iter().rev() {
                    self.tasks.push(Task::Pat {
                        sx: sub,
                        expected: None,
                        first_local,
                        levels: levels + 1,
                    });
                }
                return Ok(());
            }
        };
        // A match on a reference is a match by reference, and its binders are references.
        let (mode, base) = match expected {
            Some(ty) => self.deref_once(ty),
            None => (None, self.data_type(info.data)),
        };
        let data_ty = self.data_type(info.data);
        let matches_data = base == data_ty;
        if !matches_data {
            let shown = self.show(base);
            self.fail(
                Diagnostic::new(
                    Code::TypeMismatch,
                    format!(
                        "expected `{shown}`, found a pattern for `{}`",
                        self.ctx.program.defs[info.data.index()].name
                    ),
                )
                .with_primary(origin, format!("`{}` is not `{shown}`", name)),
            );
        }
        if info.fields.len() != subs.len() {
            self.fail(
                Diagnostic::new(
                    Code::WrongArgumentCount,
                    format!(
                        "`{name}` has {} field{}, but the pattern has {}",
                        info.fields.len(),
                        super::expr::plural(info.fields.len()),
                        subs.len()
                    ),
                )
                .with_primary(
                    origin,
                    format!(
                        "{} sub-pattern{} here",
                        subs.len(),
                        super::expr::plural(subs.len())
                    ),
                )
                .with_secondary(
                    info.span,
                    format!(
                        "`{name}` is declared with {} field{}",
                        info.fields.len(),
                        super::expr::plural(info.fields.len())
                    ),
                ),
            );
        }
        let node_ty = match expected {
            Some(ty) if matches_data => ty,
            _ => data_ty,
        };
        let usable = matches_data && info.fields.len() == subs.len();
        let mut sub_types = Vec::with_capacity(subs.len());
        for (i, _) in subs.iter().enumerate() {
            let field_ty = match info.fields.get(i) {
                Some(&Named {
                    ty: Some(field), ..
                }) if usable => Some(match mode {
                    Some(rm) => self.intern_ref(rm, field),
                    None => field,
                }),
                _ => None,
            };
            sub_types.push(field_ty);
        }
        let start = self.body.len();
        self.tasks.push(Task::PatCtor {
            start,
            ctor: info.def,
            ty: node_ty,
            origin,
        });
        for (&sub, expected) in subs.iter().zip(sub_types).rev() {
            self.tasks.push(Task::Pat {
                sx: sub,
                expected,
                first_local,
                levels: levels + 1,
            });
        }
        Ok(())
    }

    fn check_literal_pattern(&mut self, origin: Span, expected: Option<TypeId>) {
        let Some(ty) = expected else { return };
        let (_, base) = self.deref_once(ty);
        let int = self.int_type();
        if base != int {
            let shown = self.show(ty);
            self.fail(
                Diagnostic::new(
                    Code::TypeMismatch,
                    format!("expected `{shown}`, found an integer pattern"),
                )
                .with_primary(origin, "this pattern matches an `Int`"),
            );
        }
    }

    /// Resolves a type written in a binder. Reports unknown names; a syntax error stops.
    fn resolve_ty(&mut self, node: u32) -> Result<Option<TypeId>, Stop> {
        let mut sub = super::items::Ctx {
            tree: self.ctx.tree,
            program: &mut *self.ctx.program,
            diags: &mut *self.ctx.diags,
        };
        super::items::resolve_type(&mut sub, self.names, node)
    }

    fn int_type(&mut self) -> TypeId {
        self.ctx.program.types.intern(Ty::Int)
    }

    fn data_type(&mut self, def: DefId) -> TypeId {
        self.ctx.program.types.intern(Ty::Data(def))
    }
}
