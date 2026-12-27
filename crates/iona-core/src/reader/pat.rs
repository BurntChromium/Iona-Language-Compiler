//! Patterns. A pattern is read top down. Its sub-patterns are read before the pattern node is
//! emitted, so the nodes come out in postorder like the expressions do.
//!
//! A binder's annotation is written into the binder's node, and checked against the type the
//! pattern meets by inference. A match on a reference is a match by reference: inference gives each
//! binder beneath it a reference to its field, so nothing here depends on the scrutinee's type.

use iona_base::{Code, Diagnostic, Span};

use super::expr::{Checker, Stop, Task};
use crate::ids::TypeId;
use crate::program::Kind;

impl Checker<'_, '_, '_> {
    /// Reads one pattern, binding its locals. Binders in one pattern must have distinct names.
    /// `levels` is the pattern's nesting: the top pattern of an arm or a `let` is one level.
    pub fn pat(&mut self, sx: u32, first_local: u32, levels: usize) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        let origin = tree.span(sx);
        if !tree.nodes[sx as usize].is_list {
            let text = tree.atom(sx).expect("an atom");
            if text == "_" {
                self.wildcard(origin);
                return Ok(());
            }
            if let Ok(value) = text.parse::<i64>() {
                let index = self.body.literals.len() as u32;
                self.body.literals.push(value);
                self.emit(Kind::PLit, index, origin, None, self.body.len());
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
                let local = self.bind(name, origin);
                let ty = annotated.unwrap_or(self.unknown);
                self.body
                    .push(Kind::PVar, local.raw(), origin, ty, None, self.body.len());
                Ok(())
            }
            Some(_) => self.ctor_pattern(sx, kids, first_local, levels),
            _ => Err(self.syntax(
                origin,
                "a pattern is `_`, an integer, `(bind name type)` or `(Ctor pattern*)`",
            )),
        }
    }

    /// A wildcard: a local no name refers to, so Own sees the value it takes and drops it at the
    /// end of its scope.
    fn wildcard(&mut self, origin: Span) {
        let local = self.bind_anonymous("_", origin);
        self.undo.push((String::new(), local));
        self.emit(Kind::PVar, local.raw(), origin, None, self.body.len());
    }

    fn ctor_pattern(
        &mut self,
        sx: u32,
        kids: &[u32],
        first_local: u32,
        levels: usize,
    ) -> Result<(), Stop> {
        let tree = self.ctx.tree;
        let origin = tree.span(sx);
        if levels > iona_base::limits::MAX_PATTERN_DEPTH {
            // The pattern is too deep to read. It is reported once; the body is not kept, so no
            // later pass sees a pattern past the limit.
            self.fail(
                Diagnostic::new(
                    Code::MatchTooComplex,
                    "this pattern is nested too deeply to check",
                )
                .with_primary(origin, "add a catch-all `_` arm, or split the pattern"),
            );
            return Ok(());
        }
        let name = self.simple(kids[0])?;
        let subs = &kids[1..];
        let Some((ctor, count, decl_span)) = self.ctor_info(name) else {
            self.fail(
                Diagnostic::new(Code::UnknownName, format!("no constructor named `{name}`"))
                    .with_primary(tree.span(kids[0]), "this constructor is not declared"),
            );
            // Still read the sub-patterns, so that their binders are in scope.
            for &sub in subs.iter().rev() {
                self.tasks.push(Task::Pat {
                    sx: sub,
                    first_local,
                    levels: levels + 1,
                });
            }
            return Ok(());
        };
        if count != subs.len() {
            self.fail(
                Diagnostic::new(
                    Code::WrongArgumentCount,
                    format!(
                        "`{name}` has {count} field{}, but the pattern has {}",
                        super::expr::plural(count),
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
                    decl_span,
                    format!(
                        "`{name}` is declared with {count} field{}",
                        super::expr::plural(count)
                    ),
                ),
            );
        }
        let start = self.body.len();
        self.tasks.push(Task::PatCtor {
            start,
            ctor,
            origin,
        });
        for &sub in subs.iter().rev() {
            self.tasks.push(Task::Pat {
                sx: sub,
                first_local,
                levels: levels + 1,
            });
        }
        Ok(())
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
}
