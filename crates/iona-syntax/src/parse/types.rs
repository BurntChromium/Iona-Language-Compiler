//! Paths, types, kinds and session types.

use super::{Parser, Res};
use crate::token::{TokenId, TokenKind as K};
use crate::tree::NodeKind as N;

/// Where a path is read, which decides how its names and type arguments may be written.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PathMode {
    /// A name in an expression: `a.b[T].c`, with type arguments after any segment.
    Expr,
    /// The name of a pipeline stage: type arguments only after the last segment.
    Stage,
    /// A type or a bound: module names in lowercase, then type names in uppercase, with type
    /// arguments only after the last.
    Type,
    /// A constructor in a pattern: as a type, without type arguments.
    Pattern,
    /// A module path in an import: lowercase names only.
    Import,
}

impl<'a> Parser<'a> {
    /// A dotted name, with type arguments where the mode allows them. Emits a `Path`.
    pub(crate) fn path(&mut self, mode: PathMode) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        loop {
            let is_upper = self.kind() == K::Upper;
            match self.kind() {
                K::Lower | K::Upper => {}
                K::Session if mode == PathMode::Import => {}
                _ => {
                    return self.expected(match mode {
                        PathMode::Import => "a module name",
                        PathMode::Type | PathMode::Pattern => "a type name",
                        _ => "a name",
                    });
                }
            }
            if mode == PathMode::Import && is_upper {
                return self.expected("a module name");
            }
            if matches!(mode, PathMode::Type | PathMode::Pattern)
                && !is_upper
                && self.kind_at(1) != K::Dot
            {
                return self.expected("a type name");
            }
            let name = self.bump();
            self.leaf(N::Name, name);
            let mut type_args = false;
            // In an expression, a `[` after a lowercase name may be an index, which `postfix` takes.
            let index = mode == PathMode::Expr
                && !is_upper
                && self.at(K::LBracket)
                && self.bracket_is_index();
            if self.at(K::LBracket)
                && !index
                && !matches!(mode, PathMode::Import | PathMode::Pattern)
            {
                self.type_args()?;
                type_args = true;
            }
            if !self.at(K::Dot) {
                break;
            }
            let next = self.kind_at(1);
            let continues = match mode {
                PathMode::Expr => matches!(next, K::Lower | K::Upper),
                PathMode::Stage => !type_args && matches!(next, K::Lower | K::Upper),
                PathMode::Type | PathMode::Pattern => {
                    !type_args
                        && if is_upper {
                            next == K::Upper
                        } else {
                            matches!(next, K::Lower | K::Upper)
                        }
                }
                PathMode::Import => matches!(next, K::Lower | K::Session),
            };
            if !continues {
                break;
            }
            self.bump();
        }
        self.finish(N::Path, first, s);
        Ok(())
    }

    /// `[ targ, ... ]`, where a targ is a type or a row.
    pub(crate) fn type_args(&mut self) -> Res {
        let s = self.start();
        let open = self.expect(K::LBracket, "`[`")?;
        loop {
            if self.at(K::LBrace) {
                self.row()?;
            } else {
                self.type_()?;
            }
            if self.eat(K::Comma).is_none() {
                break;
            }
        }
        self.expect(K::RBracket, "`]`")?;
        self.finish(N::TypeArgs, open, s);
        Ok(())
    }

    /// A type: a union of type terms, `type | type`.
    pub(crate) fn type_(&mut self) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        self.type_term()?;
        let mut members = 1;
        while self.eat(K::Pipe).is_some() {
            self.type_term()?;
            members += 1;
        }
        if members > 1 {
            self.finish(N::TyUnion, first, s);
        }
        Ok(())
    }

    /// `view atype`, `mut atype`, a function type, or an atomic type.
    fn type_term(&mut self) -> Res {
        match self.kind() {
            K::View => self.type_ref(),
            K::Mut if self.kind_at(1) != K::Fn => self.type_ref(),
            K::Once | K::Mut | K::Fn => self.nested(|p| p.fn_type()),
            _ => self.atype(),
        }
    }

    fn type_ref(&mut self) -> Res {
        let s = self.start();
        let t = self.bump();
        self.atype()?;
        self.finish(N::TyRef, t, s);
        Ok(())
    }

    /// `[once] [mut] fn ( ) -> type [effects]`, with each parameter in parentheses.
    fn fn_type(&mut self) -> Res {
        let s = self.start();
        if self.at(K::Once) {
            let t = self.bump();
            self.leaf(N::Kw, t);
        }
        if self.at(K::Mut) {
            let t = self.bump();
            self.leaf(N::Kw, t);
        }
        let kw = self.expect(K::Fn, "`fn`")?;
        self.leaf(N::Kw, kw);
        if !self.at(K::LParen) {
            return self.expected("`(` after `fn`");
        }
        if self.kind_at(1) == K::RParen {
            self.bump();
            self.bump();
        } else {
            while self.at(K::LParen) {
                self.bump();
                self.type_()?;
                self.expect(K::RParen, "`)`")?;
            }
        }
        self.expect(K::Arrow, "`->`")?;
        self.type_()?;
        if matches!(self.kind(), K::Bang | K::BangBang) {
            self.effects()?;
        }
        self.finish(N::TyFn, kw, s);
        Ok(())
    }

    /// Whether the current token can begin an atomic type.
    pub(crate) fn starts_atype(&self) -> bool {
        match self.kind() {
            K::Upper | K::LParen => true,
            K::Lower => self.word("dual") || self.kind_at(1) == K::Dot,
            _ => false,
        }
    }

    /// An atomic type: a path, `dual` of one, `()`, `(type)`, or a tuple.
    pub(crate) fn atype(&mut self) -> Res {
        self.nested(|p| p.atype_inner())
    }

    fn atype_inner(&mut self) -> Res {
        let s = self.start();
        match self.kind() {
            K::Upper | K::Lower if !(self.word("dual") && self.kind_at(1) != K::Dot) => {
                self.path(PathMode::Type)
            }
            K::Lower => {
                let t = self.bump();
                self.leaf(N::Kw, t);
                self.atype()?;
                self.finish(N::TyDual, t, s);
                Ok(())
            }
            K::LParen => {
                let open = self.bump();
                if self.eat(K::RParen).is_some() {
                    self.leaf(N::Unit, open);
                    return Ok(());
                }
                self.type_()?;
                if self.at(K::Comma) {
                    while self.eat(K::Comma).is_some() {
                        self.type_()?;
                    }
                    self.expect(K::RParen, "`)`")?;
                    self.finish(N::TyTuple, open, s);
                } else {
                    self.expect(K::RParen, "`)`")?;
                }
                Ok(())
            }
            _ => self.expected("a type"),
        }
    }

    /// A kind: `UPPER`, `( kind )`, or `kind -> kind`, which is right associative.
    pub(crate) fn kind_(&mut self) -> Res {
        let mut arrows: Vec<(usize, TokenId)> = Vec::new();
        loop {
            let s = self.start();
            match self.kind() {
                K::Upper => {
                    let name = self.bump();
                    self.leaf(N::Name, name);
                }
                K::LParen => {
                    self.bump();
                    self.nested(|p| p.kind_())?;
                    self.expect(K::RParen, "`)`")?;
                }
                _ => return self.expected("a kind"),
            }
            if self.at(K::Arrow) {
                let arrow = self.bump();
                arrows.push((s, arrow));
            } else {
                break;
            }
        }
        while let Some((s, arrow)) = arrows.pop() {
            self.finish(N::KindArrow, arrow, s);
        }
        Ok(())
    }

    /// A session type. A chain of `send`/`recv` steps is a loop; the tail is a choice, `end`,
    /// `dual`, a session name, or a parenthesized session type.
    pub(crate) fn stype(&mut self) -> Res {
        self.nested(|p| p.stype_chain())
    }

    fn stype_chain(&mut self) -> Res {
        let mut steps: Vec<(usize, TokenId)> = Vec::new();
        while self.word("send") || self.word("recv") {
            let s = self.start();
            let t = self.bump();
            self.leaf(N::Kw, t);
            self.atype()?;
            if !self.word("then") {
                return self.fail(
                    "expected `then` after the message type",
                    Some("a session step is written `send T then S` or `recv T then S`"),
                );
            }
            self.bump();
            steps.push((s, t));
        }
        let s = self.start();
        if self.word("end") {
            let t = self.bump();
            self.leaf(N::Kw, t);
        } else if self.word("choose") || self.word("offer") {
            let t = self.bump();
            self.leaf(N::Kw, t);
            self.path(PathMode::Type)?;
            self.expect(K::LBrace, "`{`")?;
            self.skip_separators();
            if self.at(K::RBrace) {
                return self.expected("at least one arm, `| Label -> ...`");
            }
            loop {
                self.skip_separators();
                if matches!(self.kind(), K::RBrace | K::Eof) {
                    break;
                }
                self.guarded(super::Stops::NONE, |p| p.session_arm());
            }
            self.expect(K::RBrace, "`}`")?;
            self.finish(N::SChoice, t, s);
        } else if self.word("dual") && self.kind_at(1) != K::Dot {
            let t = self.bump();
            self.leaf(N::Kw, t);
            self.stype()?;
            self.finish(N::SDual, t, s);
        } else if matches!(self.kind(), K::Upper | K::Lower) {
            self.path(PathMode::Type)?;
        } else if self.at(K::LParen) {
            self.bump();
            self.stype()?;
            self.expect(K::RParen, "`)`")?;
        } else {
            return self.expected("a session type");
        }
        while let Some((s, t)) = steps.pop() {
            self.finish(N::SStep, t, s);
        }
        Ok(())
    }

    /// `| UPPER -> stype`.
    fn session_arm(&mut self) -> Res {
        let s = self.start();
        let bar = self.expect(K::Pipe, "`|` to start a choice")?;
        self.leaf(N::Kw, bar);
        let label = self.expect(K::Upper, "a label")?;
        self.leaf(N::Name, label);
        self.expect(K::Arrow, "`->`")?;
        self.stype()?;
        self.finish(N::SArm, bar, s);
        Ok(())
    }
}
