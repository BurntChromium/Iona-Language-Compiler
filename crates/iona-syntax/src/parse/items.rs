//! Items: imports, declarations, type bodies, traits, impls, resources and tests.

use super::types::PathMode;
use super::{Parser, Res, Stops};
use crate::token::{TokenId, TokenKind as K};
use crate::tree::NodeKind as N;

/// How the entries of a type body are read, which decides what may follow them.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Body {
    None,
    Fields,
    Ctors,
    Members,
    Other,
}

impl<'a> Parser<'a> {
    /// `[pub] import mpath [as LOWER] [with renamed, ...]`. The caller has checked that the
    /// import starts here: an `import` keyword, or `pub` before one.
    pub(crate) fn import(&mut self) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        if self.at(K::Pub) {
            let t = self.bump();
            self.leaf(N::Kw, t);
        }
        let kw = self.expect(K::Import, "`import`")?;
        self.leaf(N::Kw, kw);
        self.path(PathMode::Import)?;
        if self.at(K::As) {
            let alias = self.start();
            let t = self.bump();
            self.leaf(N::Kw, t);
            let name = self.expect(K::Lower, "a name after `as`")?;
            self.leaf(N::Name, name);
            self.finish(N::ImportAs, t, alias);
        }
        if self.at(K::With) {
            let list = self.start();
            let t = self.bump();
            self.leaf(N::Kw, t);
            loop {
                self.renamed()?;
                if self.eat(K::Comma).is_none() {
                    break;
                }
            }
            self.finish(N::ImportWith, t, list);
        }
        self.end_of_line()?;
        self.finish(N::Import, first, s);
        Ok(())
    }

    /// `name [as name]`, where a rename keeps the case of the name: both LOWER or both UPPER.
    fn renamed(&mut self) -> Res {
        let s = self.start();
        if !matches!(self.kind(), K::Lower | K::Upper) {
            return self.expected("a name to import");
        }
        let first = self.bump();
        self.leaf(N::Name, first);
        if self.at(K::As) {
            let t = self.bump();
            self.leaf(N::Kw, t);
            if !matches!(self.kind(), K::Lower | K::Upper) {
                return self.expected("a name after `as`");
            }
            let second = self.pos;
            if (self.kind() == K::Upper) != (self.toks[first as usize].kind == K::Upper) {
                return self.fail(
                    "a rename keeps the case of the name",
                    Some("both names are lowercase, or both are uppercase"),
                );
            }
            let name = self.bump();
            debug_assert_eq!(name as usize, second);
            self.leaf(N::Name, name);
        }
        self.finish(N::Renamed, first, s);
        Ok(())
    }

    /// One top-level item: `[lang STRING] [pub [opaque]] declaration`, or `tests { ... }`.
    pub(crate) fn item(&mut self) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        let mut modified = false;
        if self.word("lang") {
            let lang = self.start();
            let t = self.bump();
            self.leaf(N::Kw, t);
            let text = self.expect(K::Str, "a string after `lang`")?;
            self.leaf(N::Str, text);
            self.finish(N::LangItem, t, lang);
            modified = true;
        }
        if self.at(K::Pub) {
            let t = self.bump();
            self.leaf(N::Kw, t);
            modified = true;
            if self.at(K::Opaque) {
                let t = self.bump();
                self.leaf(N::Kw, t);
            }
        }
        if self.word("tests") && !modified {
            self.tests()?;
        } else {
            if modified && self.at(K::Impl) {
                return self.fail(
                    "an impl cannot be marked `pub` or `lang`",
                    Some("visibility belongs to the types and functions an impl provides"),
                );
            }
            self.declaration()?;
        }
        self.end_of_line()?;
        self.finish(N::Item, first, s);
        Ok(())
    }

    /// Whether the current position starts `partial fn`.
    pub(crate) fn is_partial_fn(&self) -> bool {
        self.word("partial") && self.kind_at(1) == K::Fn
    }

    /// A declaration: a function, type, alias, session, trait, resource or impl.
    pub(crate) fn declaration(&mut self) -> Res {
        match self.kind() {
            K::Fn => self.fn_decl(),
            K::Lower if self.is_partial_fn() => self.fn_decl(),
            K::Type => self.type_decl(),
            K::Alias => self.alias(),
            K::Session => self.session(),
            K::Trait => self.trait_decl(),
            K::Resource => self.resource(),
            K::Impl => self.impl_decl(),
            _ => self.fail(
                "expected a declaration",
                Some(
                    "a declaration starts with `fn`, `partial fn`, `type`, `alias`, `session`, \
                     `trait`, `impl` or `resource`",
                ),
            ),
        }
    }

    /// `[partial] fn NAME [generics] params [-> result] [effects] [where] [= body]`.
    pub(crate) fn fn_decl(&mut self) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        if self.is_partial_fn() {
            let p = self.bump();
            self.leaf(N::Kw, p);
        }
        let kw = self.expect(K::Fn, "`fn`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Lower, "a function name")?;
        self.leaf(N::Name, name);
        if self.at(K::LBracket) {
            self.generics()?;
        }
        self.params()?;
        if self.at(K::Arrow) {
            self.result()?;
        }
        if self.at(K::Comma) {
            return self.fail(
                "parameters are not separated by commas",
                Some("each parameter is in its own parentheses: `(a : Int) (b : Int)`"),
            );
        }
        if matches!(self.kind(), K::Bang | K::BangBang) {
            self.effects()?;
        }
        if self.at(K::Where) {
            self.where_clause()?;
        }
        if self.at(K::Assign) {
            let body = self.start();
            let t = self.bump();
            self.expr()?;
            self.finish(N::Body, t, body);
        }
        self.finish(N::Fn, first, s);
        Ok(())
    }

    /// `( ) | param { param }`, where a param is `(LOWER : type)`.
    pub(crate) fn params(&mut self) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        if self.at(K::LParen) && self.kind_at(1) == K::RParen {
            self.bump();
            self.bump();
            self.finish(N::Params, first, s);
            return Ok(());
        }
        if !self.at(K::LParen) {
            return self.expected("the parameters `(name : type)`");
        }
        while self.at(K::LParen) {
            let param = self.start();
            self.bump();
            let name = self.expect(K::Lower, "a parameter name")?;
            self.leaf(N::Name, name);
            self.expect(K::Colon, "`:` after the parameter name")?;
            if self.at(K::Lower)
                && matches!(self.text_of(self.pos), "unique" | "local")
                && !matches!(self.kind_at(1), K::RParen | K::Comma)
            {
                let q = self.bump();
                self.leaf(N::Kw, q);
            }
            self.type_()?;
            if self.at(K::Comma) {
                return self.fail(
                    "expected `)`",
                    Some("parameters are written `(a : A) (b : B)`, one group each"),
                );
            }
            self.expect(K::RParen, "`)`")?;
            self.finish(N::Param, name, param);
        }
        self.finish(N::Params, first, s);
        Ok(())
    }

    /// `[ GParam, ... ]`, where a parameter is `UPPER [: kind]`.
    pub(crate) fn generics(&mut self) -> Res {
        let s = self.start();
        let open = self.expect(K::LBracket, "`[`")?;
        loop {
            let param = self.start();
            let name = self.expect(K::Upper, "a type parameter")?;
            self.leaf(N::Name, name);
            if self.eat(K::Colon).is_some() {
                self.kind_()?;
            }
            self.finish(N::GParam, name, param);
            if self.eat(K::Comma).is_none() {
                break;
            }
        }
        self.expect(K::RBracket, "`]`")?;
        self.finish(N::Generics, open, s);
        Ok(())
    }

    /// `-> type`.
    fn result(&mut self) -> Res {
        let s = self.start();
        let arrow = self.expect(K::Arrow, "`->`")?;
        self.type_()?;
        self.finish(N::Result, arrow, s);
        Ok(())
    }

    /// `!` row, or `!!`.
    pub(crate) fn effects(&mut self) -> Res {
        let s = self.start();
        let bang = self.bump();
        if self.text_of(bang as usize) == "!!" {
            self.leaf(N::Effects, bang);
            return Ok(());
        }
        match self.kind() {
            K::LBrace => self.row()?,
            K::Upper => {
                let row = self.start();
                let name = self.pos as TokenId;
                self.path(PathMode::Type)?;
                self.finish(N::Row, name, row);
            }
            _ => return self.expected("`{` or a row name after `!`"),
        }
        self.finish(N::Effects, bang, s);
        Ok(())
    }

    /// `{ entry, ... [| e] }`, where an entry is a row name, `resource.op["index"]` or `resource.*`,
    /// and an optional tail `| e` makes the row open.
    pub(crate) fn row(&mut self) -> Res {
        let s = self.start();
        let open = self.expect(K::LBrace, "`{`")?;
        if !self.at(K::RBrace) && !self.at(K::Pipe) {
            loop {
                match self.kind() {
                    K::Upper => self.path(PathMode::Type)?,
                    K::Lower => {
                        let entry = self.start();
                        let resource = self.bump();
                        self.leaf(N::Name, resource);
                        self.expect(K::Dot, "`.` after a resource name")?;
                        if self.at(K::Star) {
                            let star = self.bump();
                            self.finish(N::RowAll, star, entry);
                        } else {
                            let op = self.expect(K::Lower, "an operation name")?;
                            self.leaf(N::Name, op);
                            if self.eat(K::LBracket).is_some() {
                                let index = self.expect(K::Str, "an index string")?;
                                self.leaf(N::Str, index);
                                self.expect(K::RBracket, "`]`")?;
                            }
                            self.finish(N::RowOp, op, entry);
                        }
                    }
                    _ => return self.expected("a row entry"),
                }
                if self.eat(K::Comma).is_none() {
                    break;
                }
                if self.at(K::Pipe) || self.at(K::RBrace) {
                    break;
                }
            }
        }
        if self.eat(K::Pipe).is_some() {
            let tail = if self.at(K::Lower) || self.at(K::Upper) {
                self.bump()
            } else {
                return self.expected("an effect row variable after `|`");
            };
            self.leaf(N::RowTail, tail);
        }
        self.expect(K::RBrace, "`}`")?;
        self.finish(N::Row, open, s);
        Ok(())
    }

    /// `where constraint, ...`.
    pub(crate) fn where_clause(&mut self) -> Res {
        let s = self.start();
        let t = self.expect(K::Where, "`where`")?;
        loop {
            self.constraint()?;
            if self.eat(K::Comma).is_none() {
                break;
            }
        }
        self.finish(N::Where, t, s);
        Ok(())
    }

    fn constraint(&mut self) -> Res {
        let s = self.start();
        self.type_()?;
        match self.kind() {
            K::Colon => {
                let t = self.bump();
                loop {
                    self.path(PathMode::Type)?;
                    if self.eat(K::Plus).is_none() {
                        break;
                    }
                }
                self.finish(N::ConstraintBound, t, s);
            }
            K::EqEq => {
                let t = self.bump();
                self.type_()?;
                self.finish(N::ConstraintEq, t, s);
            }
            _ => return self.expected("`:` or `==` in a constraint"),
        }
        Ok(())
    }

    /// `type NAME [generics] [derives] { ... }`, or `type NAME [generics] = type [derives]
    /// [{ members }]` for a distinct type.
    fn type_decl(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Type, "`type`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Upper, "a type name")?;
        self.leaf(N::Name, name);
        if self.at(K::LBracket) {
            self.generics()?;
        }
        if self.eat(K::Assign).is_some() {
            self.type_()?;
            if self.at(K::Derives) {
                self.derives()?;
            }
            if self.at(K::LBrace) {
                self.type_body(true)?;
            }
            self.finish(N::Newtype, kw, s);
            return Ok(());
        }
        if self.at(K::Derives) {
            self.derives()?;
        }
        self.type_body(false)?;
        self.finish(N::TypeDecl, kw, s);
        Ok(())
    }

    /// `derives bound, ...`.
    pub(crate) fn derives(&mut self) -> Res {
        let s = self.start();
        let t = self.expect(K::Derives, "`derives`")?;
        self.leaf(N::Kw, t);
        loop {
            self.path(PathMode::Type)?;
            if self.eat(K::Comma).is_none() {
                break;
            }
        }
        self.finish(N::Derives, t, s);
        Ok(())
    }

    /// The body of a record or sum (fields or constructors, then functions), or of a distinct
    /// type (functions only). Entries are checked one at a time, and a bad entry is recovered
    /// from.
    fn type_body(&mut self, distinct: bool) -> Res {
        self.expect(K::LBrace, "`{`")?;
        let mut mode = Body::None;
        loop {
            self.skip_separators();
            if matches!(self.kind(), K::RBrace | K::Eof) {
                break;
            }
            let entry = if distinct {
                Body::Members
            } else if self.at(K::Pipe) {
                Body::Ctors
            } else if matches!(self.kind(), K::Pub | K::Fn) || self.is_partial_fn() {
                Body::Members
            } else if self.kind() == K::Lower && self.kind_at(1) == K::Colon {
                Body::Fields
            } else {
                Body::Other
            };
            let problem = match (mode, entry) {
                (Body::Members, Body::Fields | Body::Ctors) => {
                    Some("fields and constructors come before the functions")
                }
                (Body::Fields, Body::Ctors) | (Body::Ctors, Body::Fields) => {
                    Some("a type body holds fields or constructors, never both")
                }
                _ => None,
            };
            if entry != Body::Other {
                mode = if mode == Body::Members {
                    Body::Members
                } else {
                    entry
                };
            }
            let stops = if entry == Body::Ctors {
                Stops::PIPE
            } else {
                Stops::NONE
            };
            self.guarded(stops, move |p| {
                if let Some(message) = problem {
                    return p.fail(message, None);
                }
                match entry {
                    Body::Ctors => p.ctor()?,
                    Body::Fields => p.field()?,
                    Body::Members => p.member()?,
                    _ => return p.expected("a field, a constructor or a function"),
                }
                match p.kind() {
                    K::Comma => {
                        p.bump();
                        Ok(())
                    }
                    K::Sep | K::RBrace | K::Pipe => Ok(()),
                    _ => p.expected("`,` or the end of the line after an entry"),
                }
            });
        }
        self.expect(K::RBrace, "`}`")?;
        Ok(())
    }

    /// `NAME : type`.
    fn field(&mut self) -> Res {
        let s = self.start();
        let name = self.expect(K::Lower, "a field name")?;
        self.leaf(N::Name, name);
        self.expect(K::Colon, "`:` after the field name")?;
        self.type_()?;
        self.finish(N::Field, name, s);
        Ok(())
    }

    /// `| NAME type ...`, or `| NAME { field, ... }`.
    fn ctor(&mut self) -> Res {
        let s = self.start();
        let bar = self.expect(K::Pipe, "`|`")?;
        self.leaf(N::Kw, bar);
        let name = self.expect(K::Upper, "a constructor name")?;
        self.leaf(N::Name, name);
        if self.at(K::LBrace) {
            self.bump();
            loop {
                self.skip_separators();
                if self.at(K::RBrace) {
                    break;
                }
                self.field()?;
                if self.eat(K::Comma).is_some() || self.at(K::Sep) {
                    continue;
                }
                break;
            }
            self.expect(K::RBrace, "`}`")?;
            self.finish(N::CtorRecord, bar, s);
        } else {
            while self.starts_atype() {
                self.atype()?;
            }
            self.finish(N::Ctor, bar, s);
        }
        Ok(())
    }

    /// `[pub] fn ...` in a type body.
    fn member(&mut self) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        if self.at(K::Pub) {
            let t = self.bump();
            self.leaf(N::Kw, t);
        }
        self.fn_decl()?;
        self.finish(N::Member, first, s);
        Ok(())
    }

    /// `alias NAME [generics] = (type | row)`.
    fn alias(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Alias, "`alias`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Upper, "an alias name")?;
        self.leaf(N::Name, name);
        if self.at(K::LBracket) {
            self.generics()?;
        }
        self.expect(K::Assign, "`=`")?;
        if self.at(K::LBrace) {
            self.row()?;
        } else {
            self.type_()?;
        }
        self.finish(N::Alias, kw, s);
        Ok(())
    }

    /// `session NAME [generics] = stype`.
    fn session(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Session, "`session`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Upper, "a session name")?;
        self.leaf(N::Name, name);
        if self.at(K::LBracket) {
            self.generics()?;
        }
        self.expect(K::Assign, "`=`")?;
        self.stype()?;
        self.finish(N::Session, kw, s);
        Ok(())
    }

    /// `trait NAME [generics] [where] { functions and associated types }`.
    fn trait_decl(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Trait, "`trait`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Upper, "a trait name")?;
        self.leaf(N::Name, name);
        if self.at(K::LBracket) {
            self.generics()?;
        }
        if self.at(K::Where) {
            self.where_clause()?;
        }
        self.expect(K::LBrace, "`{`")?;
        self.member_list(|p| {
            if p.at(K::Type) {
                p.assoc_type(false)
            } else {
                p.fn_decl()
            }
        })?;
        self.finish(N::Trait, kw, s);
        Ok(())
    }

    /// `impl [generics] trait for type [where] { functions and associated types }`.
    fn impl_decl(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Impl, "`impl`")?;
        self.leaf(N::Kw, kw);
        if self.at(K::LBracket) {
            self.generics()?;
        }
        let trait_ref = self.start();
        let first = self.pos as TokenId;
        self.path(PathMode::Type)?;
        self.finish(N::TraitRef, first, trait_ref);
        self.expect(K::For, "`for`")?;
        self.type_()?;
        if self.at(K::Where) {
            self.where_clause()?;
        }
        self.expect(K::LBrace, "`{`")?;
        self.member_list(|p| {
            if p.at(K::Type) {
                p.assoc_type(true)
            } else {
                p.fn_decl()
            }
        })?;
        self.finish(N::Impl, kw, s);
        Ok(())
    }

    /// `type NAME [generics] [: kind]` in a trait, or `type NAME [generics] = type` in an impl.
    fn assoc_type(&mut self, in_impl: bool) -> Res {
        let s = self.start();
        let kw = self.expect(K::Type, "`type`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Upper, "an associated type name")?;
        self.leaf(N::Name, name);
        if self.at(K::LBracket) {
            self.generics()?;
        }
        if in_impl {
            self.expect(K::Assign, "`=`")?;
            self.type_()?;
        } else if self.eat(K::Colon).is_some() {
            self.kind_()?;
        }
        self.finish(N::AssocType, kw, s);
        Ok(())
    }

    /// The members between braces: each is recovered from on its own, and each must end its line.
    fn member_list(&mut self, entry: impl Fn(&mut Self) -> Res) -> Res {
        loop {
            self.skip_separators();
            if matches!(self.kind(), K::RBrace | K::Eof) {
                break;
            }
            self.guarded(Stops::NONE, |p| {
                entry(p)?;
                match p.kind() {
                    K::Sep | K::RBrace => Ok(()),
                    _ => p.expected("the end of the line after a member"),
                }
            });
        }
        self.expect(K::RBrace, "`}`")?;
        Ok(())
    }

    /// `resource NAME { operations }`.
    fn resource(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Resource, "`resource`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Lower, "a resource name")?;
        self.leaf(N::Name, name);
        self.expect(K::LBrace, "`{`")?;
        self.member_list(|p| p.resource_member())?;
        self.finish(N::Resource, kw, s);
        Ok(())
    }

    fn resource_member(&mut self) -> Res {
        let s = self.start();
        if self.word("commute") {
            let t = self.bump();
            self.leaf(N::Kw, t);
            loop {
                let name = self.expect(K::Lower, "an operation name")?;
                self.leaf(N::Name, name);
                if self.eat(K::Comma).is_none() {
                    break;
                }
            }
            self.finish(N::Commute, t, s);
            return Ok(());
        }
        if self.word("index") {
            let t = self.bump();
            self.leaf(N::Kw, t);
            self.type_()?;
            self.finish(N::ResIndex, t, s);
            return Ok(());
        }
        let kw = self.expect(K::Fn, "`fn`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Lower, "an operation name")?;
        self.leaf(N::Name, name);
        if self.at(K::LBracket) {
            let index = self.start();
            let open = self.bump();
            let index_name = self.expect(K::Lower, "an index name")?;
            self.leaf(N::Name, index_name);
            self.expect(K::Colon, "`:` after the index name")?;
            self.type_()?;
            self.expect(K::RBracket, "`]`")?;
            self.finish(N::ResIndex, open, index);
        }
        if self.at(K::LParen) {
            self.params()?;
        }
        self.expect(K::Arrow, "`->`")?;
        self.type_()?;
        self.finish(N::ResOp, kw, s);
        Ok(())
    }

    /// `tests { declarations, impls and test blocks }`.
    pub(crate) fn tests(&mut self) -> Res {
        let s = self.start();
        let kw = self.bump();
        self.leaf(N::Kw, kw);
        self.expect(K::LBrace, "`{`")?;
        loop {
            self.skip_separators();
            if matches!(self.kind(), K::RBrace | K::Eof) {
                break;
            }
            self.guarded(Stops::NONE, |p| {
                if p.word("test") {
                    p.test_block()?;
                } else {
                    let item = p.start();
                    let first = p.pos as TokenId;
                    p.declaration()?;
                    p.finish(N::Item, first, item);
                }
                match p.kind() {
                    K::Sep | K::RBrace | K::Eof => Ok(()),
                    _ => p.expected("the end of the line after a test or declaration"),
                }
            });
        }
        self.expect(K::RBrace, "`}`")?;
        self.finish(N::Tests, kw, s);
        Ok(())
    }

    /// `test STRING block`.
    fn test_block(&mut self) -> Res {
        let s = self.start();
        let kw = self.bump();
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Str, "a test name")?;
        self.leaf(N::Str, name);
        self.block()?;
        self.finish(N::Test, kw, s);
        Ok(())
    }
}
