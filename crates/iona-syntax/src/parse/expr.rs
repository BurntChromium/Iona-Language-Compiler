//! Expressions, blocks, forms (`match`, `if`, lambdas, `speculate`) and patterns.
//!
//! The operator levels are loops: a chain at one level is one node per operator, each covering
//! everything from the chain's start, so `a - b - c` is left nested without recursion.

use iona_base::{Code, Diagnostic};

use super::types::PathMode;
use super::{Parser, Res, Stops};
use crate::token::{INT_MIN_MAGNITUDE, TokenId, TokenKind as K, int_value};
use crate::tree::NodeKind as N;

impl<'a> Parser<'a> {
    /// An expression, which may be a write `place := value`.
    pub(crate) fn expr(&mut self) -> Res {
        self.nested(|p| {
            let s = p.start();
            p.pipe()?;
            if p.at(K::ColonEq) {
                let t = p.bump();
                p.pipe()?;
                p.finish(N::Write, t, s);
                if p.at(K::ColonEq) {
                    return p.fail(
                        "`:=` does not chain",
                        Some("write one place per `:=`, on its own line"),
                    );
                }
            }
            Ok(())
        })
    }

    /// `disj { |> stage }`.
    fn pipe(&mut self) -> Res {
        let s = self.start();
        self.disj()?;
        let mut first_bar: Option<TokenId> = None;
        while self.at(K::PipeGt) {
            let bar = self.bump();
            first_bar.get_or_insert(bar);
            self.stage()?;
        }
        if let Some(bar) = first_bar {
            self.finish(N::Pipe, bar, s);
        }
        Ok(())
    }

    /// A pipeline stage: a function name, its arguments, and any `?` on the call.
    fn stage(&mut self) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        if !matches!(self.kind(), K::Lower | K::Upper) {
            return self.expected("a function name after `|>`");
        }
        self.path(PathMode::Stage)?;
        while self.starts_arg() {
            self.postfix()?;
        }
        self.finish(N::Stage, first, s);
        while self.at(K::Question) {
            let t = self.bump();
            self.finish(N::Try, t, s);
        }
        Ok(())
    }

    /// `conj { or conj }`.
    fn disj(&mut self) -> Res {
        let s = self.start();
        self.conj()?;
        while self.at(K::Or) {
            let t = self.bump();
            self.conj()?;
            self.finish(N::Binary, t, s);
        }
        Ok(())
    }

    /// `neg { and neg }`.
    fn conj(&mut self) -> Res {
        let s = self.start();
        self.neg()?;
        while self.at(K::And) {
            let t = self.bump();
            self.neg()?;
            self.finish(N::Binary, t, s);
        }
        Ok(())
    }

    /// `not neg | cmp`.
    fn neg(&mut self) -> Res {
        if self.at(K::Not) {
            return self.nested(|p| {
                let s = p.start();
                let t = p.bump();
                p.neg()?;
                p.finish(N::Not, t, s);
                Ok(())
            });
        }
        self.cmp()
    }

    /// `sum [cmp-op sum]`. Comparisons do not chain.
    fn cmp(&mut self) -> Res {
        let s = self.start();
        self.sum()?;
        if is_comparison(self.kind()) {
            let t = self.bump();
            self.sum()?;
            self.finish(N::Binary, t, s);
            if is_comparison(self.kind()) {
                return self.fail(
                    "comparisons do not chain",
                    Some("join the comparisons with `and`, as in `a < b and b < c`"),
                );
            }
        }
        Ok(())
    }

    /// `prod { (+ | -) prod }`.
    fn sum(&mut self) -> Res {
        let s = self.start();
        self.prod()?;
        while matches!(self.kind(), K::Plus | K::Minus) {
            let t = self.bump();
            self.prod()?;
            self.finish(N::Binary, t, s);
        }
        Ok(())
    }

    /// `unary { (* | / | %) unary }`.
    fn prod(&mut self) -> Res {
        let s = self.start();
        self.unary()?;
        while matches!(self.kind(), K::Star | K::Slash | K::Percent) {
            let t = self.bump();
            self.unary()?;
            self.finish(N::Binary, t, s);
        }
        Ok(())
    }

    /// `- unary | try`.
    fn unary(&mut self) -> Res {
        if self.at(K::Minus) {
            return self.nested(|p| {
                let s = p.start();
                let t = p.bump();
                if p.at(K::Int) {
                    p.min_ok = p.pos;
                }
                p.unary()?;
                p.finish(N::Neg, t, s);
                Ok(())
            });
        }
        self.try_expr()
    }

    /// `app { ? }`.
    fn try_expr(&mut self) -> Res {
        let s = self.start();
        self.app()?;
        while self.at(K::Question) {
            let t = self.bump();
            self.finish(N::Try, t, s);
        }
        Ok(())
    }

    /// `postfix { arg }`, or a form on its own.
    fn app(&mut self) -> Res {
        if self.starts_form() {
            return self.form();
        }
        let s = self.start();
        let first = self.pos as TokenId;
        self.postfix()?;
        let mut args = 0usize;
        while self.starts_arg() {
            self.postfix()?;
            args += 1;
        }
        if args > 0 {
            self.finish(N::App, first, s);
        }
        Ok(())
    }

    /// Whether the current token can begin an argument of an application.
    pub(crate) fn starts_arg(&self) -> bool {
        match self.kind() {
            K::Lower | K::Upper | K::Int | K::Float | K::Str | K::LParen => true,
            K::LBrace => !self.no_brace,
            _ => false,
        }
    }

    fn starts_form(&self) -> bool {
        matches!(self.kind(), K::Match | K::If | K::Fn | K::For | K::With)
            || (self.word("select") && self.kind_at(1) == K::LBrace)
    }

    fn form(&mut self) -> Res {
        if self.word("select") && self.kind_at(1) == K::LBrace {
            return self.select_expr();
        }
        match self.kind() {
            K::Match => self.match_expr(),
            K::If => self.if_expr(),
            K::Fn => self.lambda(),
            K::For => self.for_expr(),
            K::With => self.with_expr(),
            _ => self.expected("an expression"),
        }
    }

    /// Whether the `[` at the current token opens an index rather than type arguments. This is the
    /// one place the choice is made, from the tokens alone: a list of type arguments has a comma at
    /// its top level, or begins with an uppercase name or a brace (a type or an effect row), and
    /// anything else is an index. The parser cannot tell a local from a function, so the rule
    /// is about the bracket's contents only; `v[i]` and `v[0]` are indexes, `f[Int]` is not.
    pub(crate) fn bracket_is_index(&self) -> bool {
        if matches!(self.kind_at(1), K::Upper | K::LBrace) {
            return false;
        }
        let mut depth = 0usize;
        for offset in 1..self.toks.len().saturating_sub(self.pos) {
            match self.kind_at(offset) {
                K::LParen | K::LBracket | K::LBrace => depth += 1,
                K::RParen | K::RBrace | K::RBracket if depth == 0 => return true,
                K::RParen | K::RBrace | K::RBracket => depth -= 1,
                K::Comma if depth == 0 => return false,
                _ => {}
            }
        }
        true
    }

    /// An atom with its `.name` reads and `[index]` suffixes. A name's dotted path is part of the
    /// `Path`, so a `[` after a path's last lowercase name is taken here.
    pub(crate) fn postfix(&mut self) -> Res {
        let s = self.start();
        self.atom()?;
        loop {
            if self.at(K::Dot) {
                self.bump();
                if !matches!(self.kind(), K::Lower | K::Upper) {
                    return self.expected("a field or method name after `.`");
                }
                let name = self.bump();
                self.leaf(N::Name, name);
                if self.at(K::LBracket) && !self.bracket_is_index() {
                    self.type_args()?;
                }
                self.finish(N::Access, name, s);
            } else if self.at(K::LBracket) {
                let open = self.bump();
                let saved = std::mem::replace(&mut self.no_brace, false);
                let index = self.expr();
                self.no_brace = saved;
                index?;
                self.expect(K::RBracket, "`]`")?;
                self.finish(N::Index, open, s);
            } else {
                return Ok(());
            }
        }
    }

    fn atom(&mut self) -> Res {
        match self.kind() {
            K::Int => self.int_literal(),
            K::Float => {
                let t = self.bump();
                self.leaf(N::Float, t);
                Ok(())
            }
            K::Str => {
                let t = self.bump();
                self.leaf(N::Str, t);
                Ok(())
            }
            K::Lower | K::Upper => self.path_expr(),
            K::LParen => {
                let s = self.start();
                let open = self.bump();
                let saved = std::mem::replace(&mut self.no_brace, false);
                let result = self.paren_contents(s, open);
                self.no_brace = saved;
                result
            }
            K::LBrace if !self.no_brace => self.block(),
            _ => self.expected("an expression"),
        }
    }

    /// An integer literal. `2^63` is valid only directly after a unary minus.
    fn int_literal(&mut self) -> Res {
        let t = self.bump();
        if int_value(self.text_of(t as usize)) == INT_MIN_MAGNITUDE && self.min_ok != t as usize {
            self.report(
                Code::NumberTooLarge,
                "integer literal is too large",
                "the largest integer is 9223372036854775807; `-9223372036854775808` is the smallest",
                t,
            );
        }
        self.leaf(N::Int, t);
        Ok(())
    }

    /// Records a diagnostic on a token that the parse goes on past.
    pub(crate) fn report(&mut self, code: Code, message: &str, help: &str, at: TokenId) {
        let index = at as usize;
        let diagnostic = Diagnostic::new(code, message)
            .with_primary(self.span_of(index), "here")
            .with_help(help);
        self.push_diagnostic(diagnostic, index);
    }

    /// `(`, then `)`, a parenthesized expression, or a tuple. The `(` is already consumed.
    fn paren_contents(&mut self, s: usize, open: TokenId) -> Res {
        if self.eat(K::RParen).is_some() {
            self.leaf(N::Unit, open);
            return Ok(());
        }
        self.expr()?;
        if self.at(K::Comma) {
            while self.eat(K::Comma).is_some() {
                self.expr()?;
            }
            self.expect(K::RParen, "`)`")?;
            self.finish(N::Tuple, open, s);
        } else {
            self.expect(K::RParen, "`)`")?;
        }
        Ok(())
    }

    /// A name, and a record literal if one follows it. The record rule: a `{` after a path
    /// that ends in an uppercase name starts a record when `}` or `name =` follows it.
    fn path_expr(&mut self) -> Res {
        let s = self.start();
        let first = self.pos as TokenId;
        self.path(PathMode::Expr)?;
        let ends_upper = self.pos > 0 && self.toks[self.pos - 1].kind == K::Upper;
        if self.at(K::LBrace) && ends_upper && self.record_follows() {
            // In a condition or a scrutinee the `{` opens a block, unless it is `name =`: no block
            // begins so, which makes this a record written without parentheses. It is read as a
            // record and reported, so the parse goes on past it. `{ }` there is still a block.
            // In a `with r = Provider { ... } { ... }` header, record literals are allowed directly.
            let bare = self.kind_at(1) == K::Lower;
            if !self.no_brace || self.in_with_header || bare {
                if self.no_brace && !self.in_with_header {
                    self.report(
                        Code::SyntaxError,
                        "a record literal in an `if` condition or a `match` scrutinee needs parentheses",
                        "wrap the record literal in parentheses, as in `(Point { x = 1 })`",
                        first,
                    );
                }
                self.record_fields()?;
                self.finish(N::Record, first, s);
            }
        }
        Ok(())
    }

    /// Whether the `{` at the current token opens a record: `}` or `name =` follows it.
    fn record_follows(&self) -> bool {
        match self.kind_at(1) {
            K::RBrace => true,
            K::Lower => self.kind_at(2) == K::Assign,
            _ => false,
        }
    }

    /// `{ name = expr, ... }`, from the `{` to the `}`.
    fn record_fields(&mut self) -> Res {
        self.expect(K::LBrace, "`{`")?;
        loop {
            self.skip_separators();
            if self.at(K::RBrace) {
                break;
            }
            let s = self.start();
            let name = self.expect(K::Lower, "a field name")?;
            self.leaf(N::Name, name);
            self.expect(K::Assign, "`=` after the field name")?;
            self.expr()?;
            self.finish(N::FieldInit, name, s);
            if self.eat(K::Comma).is_some() || self.at(K::Sep) {
                continue;
            }
            if self.at(K::RBrace) {
                break;
            }
            return self.expected("`,` or `}` after a field");
        }
        self.expect(K::RBrace, "`}`")?;
        Ok(())
    }

    /// `{ item SEP ... }`: a block of `let`s and expressions, the last of which is its value.
    pub(crate) fn block(&mut self) -> Res {
        // A block is not counted against the nesting limit itself: each of its items is an
        // expression or a `let`, and those count, so a block counts once.
        let s = self.start();
        let open = self.expect(K::LBrace, "`{`")?;
        let saved = std::mem::replace(&mut self.no_brace, false);
        let result = self.block_items();
        self.no_brace = saved;
        result?;
        self.finish(N::Block, open, s);
        Ok(())
    }

    fn block_items(&mut self) -> Res {
        let mut items = 0usize;
        loop {
            self.skip_separators();
            if matches!(self.kind(), K::RBrace | K::Eof) {
                break;
            }
            self.guarded(Stops::NONE, |p| p.block_item());
            items += 1;
        }
        if items == 0 {
            return self.expected("an expression in the block");
        }
        self.expect(K::RBrace, "`}`")?;
        Ok(())
    }

    fn block_item(&mut self) -> Res {
        if self.word("return") && !matches!(self.kind_at(1), K::Sep | K::RBrace | K::Eof) {
            return self.fail(
                "there is no `return`",
                Some(
                    "a block's value is its last expression; use `if` or `match` to choose \
                     between values",
                ),
            );
        }
        if self.at(K::Let) {
            self.let_item()?;
        } else {
            self.expr()?;
        }
        match self.kind() {
            K::Sep | K::RBrace | K::Eof => Ok(()),
            _ => self.expected("the end of the line or `}`"),
        }
    }

    /// `let pattern [: type] = expr`.
    fn let_item(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Let, "`let`")?;
        self.leaf(N::Kw, kw);
        let pattern_at = self.pos;
        self.pattern()?;
        if self.at(K::Colon) {
            let ann = self.start();
            let colon = self.bump();
            self.type_()?;
            self.finish(N::Ann, colon, ann);
        }
        if self.kind() == K::Lower && self.text_of(pattern_at) == "mut" {
            return self.fail(
                "`let` binds a value once; there is no `mut`",
                Some("a name's value does not change: write a new `let`, or write the place with `:=`"),
            );
        }
        self.expect(K::Assign, "`=`")?;
        self.expr()?;
        self.finish(N::Let, kw, s);
        Ok(())
    }

    /// `match scrutinee { arms }`.
    fn match_expr(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Match, "`match`")?;
        self.leaf(N::Kw, kw);
        self.scrutinee()?;
        self.expect(K::LBrace, "`{` to open the arms")?;
        let mut arms = 0usize;
        loop {
            self.skip_separators();
            if matches!(self.kind(), K::RBrace | K::Eof) {
                break;
            }
            self.guarded(Stops::PIPE, |p| p.arm());
            arms += 1;
        }
        if arms == 0 {
            return self.expected("an arm `| pattern -> expression`");
        }
        self.expect(K::RBrace, "`}`")?;
        self.finish(N::Match, kw, s);
        Ok(())
    }

    /// `| pattern -> expr`.
    fn arm(&mut self) -> Res {
        let s = self.start();
        let bar = self.expect(K::Pipe, "`|` to start an arm")?;
        self.leaf(N::Kw, bar);
        self.pattern()?;
        self.expect(K::Arrow, "`->`")?;
        self.expr()?;
        if !matches!(self.kind(), K::Pipe | K::RBrace | K::Sep | K::Eof) {
            return self.expected("`|` or `}` after the arm");
        }
        self.finish(N::Arm, bar, s);
        Ok(())
    }

    /// `select { | (val, ch) = receive c -> body | Label ch = offer c -> body | timeout ms -> body }`.
    fn select_expr(&mut self) -> Res {
        let s = self.start();
        let kw = self.bump();
        self.leaf(N::Kw, kw);
        self.expect(K::LBrace, "`{` to open the select arms")?;
        let mut arms = 0usize;
        loop {
            self.skip_separators();
            if matches!(self.kind(), K::RBrace | K::Eof) {
                break;
            }
            self.guarded(Stops::PIPE, |p| p.select_arm());
            arms += 1;
        }
        if arms == 0 {
            return self.expected("at least one select arm");
        }
        self.expect(K::RBrace, "`}`")?;
        self.finish(N::Select, kw, s);
        Ok(())
    }

    /// One arm of a `select` expression.
    fn select_arm(&mut self) -> Res {
        let s = self.start();
        let bar = self.expect(K::Pipe, "`|` to start a select arm")?;
        self.leaf(N::Kw, bar);
        if self.word("timeout") {
            let tkw = self.bump();
            self.leaf(N::Kw, tkw);
            self.expr()?;
            self.expect(K::Arrow, "`->`")?;
            self.expr()?;
        } else {
            self.pattern()?;
            self.expect(K::Assign, "`=`")?;
            if self.word("receive") || self.word("offer") {
                let op = self.bump();
                self.leaf(N::Kw, op);
            } else {
                return self.expected("`receive` or `offer`");
            }
            self.expr()?;
            self.expect(K::Arrow, "`->`")?;
            self.expr()?;
        }
        if !matches!(self.kind(), K::Pipe | K::RBrace | K::Sep | K::Eof) {
            return self.expected("`|` or `}` after the select arm");
        }
        self.finish(N::SelectArm, bar, s);
        Ok(())
    }

    /// The expression of a `match` or `if`. A `{` there ends it rather than starting a block
    /// or a record, unless it is inside parentheses.
    fn scrutinee(&mut self) -> Res {
        let saved = std::mem::replace(&mut self.no_brace, true);
        let result = self.expr();
        self.no_brace = saved;
        result
    }

    /// `if cond block [else (block | if)]`. An `else if` chain is a loop: each `if` in the chain
    /// is pushed on a stack and completed at the end, innermost first.
    fn if_expr(&mut self) -> Res {
        let mut pending: Vec<(usize, TokenId)> = Vec::new();
        loop {
            let s = self.start();
            let kw = self.expect(K::If, "`if`")?;
            self.leaf(N::Kw, kw);
            self.scrutinee()?;
            if !self.at(K::LBrace) {
                return self.fail(
                    "expected `{`",
                    Some("`if` takes blocks: write `if c { ... } else { ... }`"),
                );
            }
            self.block()?;
            pending.push((s, kw));
            if self.eat(K::Else).is_none() {
                break;
            }
            if self.at(K::If) {
                continue;
            }
            self.block()?;
            break;
        }
        while let Some((s, kw)) = pending.pop() {
            self.finish(N::If, kw, s);
        }
        Ok(())
    }

    /// `for pattern in iter block`, where `iter` is `disj [.. disj]`.
    fn for_expr(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::For, "`for`")?;
        self.leaf(N::Kw, kw);
        self.pattern()?;
        if !self.word("in") {
            return self.expected("`in` after the `for` pattern");
        }
        self.bump();
        let saved = std::mem::replace(&mut self.no_brace, true);
        let iter_res = (|| {
            let rs = self.start();
            self.disj()?;
            if self.at(K::DotDot) {
                let dotdot = self.bump();
                self.disj()?;
                self.finish(N::Range, dotdot, rs);
            }
            Ok(())
        })();
        self.no_brace = saved;
        iter_res?;
        if !self.at(K::LBrace) {
            return self.fail(
                "expected `{`",
                Some("`for` takes a block: write `for i in 0..n { ... }`"),
            );
        }
        self.block()?;
        self.finish(N::For, kw, s);
        Ok(())
    }

    /// `with resource = provider block`.
    fn with_expr(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::With, "`with`")?;
        self.leaf(N::Kw, kw);
        let name = self.expect(K::Lower, "a resource name after `with`")?;
        self.leaf(N::Name, name);
        self.expect(K::Assign, "`=` after the resource name")?;
        let saved = std::mem::replace(&mut self.no_brace, true);
        let saved_with = std::mem::replace(&mut self.in_with_header, true);
        let res = self.expr();
        self.no_brace = saved;
        self.in_with_header = saved_with;
        res?;
        if !self.at(K::LBrace) {
            return self.fail(
                "expected `{`",
                Some("`with` takes a block: write `with r = provider { ... }`"),
            );
        }
        self.block()?;
        self.finish(N::With, kw, s);
        Ok(())
    }

    /// `fn lparam { lparam } -> expr`.
    fn lambda(&mut self) -> Res {
        let s = self.start();
        let kw = self.expect(K::Fn, "`fn`")?;
        self.leaf(N::Kw, kw);
        let mut params = 0usize;
        while matches!(self.kind(), K::Lower | K::Underscore | K::LParen) {
            self.lparam()?;
            params += 1;
        }
        if params == 0 {
            return self.expected("a parameter");
        }
        if self.at(K::Assign) {
            return self.fail(
                "a lambda is written `fn x -> body`",
                Some("a named function is declared at the top level, as `fn name (x : T) -> R = body`"),
            );
        }
        self.expect(K::Arrow, "`->`")?;
        self.expr()?;
        self.finish(N::Lambda, kw, s);
        Ok(())
    }

    /// A lambda parameter: a name, `_`, `()`, or `(pattern [: type])`.
    fn lparam(&mut self) -> Res {
        let s = self.start();
        let t = self.pos as TokenId;
        match self.kind() {
            K::Lower => {
                self.bump();
                self.leaf(N::Bind, t);
            }
            K::Underscore => {
                self.bump();
                self.leaf(N::Wild, t);
            }
            _ => {
                self.bump();
                if self.eat(K::RParen).is_some() {
                    self.leaf(N::Unit, t);
                } else {
                    self.pattern()?;
                    if self.at(K::Colon) {
                        let ann = self.start();
                        let colon = self.bump();
                        self.type_()?;
                        self.finish(N::Ann, colon, ann);
                    }
                    self.expect(K::RParen, "`)`")?;
                }
            }
        }
        self.finish(N::LParam, t, s);
        Ok(())
    }

    // ----- Patterns -----

    /// A pattern: a constructor with argument patterns, a record pattern, or an atom.
    pub(crate) fn pattern(&mut self) -> Res {
        self.nested(|p| {
            if p.starts_constructor() {
                let s = p.start();
                let first = p.pos as TokenId;
                p.path(PathMode::Pattern)?;
                if p.at(K::LBrace) {
                    return p.record_pattern(first, s);
                }
                while p.starts_patom() {
                    p.patom()?;
                }
                p.finish(N::PatCtor, first, s);
                return Ok(());
            }
            p.patom()
        })
    }

    /// Whether a constructor name begins here: an uppercase name, or a module path.
    fn starts_constructor(&self) -> bool {
        match self.kind() {
            K::Upper => true,
            K::Lower => self.kind_at(1) == K::Dot,
            _ => false,
        }
    }

    fn starts_patom(&self) -> bool {
        matches!(
            self.kind(),
            K::Underscore | K::Lower | K::Upper | K::Int | K::Float | K::Str | K::Minus | K::LParen
        )
    }

    /// `{ name = pattern, ... }` after a constructor.
    fn record_pattern(&mut self, first: TokenId, s: usize) -> Res {
        self.expect(K::LBrace, "`{`")?;
        loop {
            self.skip_separators();
            if self.at(K::RBrace) {
                break;
            }
            let field = self.start();
            let name = self.expect(K::Lower, "a field name")?;
            self.leaf(N::Name, name);
            self.expect(K::Assign, "`=` after the field name")?;
            self.pattern()?;
            self.finish(N::PatField, name, field);
            if self.eat(K::Comma).is_some() || self.at(K::Sep) {
                continue;
            }
            if self.at(K::RBrace) {
                break;
            }
            return self.expected("`,` or `}` after a field");
        }
        self.expect(K::RBrace, "`}`")?;
        self.finish(N::PatRecord, first, s);
        Ok(())
    }

    /// An atomic pattern: `_`, a binder, a constructor without arguments, a literal (negative
    /// ones too), `()`, `(pattern)` or a tuple.
    fn patom(&mut self) -> Res {
        let s = self.start();
        let t = self.pos as TokenId;
        match self.kind() {
            K::Underscore => {
                self.bump();
                self.leaf(N::Wild, t);
                Ok(())
            }
            K::Lower if self.kind_at(1) != K::Dot => {
                self.bump();
                self.leaf(N::Bind, t);
                Ok(())
            }
            K::Lower | K::Upper => {
                self.path(PathMode::Pattern)?;
                self.finish(N::PatCtor, t, s);
                Ok(())
            }
            K::Int => self.int_literal(),
            K::Float => {
                self.bump();
                self.leaf(N::Float, t);
                Ok(())
            }
            K::Str => {
                self.bump();
                self.leaf(N::Str, t);
                Ok(())
            }
            K::Minus => {
                self.bump();
                match self.kind() {
                    K::Int => {
                        self.min_ok = self.pos;
                        self.int_literal()?;
                    }
                    K::Float => {
                        let number = self.bump();
                        self.leaf(N::Float, number);
                    }
                    _ => return self.expected("a number after `-`"),
                }
                self.finish(N::Neg, t, s);
                Ok(())
            }
            K::LParen => {
                self.bump();
                if self.eat(K::RParen).is_some() {
                    self.leaf(N::Unit, t);
                    return Ok(());
                }
                self.pattern()?;
                if self.at(K::Comma) {
                    while self.eat(K::Comma).is_some() {
                        self.pattern()?;
                    }
                    self.expect(K::RParen, "`)`")?;
                    self.finish(N::PatTuple, t, s);
                } else {
                    self.expect(K::RParen, "`)`")?;
                }
                Ok(())
            }
            _ => self.expected("a pattern"),
        }
    }
}

fn is_comparison(kind: K) -> bool {
    matches!(kind, K::EqEq | K::NotEq | K::Lt | K::Le | K::Gt | K::Ge)
}
