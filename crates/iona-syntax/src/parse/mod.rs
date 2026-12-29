//! The parser: one forward pass over the tokens, building the postorder tree with no
//! backtracking. Every construct either completes or fails; a failure is one diagnostic, and
//! the innermost list of items (statements, arms, members, top-level items) wraps the failed
//! item in an `Error` node, skips to the next separator or closing bracket, and goes on.
//!
//! Postorder means a node is pushed when it is complete, after its children. A construct
//! records the position where it starts and pushes its node with the size that covers
//! everything since then. Long chains (operators, pipes, arguments, `else if`, session steps)
//! are loops that remember their starts on a small stack, so they never recurse.

mod expr;
mod items;
mod types;

use iona_base::limits::MAX_SYNTAX_NESTING;
use iona_base::{Code, Diagnostic, FileId, Span};

use crate::lex::{Doc, lex};
use crate::token::{Token, TokenId, TokenKind};
use crate::tree::{NodeKind, Tree};

/// The result of parsing one file.
#[derive(Debug)]
pub struct Parsed {
    /// The tokens, including the separators the lexer inserted and the final `Eof`.
    pub tokens: Vec<Token>,
    pub tree: Tree,
    pub docs: Vec<Doc>,
    pub module_doc: Option<Span>,
    /// The lexical diagnostics, then the syntax diagnostics.
    pub diagnostics: Vec<Diagnostic>,
}

/// Lexes and parses one file. The tree always covers the file's tokens and is well formed,
/// whatever the input.
pub fn parse(file: FileId, text: &str) -> Parsed {
    let lexed = lex(file, text);
    let mut parser = Parser::new(text, &lexed.tokens);
    parser.module();
    let Parser {
        tree,
        diagnostics: syntax,
        ..
    } = parser;
    let mut diagnostics = lexed.diagnostics;
    diagnostics.extend(syntax);
    Parsed {
        tokens: lexed.tokens,
        tree,
        docs: lexed.docs,
        module_doc: lexed.module_doc,
        diagnostics,
    }
}

/// The failure of a construct. The diagnostic is already recorded; the innermost list of items
/// recovers from it.
#[derive(Debug)]
pub(crate) struct Bail;

pub(crate) type Res<T = ()> = Result<T, Bail>;

/// Where error recovery stops, besides a separator or a closing bracket at the same depth.
#[derive(Clone, Copy)]
pub(crate) struct Stops {
    /// Item keywords (`fn`, `type`, ...), for a list of top-level items.
    pub items: bool,
    /// `|`, for a list of arms or constructors.
    pub pipe: bool,
}

impl Stops {
    pub(crate) const NONE: Stops = Stops {
        items: false,
        pipe: false,
    };
    pub(crate) const ITEMS: Stops = Stops {
        items: true,
        pipe: false,
    };
    pub(crate) const PIPE: Stops = Stops {
        items: false,
        pipe: true,
    };
}

pub(crate) struct Parser<'a> {
    text: &'a str,
    toks: &'a [Token],
    /// The current token.
    pos: usize,
    pub(crate) tree: Tree,
    pub(crate) diagnostics: Vec<Diagnostic>,
    /// The token of the last diagnostic. A second failure at the same token is the same mistake,
    /// so it is not reported again.
    last_error: Option<usize>,
    /// The depth of nested constructs, for the limit.
    nest: usize,
    /// Set while a scrutinee or condition is parsed: a `{` there ends it rather than starting a
    /// block or a record.
    pub(crate) no_brace: bool,
    /// Set while the provider expression of a `with r = provider { ... }` header is parsed:
    /// a record literal (`Upper { field = ... }` or `Upper {}`) is allowed without parens.
    pub(crate) in_with_header: bool,
    /// The token that may be the magnitude `2^63` of an integer literal: the one right after a
    /// unary minus. Any other use of that literal is a `number-too-large` error.
    pub(crate) min_ok: usize,
}

impl<'a> Parser<'a> {
    fn new(text: &'a str, toks: &'a [Token]) -> Self {
        Parser {
            text,
            toks,
            pos: 0,
            tree: Tree::default(),
            diagnostics: Vec::new(),
            last_error: None,
            nest: 0,
            no_brace: false,
            in_with_header: false,
            min_ok: usize::MAX,
        }
    }

    // ----- The cursor -----

    pub(crate) fn kind(&self) -> TokenKind {
        self.toks[self.pos].kind
    }

    /// The kind of the token `offset` places after the current one; `Eof` past the end.
    pub(crate) fn kind_at(&self, offset: usize) -> TokenKind {
        self.toks[(self.pos + offset).min(self.toks.len() - 1)].kind
    }

    pub(crate) fn at(&self, kind: TokenKind) -> bool {
        self.kind() == kind
    }

    pub(crate) fn text_of(&self, index: usize) -> &'a str {
        let span = self.toks[index].span;
        &self.text[span.start as usize..span.end as usize]
    }

    /// Whether the current token is the contextual word `word`.
    pub(crate) fn word(&self, word: &str) -> bool {
        self.kind() == TokenKind::Lower && self.text_of(self.pos) == word
    }

    /// Advances past the current token and returns its id. `Eof` is never passed.
    pub(crate) fn bump(&mut self) -> TokenId {
        let token = self.pos as TokenId;
        if self.kind() != TokenKind::Eof {
            self.pos += 1;
        }
        token
    }

    pub(crate) fn eat(&mut self, kind: TokenKind) -> Option<TokenId> {
        if self.at(kind) {
            Some(self.bump())
        } else {
            None
        }
    }

    pub(crate) fn skip_separators(&mut self) {
        while self.at(TokenKind::Sep) {
            self.bump();
        }
    }

    /// Requires the end of an item: a separator, or the end of the file.
    pub(crate) fn end_of_line(&mut self) -> Res {
        if matches!(self.kind(), TokenKind::Sep | TokenKind::Eof) {
            Ok(())
        } else {
            self.expected("the end of the line")
        }
    }

    // ----- Building the tree -----

    /// The index the next node will take. A construct that starts here covers every node from
    /// this index on.
    pub(crate) fn start(&self) -> usize {
        self.tree.len()
    }

    pub(crate) fn leaf(&mut self, kind: NodeKind, token: TokenId) {
        self.push(kind, token, 1);
    }

    /// Completes a node whose subtree began at `start`.
    pub(crate) fn finish(&mut self, kind: NodeKind, token: TokenId, start: usize) {
        let size = (self.tree.len() - start + 1) as u32;
        self.push(kind, token, size);
    }

    fn push(&mut self, kind: NodeKind, token: TokenId, size: u32) {
        self.tree.kinds.push(kind);
        self.tree.tokens.push(token);
        self.tree.sizes.push(size);
    }

    // ----- Failures -----

    pub(crate) fn span_of(&self, index: usize) -> Span {
        self.toks[index].span
    }

    /// Records a diagnostic about the token at `index`, unless one was already recorded there.
    pub(crate) fn push_diagnostic(&mut self, diagnostic: Diagnostic, index: usize) {
        if self.last_error != Some(index) {
            self.diagnostics.push(diagnostic);
            self.last_error = Some(index);
        }
    }

    /// How the current token reads in a message.
    pub(crate) fn describe(&self, index: usize) -> String {
        match self.toks[index].kind {
            TokenKind::Sep => {
                if self.text_of(index) == ";" {
                    "`;`".to_string()
                } else {
                    "the end of the line".to_string()
                }
            }
            TokenKind::Eof => "the end of the file".to_string(),
            TokenKind::Lower | TokenKind::Upper => format!("the name `{}`", self.text_of(index)),
            TokenKind::Int | TokenKind::Float | TokenKind::Str => "a literal".to_string(),
            _ => format!("`{}`", self.text_of(index)),
        }
    }

    /// Records a diagnostic at the current token, unless one was already recorded there, and
    /// fails.
    pub(crate) fn fail<T>(&mut self, message: impl Into<String>, help: Option<&str>) -> Res<T> {
        self.fail_with(Code::SyntaxError, message, help)
    }

    pub(crate) fn fail_with<T>(
        &mut self,
        code: Code,
        message: impl Into<String>,
        help: Option<&str>,
    ) -> Res<T> {
        if self.last_error != Some(self.pos) {
            let label = format!("found {}", self.describe(self.pos));
            let mut diagnostic =
                Diagnostic::new(code, message).with_primary(self.span_of(self.pos), label);
            if let Some(help) = help {
                diagnostic = diagnostic.with_help(help);
            }
            self.push_diagnostic(diagnostic, self.pos);
        }
        Err(Bail)
    }

    /// Fails because the current token is not `what`.
    pub(crate) fn expected<T>(&mut self, what: &str) -> Res<T> {
        let help = (self.at(TokenKind::FatArrow)).then_some("Iona writes `->` for an arrow");
        self.fail(format!("expected {what}"), help)
    }

    pub(crate) fn expect(&mut self, kind: TokenKind, what: &str) -> Res<TokenId> {
        if self.at(kind) {
            Ok(self.bump())
        } else {
            self.expected(what)
        }
    }

    /// Runs a nested construct, counting its depth against the limit.
    pub(crate) fn nested<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
        if self.nest >= MAX_SYNTAX_NESTING {
            return self.fail_with(
                Code::NestingTooDeep,
                "nesting is too deep",
                Some("split the code into named parts with `let`, or into separate functions"),
            );
        }
        self.nest += 1;
        let result = f(self);
        self.nest -= 1;
        result
    }

    // ----- Lists and recovery -----

    /// Parses one entry of a list. On failure, wraps what the entry produced in an `Error`
    /// node, skips to where the list can go on, and returns. A list therefore never fails.
    pub(crate) fn guarded(&mut self, stops: Stops, entry: impl FnOnce(&mut Self) -> Res) {
        let saved = std::mem::replace(&mut self.no_brace, false);
        let first = self.pos;
        let start = self.start();
        if entry(self).is_err() {
            self.finish(NodeKind::Error, first as TokenId, start);
            if self.pos == first && !self.at(TokenKind::Eof) {
                // The entry failed on its first token, so skip that token, or the list would
                // stop here forever.
                self.bump();
            }
            // Brackets the entry opened and has not closed are still open for the skip, so
            // their closers are skipped rather than taken as the list's own.
            let open = self.unmatched_openers(first, self.pos);
            self.resync(stops, open);
        }
        self.no_brace = saved;
    }

    /// The number of brackets opened in `from..to` and not closed there.
    fn unmatched_openers(&self, from: usize, to: usize) -> usize {
        let mut open = 0usize;
        for token in &self.toks[from..to] {
            match token.kind {
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => open += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    open = open.saturating_sub(1)
                }
                _ => {}
            }
        }
        open
    }

    /// Skips tokens up to a separator, a closing bracket, or (for some lists) an item keyword,
    /// at the depth the skip starts at: `depth` brackets are open already, and brackets opened
    /// while skipping are skipped with their closers.
    fn resync(&mut self, stops: Stops, mut depth: usize) {
        loop {
            match self.kind() {
                TokenKind::Eof => return,
                TokenKind::Sep if depth == 0 => return,
                TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
                TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                    if depth == 0 {
                        return;
                    }
                    depth -= 1;
                }
                TokenKind::Pipe if depth == 0 && stops.pipe => return,
                kind if depth == 0 && stops.items && is_item_keyword(kind) => return,
                _ => {}
            }
            self.pos += 1;
        }
    }

    /// The module: imports, then items, to the end of the file.
    fn module(&mut self) {
        let start = self.start();
        let mut in_imports = true;
        loop {
            self.skip_separators();
            if self.at(TokenKind::Eof) {
                break;
            }
            if self.at(TokenKind::Import)
                || (self.at(TokenKind::Pub) && self.kind_at(1) == TokenKind::Import)
            {
                if in_imports {
                    self.guarded(Stops::NONE, |p| p.import());
                } else {
                    self.guarded(Stops::NONE, |p| {
                        p.fail(
                            "an import must come before the declarations",
                            Some("move the `import` line to the top of the file"),
                        )
                    });
                }
            } else {
                in_imports = false;
                self.guarded(Stops::ITEMS, |p| p.item());
            }
        }
        self.finish(NodeKind::Module, 0, start);
    }
}

/// The keywords that begin a top-level item.
fn is_item_keyword(kind: TokenKind) -> bool {
    matches!(
        kind,
        TokenKind::Fn
            | TokenKind::Type
            | TokenKind::Alias
            | TokenKind::Session
            | TokenKind::Trait
            | TokenKind::Impl
            | TokenKind::Resource
            | TokenKind::Import
            | TokenKind::Pub
    )
}
