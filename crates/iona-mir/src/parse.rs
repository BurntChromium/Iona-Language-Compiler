//! The textual form of MIR: a lexer and a recursive-descent parser.
//!
//! The grammar is in `docs/iona-implementation.md`, under "MIR", with the additions this parser
//! needs: result annotations (`%x: f64 = load 64 %p+0;`), intrinsic and entry declarations, and
//! the entry block, which takes the function's header parameters. Comments start with `#`.
//!
//! Parsing resolves names: functions, layouts and intrinsics by a first pass over the module,
//! and blocks, values and slots within a function. Blocks are numbered in the order they are
//! written, so forward references need one pre-scan of the function, not a second parse. The
//! parser checks syntax and names. Types, dominance and the rest belong to the verifier.
//!
//! Every instruction and terminator records its source span: the file name given to [`parse`],
//! and the byte range of its text. Those spans reach the debug table of the emitted unit.

use std::collections::HashMap;

use crate::model::{
    BinOp, Block, BlockId, Callee, Case, CtorDesc, DescTy, Effect, Entry, FieldDesc, FuncId,
    Function, Inst, IntrinsicDecl, IntrinsicId, Layout, LayoutId, Module, Op, OvfOp, Range, SigId,
    Signature, SlotDef, SlotId, Span, SpanId, Sym, Target, Term, Ty, TypeDesc, TypeDescId, UnOp,
    ValueDef, ValueId, Width,
};

/// A syntax or name error, at a byte offset of the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub offset: usize,
    pub message: String,
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "at byte {}: {}", self.offset, self.message)
    }
}

impl std::error::Error for ParseError {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Ident,
    Value,
    Block,
    Slot,
    Number,
    Arrow,
    Punct(u8),
    Eof,
}

#[derive(Clone, Copy, Debug)]
struct Tok {
    kind: Kind,
    start: usize,
    end: usize,
}

fn is_ident_start(c: u8) -> bool {
    c.is_ascii_alphabetic() || c == b'_'
}

fn is_ident_char(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c == b'.'
}

/// The index after the closing quote of a quoted name whose opening quote is at `start`. A name in
/// quotes holds any text but a quote or a line break, so a generated name such as `Box[P].Full`
/// reads back as the name it was printed from.
fn quoted_end(bytes: &[u8], start: usize) -> Result<usize, ParseError> {
    let mut i = start + 1;
    while i < bytes.len() && bytes[i] != b'"' && bytes[i] != b'\n' {
        i += 1;
    }
    if i >= bytes.len() || bytes[i] != b'"' {
        return Err(ParseError {
            offset: start,
            message: "a quoted name is not closed on its line".to_owned(),
        });
    }
    if i == start + 1 {
        return Err(ParseError {
            offset: start,
            message: "a quoted name is empty".to_owned(),
        });
    }
    Ok(i + 1)
}

/// A name without its quotes, if it has them.
fn unquote(text: &str) -> &str {
    text.strip_prefix('"')
        .and_then(|t| t.strip_suffix('"'))
        .unwrap_or(text)
}

fn lex(src: &str) -> Result<Vec<Tok>, ParseError> {
    let bytes = src.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        let start = i;
        let sigil = |i: &mut usize, kind: Kind| {
            *i += 1;
            if bytes.get(*i) == Some(&b'"') {
                *i = quoted_end(bytes, *i)?;
                return Ok(kind);
            }
            while *i < bytes.len() && is_ident_char(bytes[*i]) {
                *i += 1;
            }
            Ok(kind)
        };
        let kind = match c {
            b'%' => sigil(&mut i, Kind::Value)?,
            b'^' => sigil(&mut i, Kind::Block)?,
            b'$' => sigil(&mut i, Kind::Slot)?,
            b'"' => {
                i = quoted_end(bytes, i)?;
                Kind::Ident
            }
            b'-' if bytes.get(i + 1) == Some(&b'>') => {
                i += 2;
                Kind::Arrow
            }
            b'-' | b'0'..=b'9' => {
                i += 1;
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'.') {
                    i += 1;
                }
                Kind::Number
            }
            _ if is_ident_start(c) => {
                while i < bytes.len() && is_ident_char(bytes[i]) {
                    i += 1;
                }
                Kind::Ident
            }
            b'(' | b')' | b'[' | b']' | b'{' | b'}' | b',' | b':' | b';' | b'=' | b'+' | b'@'
            | b'!' => {
                i += 1;
                Kind::Punct(c)
            }
            _ => {
                return Err(ParseError {
                    offset: i,
                    message: format!("unexpected character `{}`", c as char),
                });
            }
        };
        if matches!(kind, Kind::Value | Kind::Block | Kind::Slot) && i == start + 1 {
            return Err(ParseError {
                offset: start,
                message: "a name is expected after the sigil".to_owned(),
            });
        }
        toks.push(Tok {
            kind,
            start,
            end: i,
        });
    }
    toks.push(Tok {
        kind: Kind::Eof,
        start: bytes.len(),
        end: bytes.len(),
    });
    Ok(toks)
}

/// The block and function bodies of the module, recorded by the first pass.
struct PendingFunction {
    /// The index of the function's `fn` token.
    token: usize,
    id: FuncId,
}

/// The state of one function being parsed.
struct FnCtx {
    values: HashMap<Sym, ValueId>,
    value_defined: Vec<bool>,
    blocks: HashMap<Sym, BlockId>,
    block_defined: Vec<bool>,
    slots: HashMap<Sym, SlotId>,
    func: Function,
    /// The header parameters, which become the entry block's.
    header_params: Range,
}

struct Parser<'a> {
    src: &'a str,
    toks: Vec<Tok>,
    pos: usize,
    file: Sym,
    module: Module,
    symbols: HashMap<String, Sym>,
    layouts: HashMap<Sym, LayoutId>,
    intrinsics: HashMap<Sym, IntrinsicId>,
    functions: HashMap<Sym, FuncId>,
    types: HashMap<Sym, TypeDescId>,
    /// Constructors as written, with their layout and field type names, resolved after the first
    /// pass, since a type may name a type declared after it.
    constructors: Vec<(TypeDescId, PendingCtor)>,
    /// Entries as written, with their result type's name, resolved after the first pass.
    entries: Vec<PendingEntry>,
}

/// An entry as written: its position for errors, its name and function, and its result type's
/// name with the byte offset of that name.
struct PendingEntry {
    offset: usize,
    name: Sym,
    function: Sym,
    result: Option<(Sym, usize)>,
}

/// A constructor as written: its name, its layout name (`None` for `none`), and its fields as
/// (name, type name, byte offset of the type name, for errors).
struct PendingCtor {
    name: Sym,
    layout: Option<(Sym, usize)>,
    fields: Vec<(Sym, Sym, usize)>,
}

type Res<T> = Result<T, ParseError>;

/// Parses a module. `file` names the source in the spans of its instructions.
pub fn parse(file: &str, src: &str) -> Res<Module> {
    let toks = lex(src)?;
    let mut parser = Parser {
        src,
        toks,
        pos: 0,
        file: Sym(0),
        module: Module {
            name: "mir".to_owned(),
            ..Module::default()
        },
        symbols: HashMap::new(),
        layouts: HashMap::new(),
        intrinsics: HashMap::new(),
        functions: HashMap::new(),
        types: HashMap::new(),
        constructors: Vec::new(),
        entries: Vec::new(),
    };
    parser.file = parser.intern(file);
    let pending = parser.declarations()?;
    for function in pending {
        parser.pos = function.token;
        let parsed = parser.function(function.id)?;
        parser.module.functions.push(parsed);
    }
    parser.finish_types()?;
    parser.finish_entries()?;
    Ok(parser.module)
}

impl<'a> Parser<'a> {
    fn intern(&mut self, text: &str) -> Sym {
        if let Some(&sym) = self.symbols.get(text) {
            return sym;
        }
        let sym = Sym(self.module.symbols.len() as u32);
        self.module.symbols.push(text.to_owned());
        self.symbols.insert(text.to_owned(), sym);
        sym
    }

    /// The text of a token, without the quotes of a quoted name.
    fn text(&self, tok: Tok) -> &'a str {
        unquote(&self.src[tok.start..tok.end])
    }

    /// The text of a sigiled name, without the sigil and any quotes.
    fn name_of(&self, tok: Tok) -> &'a str {
        unquote(&self.src[tok.start + 1..tok.end])
    }

    fn peek(&self) -> Tok {
        self.toks[self.pos]
    }

    fn bump(&mut self) -> Tok {
        let tok = self.toks[self.pos];
        if tok.kind != Kind::Eof {
            self.pos += 1;
        }
        tok
    }

    fn error<T>(&self, offset: usize, message: impl Into<String>) -> Res<T> {
        Err(ParseError {
            offset,
            message: message.into(),
        })
    }

    fn describe(&self, tok: Tok) -> String {
        match tok.kind {
            Kind::Eof => "the end of the file".to_owned(),
            _ => format!("`{}`", self.text(tok)),
        }
    }

    fn expect_punct(&mut self, punct: u8) -> Res<Tok> {
        let tok = self.peek();
        if tok.kind == Kind::Punct(punct) {
            Ok(self.bump())
        } else {
            self.error(
                tok.start,
                format!("expected `{}`, found {}", punct as char, self.describe(tok)),
            )
        }
    }

    fn eat_punct(&mut self, punct: u8) -> bool {
        if self.peek().kind == Kind::Punct(punct) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn expect_kind(&mut self, kind: Kind, what: &str) -> Res<Tok> {
        let tok = self.peek();
        if tok.kind == kind {
            Ok(self.bump())
        } else {
            self.error(
                tok.start,
                format!("expected {what}, found {}", self.describe(tok)),
            )
        }
    }

    fn expect_keyword(&mut self, word: &str) -> Res<Tok> {
        let tok = self.peek();
        if tok.kind == Kind::Ident && self.text(tok) == word {
            Ok(self.bump())
        } else {
            self.error(
                tok.start,
                format!("expected `{word}`, found {}", self.describe(tok)),
            )
        }
    }

    fn is_keyword(&self, tok: Tok, word: &str) -> bool {
        tok.kind == Kind::Ident && self.text(tok) == word
    }

    fn number_u32(&mut self, what: &str) -> Res<u32> {
        let tok = self.expect_kind(Kind::Number, what)?;
        self.text(tok).parse::<u32>().or_else(|_| {
            self.error(
                tok.start,
                format!("{what} must be a 32-bit unsigned number"),
            )
        })
    }

    fn ty(&mut self) -> Res<Ty> {
        let tok = self.expect_kind(Kind::Ident, "a type")?;
        match Ty::from_name(self.text(tok)) {
            Some(ty) => Ok(ty),
            None => self.error(tok.start, format!("`{}` is not a type", self.text(tok))),
        }
    }

    /// `ty {, ty}` up to the closing punctuation, which is not consumed.
    fn ty_list(&mut self, close: u8) -> Res<Vec<Ty>> {
        let mut tys = Vec::new();
        if self.peek().kind == Kind::Punct(close) {
            return Ok(tys);
        }
        loop {
            tys.push(self.ty()?);
            if !self.eat_punct(b',') {
                break;
            }
        }
        Ok(tys)
    }

    /// The declarations of the module, which the first pass records, and the functions'
    /// token positions, which the second pass parses.
    fn declarations(&mut self) -> Res<Vec<PendingFunction>> {
        let mut functions = Vec::new();
        // Functions are numbered first, so every body can name any of them.
        let mut scan = self.pos;
        while self.toks[scan].kind != Kind::Eof {
            let tok = self.toks[scan];
            if self.is_keyword(tok, "fn") {
                let name_tok = self.toks[scan + 1];
                let name = self.intern(self.text(name_tok));
                if self.functions.contains_key(&name) {
                    return self.error(name_tok.start, "a function is declared twice");
                }
                let id = FuncId(functions.len() as u32);
                self.functions.insert(name, id);
                functions.push(PendingFunction { token: scan, id });
                scan = self.body_end(scan)?;
            }
            scan += 1;
        }
        while self.peek().kind != Kind::Eof {
            let tok = self.peek();
            if self.is_keyword(tok, "module") {
                self.bump();
                let name = self.expect_kind(Kind::Ident, "a module name")?;
                self.module.name = self.text(name).to_owned();
            } else if self.is_keyword(tok, "layout") {
                self.layout_decl()?;
            } else if self.is_keyword(tok, "type") {
                self.type_decl()?;
            } else if self.is_keyword(tok, "intrinsic") {
                self.intrinsic_decl()?;
            } else if self.is_keyword(tok, "entry") {
                self.bump();
                let name = self.expect_kind(Kind::Ident, "an entry name")?;
                let func = self.expect_kind(Kind::Ident, "a function name")?;
                let name_sym = self.intern(self.text(name));
                let func_sym = self.intern(self.text(func));
                let result = if self.peek().kind == Kind::Arrow {
                    self.bump();
                    let ty = self.expect_kind(Kind::Ident, "a result type")?;
                    Some((self.intern(self.text(ty)), ty.start))
                } else {
                    None
                };
                self.entries.push(PendingEntry {
                    offset: name.start,
                    name: name_sym,
                    function: func_sym,
                    result,
                });
            } else if self.is_keyword(tok, "fn") {
                self.pos = self.body_end(self.pos)? + 1;
            } else {
                return self.error(
                    tok.start,
                    format!("expected a declaration, found {}", self.describe(tok)),
                );
            }
        }
        Ok(functions)
    }

    /// The index of the `}` that closes the body of the `fn` token at `fn_token`.
    fn body_end(&self, fn_token: usize) -> Res<usize> {
        let mut open = fn_token;
        while self.toks[open].kind != Kind::Punct(b'{') {
            if self.toks[open].kind == Kind::Eof {
                return self.error(self.toks[fn_token].start, "the function has no body");
            }
            open += 1;
        }
        self.matching(open, b'{', b'}')
    }

    /// The index of the token that closes the bracket opened at `open`. `open` must be the
    /// opening token itself or any token before it; the scan starts at the first `open` after
    /// `from`.
    fn matching(&self, from: usize, open: u8, close: u8) -> Res<usize> {
        let mut depth = 0usize;
        let mut i = from;
        loop {
            let tok = self.toks[i];
            match tok.kind {
                Kind::Eof => {
                    return self.error(tok.start, "the bracket is not closed");
                }
                Kind::Punct(c) if c == open => depth += 1,
                Kind::Punct(c) if c == close => {
                    depth -= 1;
                    if depth == 0 {
                        return Ok(i);
                    }
                }
                _ => {}
            }
            i += 1;
        }
    }

    fn layout_decl(&mut self) -> Res<()> {
        self.bump();
        let name_tok = self.expect_kind(Kind::Ident, "a layout name")?;
        let size = self.number_u32("a layout size")?;
        let align = self.number_u32("a layout alignment")?;
        let mut pointers = Vec::new();
        if self.is_keyword(self.peek(), "ptrs") {
            self.bump();
            while self.peek().kind == Kind::Number {
                pointers.push(self.number_u32("a pointer offset")?);
            }
        }
        let name = self.intern(self.text(name_tok));
        if self.layouts.contains_key(&name) {
            return self.error(name_tok.start, "a layout is declared twice");
        }
        self.layouts
            .insert(name, LayoutId(self.module.layouts.len() as u32));
        self.module.layouts.push(Layout {
            name,
            size,
            align,
            pointers,
        });
        Ok(())
    }

    /// `type NAME { CTOR LAYOUT [(FIELD: TYPE, ...)] ... }`, where LAYOUT is a layout name or
    /// `none`, for a tag type's constructors. The constructors are resolved by `finish_types`.
    fn type_decl(&mut self) -> Res<()> {
        self.bump();
        let name_tok = self.expect_kind(Kind::Ident, "a type name")?;
        let name = self.intern(self.text(name_tok));
        if iona_bc::unit::DescTy::from_keyword(self.text(name_tok)).is_some() {
            return self.error(name_tok.start, "a type keyword is not a type name");
        }
        if self.types.contains_key(&name) {
            return self.error(name_tok.start, "a type is declared twice");
        }
        let id = TypeDescId(self.module.types.len() as u32);
        self.types.insert(name, id);
        self.module.types.push(TypeDesc {
            name,
            constructors: Vec::new(),
        });
        self.expect_punct(b'{')?;
        while !self.eat_punct(b'}') {
            let ctor_tok = self.expect_kind(Kind::Ident, "a constructor name")?;
            let ctor_name = self.intern(self.text(ctor_tok));
            let layout_tok = self.expect_kind(Kind::Ident, "a layout name, or `none`")?;
            let layout = if self.text(layout_tok) == "none" {
                None
            } else {
                Some((self.intern(self.text(layout_tok)), layout_tok.start))
            };
            let mut fields = Vec::new();
            if self.eat_punct(b'(') {
                while !self.eat_punct(b')') {
                    if !fields.is_empty() {
                        self.expect_punct(b',')?;
                    }
                    let field_tok = self.expect_kind(Kind::Ident, "a field name")?;
                    self.expect_punct(b':')?;
                    let ty_tok = self.expect_kind(Kind::Ident, "a field type")?;
                    fields.push((
                        self.intern(self.text(field_tok)),
                        self.intern(self.text(ty_tok)),
                        ty_tok.start,
                    ));
                }
            }
            self.constructors.push((
                id,
                PendingCtor {
                    name: ctor_name,
                    layout,
                    fields,
                },
            ));
        }
        Ok(())
    }

    fn intrinsic_decl(&mut self) -> Res<()> {
        self.bump();
        let name_tok = self.expect_kind(Kind::Ident, "an intrinsic name")?;
        self.expect_punct(b'(')?;
        let params = self.ty_list(b')')?;
        self.expect_punct(b')')?;
        self.expect_kind(Kind::Arrow, "`->`")?;
        self.expect_punct(b'(')?;
        let results = self.ty_list(b')')?;
        self.expect_punct(b')')?;
        let name = self.intern(self.text(name_tok));
        if self.intrinsics.contains_key(&name) {
            return self.error(name_tok.start, "an intrinsic is declared twice");
        }
        self.intrinsics
            .insert(name, IntrinsicId(self.module.intrinsics.len() as u32));
        self.module.intrinsics.push(IntrinsicDecl {
            name,
            params,
            results,
        });
        Ok(())
    }

    /// The type a name stands for: `int`, `ref`, or a data type of the module.
    fn desc_ty_named(&self, name: Sym, offset: usize) -> Res<DescTy> {
        let text = self.module.name(name);
        match iona_bc::unit::DescTy::from_keyword(text) {
            Some(iona_bc::unit::DescTy::Int) => Ok(DescTy::Int),
            Some(iona_bc::unit::DescTy::Ref) => Ok(DescTy::Ref),
            Some(iona_bc::unit::DescTy::Str) => Ok(DescTy::Str),
            Some(iona_bc::unit::DescTy::Byte) => Ok(DescTy::Byte),
            Some(iona_bc::unit::DescTy::U64) => Ok(DescTy::U64),
            Some(_) => self.error(offset, format!("`{text}` is not a type")),
            None => match self.types.get(&name) {
                Some(&id) => Ok(DescTy::Data(id.ix() as u32)),
                None => self.error(offset, format!("`{text}` is not a type")),
            },
        }
    }

    /// Resolves the constructors of each type, and checks their layouts and field types.
    fn finish_types(&mut self) -> Res<()> {
        for (id, ctor) in std::mem::take(&mut self.constructors) {
            let layout = match ctor.layout {
                None => None,
                Some((name, offset)) => match self.layouts.get(&name) {
                    Some(&layout) => Some(layout),
                    None => {
                        return self.error(
                            offset,
                            format!("`{}` is not a layout", self.module.name(name)),
                        );
                    }
                },
            };
            let mut fields = Vec::with_capacity(ctor.fields.len());
            for (name, ty, offset) in ctor.fields {
                fields.push(FieldDesc {
                    name,
                    ty: self.desc_ty_named(ty, offset)?,
                });
            }
            self.module.types[id.ix()].constructors.push(CtorDesc {
                name: ctor.name,
                layout,
                fields,
            });
        }
        Ok(())
    }

    fn finish_entries(&mut self) -> Res<()> {
        for entry in std::mem::take(&mut self.entries) {
            let Some(&function) = self.functions.get(&entry.function) else {
                return self.error(entry.offset, "an entry names no function");
            };
            let (name, result) = (entry.name, entry.result);
            let result = match result {
                Some((ty, at)) => Some(self.desc_ty_named(ty, at)?),
                None => None,
            };
            self.module.entries.push(Entry {
                name,
                function,
                result,
            });
        }
        Ok(())
    }

    /// Parses one function, from its `fn` token.
    fn function(&mut self, id: FuncId) -> Res<Function> {
        self.expect_keyword("fn")?;
        let name_tok = self.expect_kind(Kind::Ident, "a function name")?;
        let name = self.intern(self.text(name_tok));
        debug_assert_eq!(self.functions.get(&name), Some(&id));
        let mut ctx = FnCtx {
            values: HashMap::new(),
            value_defined: Vec::new(),
            blocks: HashMap::new(),
            block_defined: Vec::new(),
            slots: HashMap::new(),
            func: Function {
                name,
                results: Vec::new(),
                borrows: false,
                slots: Vec::new(),
                values: Vec::new(),
                blocks: Vec::new(),
                insts: Vec::new(),
                lists: Vec::new(),
                cases: Vec::new(),
                aliases: Vec::new(),
                sigs: Vec::new(),
            },
            header_params: Range::default(),
        };
        // The header: parameters, then results.
        self.expect_punct(b'(')?;
        let mut params = Vec::new();
        while self.peek().kind != Kind::Punct(b')') {
            let tok = self.expect_kind(Kind::Value, "a parameter")?;
            self.expect_punct(b':')?;
            let ty = self.ty()?;
            params.push(self.define_value(&mut ctx, tok, ty, true)?);
            if !self.eat_punct(b',') {
                break;
            }
        }
        self.expect_punct(b')')?;
        self.expect_kind(Kind::Arrow, "`->`")?;
        self.expect_punct(b'(')?;
        ctx.func.results = self.ty_list(b')')?;
        self.expect_punct(b')')?;
        if self.is_keyword(self.peek(), "borrows") {
            self.bump();
            ctx.func.borrows = true;
        }
        ctx.header_params = push_list(&mut ctx.func.lists, &params);
        self.expect_punct(b'{')?;

        self.pre_scan_blocks(&mut ctx)?;
        while self.peek().kind == Kind::Slot {
            self.slot_decl(&mut ctx)?;
        }
        let mut first = true;
        while self.peek().kind == Kind::Block {
            self.block(&mut ctx, first)?;
            first = false;
        }
        self.expect_punct(b'}')?;
        if first {
            return self.error(name_tok.start, "a function has no blocks");
        }
        for (i, defined) in ctx.value_defined.iter().enumerate() {
            if !defined {
                let name = self.module.name(ctx.func.values[i].name).to_owned();
                return self.error(name_tok.start, format!("`%{name}` is never defined"));
            }
        }
        for (i, defined) in ctx.block_defined.iter().enumerate() {
            if !defined {
                let name = self.module.name(ctx.func.blocks[i].name).to_owned();
                return self.error(name_tok.start, format!("`^{name}` is never defined"));
            }
        }
        Ok(ctx.func)
    }

    /// Numbers the blocks of the function in the order they are defined. A block definition is
    /// a block name followed by a parenthesised list and a colon.
    fn pre_scan_blocks(&mut self, ctx: &mut FnCtx) -> Res<()> {
        // Bodies hold no braces, so the body ends at the first `}`.
        let mut scan = self.pos;
        while self.toks[scan].kind != Kind::Punct(b'}') {
            let tok = self.toks[scan];
            match tok.kind {
                Kind::Eof => return self.error(tok.start, "the function is not closed"),
                Kind::Block if self.toks[scan + 1].kind == Kind::Punct(b'(') => {
                    let close = self.matching(scan + 1, b'(', b')')?;
                    if self.toks[close + 1].kind == Kind::Punct(b':') {
                        let name = self.intern(self.name_of(tok));
                        if ctx.blocks.contains_key(&name) {
                            return self.error(tok.start, "a block is defined twice");
                        }
                        let id = BlockId(ctx.blocks.len() as u32);
                        ctx.blocks.insert(name, id);
                        ctx.block_defined.push(false);
                    }
                }
                _ => {}
            }
            scan += 1;
        }
        Ok(())
    }

    fn slot_decl(&mut self, ctx: &mut FnCtx) -> Res<()> {
        let tok = self.bump();
        let name = self.intern(self.name_of(tok));
        if ctx.slots.contains_key(&name) {
            return self.error(tok.start, "a slot is declared twice");
        }
        self.expect_punct(b':')?;
        let size = self.number_u32("a slot size")?;
        self.expect_punct(b',')?;
        let align = self.number_u32("a slot alignment")?;
        self.expect_punct(b';')?;
        ctx.slots.insert(name, SlotId(ctx.func.slots.len() as u32));
        ctx.func.slots.push(SlotDef { name, size, align });
        Ok(())
    }

    /// The value a name refers to, created undefined when it is first mentioned.
    fn value_ref(&mut self, ctx: &mut FnCtx, tok: Tok) -> ValueId {
        let name = self.intern(self.name_of(tok));
        if let Some(&id) = ctx.values.get(&name) {
            return id;
        }
        let id = ValueId(ctx.func.values.len() as u32);
        ctx.func.values.push(ValueDef {
            ty: Ty::I64,
            name,
            annotated: false,
        });
        ctx.value_defined.push(false);
        ctx.values.insert(name, id);
        id
    }

    /// Defines a value at its definition, setting its type.
    fn define_value(&mut self, ctx: &mut FnCtx, tok: Tok, ty: Ty, annotated: bool) -> Res<ValueId> {
        let id = self.value_ref(ctx, tok);
        if ctx.value_defined[id.ix()] {
            return self.error(tok.start, format!("`{}` is defined twice", self.text(tok)));
        }
        ctx.value_defined[id.ix()] = true;
        ctx.func.values[id.ix()].ty = ty;
        ctx.func.values[id.ix()].annotated = annotated;
        Ok(id)
    }

    fn value_use(&mut self, ctx: &mut FnCtx) -> Res<ValueId> {
        let tok = self.expect_kind(Kind::Value, "a value")?;
        Ok(self.value_ref(ctx, tok))
    }

    /// `( value {, value} )`, which may be empty.
    fn value_args(&mut self, ctx: &mut FnCtx) -> Res<Vec<ValueId>> {
        self.expect_punct(b'(')?;
        let mut args = Vec::new();
        while self.peek().kind != Kind::Punct(b')') {
            args.push(self.value_use(ctx)?);
            if !self.eat_punct(b',') {
                break;
            }
        }
        self.expect_punct(b')')?;
        Ok(args)
    }

    fn block_ref(&mut self, ctx: &FnCtx, tok: Tok) -> Res<BlockId> {
        let name = self.intern(self.name_of(tok));
        match ctx.blocks.get(&name) {
            Some(&id) => Ok(id),
            None => self.error(tok.start, format!("`{}` is not a block", self.text(tok))),
        }
    }

    /// `^name ( value {, value} )`: a jump target.
    fn target(&mut self, ctx: &mut FnCtx) -> Res<Target> {
        let tok = self.expect_kind(Kind::Block, "a block")?;
        let block = self.block_ref(ctx, tok)?;
        let args = self.value_args(ctx)?;
        Ok(Target {
            block,
            args: push_list(&mut ctx.func.lists, &args),
        })
    }

    fn span(&mut self, start: usize) -> Option<SpanId> {
        let end = self.toks[self.pos.saturating_sub(1)].end;
        let id = SpanId(self.module.spans.len() as u32);
        self.module.spans.push(Span {
            file: self.file,
            start: start as u32,
            end: end as u32,
        });
        Some(id)
    }

    fn block(&mut self, ctx: &mut FnCtx, first: bool) -> Res<()> {
        let head = self.expect_kind(Kind::Block, "a block")?;
        let block = self.block_ref(ctx, head)?;
        if ctx.block_defined[block.ix()] {
            return self.error(head.start, "a block is defined twice");
        }
        ctx.block_defined[block.ix()] = true;
        self.expect_punct(b'(')?;
        let mut params = Vec::new();
        while self.peek().kind != Kind::Punct(b')') {
            let tok = self.expect_kind(Kind::Value, "a block parameter")?;
            self.expect_punct(b':')?;
            let ty = self.ty()?;
            params.push(self.define_value(ctx, tok, ty, true)?);
            if !self.eat_punct(b',') {
                break;
            }
        }
        self.expect_punct(b')')?;
        self.expect_punct(b':')?;
        let params = if first {
            if !params.is_empty() {
                return self.error(
                    head.start,
                    "the entry block takes no parameters: the function's header declares them",
                );
            }
            ctx.header_params
        } else {
            push_list(&mut ctx.func.lists, &params)
        };
        let name = self.intern(self.name_of(head));
        let placeholder = Block {
            name,
            params,
            insts: Range {
                start: ctx.func.insts.len() as u32,
                len: 0,
            },
            term: Term::Unreachable,
            term_span: None,
        };
        debug_assert_eq!(block.ix(), ctx.func.blocks.len());
        ctx.func.blocks.push(placeholder);

        let insts_start = ctx.func.insts.len();
        loop {
            let tok = self.peek();
            if tok.kind == Kind::Ident && self.is_terminator(tok) {
                break;
            }
            if tok.kind == Kind::Ident || tok.kind == Kind::Value {
                self.instruction(ctx)?;
            } else {
                return self.error(
                    tok.start,
                    format!(
                        "expected an instruction or a terminator, found {}",
                        self.describe(tok)
                    ),
                );
            }
        }
        let insts_len = ctx.func.insts.len() - insts_start;
        let term_start = self.peek().start;
        let term = self.terminator(ctx)?;
        let term_span = self.span(term_start);
        let slot = &mut ctx.func.blocks[block.ix()];
        slot.insts = Range {
            start: insts_start as u32,
            len: insts_len as u32,
        };
        slot.term = term;
        slot.term_span = term_span;
        Ok(())
    }

    fn is_terminator(&self, tok: Tok) -> bool {
        ["jump", "branch", "switch", "return", "tail", "unreachable"]
            .iter()
            .any(|word| self.is_keyword(tok, word))
    }

    fn terminator(&mut self, ctx: &mut FnCtx) -> Res<Term> {
        let word = self.bump();
        match self.text(word) {
            "jump" => Ok(Term::Jump(self.target(ctx)?)),
            "branch" => {
                let cond = self.value_use(ctx)?;
                self.expect_punct(b',')?;
                let then = self.target(ctx)?;
                self.expect_punct(b',')?;
                let otherwise = self.target(ctx)?;
                Ok(Term::Branch {
                    cond,
                    then,
                    otherwise,
                })
            }
            "switch" => {
                let sel = self.value_use(ctx)?;
                self.expect_punct(b'[')?;
                let mut cases = Vec::new();
                while self.peek().kind == Kind::Number {
                    let key_tok = self.bump();
                    let key = parse_int(self.text(key_tok)).ok_or_else(|| ParseError {
                        offset: key_tok.start,
                        message: "a case key must be a 64-bit integer".to_owned(),
                    })?;
                    self.expect_punct(b':')?;
                    let target = self.target(ctx)?;
                    self.eat_punct(b',');
                    cases.push(Case { key, target });
                }
                self.expect_punct(b']')?;
                self.expect_keyword("default")?;
                let default = self.target(ctx)?;
                let start = ctx.func.cases.len();
                ctx.func.cases.extend(cases);
                Ok(Term::Switch {
                    sel,
                    cases: Range {
                        start: start as u32,
                        len: (ctx.func.cases.len() - start) as u32,
                    },
                    default,
                })
            }
            "return" => {
                let mut values = Vec::new();
                while self.peek().kind == Kind::Value {
                    values.push(self.value_use(ctx)?);
                    if !self.eat_punct(b',') {
                        break;
                    }
                }
                Ok(Term::Return(push_list(&mut ctx.func.lists, &values)))
            }
            "tail" => {
                let callee = self.callee(ctx)?;
                let args = self.value_args(ctx)?;
                let callee = self.with_signature(ctx, callee)?;
                Ok(Term::Tail {
                    callee,
                    args: push_list(&mut ctx.func.lists, &args),
                })
            }
            "unreachable" => Ok(Term::Unreachable),
            _ => self.error(word.start, "expected a terminator"),
        }
    }

    fn callee(&mut self, ctx: &mut FnCtx) -> Res<Callee> {
        let tok = self.peek();
        match tok.kind {
            Kind::Value => Ok(Callee::Indirect {
                value: self.value_use(ctx)?,
                sig: SigId(u32::MAX),
            }),
            Kind::Ident => {
                self.bump();
                let name = self.intern(self.text(tok));
                match self.functions.get(&name) {
                    Some(&id) => Ok(Callee::Direct(id)),
                    None => {
                        self.error(tok.start, format!("`{}` is not a function", self.text(tok)))
                    }
                }
            }
            _ => self.error(tok.start, "expected a function or a function value"),
        }
    }

    /// Reads the signature that an indirect call must be written with: `: (tys) -> (tys)`.
    /// A direct callee takes none.
    fn with_signature(&mut self, ctx: &mut FnCtx, callee: Callee) -> Res<Callee> {
        match callee {
            Callee::Direct(_) => Ok(callee),
            Callee::Indirect { value, .. } => {
                self.expect_punct(b':')?;
                self.expect_punct(b'(')?;
                let params = self.ty_list(b')')?;
                self.expect_punct(b')')?;
                self.expect_kind(Kind::Arrow, "`->`")?;
                self.expect_punct(b'(')?;
                let results = self.ty_list(b')')?;
                self.expect_punct(b')')?;
                ctx.func.sigs.push(Signature { params, results });
                let sig = SigId(ctx.func.sigs.len() as u32 - 1);
                Ok(Callee::Indirect { value, sig })
            }
        }
    }

    fn function_name(&mut self) -> Res<FuncId> {
        let tok = self.expect_kind(Kind::Ident, "a function name")?;
        let name = self.intern(self.text(tok));
        match self.functions.get(&name) {
            Some(&id) => Ok(id),
            None => self.error(tok.start, format!("`{}` is not a function", self.text(tok))),
        }
    }

    fn layout_name(&mut self) -> Res<LayoutId> {
        let tok = self.expect_kind(Kind::Ident, "a layout name")?;
        let name = self.intern(self.text(tok));
        match self.layouts.get(&name) {
            Some(&id) => Ok(id),
            None => self.error(tok.start, format!("`{}` is not a layout", self.text(tok))),
        }
    }

    fn width(&mut self) -> Res<Width> {
        let tok = self.peek();
        let text = match tok.kind {
            Kind::Ident | Kind::Number => self.text(tok),
            _ => "",
        };
        match Width::from_name(text) {
            Some(width) => {
                self.bump();
                Ok(width)
            }
            None => self.error(
                tok.start,
                format!("expected a width, found {}", self.describe(tok)),
            ),
        }
    }

    /// `%p + OFFSET [ @ ALIAS ]`.
    fn mem(&mut self, ctx: &mut FnCtx) -> Res<(ValueId, u32, Option<Sym>)> {
        let base = self.value_use(ctx)?;
        self.expect_punct(b'+')?;
        let offset = self.number_u32("a byte offset")?;
        let alias = if self.eat_punct(b'@') {
            let tok = self.expect_kind(Kind::Ident, "an alias name")?;
            Some(self.intern(self.text(tok)))
        } else {
            None
        };
        Ok((base, offset, alias))
    }

    fn effect(&mut self, ctx: &mut FnCtx) -> Res<Effect> {
        if !self.eat_punct(b'!') {
            return Ok(Effect::Host);
        }
        let tok = self.expect_kind(Kind::Ident, "an effect class")?;
        match self.text(tok) {
            "pure" => Ok(Effect::Pure),
            "host" => Ok(Effect::Host),
            word @ ("reads" | "writes") => {
                self.expect_punct(b'(')?;
                let start = ctx.func.aliases.len();
                while self.peek().kind != Kind::Punct(b')') {
                    let alias = self.expect_kind(Kind::Ident, "an alias name")?;
                    let sym = self.intern(self.text(alias));
                    ctx.func.aliases.push(sym);
                    if !self.eat_punct(b',') {
                        break;
                    }
                }
                self.expect_punct(b')')?;
                let range = Range {
                    start: start as u32,
                    len: (ctx.func.aliases.len() - start) as u32,
                };
                Ok(if word == "reads" {
                    Effect::Reads(range)
                } else {
                    Effect::Writes(range)
                })
            }
            _ => self.error(tok.start, "expected `pure`, `reads`, `writes` or `host`"),
        }
    }

    /// One instruction: its results, then its operation and `;`.
    fn instruction(&mut self, ctx: &mut FnCtx) -> Res<()> {
        let start = self.peek().start;
        let mut results: Vec<(Tok, Option<Ty>)> = Vec::new();
        if self.peek().kind == Kind::Value {
            loop {
                let tok = self.expect_kind(Kind::Value, "a result")?;
                let annotation = if self.eat_punct(b':') {
                    Some(self.ty()?)
                } else {
                    None
                };
                results.push((tok, annotation));
                if !self.eat_punct(b',') {
                    break;
                }
            }
            self.expect_punct(b'=')?;
        }
        let word = self.expect_kind(Kind::Ident, "an operation")?;
        let (op, fixed) = self.operation(ctx, word)?;
        self.expect_punct(b';')?;
        let span = self.span(start);

        let defines_value = !matches!(
            op,
            Op::Store { .. } | Op::Free(_) | Op::Retain(_) | Op::Release { .. }
        );
        match op {
            Op::Ovf { .. } if results.len() != 2 => {
                return self.error(word.start, "an overflow operation defines two values");
            }
            Op::Call { .. }
            | Op::Intrinsic { .. }
            | Op::PushProv { .. }
            | Op::PopProv
            | Op::HostCall { .. } => {}
            _ if !defines_value && !results.is_empty() => {
                return self.error(word.start, "this operation defines no value");
            }
            Op::Ovf { .. } => {}
            _ if defines_value && results.len() != 1 => {
                return self.error(word.start, "this operation's value must be named");
            }
            _ => {}
        }
        let mut ids = Vec::with_capacity(results.len());
        for (tok, annotation) in &results {
            let ty = annotation.or(fixed).unwrap_or(Ty::I64);
            ids.push(self.define_value(ctx, *tok, ty, annotation.is_some())?);
        }
        let results = push_list(&mut ctx.func.lists, &ids);
        ctx.func.insts.push(Inst { op, results, span });
        Ok(())
    }

    /// The operation after the results, and the fixed type of its single result if it has one.
    fn operation(&mut self, ctx: &mut FnCtx, word: Tok) -> Res<(Op, Option<Ty>)> {
        let name = self.text(word);
        if let Some(op) = BinOp::from_name(name) {
            let a = self.value_use(ctx)?;
            self.expect_punct(b',')?;
            let b = self.value_use(ctx)?;
            return Ok((Op::Bin { op, a, b }, Some(op.result_ty())));
        }
        if let Some(op) = UnOp::from_name(name) {
            let a = self.value_use(ctx)?;
            return Ok((Op::Un { op, a }, Some(op.result_ty())));
        }
        match name {
            "const" => {
                let ty = self.ty()?;
                let tok = self.expect_kind(Kind::Number, "a literal")?;
                let bits = literal_bits(ty, self.text(tok)).ok_or_else(|| ParseError {
                    offset: tok.start,
                    message: format!("`{}` is not a {} literal", self.text(tok), ty.name()),
                })?;
                Ok((Op::Const { ty, bits }, Some(ty)))
            }
            "func" => {
                let func = self.function_name()?;
                Ok((Op::FuncAddr(func), Some(Ty::I64)))
            }
            "ovf" => {
                let kind = self.expect_kind(Kind::Ident, "add, sub or mul")?;
                let op = match self.text(kind) {
                    "add" => OvfOp::Add,
                    "sub" => OvfOp::Sub,
                    "mul" => OvfOp::Mul,
                    _ => return self.error(kind.start, "expected add, sub or mul"),
                };
                let a = self.value_use(ctx)?;
                self.expect_punct(b',')?;
                let b = self.value_use(ctx)?;
                Ok((Op::Ovf { op, a, b }, Some(Ty::I64)))
            }
            "ptr.add" => {
                let p = self.value_use(ctx)?;
                self.expect_punct(b',')?;
                let n = self.value_use(ctx)?;
                Ok((Op::PtrAdd { p, n }, Some(Ty::Ptr)))
            }
            "slot" => {
                let tok = self.expect_kind(Kind::Slot, "a slot")?;
                let name = self.intern(self.name_of(tok));
                match ctx.slots.get(&name) {
                    Some(&id) => Ok((Op::SlotAddr(id), Some(Ty::Ptr))),
                    None => self.error(tok.start, format!("`{}` is not a slot", self.text(tok))),
                }
            }
            "load" => {
                let width = self.width()?;
                let (base, offset, alias) = self.mem(ctx)?;
                let fixed = Some(Ty::I64);
                Ok((
                    Op::Load {
                        width,
                        base,
                        offset,
                        alias,
                    },
                    fixed,
                ))
            }
            "store" => {
                let width = self.width()?;
                let (base, offset, alias) = self.mem(ctx)?;
                self.expect_punct(b',')?;
                let value = self.value_use(ctx)?;
                Ok((
                    Op::Store {
                        width,
                        base,
                        offset,
                        alias,
                        value,
                    },
                    None,
                ))
            }
            "alloc" => Ok((Op::Alloc(self.layout_name()?), Some(Ty::Ptr))),
            "free" => Ok((Op::Free(self.value_use(ctx)?), None)),
            "retain" => Ok((Op::Retain(self.value_use(ctx)?), None)),
            "cow" => Ok((Op::Cow(self.value_use(ctx)?), Some(Ty::Ptr))),
            "release" => {
                let value = self.value_use(ctx)?;
                self.expect_punct(b',')?;
                let drop = self.function_name()?;
                Ok((Op::Release { value, drop }, None))
            }
            "call" => {
                let callee = self.callee(ctx)?;
                let args = self.value_args(ctx)?;
                let callee = self.with_signature(ctx, callee)?;
                let effect = self.effect(ctx)?;
                let args = push_list(&mut ctx.func.lists, &args);
                Ok((
                    Op::Call {
                        callee,
                        args,
                        effect,
                    },
                    None,
                ))
            }
            "intrinsic" => {
                let tok = self.expect_kind(Kind::Ident, "an intrinsic name")?;
                let sym = self.intern(self.text(tok));
                let Some(&id) = self.intrinsics.get(&sym) else {
                    return self.error(
                        tok.start,
                        format!("`{}` is not an intrinsic", self.text(tok)),
                    );
                };
                let args = self.value_args(ctx)?;
                let args = push_list(&mut ctx.func.lists, &args);
                Ok((Op::Intrinsic { id, args }, None))
            }
            _ => self.error(word.start, format!("`{name}` is not an operation")),
        }
    }
}

/// Appends a list of values to the function's value lists and returns its range.
fn push_list(lists: &mut Vec<ValueId>, values: &[ValueId]) -> Range {
    let start = lists.len();
    lists.extend_from_slice(values);
    Range {
        start: start as u32,
        len: values.len() as u32,
    }
}

/// An integer literal: decimal with an optional sign, or hexadecimal as a bit pattern.
pub fn parse_int(text: &str) -> Option<i64> {
    if let Some(hex) = text.strip_prefix("0x") {
        return u64::from_str_radix(hex, 16).ok().map(|v| v as i64);
    }
    text.parse::<i64>().ok()
}

/// The bits of a literal of a type. Floats are written as decimals or as their bit patterns.
fn literal_bits(ty: Ty, text: &str) -> Option<u64> {
    match ty {
        Ty::I64 => parse_int(text).map(|v| v as u64),
        Ty::F64 => {
            if let Some(hex) = text.strip_prefix("0x") {
                u64::from_str_radix(hex, 16).ok()
            } else {
                text.parse::<f64>().ok().map(f64::to_bits)
            }
        }
        Ty::Ptr => match parse_int(text) {
            Some(0) => Some(0),
            _ => None,
        },
    }
}
