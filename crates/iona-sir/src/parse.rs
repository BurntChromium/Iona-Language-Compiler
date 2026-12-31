//! The parser: SIR text to a [`Module`].
//!
//! The lexer makes one pass over the text and the parser one pass over the tokens. Nested regions
//! and matches are parsed with an explicit stack of frames, so nesting depth costs heap, not Rust
//! stack. Names are resolved as they are read: a local must be declared before it is used, a data
//! type before its constructors and fields are named, and every global must be defined by the end.
//! The types of places are checked here, because a field step can only be resolved against the
//! type it steps into. Everything else is the verifier's business.
//!
//! A region's statements, locals and a match's arms are collected in the frame and appended to the
//! function's arrays when the frame closes, so each is one contiguous run.
//!
//! The grammar is in `docs/iona-implementation.md`, "## SIR", "### Textual form".

use std::collections::HashMap;

use iona_core::{Lang, Primitive};

use crate::model::{
    Arm, ArmKey, Ctor, CtorId, Data, DataId, Field, FnId, Function, Global, GlobalDef, GlobalId,
    ImplDef, Local, LocalId, LocalKind, MatchMode, Module, Operand, Place, Range, RefMode, Region,
    RegionId, Roots, Rvalue, Stmt, TraitDef, Ty, TyId, Witness,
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

type Res<T> = Result<T, ParseError>;

/// Words that cannot name a declaration or a local.
const KEYWORDS: &[&str] = &[
    "data",
    "owned",
    "intrinsic",
    "fn",
    "let",
    "of",
    "replace",
    "drop",
    "release",
    "block",
    "exit",
    "match",
    "by",
    "borrow",
    "construct",
    "call",
    "move",
    "copy",
    "view",
    "mut",
    "ref",
    "Int",
    "applied",
    "plain",
    "trait",
    "impl",
];

/// Whether a global or a trait cannot be named, because the text reads its word in an item or
/// header position: a keyword, or one of the words that follow a function's type parameters or an
/// implementation's methods.
pub(crate) fn reserved(word: &str) -> bool {
    KEYWORDS.contains(&word) || matches!(word, "default" | "supers" | "witnesses")
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Word,
    Int(i64),
    Sym(&'static str),
    End,
}

#[derive(Clone, Copy, Debug)]
struct Tok {
    kind: Kind,
    start: usize,
    end: usize,
}

const SYMBOLS: &[&str] = &[
    "->", "=>", "..", "(", ")", "{", "}", "[", "]", ",", ":", ";", "=", "!", "*", ".", "|", "$",
];

fn lex(src: &str) -> Res<Vec<Tok>> {
    let bytes = src.as_bytes();
    let mut toks = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
        } else if c == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if c.is_ascii_alphabetic() || c == b'_' {
            let start = i;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            toks.push(Tok {
                kind: Kind::Word,
                start,
                end: i,
            });
        } else if c.is_ascii_digit()
            || (c == b'-' && bytes.get(i + 1).is_some_and(u8::is_ascii_digit))
        {
            let start = i;
            i += 1;
            while i < bytes.len() && bytes[i].is_ascii_digit() {
                i += 1;
            }
            let text = &src[start..i];
            let value: i64 = text.parse().map_err(|_| ParseError {
                offset: start,
                message: format!("integer `{text}` is out of range"),
            })?;
            toks.push(Tok {
                kind: Kind::Int(value),
                start,
                end: i,
            });
        } else {
            let sym: &'static str = SYMBOLS
                .iter()
                .copied()
                .find(|s| src[i..].starts_with(*s))
                .ok_or_else(|| ParseError {
                    offset: i,
                    message: format!("unexpected character `{}`", c as char),
                })?;
            toks.push(Tok {
                kind: Kind::Sym(sym),
                start: i,
                end: i + sym.len(),
            });
            i += sym.len();
        }
    }
    toks.push(Tok {
        kind: Kind::End,
        start: src.len(),
        end: src.len(),
    });
    Ok(toks)
}

/// What a region is for, which decides what its close does in the enclosing frame.
enum RegionKind {
    /// The body of a function. It has no enclosing frame.
    Body,
    /// A nested region of a `block` statement, with its label if it has one. Its close adds a
    /// `Block` statement.
    Block(Option<String>),
    /// The body of a match arm, with what it matches and its binders.
    Arm(ArmKey, Vec<LocalId>),
    /// The body of a `for` loop, with its loop variable name (declared by `let` inside the body)
    /// and bounds.
    For {
        var_name: String,
        start: Operand,
        end: Operand,
    },
}

/// A frame of the explicit stack: a region being parsed, or a match collecting its arms.
enum Frame {
    Region {
        id: RegionId,
        kind: RegionKind,
        locals: Vec<LocalId>,
        stmts: Vec<Stmt>,
        /// The indices, in `stmts`, of the statements marked as tail calls.
        tails: Vec<usize>,
        /// Whether declarations may still appear: they come first in a region.
        head: bool,
    },
    Match {
        scrut: Place,
        /// The type of the scrutinee, which gives the field types of each arm.
        ty: TyId,
        mode: MatchMode,
        /// The matched data type, or `None` for a match on `Int`.
        data: Option<DataId>,
        arms: Vec<Arm>,
    },
}

/// The state of the function being parsed.
struct FnState<'a> {
    func: Function,
    names: HashMap<&'a str, LocalId>,
    frames: Vec<Frame>,
}

struct Parser<'a> {
    src: &'a str,
    toks: Vec<Tok>,
    pos: usize,
    m: Module,
    data_ids: HashMap<&'a str, DataId>,
    data_defined: Vec<bool>,
    data_first_use: Vec<usize>,
    ctor_ids: HashMap<&'a str, CtorId>,
    global_ids: HashMap<&'a str, GlobalId>,
    global_first_use: Vec<usize>,
    trait_ids: HashMap<&'a str, u32>,
    /// The type parameters in scope: those of the declaration being read. A name among them is a
    /// parameter, by its position.
    params: Vec<&'a str>,
    /// Each use of a data type with its number of arguments and offset, checked once every
    /// declaration is read.
    arity_uses: Vec<(DataId, usize, usize)>,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Kind {
        self.toks[self.pos].kind
    }

    fn offset(&self) -> usize {
        self.toks[self.pos].start
    }

    fn err<T>(&self, message: impl Into<String>) -> Res<T> {
        Err(ParseError {
            offset: self.offset(),
            message: message.into(),
        })
    }

    fn text(&self, tok: Tok) -> &'a str {
        &self.src[tok.start..tok.end]
    }

    fn describe(&self) -> String {
        match self.peek() {
            Kind::Word => format!("`{}`", self.text(self.toks[self.pos])),
            Kind::Int(v) => format!("`{v}`"),
            Kind::Sym(s) => format!("`{s}`"),
            Kind::End => "end of input".to_owned(),
        }
    }

    fn is_sym(&self, sym: &str) -> bool {
        matches!(self.peek(), Kind::Sym(s) if s == sym)
    }

    fn is_word(&self, word: &str) -> bool {
        self.peek() == Kind::Word && self.text(self.toks[self.pos]) == word
    }

    fn expect_sym(&mut self, sym: &str) -> Res<()> {
        if self.is_sym(sym) {
            self.pos += 1;
            Ok(())
        } else {
            self.err(format!("expected `{sym}`, found {}", self.describe()))
        }
    }

    fn expect_word(&mut self, word: &str) -> Res<()> {
        if self.is_word(word) {
            self.pos += 1;
            Ok(())
        } else {
            self.err(format!("expected `{word}`, found {}", self.describe()))
        }
    }

    fn u32_tok(&mut self, what: &str) -> Res<u32> {
        match self.peek() {
            Kind::Int(v) if v >= 0 => {
                self.pos += 1;
                Ok(v as u32)
            }
            _ => self.err(format!("expected {what}, found {}", self.describe())),
        }
    }

    /// A name that is not a keyword: a declaration's or a local's name.
    fn name(&mut self) -> Res<&'a str> {
        if self.peek() != Kind::Word {
            return self.err(format!("expected a name, found {}", self.describe()));
        }
        let text = self.text(self.toks[self.pos]);
        if KEYWORDS.contains(&text) {
            return self.err(format!("`{text}` is a keyword, not a name"));
        }
        self.pos += 1;
        Ok(text)
    }

    /// Any word, where the grammar expects one of a fixed set.
    fn word(&mut self) -> Res<&'a str> {
        if self.peek() != Kind::Word {
            return self.err(format!("expected a word, found {}", self.describe()));
        }
        let text = self.text(self.toks[self.pos]);
        self.pos += 1;
        Ok(text)
    }

    fn data_ref(&mut self, name: &'a str) -> DataId {
        if let Some(&d) = self.data_ids.get(name) {
            return d;
        }
        let sym = self.m.sym(name);
        let id = DataId(self.m.datas.len() as u32);
        self.m.datas.push(Data {
            name: sym,
            owned: false,
            strict: false,
            group: id,
            tag: false,
            ctors: Range::default(),
            lang: None,
            args: Vec::new(),
            param_names: Vec::new(),
        });
        self.data_defined.push(false);
        self.data_first_use.push(self.offset());
        self.data_ids.insert(name, id);
        id
    }

    fn global_ref(&mut self, name: &'a str) -> GlobalId {
        if let Some(&g) = self.global_ids.get(name) {
            return g;
        }
        let sym = self.m.sym(name);
        let id = GlobalId(self.m.globals.len() as u32);
        self.m.globals.push(Global {
            name: sym,
            def: GlobalDef::Undefined,
        });
        self.global_first_use.push(self.offset());
        self.global_ids.insert(name, id);
        id
    }

    /// A type: `Int`, a type parameter in scope, a data type, an application `T[ARGS]` of a data
    /// type, or `ref [view|edit] T` of any type but a reference. A parameter may also be written by
    /// its position, `$N`, which is how the printer writes one.
    fn ty(&mut self) -> Res<TyId> {
        let at = self.offset();
        if self.is_sym("$") {
            self.pos += 1;
            let index = match self.peek() {
                Kind::Int(v) if v >= 0 => v as u32,
                _ => {
                    return self.err(format!(
                        "expected a parameter index, found {}",
                        self.describe()
                    ));
                }
            };
            self.pos += 1;
            return Ok(self.m.intern(Ty::Param { index }));
        }
        let word = self.word()?;
        match word {
            "Int" => Ok(self.m.intern(Ty::Int)),
            "ref" => {
                self.expect_sym("[")?;
                let mode = self.ref_mode()?;
                self.expect_sym("]")?;
                let inner = self.ty()?;
                if matches!(self.m.ty(inner), Ty::Ref(..)) {
                    return self.err("a reference to a reference has no use");
                }
                Ok(self.m.intern(Ty::Ref(mode, inner)))
            }
            name if !KEYWORDS.contains(&name) => {
                if let Some(index) = self.params.iter().position(|p| *p == name) {
                    return Ok(self.m.intern(Ty::Param {
                        index: index as u32,
                    }));
                }
                let d = self.data_ref(name);
                let args = self.type_args()?.unwrap_or_default();
                self.arity_uses.push((d, args.len(), at));
                let mut ty = self.m.intern(Ty::Data(d));
                for arg in args {
                    ty = self.m.intern(Ty::Apply(ty, arg));
                }
                Ok(ty)
            }
            _ => self.err(format!("`{word}` is not a type")),
        }
    }

    /// The arguments of an application written in brackets, when there are brackets.
    fn type_args(&mut self) -> Res<Option<Vec<TyId>>> {
        if !self.is_sym("[") {
            return Ok(None);
        }
        self.pos += 1;
        let mut list = Vec::new();
        if !self.is_sym("]") {
            loop {
                list.push(self.ty()?);
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        self.expect_sym("]")?;
        Ok(Some(list))
    }

    /// The type parameters of a declaration, in brackets when it has any.
    fn type_params(&mut self) -> Res<Vec<&'a str>> {
        let mut names: Vec<&'a str> = Vec::new();
        if !self.is_sym("[") {
            return Ok(names);
        }
        self.pos += 1;
        loop {
            let at = self.offset();
            let name = self.name()?;
            if names.contains(&name) {
                return Err(ParseError {
                    offset: at,
                    message: format!("type parameter `{name}` is declared twice"),
                });
            }
            names.push(name);
            if self.is_sym(",") {
                self.pos += 1;
            } else {
                break;
            }
        }
        self.expect_sym("]")?;
        Ok(names)
    }

    /// The type a field has in a value of type `ty`: the declared field with the arguments of `ty`
    /// substituted for the parameters.
    fn field_type_of(&mut self, ty: TyId, ctor: CtorId, index: usize) -> TyId {
        let template = self.m.fields_of(ctor)[index].ty;
        let (_, args) = self.m.spine(ty);
        if args.is_empty() {
            template
        } else {
            self.m.subst(template, &args)
        }
    }

    fn ref_mode(&mut self) -> Res<RefMode> {
        match self.word()? {
            "view" => Ok(RefMode::View),
            "mut" => Ok(RefMode::Mut),
            other => self.err(format!("expected `view` or `mut`, found `{other}`")),
        }
    }

    fn data_decl(&mut self) -> Res<()> {
        self.expect_word("data")?;
        let at = self.offset();
        let name = self.name()?;
        let id = self.data_ref(name);
        if self.data_defined[id.ix()] {
            return Err(ParseError {
                offset: at,
                message: format!("data type `{name}` is declared twice"),
            });
        }
        self.data_defined[id.ix()] = true;
        self.params = self.type_params()?;
        let param_names = self.params.iter().map(|p| self.m.sym(p)).collect();
        let lang = if self.is_word("lang") {
            self.pos += 1;
            let at = self.offset();
            let word = self.name()?;
            let Some(lang) = Lang::from_word(word) else {
                return Err(ParseError {
                    offset: at,
                    message: format!("no lang role named `{word}`"),
                });
            };
            if self.m.datas.iter().any(|d| d.lang == Some(lang)) {
                return Err(ParseError {
                    offset: at,
                    message: format!("lang role `{word}` is marked twice"),
                });
            }
            Some(lang)
        } else {
            None
        };
        let (declared_owned, declared_strict) = if self.is_word("owned") {
            self.pos += 1;
            (true, true)
        } else if self.is_word("value") {
            self.pos += 1;
            (true, false)
        } else {
            (false, false)
        };
        // The recursive group, when it is not the type itself. Its name may come later in the text.
        let declared_group = if self.is_word("group") {
            self.pos += 1;
            let at = self.offset();
            let gname = self.name()?;
            if gname == name {
                return Err(ParseError {
                    offset: at,
                    message: format!(
                        "`{name}` is its own group, so its `group` clause is left out"
                    ),
                });
            }
            Some(self.data_ref(gname))
        } else {
            None
        };
        self.expect_sym("=")?;
        let first = self.m.ctors.len() as u32;
        let mut tag = 0;
        // A type with no constructors (the `Never` role) has nothing after its `=`.
        if !self.at_item_end() {
            loop {
                let at = self.offset();
                let cname = self.name()?;
                if self.ctor_ids.contains_key(cname) {
                    return Err(ParseError {
                        offset: at,
                        message: format!("constructor `{cname}` is declared twice"),
                    });
                }
                let csym = self.m.sym(cname);
                let fields_start = self.m.fields.len() as u32;
                if self.is_sym("(") {
                    self.pos += 1;
                    if !self.is_sym(")") {
                        loop {
                            let fname = self.word()?;
                            self.expect_sym(":")?;
                            let fty = self.ty()?;
                            if matches!(self.m.ty(fty), Ty::Ref(..)) {
                                return self.err("a reference cannot be stored in data");
                            }
                            let fsym = self.m.sym(fname);
                            self.m.fields.push(Field {
                                name: fsym,
                                ty: fty,
                            });
                            if self.is_sym(",") {
                                self.pos += 1;
                            } else {
                                break;
                            }
                        }
                    }
                    self.expect_sym(")")?;
                }
                let cid = CtorId(self.m.ctors.len() as u32);
                self.m.ctors.push(Ctor {
                    name: csym,
                    data: id,
                    tag,
                    fields: Range {
                        start: fields_start,
                        len: self.m.fields.len() as u32 - fields_start,
                    },
                });
                self.ctor_ids.insert(cname, cid);
                tag += 1;
                if self.is_sym("|") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        self.params.clear();
        let data = &mut self.m.datas[id.ix()];
        data.owned = declared_owned;
        data.strict = declared_strict;
        data.group = declared_group.unwrap_or(id);
        data.lang = lang;
        data.param_names = param_names;
        data.ctors = Range {
            start: first,
            len: self.m.ctors.len() as u32 - first,
        };
        self.m.seal_data(id);
        Ok(())
    }

    /// An applied type with its capability: `applied T[ARGS] owned|plain ;`.
    fn applied_decl(&mut self) -> Res<()> {
        self.expect_word("applied")?;
        let at = self.offset();
        let ty = self.ty()?;
        if !matches!(self.m.ty(ty), Ty::Apply(..)) {
            return Err(ParseError {
                offset: at,
                message: "an applied declaration names an application, such as `Box[Int]`"
                    .to_owned(),
            });
        }
        let owned = match self.word()? {
            "owned" => true,
            "plain" => false,
            other => {
                return self.err(format!("expected `owned` or `plain`, found `{other}`"));
            }
        };
        self.expect_sym(";")?;
        if self.m.applied.contains_key(&ty) {
            return Err(ParseError {
                offset: at,
                message: format!("`{}` is declared twice", self.m.show(ty)),
            });
        }
        self.m.declare_applied(ty, owned);
        Ok(())
    }

    fn intrinsic_decl(&mut self) -> Res<()> {
        self.expect_word("intrinsic")?;
        let at = self.offset();
        let name = self.name()?;
        let Some(prim) = Primitive::from_name(name) else {
            return Err(ParseError {
                offset: at,
                message: format!("`{name}` is not an intrinsic of the runtime"),
            });
        };
        let gid = self.global_ref(name);
        if self.m.globals[gid.ix()].def != GlobalDef::Undefined {
            return Err(ParseError {
                offset: at,
                message: format!("`{name}` is declared twice"),
            });
        }
        self.expect_sym("(")?;
        let mut params = Vec::new();
        if !self.is_sym(")") {
            loop {
                self.name()?;
                self.expect_sym(":")?;
                params.push(self.ty()?);
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        self.expect_sym(")")?;
        self.expect_sym("->")?;
        let ret = self.ty()?;
        let index = self.m.push_intrinsic(prim, params, ret);
        self.m.globals[gid.ix()].def = GlobalDef::Intrinsic(index);
        Ok(())
    }

    /// A trait: its name, then its methods in slot order, each a global of its own. A trait with no
    /// methods has none after its `=`.
    fn trait_decl(&mut self) -> Res<()> {
        self.expect_word("trait")?;
        let at = self.offset();
        let name = self.name()?;
        if self.trait_ids.contains_key(name) {
            return Err(ParseError {
                offset: at,
                message: format!("trait `{name}` is declared twice"),
            });
        }
        self.expect_sym("=")?;
        let mut methods = Vec::new();
        if !self.at_item_end() {
            loop {
                let at = self.offset();
                let method = self.name()?;
                let gid = self.global_ref(method);
                if self.m.globals[gid.ix()].def != GlobalDef::Undefined {
                    return Err(ParseError {
                        offset: at,
                        message: format!("`{method}` is declared twice"),
                    });
                }
                self.m.globals[gid.ix()].def = GlobalDef::Method(methods.len() as u32);
                methods.push(gid);
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        self.trait_ids.insert(name, self.m.traits.len() as u32);
        let name = self.m.sym(name);
        self.m.traits.push(TraitDef { name, methods });
        Ok(())
    }

    /// An implementation: its trait, which must be declared before it, and its head type, then the
    /// global of each method in slot order, `default` before a method that is the trait's default,
    /// then the witnesses of its supertraits in brackets after `supers`, when there are any.
    fn impl_decl(&mut self) -> Res<()> {
        self.expect_word("impl")?;
        let at = self.offset();
        let trait_name = self.name()?;
        let Some(&trait_index) = self.trait_ids.get(trait_name) else {
            return Err(ParseError {
                offset: at,
                message: format!(
                    "`{trait_name}` is not a trait declared before this implementation"
                ),
            });
        };
        self.expect_word("for")?;
        let head_name = self.name()?;
        let head = self.data_ref(head_name);
        self.expect_sym("=")?;
        let mut methods = Vec::new();
        let mut defaulted = Vec::new();
        if !self.at_item_end() && !self.is_word("supers") {
            loop {
                let is_default = self.is_word("default");
                if is_default {
                    self.pos += 1;
                }
                let method = self.name()?;
                methods.push(self.global_ref(method));
                defaulted.push(is_default);
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        let expected = self.m.traits[trait_index as usize].methods.len();
        if methods.len() != expected {
            return Err(ParseError {
                offset: at,
                message: format!(
                    "an implementation of `{trait_name}` gives {} methods, and the trait has {expected}",
                    methods.len()
                ),
            });
        }
        let mut supers = Vec::new();
        if self.is_word("supers") {
            self.pos += 1;
            self.expect_sym("[")?;
            if !self.is_sym("]") {
                loop {
                    supers.push(self.witness()?);
                    if self.is_sym(",") {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
            }
            self.expect_sym("]")?;
        }
        self.m.impls.push(ImplDef {
            trait_index,
            head,
            methods,
            defaulted,
            supers,
        });
        Ok(())
    }

    /// A function: its header, then its body, which is parsed by [`Self::run_body`].
    fn fn_decl(&mut self) -> Res<()> {
        self.expect_word("fn")?;
        let at = self.offset();
        let name = self.name()?;
        let gid = self.global_ref(name);
        if self.m.globals[gid.ix()].def != GlobalDef::Undefined {
            return Err(ParseError {
                offset: at,
                message: format!("`{name}` is declared twice"),
            });
        }
        let fid = FnId(self.m.fns.len() as u32);
        self.m.globals[gid.ix()].def = GlobalDef::Fn(fid);
        self.params = self.type_params()?;
        let witnesses = if self.is_word("witnesses") {
            self.pos += 1;
            self.number()? as u32
        } else {
            0
        };
        let unit = self.m.intern(Ty::Int);
        let result_name = self.m.sym("_0");
        let mut st = FnState {
            func: Function::new(self.m.sym(name), unit, result_name),
            names: HashMap::new(),
            frames: Vec::new(),
        };
        st.func.type_names = self.params.iter().map(|p| self.m.sym(p)).collect();
        st.func.witnesses = witnesses;
        st.names.insert("_0", LocalId(0));
        self.expect_sym("(")?;
        let mut params = Vec::new();
        if !self.is_sym(")") {
            loop {
                let pname = self.name()?;
                self.expect_sym(":")?;
                let pty = self.ty()?;
                let lid = LocalId(st.func.locals.len() as u32);
                if st.names.insert(pname, lid).is_some() {
                    return self.err(format!("`{pname}` is declared twice"));
                }
                let psym = self.m.sym(pname);
                st.func.locals.push(Local {
                    name: psym,
                    ty: pty,
                    kind: LocalKind::Param,
                    region: RegionId(0),
                    roots: Roots::None,
                });
                params.push(lid);
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        self.expect_sym(")")?;
        self.expect_sym("->")?;
        let ret = self.ty()?;
        st.func.ret = ret;
        st.func.locals[0].ty = ret;
        let ret_is_ref = matches!(self.m.ty(ret), Ty::Ref(..));
        let mut ret_roots = Vec::new();
        if self.is_word("of") {
            let of_at = self.offset();
            if !ret_is_ref {
                return Err(ParseError {
                    offset: of_at,
                    message: "only a function that returns a reference has roots".to_owned(),
                });
            }
            self.pos += 1;
            loop {
                let at = self.offset();
                let root = self.name()?;
                match st.names.get(root) {
                    Some(&rid)
                        if params.contains(&rid)
                            && matches!(self.m.ty(st.func.locals[rid.ix()].ty), Ty::Ref(..)) =>
                    {
                        ret_roots.push(rid);
                    }
                    _ => {
                        return Err(ParseError {
                            offset: at,
                            message: format!("`{root}` is not a reference parameter"),
                        });
                    }
                }
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        } else if ret_is_ref {
            // Without a clause, a returned reference may borrow from any reference parameter.
            ret_roots = params
                .iter()
                .copied()
                .filter(|p| matches!(self.m.ty(st.func.locals[p.ix()].ty), Ty::Ref(..)))
                .collect();
        }
        if ret_is_ref {
            let start = st.func.lists.len() as u32;
            st.func.lists.extend(ret_roots);
            st.func.locals[0].roots = Roots::List(Range {
                start,
                len: st.func.lists.len() as u32 - start,
            });
        }
        self.expect_sym("!")?;
        self.expect_sym("{")?;
        self.expect_sym("}")?;
        st.func.params = params.clone();
        self.open_region(&mut st, RegionKind::Body, params);
        self.expect_sym("{")?;
        self.run_body(&mut st)?;
        self.params.clear();
        // The body's close stored the function's arrays; the function itself goes last so that
        // its id is the position it was declared at.
        let func = st.func;
        self.m.fns.push(func);
        Ok(())
    }

    /// Opens a region: a placeholder in the function's region array, and a frame.
    fn open_region(&self, st: &mut FnState<'a>, kind: RegionKind, locals: Vec<LocalId>) {
        let id = RegionId(st.func.regions.len() as u32);
        st.func.regions.push(Region {
            locals: Range::default(),
            stmts: Range::default(),
        });
        st.frames.push(Frame::Region {
            id,
            kind,
            locals,
            stmts: Vec::new(),
            tails: Vec::new(),
            head: true,
        });
    }

    /// Parses regions and matches until the body's closing brace has been read and its region
    /// closed.
    fn run_body(&mut self, st: &mut FnState<'a>) -> Res<()> {
        while !st.frames.is_empty() {
            if matches!(st.frames.last(), Some(Frame::Match { .. })) {
                if self.is_sym("}") {
                    self.pos += 1;
                    self.close_match(st);
                } else {
                    self.arm(st)?;
                }
                continue;
            }
            if self.is_sym("}") {
                self.pos += 1;
                self.close_region(st);
                continue;
            }
            let head = matches!(st.frames.last(), Some(Frame::Region { head: true, .. }));
            if head && self.is_word("let") {
                let lid = self.decl(st)?;
                if let Some(Frame::Region { locals, .. }) = st.frames.last_mut() {
                    locals.push(lid);
                }
                continue;
            }
            if let Some(Frame::Region { head, .. }) = st.frames.last_mut() {
                *head = false;
            }
            self.stmt(st)?;
        }
        Ok(())
    }

    /// Closes the innermost region: its locals and statements go to the function's arrays, and
    /// its parent frame takes the region.
    fn close_region(&mut self, st: &mut FnState<'a>) {
        let Some(Frame::Region {
            id,
            kind,
            locals,
            stmts,
            tails,
            ..
        }) = st.frames.pop()
        else {
            unreachable!("a region frame is on top when a region closes");
        };
        let lstart = st.func.lists.len() as u32;
        st.func.lists.extend(locals);
        let sstart = st.func.stmts.len();
        st.func.stmts.extend(stmts);
        st.func.tail.resize(st.func.stmts.len(), false);
        for k in tails {
            st.func.tail[sstart + k] = true;
        }
        let sstart = sstart as u32;
        // Textual SIR has no source spans.
        st.func.spans.resize(st.func.stmts.len(), None);
        st.func.regions[id.ix()] = Region {
            locals: Range {
                start: lstart,
                len: st.func.lists.len() as u32 - lstart,
            },
            stmts: Range {
                start: sstart,
                len: st.func.stmts.len() as u32 - sstart,
            },
        };
        match kind {
            RegionKind::Body => {}
            RegionKind::Block(_) => {
                if let Some(Frame::Region { stmts, .. }) = st.frames.last_mut() {
                    stmts.push(Stmt::Block(id));
                }
            }
            RegionKind::Arm(key, binders) => {
                let bstart = st.func.lists.len() as u32;
                st.func.lists.extend(binders);
                let binders = Range {
                    start: bstart,
                    len: st.func.lists.len() as u32 - bstart,
                };
                if let Some(Frame::Match { arms, .. }) = st.frames.last_mut() {
                    arms.push(Arm {
                        key,
                        binders,
                        body: id,
                    });
                }
            }
            RegionKind::For {
                var_name,
                start,
                end,
            } => {
                let var = st
                    .names
                    .get(var_name.as_str())
                    .copied()
                    .unwrap_or(LocalId(0));
                if let Some(Frame::Region { stmts, .. }) = st.frames.last_mut() {
                    stmts.push(Stmt::For {
                        var,
                        start,
                        end,
                        body: id,
                    });
                }
            }
        }
    }

    /// Closes a match: its arms go to the function's arm array, and its statement joins the
    /// enclosing region.
    fn close_match(&mut self, st: &mut FnState<'a>) {
        let Some(Frame::Match {
            scrut, mode, arms, ..
        }) = st.frames.pop()
        else {
            unreachable!("a match frame is on top when a match closes");
        };
        let start = st.func.arms.len() as u32;
        st.func.arms.extend(arms);
        let stmt = Stmt::Match {
            scrut,
            mode,
            arms: Range {
                start,
                len: st.func.arms.len() as u32 - start,
            },
        };
        if let Some(Frame::Region { stmts, .. }) = st.frames.last_mut() {
            stmts.push(stmt);
        }
    }

    /// Declares a local of the innermost region: `let NAME : TYPE [of NAME, ...] ;`.
    fn decl(&mut self, st: &mut FnState<'a>) -> Res<LocalId> {
        self.expect_word("let")?;
        let at = self.offset();
        let name = self.name()?;
        self.expect_sym(":")?;
        let ty = self.ty()?;
        let is_ref = matches!(self.m.ty(ty), Ty::Ref(..));
        let mut roots = Roots::None;
        if self.is_word("of") {
            let of_at = self.offset();
            self.pos += 1;
            if !is_ref {
                return Err(ParseError {
                    offset: of_at,
                    message: "only a reference local has roots".to_owned(),
                });
            }
            if self.is_sym("*") {
                self.pos += 1;
                roots = Roots::Unknown;
            } else {
                let mut list = Vec::new();
                loop {
                    let root = self.name()?;
                    let Some(&rid) = st.names.get(root) else {
                        return self.err(format!("`{root}` is not declared"));
                    };
                    list.push(rid);
                    if self.is_sym(",") {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                let start = st.func.lists.len() as u32;
                st.func.lists.extend(list);
                roots = Roots::List(Range {
                    start,
                    len: st.func.lists.len() as u32 - start,
                });
            }
        }
        self.expect_sym(";")?;
        let region = match st.frames.last() {
            Some(Frame::Region { id, .. }) => *id,
            _ => unreachable!("a declaration is read in a region"),
        };
        let lid = LocalId(st.func.locals.len() as u32);
        if st.names.insert(name, lid).is_some() {
            return Err(ParseError {
                offset: at,
                message: format!("`{name}` is declared twice"),
            });
        }
        let sym = self.m.sym(name);
        st.func.locals.push(Local {
            name: sym,
            ty,
            kind: LocalKind::Decl,
            region,
            roots,
        });
        Ok(lid)
    }

    fn local(&self, st: &FnState<'a>, name: &str) -> Res<LocalId> {
        match st.names.get(name) {
            Some(&l) => Ok(l),
            None => self.err(format!("`{name}` is not declared")),
        }
    }

    /// A place: `[*] NAME { . FIELD }`. Field steps are resolved against the type they step into.
    fn place(&mut self, st: &mut FnState<'a>) -> Res<(Place, TyId)> {
        let deref = if self.is_sym("*") {
            self.pos += 1;
            true
        } else {
            false
        };
        let at = self.offset();
        let name = self.word()?;
        let local = self.local(st, name)?;
        let mut ty = st.func.locals[local.ix()].ty;
        if deref {
            ty = match self.m.ty(ty) {
                Ty::Ref(_, target) => target,
                _ => {
                    return Err(ParseError {
                        offset: at,
                        message: format!(
                            "`{name}` is not a reference, so it cannot be dereferenced"
                        ),
                    });
                }
            };
        }
        let start = st.func.steps.len() as u32;
        while self.is_sym(".") {
            self.pos += 1;
            let at = self.offset();
            let field = self.word()?;
            let Some(d) = self.m.data_head(ty) else {
                return Err(ParseError {
                    offset: at,
                    message: format!("`{field}`: a field step needs a record"),
                });
            };
            if !self.data_defined[d.ix()] {
                return Err(ParseError {
                    offset: at,
                    message: "field step on a type that is not declared yet".to_owned(),
                });
            }
            let ctors = self.m.ctors_of(d);
            if ctors.len() != 1 {
                return Err(ParseError {
                    offset: at,
                    message: "a field step needs a single-constructor type; a sum payload is reached by a match".to_owned(),
                });
            }
            let ctor = CtorId(self.m.datas[d.ix()].ctors.start);
            let fields = self.m.fields_of(ctor);
            let Some(index) = fields.iter().position(|f| self.m.name(f.name) == field) else {
                return Err(ParseError {
                    offset: at,
                    message: format!("no field `{field}`"),
                });
            };
            st.func.steps.push(index as u32);
            ty = self.field_type_of(ty, ctor, index);
        }
        let path = Range {
            start,
            len: st.func.steps.len() as u32 - start,
        };
        Ok((Place { deref, local, path }, ty))
    }

    fn operand(&mut self, st: &mut FnState<'a>) -> Res<Operand> {
        match self.peek() {
            Kind::Int(v) => {
                self.pos += 1;
                Ok(Operand::Const(v))
            }
            Kind::Word if self.is_word("move") => {
                self.pos += 1;
                Ok(Operand::Move(self.place(st)?.0))
            }
            Kind::Word if self.is_word("copy") => {
                self.pos += 1;
                Ok(Operand::Copy(self.place(st)?.0))
            }
            _ => self.err(format!("expected an operand, found {}", self.describe())),
        }
    }

    /// A parenthesized list of operands, collected and then appended to the function's array.
    /// The witnesses of a call, in brackets after its operands when it has any, appended to the
    /// function's witness pool.
    fn witness_list(&mut self, st: &mut FnState<'a>) -> Res<Range> {
        let start = st.func.witness_pool.len() as u32;
        if self.is_word("with") {
            self.pos += 1;
            self.expect_sym("[")?;
            loop {
                let witness = self.witness()?;
                st.func.witness_pool.push(witness);
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            self.expect_sym("]")?;
        }
        Ok(Range {
            start,
            len: st.func.witness_pool.len() as u32 - start,
        })
    }

    fn number(&mut self) -> Res<i64> {
        if let Kind::Int(n) = self.toks[self.pos].kind {
            self.pos += 1;
            return Ok(n);
        }
        self.err(format!("expected a number, found {}", self.describe()))
    }

    fn operand_list(&mut self, st: &mut FnState<'a>) -> Res<Range> {
        self.expect_sym("(")?;
        let mut list = Vec::new();
        if !self.is_sym(")") {
            loop {
                list.push(self.operand(st)?);
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        self.expect_sym(")")?;
        let start = st.func.operands.len() as u32;
        st.func.operands.extend(list);
        Ok(Range {
            start,
            len: st.func.operands.len() as u32 - start,
        })
    }

    /// One witness: a bound of the caller, or an implementation with its type arguments in brackets and
    /// the witnesses of its bounds in parentheses, each when there are any.
    fn witness(&mut self) -> Res<Witness> {
        if self.is_word("param") {
            self.pos += 1;
            return Ok(Witness::Param(self.number()? as u32));
        }
        self.expect_word("impl")?;
        let index = self.number()? as u32;
        let args = self.type_args()?.unwrap_or_default();
        let mut subs = Vec::new();
        if self.is_sym("(") {
            self.pos += 1;
            if !self.is_sym(")") {
                loop {
                    subs.push(self.witness()?);
                    if self.is_sym(",") {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
            }
            self.expect_sym(")")?;
        }
        Ok(Witness::Impl { index, args, subs })
    }

    /// The type arguments of a call or construction, in brackets when there are any, appended to the
    /// function's array.
    fn type_arg_list(&mut self, st: &mut FnState<'a>) -> Res<Range> {
        let list = self.type_args()?.unwrap_or_default();
        let start = st.func.type_args.len() as u32;
        st.func.type_args.extend(list);
        Ok(Range {
            start,
            len: st.func.type_args.len() as u32 - start,
        })
    }

    fn rvalue(&mut self, st: &mut FnState<'a>) -> Res<Rvalue> {
        if self.is_word("borrow") {
            self.pos += 1;
            let mode = self.ref_mode()?;
            let (place, _) = self.place(st)?;
            return Ok(Rvalue::Borrow(mode, place));
        }
        if self.is_word("widen") {
            self.pos += 1;
            let src = self.operand(st)?;
            self.expect_word("from")?;
            let from_name = self.name()?;
            let from = self.data_ref(from_name);
            self.expect_word("to")?;
            let to_name = self.name()?;
            let to = self.data_ref(to_name);
            let (base, remap) = if self.is_word("remap") {
                self.pos += 1;
                self.expect_sym("(")?;
                let start = self.m.tag_remaps.len() as u32;
                while !self.is_sym(")") {
                    let fb = self.u32_tok("a source tag")?;
                    self.expect_sym(":")?;
                    let cnt = self.u32_tok("a tag count")?;
                    self.expect_sym("->")?;
                    let tb = self.u32_tok("a target tag")?;
                    self.m.tag_remaps.push((fb, cnt, tb));
                }
                self.expect_sym(")")?;
                let len = self.m.tag_remaps.len() as u32 - start;
                (0, Range { start, len })
            } else {
                self.expect_word("at")?;
                let base = self.u32_tok("a tag")?;
                (base, Range::default())
            };
            return Ok(Rvalue::Widen(crate::model::Widening {
                src,
                from,
                to,
                base,
                remap,
            }));
        }
        if self.is_word("construct") {
            self.pos += 1;
            let at = self.offset();
            let name = self.name()?;
            let Some(&ctor) = self.ctor_ids.get(name) else {
                return Err(ParseError {
                    offset: at,
                    message: format!("no constructor `{name}`"),
                });
            };
            let targs = self.type_arg_list(st)?;
            let args = self.operand_list(st)?;
            return Ok(Rvalue::Construct(ctor, targs, args));
        }
        if self.is_word("call") {
            self.pos += 1;
            let name = self.name()?;
            let gid = self.global_ref(name);
            let targs = self.type_arg_list(st)?;
            let args = self.operand_list(st)?;
            let witnesses = self.witness_list(st)?;
            return Ok(Rvalue::Call(gid, targs, args, witnesses));
        }
        Ok(Rvalue::Use(self.operand(st)?))
    }

    /// One statement of the innermost region, or the opening of a nested one.
    fn stmt(&mut self, st: &mut FnState<'a>) -> Res<()> {
        if self.is_word("replace") {
            self.pos += 1;
            let (dst, _) = self.place(st)?;
            self.expect_sym(",")?;
            let src = self.operand(st)?;
            self.expect_sym("->")?;
            let at = self.offset();
            let old_name = self.name()?;
            let old = self.local(st, old_name).map_err(|_| ParseError {
                offset: at,
                message: format!("`{old_name}` is not declared"),
            })?;
            self.expect_sym(";")?;
            return self.push(st, Stmt::Replace { dst, src, old });
        }
        if self.is_word("drop") {
            self.pos += 1;
            let (place, _) = self.place(st)?;
            self.expect_sym(";")?;
            return self.push(st, Stmt::Drop(place));
        }
        if self.is_word("release") {
            self.pos += 1;
            let name = self.word()?;
            let local = self.local(st, name)?;
            self.expect_sym(";")?;
            return self.push(st, Stmt::Release(local));
        }
        if self.is_word("unreachable") {
            self.pos += 1;
            self.expect_sym(";")?;
            return self.push(st, Stmt::Unreachable);
        }
        if self.is_word("for") {
            self.pos += 1;
            let var_name = self.name()?.to_owned();
            self.expect_sym("=")?;
            let start = self.operand(st)?;
            self.expect_sym("..")?;
            let end = self.operand(st)?;
            self.expect_sym("{")?;
            self.open_region(
                st,
                RegionKind::For {
                    var_name,
                    start,
                    end,
                },
                Vec::new(),
            );
            return Ok(());
        }
        if self.is_word("block") {
            self.pos += 1;
            let label = if self.is_sym("{") {
                None
            } else {
                Some(self.name()?.to_owned())
            };
            self.expect_sym("{")?;
            self.open_region(st, RegionKind::Block(label), Vec::new());
            return Ok(());
        }
        if self.is_word("exit") {
            self.pos += 1;
            let at = self.offset();
            let label = self.name()?;
            self.expect_sym(";")?;
            let target = st.frames.iter().rev().find_map(|f| match f {
                Frame::Region {
                    id,
                    kind: RegionKind::Block(Some(name)),
                    ..
                } if name == label => Some(*id),
                // The body is labelled `r0`, as the printer names it: a tail call exits to it.
                Frame::Region {
                    id,
                    kind: RegionKind::Body,
                    ..
                } if id.0 == 0 && label == "r0" => Some(*id),
                _ => None,
            });
            let Some(target) = target else {
                return Err(ParseError {
                    offset: at,
                    message: format!("`exit {label}` names no enclosing block"),
                });
            };
            return self.push(st, Stmt::Exit(target));
        }
        if self.is_word("match") {
            self.pos += 1;
            let (scrut, ty) = self.place(st)?;
            self.expect_word("by")?;
            let mode = match self.word()? {
                "move" => MatchMode::Move,
                "view" => MatchMode::Ref(RefMode::View),
                "mut" => MatchMode::Ref(RefMode::Mut),
                other => {
                    return self.err(format!("expected `move`, `view` or `mut`, found `{other}`"));
                }
            };
            self.expect_sym("{")?;
            let data = match self.m.ty(ty) {
                Ty::Int => None,
                Ty::Data(_) | Ty::Apply(..) => {
                    let data = self.m.data_head(ty).expect("a data type has a head");
                    if !self.data_defined[data.ix()] {
                        return self.err("a match on a type that is not declared yet");
                    }
                    Some(data)
                }
                Ty::Ref(..) => {
                    return self.err("a match needs a data type or Int, not a reference");
                }
                Ty::Param { .. } => {
                    return self.err("a match needs a data type or Int, not a type parameter");
                }
                Ty::Proj { .. } => {
                    return self.err("a match needs a data type or Int, not an associated type");
                }
                Ty::Fn => {
                    return self.err("a match needs a data type or Int, not a function value");
                }
            };
            st.frames.push(Frame::Match {
                scrut,
                ty,
                mode,
                data,
                arms: Vec::new(),
            });
            return Ok(());
        }
        // `place = [tail] rvalue ;`, where `tail` marks a call in tail position.
        let (dst, _) = self.place(st)?;
        self.expect_sym("=")?;
        let tail = self.is_word("tail");
        if tail {
            self.pos += 1;
        }
        let rv = self.rvalue(st)?;
        self.expect_sym(";")?;
        if tail && !matches!(rv, Rvalue::Call(..)) {
            return self.err("only a call can be a tail call");
        }
        self.push_marked(st, Stmt::Assign { dst, rv }, tail)
    }

    fn push(&mut self, st: &mut FnState<'a>, stmt: Stmt) -> Res<()> {
        self.push_marked(st, stmt, false)
    }

    /// Adds a statement to the region being read, marked as a tail call when `tail` is set.
    fn push_marked(&mut self, st: &mut FnState<'a>, stmt: Stmt, tail: bool) -> Res<()> {
        match st.frames.last_mut() {
            Some(Frame::Region { stmts, tails, .. }) => {
                if tail {
                    tails.push(stmts.len());
                }
                stmts.push(stmt);
                Ok(())
            }
            _ => unreachable!("a statement is read in a region"),
        }
    }

    /// One arm of the innermost match: `CTOR [ ( NAME, ... ) ] => { region`.
    fn arm(&mut self, st: &mut FnState<'a>) -> Res<()> {
        let (scrut, scrut_ty, mode, data) = match st.frames.last() {
            Some(Frame::Match {
                scrut,
                ty,
                mode,
                data,
                ..
            }) => (*scrut, *ty, *mode, *data),
            _ => unreachable!("an arm is read in a match"),
        };
        let at = self.offset();
        let (key, fields, name): (ArmKey, Vec<TyId>, &str) = match data {
            Some(_) if self.is_word("_") => {
                self.pos += 1;
                (ArmKey::Default, Vec::new(), "_")
            }
            Some(data) => {
                let name = self.name()?;
                let Some(&ctor) = self.ctor_ids.get(name) else {
                    return Err(ParseError {
                        offset: at,
                        message: format!("no constructor `{name}`"),
                    });
                };
                if self.m.ctors[ctor.ix()].data != data {
                    return Err(ParseError {
                        offset: at,
                        message: format!("`{name}` is not a constructor of the matched type"),
                    });
                }
                let fields = (0..self.m.fields_of(ctor).len())
                    .map(|k| self.field_type_of(scrut_ty, ctor, k))
                    .collect();
                (ArmKey::Ctor(ctor), fields, name)
            }
            None => match self.peek() {
                Kind::Int(v) => {
                    self.pos += 1;
                    (ArmKey::Int(v), Vec::new(), "_")
                }
                _ if self.is_word("_") => {
                    self.pos += 1;
                    (ArmKey::Default, Vec::new(), "_")
                }
                _ => return self.err("an arm of an integer match is a literal or `_`"),
            },
        };
        let mut names = Vec::new();
        if self.is_sym("(") {
            self.pos += 1;
            if !self.is_sym(")") {
                loop {
                    names.push(self.name()?);
                    if self.is_sym(",") {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
            }
            self.expect_sym(")")?;
        }
        if names.len() != fields.len() {
            return Err(ParseError {
                offset: at,
                message: format!(
                    "`{name}` has {} fields, and the arm binds {}",
                    fields.len(),
                    names.len()
                ),
            });
        }
        self.expect_sym("=>")?;
        self.expect_sym("{")?;
        let body = RegionId(st.func.regions.len() as u32);
        let mut binders = Vec::new();
        for (binder, &field_ty) in names.iter().zip(&fields) {
            let lid = LocalId(st.func.locals.len() as u32);
            if st.names.insert(binder, lid).is_some() {
                return Err(ParseError {
                    offset: at,
                    message: format!("`{binder}` is declared twice"),
                });
            }
            let (ty, roots) = match mode {
                MatchMode::Move => (field_ty, Roots::None),
                MatchMode::Ref(r) => (
                    self.m.intern(Ty::Ref(r, field_ty)),
                    Roots::Inherit(scrut.local),
                ),
            };
            let sym = self.m.sym(binder);
            st.func.locals.push(Local {
                name: sym,
                ty,
                kind: LocalKind::Binder,
                region: body,
                roots,
            });
            binders.push(lid);
        }
        self.open_region(st, RegionKind::Arm(key, binders.clone()), binders);
        Ok(())
    }

    fn finish(&mut self) -> Res<()> {
        for &(d, args, at) in &self.arity_uses {
            let params = self.m.datas[d.ix()].param_names.len();
            if params != args {
                let name = self.m.name(self.m.datas[d.ix()].name).to_owned();
                return Err(ParseError {
                    offset: at,
                    message: format!(
                        "`{name}` takes {params} type arguments, and is used with {args}"
                    ),
                });
            }
        }
        for (i, defined) in self.data_defined.iter().enumerate() {
            if !defined {
                let name = self.m.name(self.m.datas[i].name).to_owned();
                return Err(ParseError {
                    offset: self.data_first_use[i],
                    message: format!("data type `{name}` is used but not declared"),
                });
            }
        }
        for (i, global) in self.m.globals.iter().enumerate() {
            if global.def == GlobalDef::Undefined {
                let name = self.m.name(global.name).to_owned();
                return Err(ParseError {
                    offset: self.global_first_use[i],
                    message: format!("`{name}` is used but not declared"),
                });
            }
        }
        self.m
            .seal_applied()
            .map_err(|message| ParseError { offset: 0, message })
    }

    /// Whether the text ends here, or at the start of the next item.
    fn at_item_end(&self) -> bool {
        match self.peek() {
            Kind::End => true,
            Kind::Word => matches!(
                self.text(self.toks[self.pos]),
                "data" | "applied" | "intrinsic" | "fn" | "trait" | "impl"
            ),
            _ => false,
        }
    }

    fn items(&mut self) -> Res<()> {
        loop {
            match self.peek() {
                Kind::End => return Ok(()),
                Kind::Word => match self.text(self.toks[self.pos]) {
                    "data" => self.data_decl()?,
                    "applied" => self.applied_decl()?,
                    "intrinsic" => self.intrinsic_decl()?,
                    "fn" => self.fn_decl()?,
                    "trait" => self.trait_decl()?,
                    "impl" => self.impl_decl()?,
                    _ => return self.err(format!("expected an item, found {}", self.describe())),
                },
                _ => return self.err(format!("expected an item, found {}", self.describe())),
            }
        }
    }
    /// Reserves each `data` declaration's `DataId` in source order so that forward references in
    /// field types do not reorder `m.datas` on round-trip.
    fn predeclare_datas(&mut self) {
        let mut i = 0;
        let mut depth = 0usize;
        while i < self.toks.len() {
            match self.toks[i].kind {
                Kind::Sym("{" | "(" | "[") => depth += 1,
                Kind::Sym("}" | ")" | "]") => depth = depth.saturating_sub(1),
                Kind::Word if depth == 0 && self.text(self.toks[i]) == "data" => {
                    if let Some(&tok) = self.toks.get(i + 1)
                        && tok.kind == Kind::Word
                    {
                        let name = self.text(tok);
                        if !KEYWORDS.contains(&name) {
                            let _ = self.data_ref(name);
                        }
                    }
                }
                _ => {}
            }
            i += 1;
        }
    }
}

/// Parses a SIR module from its text.
///
/// Declarations of data types and intrinsics may appear anywhere before the functions that use
/// them. A data type may name a type declared later in its fields.
pub fn parse(src: &str) -> Result<Module, ParseError> {
    let toks = lex(src)?;
    let mut p = Parser {
        src,
        toks,
        pos: 0,
        m: Module::new(),
        data_ids: HashMap::new(),
        data_defined: Vec::new(),
        data_first_use: Vec::new(),
        ctor_ids: HashMap::new(),
        global_ids: HashMap::new(),
        global_first_use: Vec::new(),
        trait_ids: HashMap::new(),
        params: Vec::new(),
        arity_uses: Vec::new(),
    };
    p.predeclare_datas();
    p.items()?;
    p.finish()?;
    Ok(p.m)
}
