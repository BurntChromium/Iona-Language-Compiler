//! The textual assembly: a line-based syntax for units.
//!
//! The syntax is documented in `docs/iona-implementation.md`, under "Assembly syntax". In short:
//! one declaration or instruction per line, `#` starts a comment, and names are identifiers.
//! Declarations may come in any order, because names are resolved after the whole file is read.
//! The assembler checks syntax and names; the verifier checks meaning.
//!
//! **Choice.** Jump offsets are placed by iteration. A jump starts with the one-word form, and
//! is widened to two words when its offset does not fit. Widening moves later code, so the
//! placement is repeated until no jump grows. Sizes only grow, so this ends.

use std::collections::HashMap;

use crate::insn::{Insn, encode_insn, words_needed};
use crate::op::{Kind, Op};
use crate::unit::{
    CtorDesc, DebugEntry, DescTy, Entry, FieldDesc, Function, Intrinsic, JumpTable, Layout, Slot,
    Span, TypeDesc, Unit,
};

/// An assembly error, at a line of the source.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AsmError {
    /// The line number, counted from 1.
    pub line: usize,
    pub message: String,
}

impl std::fmt::Display for AsmError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "line {}: {}", self.line, self.message)
    }
}

impl std::error::Error for AsmError {}

/// Splits one line into tokens. Punctuation (`, [ ] ( ) :`) and `->` are tokens of their own.
fn tokens(line: &str) -> Vec<&str> {
    let line = match line.find('#') {
        Some(at) => &line[..at],
        None => line,
    };
    let bytes = line.as_bytes();
    let is_punct = |c: u8| b",[]():".contains(&c);
    let is_arrow_at = |i: usize| bytes[i] == b'-' && bytes.get(i + 1) == Some(&b'>');
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let c = bytes[i];
        if c.is_ascii_whitespace() {
            i += 1;
        } else if is_punct(c) {
            out.push(&line[i..i + 1]);
            i += 1;
        } else if is_arrow_at(i) {
            out.push(&line[i..i + 2]);
            i += 2;
        } else {
            let start = i;
            while i < bytes.len()
                && !bytes[i].is_ascii_whitespace()
                && !is_punct(bytes[i])
                && !is_arrow_at(i)
            {
                i += 1;
            }
            out.push(&line[start..i]);
        }
    }
    out
}

fn parse_int(text: &str) -> Option<i64> {
    let (negative, digits) = match text.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, text),
    };
    // Hexadecimal literals are bit patterns over the full 64-bit range. Decimal literals are
    // magnitudes, and a negative one may reach the minimum integer.
    let (magnitude, limit) = match digits.strip_prefix("0x") {
        Some(hex) => (u64::from_str_radix(hex, 16).ok()?, u64::MAX),
        None => (
            digits.parse::<u64>().ok()?,
            if negative { 1 << 63 } else { i64::MAX as u64 },
        ),
    };
    if magnitude > limit {
        return None;
    }
    Some(if negative {
        (magnitude as i64).wrapping_neg()
    } else {
        magnitude as i64
    })
}

fn parse_hash(text: &str) -> Option<u64> {
    u64::from_str_radix(text.strip_prefix("0x").unwrap_or(text), 16).ok()
}

/// An operand: a literal, a name to resolve by the kind of operand it fills, or a label.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Operand {
    Num(i64),
    Name(String),
}

/// One instruction as it is read.
#[derive(Clone, Debug)]
struct Item {
    op: Op,
    a: u8,
    b: u8,
    x: Operand,
    line: usize,
    span: Option<Span>,
}

/// A function as it is read, before its names are resolved.
struct Draft {
    line: usize,
    params: Vec<String>,
    results: u16,
    regs: u16,
    slots: Vec<Slot>,
    slot_names: HashMap<String, u32>,
    labels: HashMap<String, usize>,
    items: Vec<Item>,
    name: String,
}

/// A jump table as it is read. Its owner is the function whose `switch` declared it.
struct TableDraft {
    owner: usize,
    line: usize,
    default: String,
    targets: Vec<String>,
}

/// A declaration whose names are resolved after the whole file is read.
struct Pending {
    line: usize,
}

/// A data type declared by a `type` line. Its constructors come from `ctor` lines.
struct TypeDraft {
    name: String,
}

/// A constructor declared by a `ctor` line, with its names unresolved.
struct CtorDraft {
    line: usize,
    type_name: String,
    name: String,
    /// A layout name, or `-` for a nullary constructor of a tag type.
    layout: String,
    /// Each field's name and type name.
    fields: Vec<(String, String)>,
}

/// An entry declared by an `entry` line, with its result type's name unresolved.
struct EntryDraft {
    pending: Pending,
    name: String,
    function: String,
    result: Option<String>,
    atoms: Vec<String>,
}

#[derive(Default)]
struct Reader {
    unit: Unit,
    layouts: HashMap<String, u32>,
    constants: HashMap<String, u32>,
    intrinsics: HashMap<String, u32>,
    atoms: HashMap<String, u32>,
    functions: HashMap<String, u32>,
    drafts: Vec<Draft>,
    tables: Vec<TableDraft>,
    current: Option<usize>,
    pending_span: Option<Span>,
    entries: Vec<EntryDraft>,
    types: Vec<TypeDraft>,
    type_names: HashMap<String, u32>,
    ctors: Vec<CtorDraft>,
}

/// Parses assembly text into a unit. Syntax and names are checked here; meaning is checked by
/// [`crate::verify::verify`], which the VM runs before anything executes.
pub fn assemble(text: &str) -> Result<Unit, AsmError> {
    let mut reader = Reader::default();
    for (index, line) in text.lines().enumerate() {
        let number = index + 1;
        let toks = tokens(line);
        if toks.is_empty() {
            continue;
        }
        reader.line(number, &toks).map_err(|message| AsmError {
            line: number,
            message,
        })?;
    }
    reader.finish()
}

type Res<T> = Result<T, String>;

/// A cursor over the tokens of one line.
struct Cursor<'a> {
    toks: &'a [&'a str],
    pos: usize,
}

impl<'a> Cursor<'a> {
    fn word(&mut self, what: &str) -> Res<&'a str> {
        match self.toks.get(self.pos) {
            Some(tok) if !matches!(*tok, "," | "[" | "]" | "(" | ")" | ":" | "->") => {
                self.pos += 1;
                Ok(tok)
            }
            _ => Err(format!("expected {what}")),
        }
    }
    fn expect(&mut self, punct: &str) -> Res<()> {
        match self.toks.get(self.pos) {
            Some(tok) if *tok == punct => {
                self.pos += 1;
                Ok(())
            }
            _ => Err(format!("expected `{punct}`")),
        }
    }
    fn keyword(&mut self, word: &str) -> Res<()> {
        if self.word(&format!("`{word}`"))? == word {
            Ok(())
        } else {
            Err(format!("expected `{word}`"))
        }
    }
    fn peek_is(&self, punct: &str) -> bool {
        self.toks.get(self.pos).is_some_and(|tok| *tok == punct)
    }
    fn at_end(&self) -> bool {
        self.pos >= self.toks.len()
    }
    fn int(&mut self, what: &str) -> Res<i64> {
        let tok = self.word(what)?;
        parse_int(tok).ok_or_else(|| format!("`{tok}` is not an integer ({what})"))
    }
    fn end(&self) -> Res<()> {
        match self.toks.get(self.pos) {
            None => Ok(()),
            Some(tok) => Err(format!("unexpected `{tok}`")),
        }
    }
}

impl Reader {
    fn line(&mut self, number: usize, toks: &[&str]) -> Res<()> {
        let mut c = Cursor { toks, pos: 0 };
        if toks.len() == 2 && toks[1] == ":" {
            return self.label(toks[0]);
        }
        let keyword = c.word("a declaration or instruction")?;
        match keyword {
            "module" => self.unit.module = c.word("a module name")?.to_owned(),
            "interface" => {
                let tok = c.word("an interface hash")?;
                self.unit.interface_hash =
                    parse_hash(tok).ok_or_else(|| format!("`{tok}` is not a hash"))?;
            }
            "layout" => self.layout(&mut c)?,
            "const" => self.constant(&mut c)?,
            "atom" => {
                let name = c.word("an atom name")?.to_owned();
                c.end()?;
                define(&mut self.atoms, &name, self.unit.atoms.len())?;
                self.unit.atoms.push(name);
            }
            "intrinsic" => {
                let name = c.word("an intrinsic name")?.to_owned();
                let tok = c.word("a signature hash")?;
                let hash = parse_hash(tok).ok_or_else(|| format!("`{tok}` is not a hash"))?;
                c.end()?;
                define(&mut self.intrinsics, &name, self.unit.intrinsics.len())?;
                self.unit.intrinsics.push(Intrinsic::new(name, hash));
            }
            "type" => {
                let name = c.word("a type name")?.to_owned();
                c.end()?;
                if DescTy::from_keyword(&name).is_some() {
                    return Err(format!("`{name}` is a type keyword, not a type name"));
                }
                define(&mut self.type_names, &name, self.types.len())?;
                self.types.push(TypeDraft { name });
            }
            "ctor" => {
                let type_name = c.word("a type name")?.to_owned();
                let name = c.word("a constructor name")?.to_owned();
                let layout = c.word("a layout name, or `-`")?.to_owned();
                let mut fields = Vec::new();
                while !c.at_end() {
                    let field = c.word("a field name")?.to_owned();
                    c.expect(":")?;
                    let ty = c.word("a field type")?.to_owned();
                    fields.push((field, ty));
                }
                self.ctors.push(CtorDraft {
                    line: number,
                    type_name,
                    name,
                    layout,
                    fields,
                });
            }
            "entry" => {
                let name = c.word("an entry name")?.to_owned();
                let function = c.word("a function name")?.to_owned();
                let result = if c.peek_is("->") {
                    c.expect("->")?;
                    Some(c.word("a result type")?.to_owned())
                } else {
                    None
                };
                let mut atoms = Vec::new();
                while !c.at_end() {
                    atoms.push(c.word("an atom name")?.to_owned());
                }
                self.entries.push(EntryDraft {
                    pending: Pending { line: number },
                    name,
                    function,
                    result,
                    atoms,
                });
            }
            "fn" => self.function(&mut c, number)?,
            "end" => {
                c.end()?;
                if self.current.take().is_none() {
                    return Err("`end` without a function".to_owned());
                }
            }
            "local" => {
                let index = self.open()?;
                let name = c.word("a slot name")?.to_owned();
                let size = c.int("a slot size")?;
                let align = c.int("a slot alignment")?;
                c.end()?;
                let draft = &mut self.drafts[index];
                define(&mut draft.slot_names, &name, draft.slots.len())?;
                draft.slots.push(Slot {
                    name,
                    size: size as u32,
                    align: align as u32,
                });
            }
            "span" => {
                self.open()?;
                let file = c.word("a file name")?.to_owned();
                let start = c.int("a span start")?;
                let end = c.int("a span end")?;
                c.end()?;
                self.pending_span = Some(Span {
                    file,
                    start: start as u32,
                    end: end as u32,
                });
            }
            mnemonic => {
                let index = self.open()?;
                let op = Op::from_name(mnemonic)
                    .ok_or_else(|| format!("`{mnemonic}` is not an instruction"))?;
                let mut item = self.instruction(index, op, &mut c, number)?;
                c.end()?;
                item.span = self.pending_span.take();
                self.drafts[index].items.push(item);
            }
        }
        Ok(())
    }

    fn open(&self) -> Res<usize> {
        self.current
            .ok_or_else(|| "this line is outside a function".to_owned())
    }

    fn label(&mut self, name: &str) -> Res<()> {
        let index = self.open()?;
        let draft = &mut self.drafts[index];
        let at = draft.items.len();
        if draft.labels.insert(name.to_owned(), at).is_some() {
            return Err(format!("the label `{name}` is defined twice"));
        }
        Ok(())
    }

    fn constant(&mut self, c: &mut Cursor<'_>) -> Res<()> {
        let name = c.word("a constant name")?.to_owned();
        let tok = c.word("a constant value")?;
        let value = match parse_int(tok) {
            Some(v) => v as u64,
            None => match tok.parse::<f64>() {
                Ok(f) => f.to_bits(),
                Err(_) => return Err(format!("`{tok}` is not a constant value")),
            },
        };
        c.end()?;
        define(&mut self.constants, &name, self.unit.constants.len())?;
        self.unit.constants.push(value);
        Ok(())
    }

    fn layout(&mut self, c: &mut Cursor<'_>) -> Res<()> {
        let name = c.word("a layout name")?.to_owned();
        let size = c.int("a size")?;
        let align = c.int("an alignment")?;
        let mut pointers = Vec::new();
        if !c.at_end() {
            c.keyword("ptrs")?;
            while !c.at_end() {
                pointers.push(c.int("a pointer offset")? as u32);
            }
        }
        define(&mut self.layouts, &name, self.unit.layouts.len())?;
        self.unit.layouts.push(Layout {
            name,
            size: size as u32,
            align: align as u32,
            pointers,
        });
        Ok(())
    }

    fn function(&mut self, c: &mut Cursor<'_>, number: usize) -> Res<()> {
        if self.current.is_some() {
            return Err("a function may not be declared inside another".to_owned());
        }
        let name = c.word("a function name")?.to_owned();
        c.expect("(")?;
        let mut params = Vec::new();
        while !c.peek_is(")") {
            params.push(c.word("a parameter name")?.to_owned());
            if !c.peek_is(")") {
                c.expect(",")?;
            }
        }
        c.expect(")")?;
        c.expect("->")?;
        let results = c.int("a result count")?;
        c.keyword("regs")?;
        let regs = c.int("a register count")?;
        c.end()?;
        define(&mut self.functions, &name, self.drafts.len())?;
        self.current = Some(self.drafts.len());
        self.drafts.push(Draft {
            line: number,
            params,
            results: results as u16,
            regs: regs as u16,
            slots: Vec::new(),
            slot_names: HashMap::new(),
            labels: HashMap::new(),
            items: Vec::new(),
            name,
        });
        Ok(())
    }

    /// One register operand: a parameter's name, or `rN` with N below 256.
    fn register(&self, index: usize, c: &mut Cursor<'_>) -> Res<u8> {
        let tok = c.word("a register")?;
        if let Some(position) = self.drafts[index].params.iter().position(|p| p == tok) {
            return Ok(position as u8);
        }
        match tok
            .strip_prefix('r')
            .and_then(|digits| digits.parse::<u8>().ok())
        {
            Some(n) if tok.len() > 1 && tok[1..].bytes().all(|b| b.is_ascii_digit()) => Ok(n),
            _ => Err(format!("`{tok}` is not a register")),
        }
    }

    /// Reads the operands of one instruction. Names are kept for [`Reader::finish`].
    fn instruction(&mut self, index: usize, op: Op, c: &mut Cursor<'_>, line: usize) -> Res<Item> {
        let mut item = Item {
            op,
            a: 0,
            b: 0,
            x: Operand::Num(0),
            line,
            span: None,
        };
        match op {
            Op::Mov
            | Op::Neg
            | Op::Not
            | Op::FNeg
            | Op::I2F
            | Op::F2I
            | Op::CallR
            | Op::TailR
            | Op::Cow => {
                item.a = self.register(index, c)?;
                c.expect(",")?;
                item.b = self.register(index, c)?;
            }
            Op::Reuse => {
                item.a = self.register(index, c)?;
                c.expect(",")?;
                item.b = self.register(index, c)?;
                c.expect(",")?;
                item.x = operand(c)?;
            }
            Op::Free | Op::Retain => item.a = self.register(index, c)?,
            Op::Unreachable => {}
            Op::Ret => {
                item.a = self.register(index, c)?;
                c.expect(",")?;
                // The count is the `b` field, an unsigned immediate of eight bits.
                let count = c.int("a return count")?;
                item.b =
                    u8::try_from(count).map_err(|_| "a return count is at most 255".to_owned())?;
            }
            Op::Jmp => item.x = Operand::Name(c.word("a label")?.to_owned()),
            Op::Jt | Op::Jf => {
                item.a = self.register(index, c)?;
                c.expect(",")?;
                item.x = Operand::Name(c.word("a label")?.to_owned());
            }
            Op::Switch => {
                item.a = self.register(index, c)?;
                c.expect("[")?;
                let mut targets = Vec::new();
                while !c.peek_is("]") {
                    targets.push(c.word("a label")?.to_owned());
                    if !c.peek_is("]") {
                        c.expect(",")?;
                    }
                }
                c.expect("]")?;
                c.keyword("default")?;
                let default = c.word("a label")?.to_owned();
                let table = self.tables.len();
                self.tables.push(TableDraft {
                    owner: index,
                    line,
                    default,
                    targets,
                });
                item.x = Operand::Num(table as i64);
            }
            Op::AddI => {
                item.a = self.register(index, c)?;
                c.expect(",")?;
                item.b = self.register(index, c)?;
                c.expect(",")?;
                item.x = Operand::Num(c.int("an immediate")?);
            }
            Op::LoadK
            | Op::LoadI
            | Op::Func
            | Op::Slot
            | Op::Alloc
            | Op::Release
            | Op::Call
            | Op::Tail
            | Op::Intr
            | Op::PushProv
            | Op::HostCall
            | Op::MkClo
            | Op::CallClo => {
                item.a = self.register(index, c)?;
                c.expect(",")?;
                item.x = operand(c)?;
            }
            Op::PopProv => {}
            Op::St8 | Op::St16 | Op::St32 | Op::St64 => {
                item.a = self.register(index, c)?;
                item.x = index_suffix(c)?;
                c.expect(",")?;
                item.b = self.register(index, c)?;
            }
            Op::Ld8U | Op::Ld8S | Op::Ld16U | Op::Ld16S | Op::Ld32U | Op::Ld32S | Op::Ld64 => {
                item.a = self.register(index, c)?;
                c.expect(",")?;
                item.b = self.register(index, c)?;
                item.x = index_suffix(c)?;
            }
            Op::Ext => return Err("`ext` is written by the assembler, not by hand".to_owned()),
            _ => {
                // The three-register forms: the integer and float operators, comparisons,
                // `padd` and `addo`. The third register is the `x` (C) operand.
                item.a = self.register(index, c)?;
                c.expect(",")?;
                item.b = self.register(index, c)?;
                c.expect(",")?;
                item.x = Operand::Num(i64::from(self.register(index, c)?));
            }
        }
        Ok(item)
    }
}

/// The type a name stands for: `int`, `ref`, or a data type declared in the file.
fn desc_ty(name: &str, types: &HashMap<String, u32>, line: usize) -> Result<DescTy, AsmError> {
    if let Some(ty) = DescTy::from_keyword(name) {
        return Ok(ty);
    }
    types
        .get(name)
        .map(|&index| DescTy::Data(index))
        .ok_or_else(|| AsmError {
            line,
            message: format!("the type `{name}` is not declared"),
        })
}

fn define(map: &mut HashMap<String, u32>, name: &str, index: usize) -> Res<()> {
    if map.insert(name.to_owned(), index as u32).is_some() {
        return Err(format!("`{name}` is declared twice"));
    }
    Ok(())
}

/// A literal, or a name to resolve, as an operand.
fn operand(c: &mut Cursor<'_>) -> Res<Operand> {
    let tok = c.word("an operand")?;
    Ok(match parse_int(tok) {
        Some(value) => Operand::Num(value),
        None => Operand::Name(tok.to_owned()),
    })
}

/// An optional `[index]` suffix of a memory operand. Without one the index is zero.
fn index_suffix(c: &mut Cursor<'_>) -> Res<Operand> {
    if !c.peek_is("[") {
        return Ok(Operand::Num(0));
    }
    c.expect("[")?;
    let value = c.int("an element index")?;
    c.expect("]")?;
    Ok(Operand::Num(value))
}

/// An instruction with its operands resolved, before the layout of jumps.
struct Resolved {
    op: Op,
    a: u8,
    b: u8,
    /// For jumps, the index of the target item; otherwise the operand value.
    x: i64,
    jump_target: Option<usize>,
    line: usize,
    span: Option<Span>,
}

impl Reader {
    /// Resolves the names of one function's instructions by the kind of operand they fill.
    fn resolve(&self, draft: &Draft) -> Result<Vec<Resolved>, AsmError> {
        let at = |line: usize, message: String| AsmError { line, message };
        let mut out = Vec::with_capacity(draft.items.len());
        for item in &draft.items {
            let info = item.op.info();
            let mut resolved = Resolved {
                op: item.op,
                a: item.a,
                b: item.b,
                x: 0,
                jump_target: None,
                line: item.line,
                span: item.span.clone(),
            };
            match (&item.x, info.x) {
                (Operand::Num(value), _) => resolved.x = *value,
                (Operand::Name(name), Kind::Jump) => {
                    let target = draft.labels.get(name).ok_or_else(|| {
                        at(item.line, format!("the label `{name}` is not defined"))
                    })?;
                    resolved.jump_target = Some(*target);
                }
                (Operand::Name(name), kind) => {
                    let index = match kind {
                        Kind::Func => self.functions.get(name).copied(),
                        Kind::Const => self.constants.get(name).copied(),
                        Kind::Layout => self.layouts.get(name).copied(),
                        Kind::Slot => draft.slot_names.get(name).copied(),
                        Kind::Intr => self.intrinsics.get(name).copied(),
                        _ => None,
                    };
                    let index = index.ok_or_else(|| {
                        at(
                            item.line,
                            format!("`{name}` is not a known name for this operand"),
                        )
                    })?;
                    resolved.x = i64::from(index);
                }
            }
            out.push(resolved);
        }
        Ok(out)
    }
}

/// The code of one function, laid out and encoded.
struct Body {
    code: Vec<u32>,
    /// The word offset of each item, and one past the end.
    positions: Vec<u32>,
    debug: Vec<(u32, Span)>,
}

/// Places the instructions and encodes them.
fn lay_out(resolved: &[Resolved]) -> Result<Body, AsmError> {
    let count = resolved.len();
    let mut sizes = vec![1usize; count];
    for (i, item) in resolved.iter().enumerate() {
        if item.jump_target.is_none() {
            sizes[i] = words_needed(&Insn::new(item.op, item.a, item.b, item.x)).map_err(|e| {
                AsmError {
                    line: item.line,
                    message: format!("{e:?}"),
                }
            })?;
        }
    }
    let mut positions = vec![0u32; count + 1];
    loop {
        for i in 0..count {
            positions[i + 1] = positions[i] + sizes[i] as u32;
        }
        let mut changed = false;
        for (i, item) in resolved.iter().enumerate() {
            let Some(target) = item.jump_target else {
                continue;
            };
            let next = i64::from(positions[i]) + sizes[i] as i64;
            let offset = i64::from(positions[target]) - next;
            let insn = Insn::new(item.op, 0, 0, offset);
            let needed = words_needed(&insn).map_err(|e| AsmError {
                line: item.line,
                message: format!("{e:?}"),
            })?;
            if needed != sizes[i] {
                sizes[i] = needed;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let mut code = Vec::new();
    let mut debug = Vec::new();
    for (i, item) in resolved.iter().enumerate() {
        let x = match item.jump_target {
            Some(target) => {
                i64::from(positions[target]) - (i64::from(positions[i]) + sizes[i] as i64)
            }
            None => item.x,
        };
        let insn = Insn::new(item.op, item.a, item.b, x);
        encode_insn(&insn, &mut code).map_err(|e| AsmError {
            line: item.line,
            message: format!("{e:?}"),
        })?;
        if let Some(span) = &item.span {
            debug.push((positions[i], span.clone()));
        }
    }
    Ok(Body {
        code,
        positions,
        debug,
    })
}

impl Reader {
    fn finish(mut self) -> Result<Unit, AsmError> {
        if let Some(index) = self.current {
            let draft = &self.drafts[index];
            return Err(AsmError {
                line: draft.line,
                message: format!("the function `{}` is not closed by `end`", draft.name),
            });
        }
        let mut bodies = Vec::with_capacity(self.drafts.len());
        for draft in &self.drafts {
            let resolved = self.resolve(draft)?;
            bodies.push(lay_out(&resolved)?);
        }

        for (index, body) in bodies.iter().enumerate() {
            for (offset, span) in &body.debug {
                self.unit.debug.push(DebugEntry {
                    function: index as u32,
                    offset: *offset,
                    span: span.clone(),
                });
            }
        }

        for table in &self.tables {
            let owner = &self.drafts[table.owner];
            let positions = &bodies[table.owner].positions;
            let position = |name: &String| -> Res<u32> {
                owner
                    .labels
                    .get(name)
                    .map(|&item| positions[item])
                    .ok_or_else(|| format!("the label `{name}` is not defined"))
            };
            let default = position(&table.default).map_err(|message| AsmError {
                line: table.line,
                message,
            })?;
            let mut targets = Vec::with_capacity(table.targets.len());
            for name in &table.targets {
                targets.push(position(name).map_err(|message| AsmError {
                    line: table.line,
                    message,
                })?);
            }
            self.unit.tables.push(JumpTable {
                owner: table.owner as u32,
                default,
                targets,
            });
        }

        for (draft, body) in self.drafts.iter().zip(bodies) {
            self.unit.functions.push(Function {
                name: draft.name.clone(),
                params: draft.params.len() as u16,
                results: draft.results,
                regs: draft.regs,
                slots: draft.slots.clone(),
                code: body.code,
            });
        }

        let function_index = |name: &str, line: usize| -> Result<u32, AsmError> {
            self.functions.get(name).copied().ok_or_else(|| AsmError {
                line,
                message: format!("the function `{name}` is not defined"),
            })
        };
        let entries = std::mem::take(&mut self.entries);
        for draft in entries {
            let line = draft.pending.line;
            let function = function_index(&draft.function, line)?;
            let mut atom_indices = Vec::new();
            for atom in &draft.atoms {
                let index = self.atoms.get(atom).copied().ok_or_else(|| AsmError {
                    line,
                    message: format!("the atom `{atom}` is not declared"),
                })?;
                atom_indices.push(index);
            }
            let result = match &draft.result {
                Some(text) => Some(desc_ty(text, &self.type_names, line)?),
                None => None,
            };
            self.unit.entries.push(Entry {
                name: draft.name,
                function,
                atoms: atom_indices,
                result,
            });
        }

        for draft in &self.types {
            self.unit.types.push(TypeDesc {
                name: draft.name.clone(),
                constructors: Vec::new(),
            });
        }
        let ctors = std::mem::take(&mut self.ctors);
        for ctor in ctors {
            let line = ctor.line;
            let at = |message: String| AsmError { line, message };
            let index = self
                .type_names
                .get(&ctor.type_name)
                .copied()
                .ok_or_else(|| at(format!("the type `{}` is not declared", ctor.type_name)))?;
            let layout = match ctor.layout.as_str() {
                "-" => None,
                name => Some(
                    self.layouts
                        .get(name)
                        .copied()
                        .ok_or_else(|| at(format!("the layout `{name}` is not defined")))?,
                ),
            };
            let mut fields = Vec::with_capacity(ctor.fields.len());
            for (name, ty) in &ctor.fields {
                fields.push(FieldDesc {
                    name: name.clone(),
                    ty: desc_ty(ty, &self.type_names, line)?,
                });
            }
            self.unit.types[index as usize].constructors.push(CtorDesc {
                name: ctor.name,
                layout,
                fields,
            });
        }
        Ok(self.unit)
    }
}
