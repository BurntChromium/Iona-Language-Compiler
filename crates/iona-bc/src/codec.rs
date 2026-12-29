//! The binary form of a unit.
//!
//! A file is the magic `IONU`, a version word, then sections. Each section is a tag byte, a
//! `u32` byte length and its payload, and each tag appears at most once. All integers are
//! little endian. Strings live in one table, referenced by index, so names are stored once.
//!
//! **Choice (not in the design).** The design lists the sections but not their encodings. The
//! encodings are in the doc of each `*_SECTION` constant below.
//!
//! Decoding never trusts a count: it reads one element at a time and fails when the bytes run
//! out, so a file cannot make the decoder allocate more than the file's own size.

use std::collections::HashMap;

use crate::runtime::Runtime;
use crate::unit::{
    CtorDesc, DebugEntry, DescTy, Entry, FieldDesc, Function, FunctionImport, Intrinsic, JumpTable,
    Layout, ProviderTable, ResourceDesc, Slot, Span, TypeDesc, Unit,
};

const MAGIC: &[u8; 4] = b"IONU";
const VERSION: u32 = 2;

/// Tag 1. `module: u32 (string)`, `interface_hash: u64`. Required.
const HEADER: u8 = 1;
/// Tag 2. `count: u32`, then `count` times `len: u32, bytes` (UTF-8).
const STRINGS: u8 = 2;
/// Tag 3. `count: u32`, then per layout `name: u32, size: u32, align: u32, n: u32, n × offset: u32`.
const LAYOUTS: u8 = 3;
/// Tag 4. `count: u32`, then `count` words of `u64`.
const CONSTANTS: u8 = 4;
/// Tag 5. `count: u32`, then per function `name: u32, params: u16, results: u16, regs: u16,
/// n: u32, n × (name: u32, size: u32, align: u32), code_len: u32` (in words).
const FUNCTIONS: u8 = 5;
/// Tag 6. All functions' instruction words, in the order of the function records.
const CODE: u8 = 6;
/// Tag 7. `count: u32`, then per table `owner: u32, default: u32, n: u32, n × target: u32`.
const TABLES: u8 = 7;
/// Tag 8. `count: u32`, then per import `module: u32, name: u32, hash: u64`.
const FUNCTION_IMPORTS: u8 = 8;
/// Tag 9. `count: u32`, then per intrinsic `name: u32, hash: u64, runtime: u8`, where the runtime is
/// its code in [`crate::runtime::Runtime`], or 0 for none.
const INTRINSICS: u8 = 9;
/// Tag 10. `count: u32`, then `count` times `name: u32`.
const ATOMS: u8 = 10;
/// Tag 11. `count: u32`, then per entry `name: u32, function: u32, n: u32, n × atom: u32`, then
/// the result: a flag byte, and if it is 1, a [`DESC_TY`].
const ENTRIES: u8 = 11;
/// Tag 12. `count: u32`, then per type `name: u32, n: u32`, then its `n` constructors. A
/// constructor is `name: u32`, a layout (a flag byte, and if it is 1, `layout: u32`), `n: u32`, and
/// `n` fields, each `name: u32` and a [`DESC_TY`].
///
/// A [`DESC_TY`] is a kind byte, 0 for `Int`, 1 for `Data`, 2 for `Ref`, and for `Data` a `u32`
/// index into this table.
const TYPES: u8 = 12;
/// Tag 13. `count: u32`, then per entry `function: u32, offset: u32, file: u32, start: u32, end: u32`.
const DEBUG: u8 = 13;
/// Tag 14. `count: u32`, then per table `resource: u32, n: u32, n × method_fn: u32`.
const PROVIDERS: u8 = 14;
/// Tag 15. `count: u32`, then per resource `name: u32, n: u32, n × op_name: u32`.
const RESOURCES: u8 = 15;

/// Where and why bytes are not a unit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecodeError {
    /// The byte offset in the file.
    pub offset: usize,
    pub what: &'static str,
}

impl std::fmt::Display for DecodeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "byte {}: {}", self.offset, self.what)
    }
}

impl std::error::Error for DecodeError {}

/// Interns strings while the sections are written.
#[derive(Default)]
struct Strings {
    index: HashMap<String, u32>,
    list: Vec<String>,
}

impl Strings {
    fn intern(&mut self, text: &str) -> u32 {
        if let Some(&id) = self.index.get(text) {
            return id;
        }
        let id = self.list.len() as u32;
        self.list.push(text.to_owned());
        self.index.insert(text.to_owned(), id);
        id
    }
}

struct Writer<'s> {
    out: Vec<u8>,
    strings: &'s mut Strings,
}

impl Writer<'_> {
    fn u16(&mut self, value: u16) {
        self.out.extend_from_slice(&value.to_le_bytes());
    }
    fn u32(&mut self, value: u32) {
        self.out.extend_from_slice(&value.to_le_bytes());
    }
    fn u8(&mut self, value: u8) {
        self.out.push(value);
    }
    fn u64(&mut self, value: u64) {
        self.out.extend_from_slice(&value.to_le_bytes());
    }
    fn desc_ty(&mut self, ty: DescTy) {
        match ty {
            DescTy::Int => self.u8(0),
            DescTy::Data(index) => {
                self.u8(1);
                self.u32(index);
            }
            DescTy::Ref => self.u8(2),
            DescTy::Str => self.u8(3),
            DescTy::Byte => self.u8(4),
            DescTy::U64 => self.u8(5),
        }
    }
    fn opt_desc(&mut self, ty: Option<DescTy>) {
        match ty {
            Some(ty) => {
                self.u8(1);
                self.desc_ty(ty);
            }
            None => self.u8(0),
        }
    }
    fn string(&mut self, text: &str) {
        let id = self.strings.intern(text);
        self.u32(id);
    }
    fn count(&mut self, len: usize) {
        self.u32(len as u32);
    }
}

/// Writes one section's payload with the given filler, sharing the string table.
fn section(strings: &mut Strings, fill: impl FnOnce(&mut Writer<'_>)) -> Vec<u8> {
    let mut writer = Writer {
        out: Vec::new(),
        strings,
    };
    fill(&mut writer);
    writer.out
}

/// Turns a unit into bytes. Encoding cannot fail: every field has a binary form.
pub fn encode(unit: &Unit) -> Vec<u8> {
    let mut strings = Strings::default();
    let mut sections: Vec<(u8, Vec<u8>)> = Vec::new();

    sections.push((
        HEADER,
        section(&mut strings, |w| {
            w.string(&unit.module);
            w.u64(unit.interface_hash);
        }),
    ));
    sections.push((
        LAYOUTS,
        section(&mut strings, |w| {
            w.count(unit.layouts.len());
            for layout in &unit.layouts {
                w.string(&layout.name);
                w.u32(layout.size);
                w.u32(layout.align);
                w.count(layout.pointers.len());
                for &offset in &layout.pointers {
                    w.u32(offset);
                }
            }
        }),
    ));
    sections.push((
        CONSTANTS,
        section(&mut strings, |w| {
            w.count(unit.constants.len());
            for &value in &unit.constants {
                w.u64(value);
            }
        }),
    ));
    let mut code = Vec::new();
    sections.push((
        FUNCTIONS,
        section(&mut strings, |w| {
            w.count(unit.functions.len());
            for function in &unit.functions {
                w.string(&function.name);
                w.u16(function.params);
                w.u16(function.results);
                w.u16(function.regs);
                w.u32(function.slots.len() as u32);
                for slot in &function.slots {
                    w.string(&slot.name);
                    w.u32(slot.size);
                    w.u32(slot.align);
                }
                w.u32(function.code.len() as u32);
                code.extend_from_slice(&function.code);
            }
        }),
    ));
    let mut code_bytes = Vec::with_capacity(code.len() * 4);
    for word in code {
        code_bytes.extend_from_slice(&word.to_le_bytes());
    }
    sections.push((CODE, code_bytes));
    sections.push((
        TABLES,
        section(&mut strings, |w| {
            w.count(unit.tables.len());
            for table in &unit.tables {
                w.u32(table.owner);
                w.u32(table.default);
                w.count(table.targets.len());
                for &target in &table.targets {
                    w.u32(target);
                }
            }
        }),
    ));
    sections.push((
        FUNCTION_IMPORTS,
        section(&mut strings, |w| {
            w.count(unit.function_imports.len());
            for import in &unit.function_imports {
                w.string(&import.module);
                w.string(&import.name);
                w.u64(import.hash);
            }
        }),
    ));
    sections.push((
        INTRINSICS,
        section(&mut strings, |w| {
            w.count(unit.intrinsics.len());
            for intrinsic in &unit.intrinsics {
                w.string(&intrinsic.name);
                w.u64(intrinsic.hash);
                w.u8(intrinsic.runtime.map_or(0, Runtime::code));
            }
        }),
    ));
    sections.push((
        ATOMS,
        section(&mut strings, |w| {
            w.count(unit.atoms.len());
            for atom in &unit.atoms {
                w.string(atom);
            }
        }),
    ));
    sections.push((
        ENTRIES,
        section(&mut strings, |w| {
            w.count(unit.entries.len());
            for entry in &unit.entries {
                w.string(&entry.name);
                w.u32(entry.function);
                w.count(entry.atoms.len());
                for &atom in &entry.atoms {
                    w.u32(atom);
                }
                w.opt_desc(entry.result);
            }
        }),
    ));
    sections.push((
        TYPES,
        section(&mut strings, |w| {
            w.count(unit.types.len());
            for desc in &unit.types {
                w.string(&desc.name);
                w.count(desc.constructors.len());
                for ctor in &desc.constructors {
                    w.string(&ctor.name);
                    match ctor.layout {
                        Some(layout) => {
                            w.u8(1);
                            w.u32(layout);
                        }
                        None => w.u8(0),
                    }
                    w.count(ctor.fields.len());
                    for field in &ctor.fields {
                        w.string(&field.name);
                        w.desc_ty(field.ty);
                    }
                }
            }
        }),
    ));
    sections.push((
        DEBUG,
        section(&mut strings, |w| {
            w.count(unit.debug.len());
            for entry in &unit.debug {
                w.u32(entry.function);
                w.u32(entry.offset);
                w.string(&entry.span.file);
                w.u32(entry.span.start);
                w.u32(entry.span.end);
            }
        }),
    ));
    if !unit.providers.is_empty() {
        sections.push((
            PROVIDERS,
            section(&mut strings, |w| {
                w.count(unit.providers.len());
                for table in &unit.providers {
                    w.u32(table.resource);
                    w.count(table.methods.len());
                    for &method in &table.methods {
                        w.u32(method);
                    }
                }
            }),
        ));
    }
    if !unit.resources.is_empty() {
        sections.push((
            RESOURCES,
            section(&mut strings, |w| {
                w.count(unit.resources.len());
                for res in &unit.resources {
                    w.string(&res.name);
                    w.count(res.ops.len());
                    for op in &res.ops {
                        w.string(op);
                    }
                }
            }),
        ));
    }

    // The string table is written last, once every section has interned its names.
    let mut string_bytes = Vec::new();
    string_bytes.extend_from_slice(&(strings.list.len() as u32).to_le_bytes());
    for text in &strings.list {
        string_bytes.extend_from_slice(&(text.len() as u32).to_le_bytes());
        string_bytes.extend_from_slice(text.as_bytes());
    }
    let mut file = Vec::new();
    file.extend_from_slice(MAGIC);
    file.extend_from_slice(&VERSION.to_le_bytes());
    let mut all = vec![(STRINGS, string_bytes)];
    all.append(&mut sections);
    for (tag, body) in all {
        file.push(tag);
        file.extend_from_slice(&(body.len() as u32).to_le_bytes());
        file.extend_from_slice(&body);
    }
    file
}

/// Reads one section's payload, failing at the first byte that is not there.
struct Reader<'a> {
    bytes: &'a [u8],
    pos: usize,
    end: usize,
}

impl Reader<'_> {
    fn fail<T>(&self, what: &'static str) -> Result<T, DecodeError> {
        Err(DecodeError {
            offset: self.pos,
            what,
        })
    }
    fn take(&mut self, len: usize) -> Result<&[u8], DecodeError> {
        let remaining = self.end - self.pos;
        if len > remaining {
            return self.fail("the section ends early");
        }
        let slice = &self.bytes[self.pos..self.pos + len];
        self.pos += len;
        Ok(slice)
    }
    fn u8(&mut self) -> Result<u8, DecodeError> {
        let b = self.take(1)?;
        Ok(b[0])
    }
    fn flag(&mut self) -> Result<bool, DecodeError> {
        match self.u8()? {
            0 => Ok(false),
            1 => Ok(true),
            _ => self.fail("a flag is neither 0 nor 1"),
        }
    }
    fn desc_ty(&mut self) -> Result<DescTy, DecodeError> {
        match self.u8()? {
            0 => Ok(DescTy::Int),
            1 => Ok(DescTy::Data(self.u32()?)),
            2 => Ok(DescTy::Ref),
            3 => Ok(DescTy::Str),
            4 => Ok(DescTy::Byte),
            5 => Ok(DescTy::U64),
            _ => self.fail("a type kind is not known"),
        }
    }
    fn opt_desc(&mut self) -> Result<Option<DescTy>, DecodeError> {
        if self.flag()? {
            Ok(Some(self.desc_ty()?))
        } else {
            Ok(None)
        }
    }
    fn u16(&mut self) -> Result<u16, DecodeError> {
        let b = self.take(2)?;
        Ok(u16::from_le_bytes([b[0], b[1]]))
    }
    fn u32(&mut self) -> Result<u32, DecodeError> {
        let b = self.take(4)?;
        Ok(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }
    fn u64(&mut self) -> Result<u64, DecodeError> {
        let b = self.take(8)?;
        let mut out = [0u8; 8];
        out.copy_from_slice(b);
        Ok(u64::from_le_bytes(out))
    }
    /// A count. It is not trusted for allocation: the caller pushes one element per iteration.
    fn count(&mut self) -> Result<usize, DecodeError> {
        Ok(self.u32()? as usize)
    }
    fn end(&self) -> Result<(), DecodeError> {
        if self.pos == self.end {
            Ok(())
        } else {
            self.fail("the section has bytes left over")
        }
    }
}

/// A string reference, resolved against the string table.
fn string_at(strings: &[String], index: u32, at: &Reader<'_>) -> Result<String, DecodeError> {
    match strings.get(index as usize) {
        Some(text) => Ok(text.clone()),
        None => at.fail("a string index is out of range"),
    }
}

/// Reads bytes into a unit. The result is structurally well formed but not verified: its code
/// may still be malformed, so run [`crate::verify::verify`] before using it.
pub fn decode(bytes: &[u8]) -> Result<Unit, DecodeError> {
    let fail = |offset: usize, what: &'static str| Err(DecodeError { offset, what });
    if bytes.len() < 8 || &bytes[0..4] != MAGIC {
        return fail(0, "not a unit (bad magic)");
    }
    let version = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
    if version != VERSION {
        return fail(4, "unsupported unit version");
    }
    let mut sections: [Option<(usize, usize)>; 16] = [None; 16];
    let mut pos = 8;
    while pos < bytes.len() {
        if bytes.len() - pos < 5 {
            return fail(pos, "a section header is cut short");
        }
        let tag = bytes[pos];
        let len = u32::from_le_bytes([
            bytes[pos + 1],
            bytes[pos + 2],
            bytes[pos + 3],
            bytes[pos + 4],
        ]) as usize;
        let start = pos + 5;
        if len > bytes.len() - start {
            return fail(pos, "a section runs past the end of the file");
        }
        let slot = sections
            .get_mut(usize::from(tag))
            .filter(|_| (1..=15).contains(&tag));
        let Some(slot) = slot else {
            return fail(pos, "an unknown section tag");
        };
        if slot.is_some() {
            return fail(pos, "a section appears twice");
        }
        *slot = Some((start, start + len));
        pos = start + len;
    }
    let reader_for = |tag: u8| -> Option<Reader<'_>> {
        sections[usize::from(tag)].map(|(start, end)| Reader {
            bytes,
            pos: start,
            end,
        })
    };
    let Some(mut header) = reader_for(HEADER) else {
        return fail(0, "the header section is missing");
    };

    let mut strings = Vec::new();
    if let Some(mut r) = reader_for(STRINGS) {
        let count = r.count()?;
        for _ in 0..count {
            let len = r.count()?;
            let raw = r.take(len)?;
            match std::str::from_utf8(raw) {
                Ok(text) => strings.push(text.to_owned()),
                Err(_) => return r.fail("a string is not UTF-8"),
            }
        }
        r.end()?;
    }

    let mut unit = Unit {
        module: string_at(&strings, header.u32()?, &header)?,
        interface_hash: header.u64()?,
        ..Unit::default()
    };
    header.end()?;

    if let Some(mut r) = reader_for(LAYOUTS) {
        for _ in 0..r.count()? {
            let name = string_at(&strings, r.u32()?, &r)?;
            let size = r.u32()?;
            let align = r.u32()?;
            let mut pointers = Vec::new();
            for _ in 0..r.count()? {
                pointers.push(r.u32()?);
            }
            unit.layouts.push(Layout {
                name,
                size,
                align,
                pointers,
            });
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(CONSTANTS) {
        for _ in 0..r.count()? {
            unit.constants.push(r.u64()?);
        }
        r.end()?;
    }

    // Function records first; their code lengths split the CODE section.
    let mut records = Vec::new();
    if let Some(mut r) = reader_for(FUNCTIONS) {
        for _ in 0..r.count()? {
            let name = string_at(&strings, r.u32()?, &r)?;
            let params = r.u16()?;
            let results = r.u16()?;
            let regs = r.u16()?;
            let slot_count = r.count()?;
            let mut slots = Vec::new();
            for _ in 0..slot_count {
                let slot_name = string_at(&strings, r.u32()?, &r)?;
                let size = r.u32()?;
                let align = r.u32()?;
                slots.push(Slot {
                    name: slot_name,
                    size,
                    align,
                });
            }
            let code_len = r.u32()? as usize;
            records.push((
                Function {
                    name,
                    params,
                    results,
                    regs,
                    slots,
                    code: Vec::new(),
                },
                code_len,
            ));
        }
        r.end()?;
    }
    let code_words = match reader_for(CODE) {
        Some(r) => {
            let len = r.end - r.pos;
            if len % 4 != 0 {
                return r.fail("the code section is not whole words");
            }
            let mut words = Vec::with_capacity(len / 4);
            let (chunks, _) = bytes[r.pos..r.end].as_chunks::<4>();
            for &chunk in chunks {
                words.push(u32::from_le_bytes(chunk));
            }
            words
        }
        None => Vec::new(),
    };
    let mut cursor = 0usize;
    for (mut function, code_len) in records {
        let Some(end) = cursor
            .checked_add(code_len)
            .filter(|&e| e <= code_words.len())
        else {
            return fail(0, "a function's code runs past the code section");
        };
        function.code = code_words[cursor..end].to_vec();
        cursor = end;
        unit.functions.push(function);
    }
    if cursor != code_words.len() {
        return fail(0, "the code section has words no function owns");
    }

    if let Some(mut r) = reader_for(TABLES) {
        for _ in 0..r.count()? {
            let owner = r.u32()?;
            let default = r.u32()?;
            let mut targets = Vec::new();
            for _ in 0..r.count()? {
                targets.push(r.u32()?);
            }
            unit.tables.push(JumpTable {
                owner,
                default,
                targets,
            });
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(FUNCTION_IMPORTS) {
        for _ in 0..r.count()? {
            let module = string_at(&strings, r.u32()?, &r)?;
            let import_name = string_at(&strings, r.u32()?, &r)?;
            let hash = r.u64()?;
            unit.function_imports.push(FunctionImport {
                module,
                name: import_name,
                hash,
            });
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(INTRINSICS) {
        for _ in 0..r.count()? {
            let intrinsic_name = string_at(&strings, r.u32()?, &r)?;
            let hash = r.u64()?;
            let code = r.u8()?;
            let runtime = match code {
                0 => None,
                code => {
                    Some(Runtime::from_code(code).map_or_else(|| r.fail("a runtime code"), Ok)?)
                }
            };
            unit.intrinsics.push(Intrinsic {
                name: intrinsic_name,
                hash,
                runtime,
            });
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(ATOMS) {
        for _ in 0..r.count()? {
            unit.atoms.push(string_at(&strings, r.u32()?, &r)?);
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(ENTRIES) {
        for _ in 0..r.count()? {
            let entry_name = string_at(&strings, r.u32()?, &r)?;
            let function = r.u32()?;
            let mut atoms = Vec::new();
            for _ in 0..r.count()? {
                atoms.push(r.u32()?);
            }
            let result = r.opt_desc()?;
            unit.entries.push(Entry {
                name: entry_name,
                function,
                atoms,
                result,
            });
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(TYPES) {
        for _ in 0..r.count()? {
            let name = string_at(&strings, r.u32()?, &r)?;
            let mut constructors = Vec::new();
            for _ in 0..r.count()? {
                let ctor_name = string_at(&strings, r.u32()?, &r)?;
                let layout = if r.flag()? { Some(r.u32()?) } else { None };
                let mut fields = Vec::new();
                for _ in 0..r.count()? {
                    let field_name = string_at(&strings, r.u32()?, &r)?;
                    let ty = r.desc_ty()?;
                    fields.push(FieldDesc {
                        name: field_name,
                        ty,
                    });
                }
                constructors.push(CtorDesc {
                    name: ctor_name,
                    layout,
                    fields,
                });
            }
            unit.types.push(TypeDesc { name, constructors });
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(DEBUG) {
        for _ in 0..r.count()? {
            let function = r.u32()?;
            let offset = r.u32()?;
            let file = string_at(&strings, r.u32()?, &r)?;
            let start = r.u32()?;
            let end = r.u32()?;
            unit.debug.push(DebugEntry {
                function,
                offset,
                span: Span { file, start, end },
            });
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(PROVIDERS) {
        for _ in 0..r.count()? {
            let resource = r.u32()?;
            let n = r.count()?;
            let mut methods = Vec::with_capacity(n);
            for _ in 0..n {
                methods.push(r.u32()?);
            }
            unit.providers.push(ProviderTable { resource, methods });
        }
        r.end()?;
    }

    if let Some(mut r) = reader_for(RESOURCES) {
        for _ in 0..r.count()? {
            let name = string_at(&strings, r.u32()?, &r)?;
            let n = r.count()?;
            let mut ops = Vec::with_capacity(n);
            for _ in 0..n {
                ops.push(string_at(&strings, r.u32()?, &r)?);
            }
            unit.resources.push(ResourceDesc { name, ops });
        }
        r.end()?;
    }

    Ok(unit)
}
