//! The structural verifier: loading step 1 of the design.
//!
//! One pass per function decodes its words and checks every operand: registers within the
//! frame, indices in range, call windows and arities, and the last instruction not falling
//! through. Jump and table targets are resolved in a second pass over a word-to-instruction map.
//! Every step is linear in the size of the unit, and no input makes it panic.
//!
//! The verifier also computes the facts the VM needs (instruction indices, slot offsets, the
//! span index), so each is computed once, here, and the VM only reads them.

use std::fmt;

use crate::insn::{Insn, WordError, decode_at};
use crate::op::{Kind, Op};
use crate::unit::{DescTy, Function, Unit, field_offset};

/// Marks a word that does not start an instruction.
const NOT_AN_INSTRUCTION: u32 = u32::MAX;

/// The code of one function after verification.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FunctionCode {
    /// The index of the function's first instruction in [`Verified::code`].
    pub first: u32,
    /// One past the index of its last instruction.
    pub end: u32,
    /// The offset of each slot from the start of the frame's slot area, after alignment.
    pub slot_offsets: Vec<u32>,
    /// The size of the frame's slot area.
    pub slot_bytes: u32,
}

/// A jump table with its targets as instruction indices.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct InsnTable {
    pub default: u32,
    pub targets: Vec<u32>,
}

/// A unit that passed verification, with the derived facts the VM uses.
///
/// **Choice (not in the design).** In a verified unit, the `x` operand of a jump is the index of
/// its target instruction in `code`, not the offset in words that the encoding stores. The
/// instruction index is what the interpreter needs, and it is computed once, here.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Verified {
    pub unit: Unit,
    /// Every function's instructions, in function order.
    pub code: Vec<Insn>,
    /// One entry per function, in the unit's order.
    pub functions: Vec<FunctionCode>,
    /// One entry per jump table, in the unit's order.
    pub tables: Vec<InsnTable>,
    /// Pairs of (instruction index, index into `unit.debug`), sorted by instruction index.
    pub spans: Vec<(u32, u32)>,
}

/// What a verification error is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Location {
    Unit,
    Layout(u32),
    Function(u32),
    /// A word of a function's code, by its offset from the start of that code.
    Word {
        function: u32,
        offset: u32,
    },
    Table(u32),
    Debug(u32),
    Entry(u32),
    Descriptor(u32),
}

/// What is wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Problem {
    /// The word is not an instruction.
    Word(WordError),
    /// A register operand is outside the frame.
    Register { register: u32, regs: u16 },
    /// An index is outside its table.
    Index {
        what: &'static str,
        index: u32,
        count: usize,
    },
    /// A call's window, or a register pair, extends past the frame.
    Window {
        what: &'static str,
        end: u32,
        regs: u16,
    },
    /// A count does not match the signature it must match.
    Arity {
        what: &'static str,
        expected: u16,
        found: u16,
    },
    /// A jump or table target is outside the function or not at an instruction.
    Target,
    /// The function's last instruction would fall through into the next function.
    FallsThrough,
    /// The function has no instructions.
    EmptyFunction,
    /// The frame has more than 256 registers, or fewer than its parameters or results.
    Frame(&'static str),
    /// A slot's alignment is not a power of two, or the slot area is too large.
    Slot(&'static str),
    /// A layout's alignment or pointer map is malformed.
    Layout(&'static str),
    /// A jump table is used by a function other than its owner.
    TableOwner { owner: u32, function: u32 },
    /// The debug table is not sorted, or does not name an instruction.
    Debug(&'static str),
    /// A name in an entry or descriptor is out of range.
    Reference {
        what: &'static str,
        index: u32,
        count: usize,
    },
    /// A data type's descriptors break a rule: its constructors are all nullary or all heap, a
    /// layout fits its fields, and its pointer map is its heap fields.
    Descriptor(&'static str),
}

/// A verification failure: where, and what.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyError {
    pub at: Location,
    pub problem: Problem,
}

impl fmt::Display for VerifyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:?}: {:?}", self.at, self.problem)
    }
}

impl std::error::Error for VerifyError {}

fn fail<T>(at: Location, problem: Problem) -> Result<T, VerifyError> {
    Err(VerifyError { at, problem })
}

/// The part of a function's signature that instructions are checked against.
#[derive(Clone, Copy)]
struct Signature {
    params: u16,
    results: u16,
    regs: u16,
    slots: usize,
}

fn check_register(register: u8, regs: u16) -> Result<(), Problem> {
    if u16::from(register) < regs {
        Ok(())
    } else {
        Err(Problem::Register {
            register: u32::from(register),
            regs,
        })
    }
}

fn check_index(what: &'static str, index: i64, count: usize) -> Result<(), Problem> {
    if index >= 0 && (index as u64) < count as u64 {
        Ok(())
    } else {
        Err(Problem::Index {
            what,
            index: index.clamp(0, i64::from(u32::MAX)) as u32,
            count,
        })
    }
}

/// Checks the operands of one decoded instruction that do not depend on where it is.
fn check_insn(
    unit: &Unit,
    signatures: &[Signature],
    function: usize,
    insn: &Insn,
) -> Result<(), Problem> {
    let sig = signatures[function];
    let info = insn.op.info();
    if info.a == Kind::Reg {
        check_register(insn.a, sig.regs)?;
    }
    if info.b == Kind::Reg {
        check_register(insn.b, sig.regs)?;
    }
    if info.x == Kind::Reg {
        check_register(insn.x as u8, sig.regs)?;
    }
    match info.x {
        Kind::Func => {
            check_index("function", insn.x, signatures.len())?;
        }
        Kind::Const => check_index("constant", insn.x, unit.constants.len())?,
        Kind::Layout => check_index("layout", insn.x, unit.layouts.len())?,
        Kind::Slot => check_index("slot", insn.x, sig.slots)?,
        Kind::Intr => check_index("intrinsic", insn.x, unit.intrinsics.len())?,
        Kind::Prov => check_index("provider", insn.x, unit.providers.len())?,
        Kind::Table => {
            check_index("table", insn.x, unit.tables.len())?;
            let owner = unit.tables[insn.x as usize].owner;
            if owner as usize != function {
                return Err(Problem::TableOwner {
                    owner,
                    function: function as u32,
                });
            }
        }
        _ => {}
    }
    let a = u32::from(insn.a);
    match insn.op {
        Op::AddO | Op::SubO | Op::MulO => {
            if a + 1 >= u32::from(sig.regs) {
                return Err(Problem::Window {
                    what: "the overflow flag",
                    end: a + 1,
                    regs: sig.regs,
                });
            }
        }
        Op::Call => {
            let callee = unit.functions[insn.x as usize].signature();
            let span = u32::from(callee.params.max(callee.results));
            if a + span > u32::from(sig.regs) {
                return Err(Problem::Window {
                    what: "a call",
                    end: a + span,
                    regs: sig.regs,
                });
            }
        }
        Op::Tail => {
            let callee = unit.functions[insn.x as usize].signature();
            if callee.results != sig.results {
                return Err(Problem::Arity {
                    what: "a tail call's results",
                    expected: sig.results,
                    found: callee.results,
                });
            }
            if a + u32::from(callee.params) > u32::from(sig.regs) {
                return Err(Problem::Window {
                    what: "a tail call's arguments",
                    end: a + u32::from(callee.params),
                    regs: sig.regs,
                });
            }
        }
        Op::Release => {
            let drop = unit.functions[insn.x as usize].signature();
            if drop.params != 1 {
                return Err(Problem::Arity {
                    what: "a drop function's parameters",
                    expected: 1,
                    found: drop.params,
                });
            }
            if drop.results != 0 {
                return Err(Problem::Arity {
                    what: "a drop function's results",
                    expected: 0,
                    found: drop.results,
                });
            }
        }
        Op::Ret => {
            let count = u16::from(insn.b);
            if count != sig.results {
                return Err(Problem::Arity {
                    what: "a return's values",
                    expected: sig.results,
                    found: count,
                });
            }
            if a + u32::from(insn.b) > u32::from(sig.regs) {
                return Err(Problem::Window {
                    what: "a return's values",
                    end: a + u32::from(insn.b),
                    regs: sig.regs,
                });
            }
        }
        _ => {}
    }
    Ok(())
}

impl Function {
    /// The part of the signature that instructions are checked against.
    fn signature(&self) -> Signature {
        Signature {
            params: self.params,
            results: self.results,
            regs: self.regs,
            slots: self.slots.len(),
        }
    }
}

/// Whether an instruction may be the last of a function: it never falls through.
fn ends_function(op: Op) -> bool {
    matches!(
        op,
        Op::Jmp | Op::Ret | Op::Tail | Op::TailR | Op::Unreachable | Op::Switch
    )
}

/// A jump whose target is resolved after every function is decoded.
struct PendingJump {
    insn: usize,
    function: u32,
    offset: u32,
}

/// Verifies a unit, returning its decoded form. The unit is consumed; the verified form keeps it.
pub fn verify(unit: Unit) -> Result<Verified, VerifyError> {
    check_declarations(&unit)?;
    let signatures: Vec<Signature> = unit.functions.iter().map(Function::signature).collect();

    let total_words: usize = unit.functions.iter().map(|f| f.code.len()).sum();
    // The word-to-instruction map, indexed by the word's position in the whole code.
    let mut word_map = vec![NOT_AN_INSTRUCTION; total_words];
    let mut insns: Vec<Insn> = Vec::new();
    let mut functions = Vec::with_capacity(unit.functions.len());
    let mut pending = Vec::new();
    let function_base = function_bases(&unit);

    for (fi, function) in unit.functions.iter().enumerate() {
        let at = |offset: usize, problem: Problem| VerifyError {
            at: Location::Word {
                function: fi as u32,
                offset: offset as u32,
            },
            problem,
        };
        let sig = signatures[fi];
        if usize::from(sig.regs) > iona_base::limits::FRAME_REGISTERS {
            return fail(
                Location::Function(fi as u32),
                Problem::Frame("more than 256 registers"),
            );
        }
        if sig.params > sig.regs || sig.results > sig.regs {
            return fail(
                Location::Function(fi as u32),
                Problem::Frame("the signature does not fit in the registers"),
            );
        }
        let (slot_offsets, slot_bytes) = slot_layout(function, fi)?;
        if function.code.is_empty() {
            return fail(Location::Function(fi as u32), Problem::EmptyFunction);
        }
        let first = insns.len() as u32;
        let code = &function.code;
        let mut index = 0usize;
        let mut last = Op::Unreachable;
        while index < code.len() {
            let (insn, used) = decode_at(code, index).map_err(|e| at(index, Problem::Word(e)))?;
            check_insn(&unit, &signatures, fi, &insn).map_err(|p| at(index, p))?;
            let mut stored = insn;
            if insn.op.info().x == Kind::Jump {
                let base = function_base[fi];
                let next = (base + index + used) as i64;
                let target = next + insn.x;
                let start = base as i64;
                let end = (base + code.len()) as i64;
                if target < start || target >= end {
                    return Err(at(index, Problem::Target));
                }
                stored.x = target;
                pending.push(PendingJump {
                    insn: insns.len(),
                    function: fi as u32,
                    offset: index as u32,
                });
            }
            word_map[function_base[fi] + index] = insns.len() as u32;
            insns.push(stored);
            last = insn.op;
            index += used;
        }
        if !ends_function(last) {
            return fail(Location::Function(fi as u32), Problem::FallsThrough);
        }
        functions.push(FunctionCode {
            first,
            end: insns.len() as u32,
            slot_offsets,
            slot_bytes,
        });
    }

    for jump in &pending {
        let at = VerifyError {
            at: Location::Word {
                function: jump.function,
                offset: jump.offset,
            },
            problem: Problem::Target,
        };
        let target = insns[jump.insn].x as usize;
        let index = word_map[target];
        if index == NOT_AN_INSTRUCTION {
            return Err(at);
        }
        insns[jump.insn].x = i64::from(index);
    }

    let mut tables = Vec::with_capacity(unit.tables.len());
    for (ti, table) in unit.tables.iter().enumerate() {
        let owner = table.owner as usize;
        if owner >= unit.functions.len() {
            return fail(
                Location::Table(ti as u32),
                Problem::Index {
                    what: "table owner",
                    index: table.owner,
                    count: unit.functions.len(),
                },
            );
        }
        let owner_base = function_base[owner];
        let owner_len = unit.functions[owner].code.len();
        let resolve = |offset: u32| -> Result<u32, VerifyError> {
            let offset = offset as usize;
            let bad = VerifyError {
                at: Location::Table(ti as u32),
                problem: Problem::Target,
            };
            if offset >= owner_len {
                return Err(bad);
            }
            let index = word_map[owner_base + offset];
            if index == NOT_AN_INSTRUCTION {
                return Err(bad);
            }
            Ok(index)
        };
        let default = resolve(table.default)?;
        let mut targets = Vec::new();
        for &target in &table.targets {
            targets.push(resolve(target)?);
        }
        tables.push(InsnTable { default, targets });
    }

    // Each debug entry names an instruction, in increasing (function, offset) order.
    let mut spans = Vec::with_capacity(unit.debug.len());
    let mut previous: Option<(u32, u32)> = None;
    for (di, entry) in unit.debug.iter().enumerate() {
        let at = Location::Debug(di as u32);
        let fi = entry.function as usize;
        if fi >= unit.functions.len() {
            return fail(
                at,
                Problem::Index {
                    what: "debug function",
                    index: entry.function,
                    count: unit.functions.len(),
                },
            );
        }
        if previous.is_some_and(|p| p >= (entry.function, entry.offset)) {
            return fail(
                at,
                Problem::Debug("the entries are not in increasing order"),
            );
        }
        previous = Some((entry.function, entry.offset));
        let offset = entry.offset as usize;
        if offset >= unit.functions[fi].code.len() {
            return fail(at, Problem::Debug("the offset is past the function's code"));
        }
        let index = word_map[function_base[fi] + offset];
        if index == NOT_AN_INSTRUCTION {
            return fail(at, Problem::Debug("the offset is not an instruction"));
        }
        spans.push((index, di as u32));
    }

    check_entries_and_types(&unit)?;

    Ok(Verified {
        unit,
        code: insns,
        functions,
        tables,
        spans,
    })
}

/// Checks the declarations that are not instructions: layouts, entries and descriptors.
fn check_declarations(unit: &Unit) -> Result<(), VerifyError> {
    for (li, layout) in unit.layouts.iter().enumerate() {
        let at = Location::Layout(li as u32);
        if layout.align == 0 || !layout.align.is_power_of_two() {
            return fail(at, Problem::Layout("the alignment is not a power of two"));
        }
        let mut previous: Option<u32> = None;
        for &offset in &layout.pointers {
            if offset % 8 != 0 || u64::from(offset) + 8 > u64::from(layout.size) {
                return fail(
                    at,
                    Problem::Layout("a pointer word does not fit the object"),
                );
            }
            if previous.is_some_and(|p| p >= offset) {
                return fail(at, Problem::Layout("the pointer map is not increasing"));
            }
            previous = Some(offset);
        }
    }
    Ok(())
}

fn check_entries_and_types(unit: &Unit) -> Result<(), VerifyError> {
    check_types(unit)?;
    for (ei, entry) in unit.entries.iter().enumerate() {
        let at = Location::Entry(ei as u32);
        if entry.function as usize >= unit.functions.len() {
            return fail(
                at,
                Problem::Reference {
                    what: "entry function",
                    index: entry.function,
                    count: unit.functions.len(),
                },
            );
        }
        for &atom in &entry.atoms {
            if atom as usize >= unit.atoms.len() {
                return fail(
                    at,
                    Problem::Reference {
                        what: "atom",
                        index: atom,
                        count: unit.atoms.len(),
                    },
                );
            }
        }
        if let Some(result) = entry.result {
            check_desc_ty(unit, at, result)?;
            // The printer reads one word, so a printed result is a single word.
            let results = unit.functions[entry.function as usize].results;
            if results != 1 {
                return fail(
                    at,
                    Problem::Arity {
                        what: "entry result",
                        expected: 1,
                        found: results,
                    },
                );
            }
        }
    }
    Ok(())
}

/// Checks that a type named by a descriptor is in the type table.
fn check_desc_ty(unit: &Unit, at: Location, ty: DescTy) -> Result<(), VerifyError> {
    if let DescTy::Data(index) = ty
        && index as usize >= unit.types.len()
    {
        return fail(
            at,
            Problem::Reference {
                what: "type",
                index,
                count: unit.types.len(),
            },
        );
    }
    Ok(())
}

/// Checks the type table. A data type is all-nullary, so every constructor has no layout and no
/// fields, or a heap type, so every constructor has a layout that fits its fields and a pointer
/// map of exactly its heap fields. A field is a heap field when its type is a heap type.
fn check_types(unit: &Unit) -> Result<(), VerifyError> {
    for (ti, desc) in unit.types.iter().enumerate() {
        let at = Location::Descriptor(ti as u32);
        for ctor in &desc.constructors {
            if let Some(layout) = ctor.layout
                && layout as usize >= unit.layouts.len()
            {
                return fail(
                    at,
                    Problem::Reference {
                        what: "layout",
                        index: layout,
                        count: unit.layouts.len(),
                    },
                );
            }
            for field in &ctor.fields {
                check_desc_ty(unit, at, field.ty)?;
            }
        }
    }
    // A type is a heap type when its first constructor has a layout, and the check below makes
    // every constructor agree with it.
    let is_heap = |index: usize| {
        unit.types[index]
            .constructors
            .first()
            .is_some_and(|ctor| ctor.layout.is_some())
    };
    for (ti, desc) in unit.types.iter().enumerate() {
        let at = Location::Descriptor(ti as u32);
        let heap = is_heap(ti);
        for ctor in &desc.constructors {
            let Some(layout) = ctor.layout else {
                if !ctor.fields.is_empty() {
                    return fail(at, Problem::Descriptor("a nullary constructor has fields"));
                }
                if heap {
                    return fail(
                        at,
                        Problem::Descriptor("a heap type has a constructor with no layout"),
                    );
                }
                continue;
            };
            if !heap {
                return fail(
                    at,
                    Problem::Descriptor("a nullary type has a constructor with a layout"),
                );
            }
            let layout = &unit.layouts[layout as usize];
            let words = 1 + ctor.fields.len() as u64;
            if u64::from(layout.size) < 8 * words {
                return fail(
                    at,
                    Problem::Descriptor("the layout is too small for the constructor's fields"),
                );
            }
            let heap_fields: Vec<u32> = ctor
                .fields
                .iter()
                .enumerate()
                // A string is a heap record, so its field is a pointer like any heap data type's.
                .filter(|(_, field)| match field.ty {
                    DescTy::Data(j) => is_heap(j as usize),
                    DescTy::Str => true,
                    DescTy::Int | DescTy::Ref | DescTy::Byte | DescTy::U64 => false,
                })
                .map(|(k, _)| field_offset(k))
                .collect();
            if layout.pointers != heap_fields {
                return fail(
                    at,
                    Problem::Descriptor(
                        "the pointer map is not the heap fields of the constructor",
                    ),
                );
            }
        }
    }
    Ok(())
}

/// The first word of each function's code, in the whole code's word numbering.
fn function_bases(unit: &Unit) -> Vec<usize> {
    let mut bases = Vec::with_capacity(unit.functions.len());
    let mut running = 0usize;
    for function in &unit.functions {
        bases.push(running);
        running += function.code.len();
    }
    bases
}

/// Each slot's offset from the start of the slot area, aligned and placed after the previous
/// slot, and the size of the whole area.
fn slot_layout(function: &Function, fi: usize) -> Result<(Vec<u32>, u32), VerifyError> {
    let at = Location::Function(fi as u32);
    let mut offsets = Vec::with_capacity(function.slots.len());
    let mut next: u64 = 0;
    for slot in &function.slots {
        if slot.align == 0 || !slot.align.is_power_of_two() {
            return fail(at, Problem::Slot("the alignment is not a power of two"));
        }
        let align = u64::from(slot.align);
        next = next.div_ceil(align) * align;
        if next + u64::from(slot.size) > u64::from(u32::MAX) {
            return fail(at, Problem::Slot("the slot area is too large"));
        }
        offsets.push(next as u32);
        next += u64::from(slot.size);
    }
    Ok((offsets, next as u32))
}
