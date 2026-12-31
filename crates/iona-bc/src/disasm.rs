//! The disassembler: a unit back to the textual assembly.
//!
//! Its output assembles back to an equal unit, with three exceptions that the syntax cannot
//! express. Constants are named `k0`, `k1`, and so on, since the binary form keeps no names.
//! Jump tables that no `switch` uses are dropped. Names that are not identifiers are printed as
//! they are, and do not read back.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

use crate::insn::{Insn, decode_at};
use crate::op::{Kind, Op};
use crate::unit::{DescTy, Unit};

/// Why a unit cannot be printed: its code is malformed, or a jump does not reach an instruction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DisasmError {
    pub function: usize,
    /// The word offset within the function's code.
    pub offset: usize,
    pub message: String,
}

impl std::fmt::Display for DisasmError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "function {} word {}: {}",
            self.function, self.offset, self.message
        )
    }
}

impl std::error::Error for DisasmError {}

/// Prints a unit as assembly text.
pub fn disassemble(unit: &Unit) -> Result<String, DisasmError> {
    let mut out = String::new();
    if !unit.module.is_empty() {
        let _ = writeln!(out, "module {}", unit.module);
    }
    let _ = writeln!(out, "interface {:#x}", unit.interface_hash);
    for layout in &unit.layouts {
        let _ = write!(
            out,
            "layout {} {} {}",
            layout.name, layout.size, layout.align
        );
        if !layout.pointers.is_empty() {
            out.push_str(" ptrs");
            for offset in &layout.pointers {
                let _ = write!(out, " {offset}");
            }
        }
        out.push('\n');
    }
    for (index, value) in unit.constants.iter().enumerate() {
        let _ = writeln!(out, "const k{index} {}", *value as i64);
    }
    for atom in &unit.atoms {
        let _ = writeln!(out, "atom {atom}");
    }
    for intrinsic in &unit.intrinsics {
        let _ = writeln!(out, "intrinsic {} {:#x}", intrinsic.name, intrinsic.hash);
    }
    for desc in &unit.types {
        let _ = writeln!(out, "type {}", desc.name);
    }
    for desc in &unit.types {
        for ctor in &desc.constructors {
            let layout = match ctor.layout {
                Some(index) => unit
                    .layouts
                    .get(index as usize)
                    .map_or("?", |l| l.name.as_str()),
                None => "-",
            };
            let _ = write!(out, "ctor {} {} {layout}", desc.name, ctor.name);
            for field in &ctor.fields {
                let _ = write!(out, " {} : {}", field.name, desc_ty_name(unit, field.ty));
            }
            out.push('\n');
        }
    }
    for entry in &unit.entries {
        let function = unit
            .functions
            .get(entry.function as usize)
            .map_or("?", |f| f.name.as_str());
        let _ = write!(out, "entry {} {function}", entry.name);
        if let Some(result) = entry.result {
            let _ = write!(out, " -> {}", desc_ty_name(unit, result));
        }
        for &atom in &entry.atoms {
            let name = unit.atoms.get(atom as usize).map_or("?", String::as_str);
            let _ = write!(out, " {name}");
        }
        out.push('\n');
    }
    for index in 0..unit.functions.len() {
        out.push('\n');
        function_text(unit, index, &mut out)?;
    }
    Ok(out)
}

/// The name a type is written with: `int`, `ref`, or the name of a data type.
fn desc_ty_name(unit: &Unit, ty: DescTy) -> &str {
    match ty {
        DescTy::Int => DescTy::INT_WORD,
        DescTy::Ref => DescTy::REF_WORD,
        DescTy::Str => DescTy::STR_WORD,
        DescTy::Byte => DescTy::BYTE_WORD,
        DescTy::U64 => DescTy::U64_WORD,
        DescTy::Data(index) => unit
            .types
            .get(index as usize)
            .map_or("?", |desc| desc.name.as_str()),
    }
}

fn reg(value: u8) -> String {
    format!("r{value}")
}

fn function_text(unit: &Unit, index: usize, out: &mut String) -> Result<(), DisasmError> {
    let function = &unit.functions[index];
    let err = |offset: usize, message: &str| DisasmError {
        function: index,
        offset,
        message: message.to_owned(),
    };
    let params: Vec<String> = (0..function.params).map(|i| format!("p{i}")).collect();
    let _ = writeln!(
        out,
        "fn {}({}) -> {} regs {}",
        function.name,
        params.join(", "),
        function.results,
        function.regs
    );
    for slot in &function.slots {
        let _ = writeln!(out, "  local {} {} {}", slot.name, slot.size, slot.align);
    }

    // Decode first: the jump targets and the instruction starts decide where labels go.
    let mut decoded = Vec::new();
    let mut index_words = 0usize;
    while index_words < function.code.len() {
        let (insn, used) = decode_at(&function.code, index_words)
            .map_err(|e| err(index_words, &format!("{e:?}")))?;
        decoded.push((index_words, used, insn));
        index_words += used;
    }
    let starts: BTreeSet<usize> = decoded.iter().map(|(at, _, _)| *at).collect();
    let mut labels: BTreeSet<usize> = BTreeSet::new();
    for (at, used, insn) in &decoded {
        if insn.op.info().x == Kind::Jump {
            let target = (*at + used) as i64 + insn.x;
            if target < 0 || !starts.contains(&(target as usize)) {
                return Err(err(*at, "a jump does not reach an instruction"));
            }
            labels.insert(target as usize);
        }
        if insn.op == Op::Switch {
            let table = unit
                .tables
                .get(insn.x as usize)
                .ok_or_else(|| err(*at, "a table is missing"))?;
            for &target in table.targets.iter().chain(std::iter::once(&table.default)) {
                let target = target as usize;
                if !starts.contains(&target) {
                    return Err(err(*at, "a table does not reach an instruction"));
                }
                labels.insert(target);
            }
        }
    }

    let mut spans: BTreeMap<usize, &crate::unit::Span> = BTreeMap::new();
    for entry in unit.debug.iter().filter(|e| e.function as usize == index) {
        spans.insert(entry.offset as usize, &entry.span);
    }

    for (at, used, insn) in &decoded {
        if labels.contains(at) {
            let _ = writeln!(out, "L{at}:");
        }
        if let Some(span) = spans.get(at) {
            let _ = writeln!(out, "  span {} {} {}", span.file, span.start, span.end);
        }
        let text = instruction_text(unit, function, *at, *used, insn)
            .map_err(|message| err(*at, &message))?;
        let _ = writeln!(out, "  {text}");
    }
    out.push_str("end\n");
    Ok(())
}

fn instruction_text(
    unit: &Unit,
    function: &crate::unit::Function,
    at: usize,
    used: usize,
    insn: &Insn,
) -> Result<String, String> {
    let info = insn.op.info();
    let name = info.name;
    let a = reg(insn.a);
    let b = reg(insn.b);
    let x = insn.x;
    let label = |offset: i64| format!("L{offset}");
    let text = match insn.op {
        Op::Mov
        | Op::Neg
        | Op::Not
        | Op::FNeg
        | Op::I2F
        | Op::F2I
        | Op::CallR
        | Op::TailR
        | Op::Cow => {
            format!("{name} {a}, {b}")
        }
        Op::Reuse => {
            let layout = unit
                .layouts
                .get(x as usize)
                .map(|l| l.name.clone())
                .unwrap_or_else(|| format!("layout#{x}"));
            format!("{name} {a}, {b}, {layout}")
        }
        Op::Free | Op::Retain => format!("{name} {a}"),
        Op::Unreachable => name.to_owned(),
        Op::Ret => format!("{name} {a}, {}", insn.b),
        Op::Jmp => format!("{name} {}", label((at + used) as i64 + x)),
        Op::Jt | Op::Jf => format!("{name} {a}, {}", label((at + used) as i64 + x)),
        Op::Switch => {
            let table = unit
                .tables
                .get(x as usize)
                .ok_or_else(|| "a table is missing".to_owned())?;
            let targets: Vec<String> = table.targets.iter().map(|t| format!("L{t}")).collect();
            format!(
                "{name} {a} [{}] default L{}",
                targets.join(", "),
                table.default
            )
        }
        Op::AddI => format!("{name} {a}, {b}, {x}"),
        Op::LoadI => format!("{name} {a}, {x}"),
        Op::LoadK => format!("{name} {a}, k{x}"),
        Op::Func => format!("{name} {a}, {}", fname(unit, x)?),
        Op::Call | Op::Tail | Op::Release => format!("{name} {a}, {}", fname(unit, x)?),
        Op::Slot => {
            let slot = function
                .slots
                .get(x as usize)
                .ok_or_else(|| "a slot is missing".to_owned())?;
            format!("{name} {a}, {}", slot.name)
        }
        Op::Alloc => {
            let layout = unit
                .layouts
                .get(x as usize)
                .ok_or_else(|| "a layout is missing".to_owned())?;
            format!("{name} {a}, {}", layout.name)
        }
        Op::Intr => {
            let intrinsic = unit
                .intrinsics
                .get(x as usize)
                .ok_or_else(|| "an intrinsic is missing".to_owned())?;
            format!("{name} {a}, {}", intrinsic.name)
        }
        Op::PushProv | Op::HostCall | Op::MkClo | Op::CallClo => format!("{name} {a}, {x}"),
        Op::PopProv => name.to_owned(),
        Op::St8 | Op::St16 | Op::St32 | Op::St64 => format!("{name} {a}[{x}], {b}"),
        Op::Ld8U | Op::Ld8S | Op::Ld16U | Op::Ld16S | Op::Ld32U | Op::Ld32S | Op::Ld64 => {
            format!("{name} {a}, {b}[{x}]")
        }
        Op::Ext => return Err("an extension word is not an instruction".to_owned()),
        _ if info.x == Kind::Reg => format!("{name} {a}, {b}, {}", reg(x as u8)),
        _ => return Err(format!("no form for {name}")),
    };
    Ok(text)
}

fn fname(unit: &Unit, index: i64) -> Result<&str, String> {
    unit.functions
        .get(index as usize)
        .map(|f| f.name.as_str())
        .ok_or_else(|| "a function is missing".to_owned())
}
