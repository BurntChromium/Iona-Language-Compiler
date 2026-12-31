//! The opcodes, their formats and their operand kinds.
//!
//! This table is the one place that says what an instruction means structurally. The codec,
//! the verifier, the assembler and the disassembler all read it, so they cannot disagree.

/// The layout of an instruction word.
///
/// `Abc` is `op:8 A:8 B:8 C:8`, `Abx` is `op:8 A:8 Bx:16`, and `Sj` is `op:8 sJ:24`. The
/// field after `A` (`C`, `Bx` or `sJ`) is the instruction's `x` operand.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Format {
    Abc,
    Abx,
    Sj,
}

impl Format {
    /// The width in bits of the `x` field.
    pub fn x_width(self) -> u32 {
        match self {
            Format::Abc => 8,
            Format::Abx => 16,
            Format::Sj => 24,
        }
    }

    /// Whether the format has an `A` field.
    pub fn has_a(self) -> bool {
        !matches!(self, Format::Sj)
    }

    /// Whether the format has a `B` field.
    pub fn has_b(self) -> bool {
        matches!(self, Format::Abc)
    }
}

/// What an operand field holds. Signedness is part of the kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// The field must be zero.
    Unused,
    /// A register of the frame, `r0` up to `regs - 1`.
    Reg,
    /// An unsigned immediate: a count, an element index or a field width.
    UImm,
    /// A signed immediate.
    SImm,
    /// An index of a function in the unit.
    Func,
    /// An index of a constant in the constant pool.
    Const,
    /// An index of a layout.
    Layout,
    /// An index of a stack slot of the instruction's own function.
    Slot,
    /// An index of a jump table.
    Table,
    /// An index of an intrinsic import.
    Intr,
    /// An index of a host resource provider table.
    Prov,
    /// A signed jump offset in words, counted from the next instruction word.
    Jump,
    /// The payload of an `EXT` word. Only `EXT` has it.
    Payload,
}

impl Kind {
    /// Whether an operand of this kind can be widened by an `EXT` word.
    ///
    /// Only the `x` operand is ever widened. Register operands never are: a register number
    /// that does not fit its field is a compiler bug, not a long form.
    pub fn is_extensible(self) -> bool {
        matches!(
            self,
            Kind::UImm
                | Kind::SImm
                | Kind::Func
                | Kind::Const
                | Kind::Layout
                | Kind::Slot
                | Kind::Table
                | Kind::Intr
                | Kind::Prov
                | Kind::Jump
        )
    }

    /// Whether the value of this kind is a two's-complement signed number.
    pub fn is_signed(self) -> bool {
        matches!(self, Kind::SImm | Kind::Jump)
    }
}

/// The structure of one opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpInfo {
    /// The mnemonic, lower case. The assembler accepts it and the disassembler prints it.
    pub name: &'static str,
    pub format: Format,
    pub a: Kind,
    /// Unused for every `Abx` and `Sj` opcode.
    pub b: Kind,
    pub x: Kind,
}

macro_rules! opcodes {
    ($( $variant:ident = $name:literal, $format:ident, $a:ident, $b:ident, $x:ident; )*) => {
        /// An opcode. The numeric value is the first byte of the instruction word.
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        #[repr(u8)]
        pub enum Op {
            $( $variant, )*
        }

        impl Op {
            /// Every opcode, in numeric order.
            pub const ALL: &'static [Op] = &[ $( Op::$variant, )* ];

            /// The structure of this opcode.
            pub fn info(self) -> OpInfo {
                match self {
                    $( Op::$variant => OpInfo {
                        name: $name,
                        format: Format::$format,
                        a: Kind::$a,
                        b: Kind::$b,
                        x: Kind::$x,
                    }, )*
                }
            }
        }
    };
}

opcodes! {
    Mov = "mov", Abc, Reg, Reg, Unused;
    LoadK = "loadk", Abx, Reg, Unused, Const;
    LoadI = "loadi", Abx, Reg, Unused, SImm;
    Func = "func", Abx, Reg, Unused, Func;
    Add = "add", Abc, Reg, Reg, Reg;
    Sub = "sub", Abc, Reg, Reg, Reg;
    Mul = "mul", Abc, Reg, Reg, Reg;
    Div = "div", Abc, Reg, Reg, Reg;
    Rem = "rem", Abc, Reg, Reg, Reg;
    And = "and", Abc, Reg, Reg, Reg;
    Or = "or", Abc, Reg, Reg, Reg;
    Xor = "xor", Abc, Reg, Reg, Reg;
    Shl = "shl", Abc, Reg, Reg, Reg;
    Shr = "shr", Abc, Reg, Reg, Reg;
    Sar = "sar", Abc, Reg, Reg, Reg;
    AddO = "addo", Abc, Reg, Reg, Reg;
    SubO = "subo", Abc, Reg, Reg, Reg;
    MulO = "mulo", Abc, Reg, Reg, Reg;
    AddI = "addi", Abc, Reg, Reg, SImm;
    Neg = "neg", Abc, Reg, Reg, Unused;
    Not = "not", Abc, Reg, Reg, Unused;
    FAdd = "fadd", Abc, Reg, Reg, Reg;
    FSub = "fsub", Abc, Reg, Reg, Reg;
    FMul = "fmul", Abc, Reg, Reg, Reg;
    FDiv = "fdiv", Abc, Reg, Reg, Reg;
    FNeg = "fneg", Abc, Reg, Reg, Unused;
    I2F = "i2f", Abc, Reg, Reg, Unused;
    F2I = "f2i", Abc, Reg, Reg, Unused;
    Eq = "eq", Abc, Reg, Reg, Reg;
    Ne = "ne", Abc, Reg, Reg, Reg;
    Lt = "lt", Abc, Reg, Reg, Reg;
    Le = "le", Abc, Reg, Reg, Reg;
    Ltu = "ltu", Abc, Reg, Reg, Reg;
    Leu = "leu", Abc, Reg, Reg, Reg;
    FEq = "feq", Abc, Reg, Reg, Reg;
    FLt = "flt", Abc, Reg, Reg, Reg;
    FLe = "fle", Abc, Reg, Reg, Reg;
    Ld8U = "ld8u", Abc, Reg, Reg, UImm;
    Ld8S = "ld8s", Abc, Reg, Reg, UImm;
    Ld16U = "ld16u", Abc, Reg, Reg, UImm;
    Ld16S = "ld16s", Abc, Reg, Reg, UImm;
    Ld32U = "ld32u", Abc, Reg, Reg, UImm;
    Ld32S = "ld32s", Abc, Reg, Reg, UImm;
    Ld64 = "ld64", Abc, Reg, Reg, UImm;
    St8 = "st8", Abc, Reg, Reg, UImm;
    St16 = "st16", Abc, Reg, Reg, UImm;
    St32 = "st32", Abc, Reg, Reg, UImm;
    St64 = "st64", Abc, Reg, Reg, UImm;
    PAdd = "padd", Abc, Reg, Reg, Reg;
    Slot = "slot", Abx, Reg, Unused, Slot;
    Alloc = "alloc", Abx, Reg, Unused, Layout;
    Free = "free", Abc, Reg, Unused, Unused;
    Retain = "retain", Abc, Reg, Unused, Unused;
    Release = "release", Abx, Reg, Unused, Func;
    Cow = "cow", Abc, Reg, Reg, Unused;
    Reuse = "reuse", Abc, Reg, Reg, Layout;
    Jmp = "jmp", Sj, Unused, Unused, Jump;
    Jt = "jt", Abx, Reg, Unused, Jump;
    Jf = "jf", Abx, Reg, Unused, Jump;
    Switch = "switch", Abx, Reg, Unused, Table;
    Call = "call", Abx, Reg, Unused, Func;
    CallR = "callr", Abc, Reg, Reg, Unused;
    Tail = "tail", Abx, Reg, Unused, Func;
    TailR = "tailr", Abc, Reg, Reg, Unused;
    Ret = "ret", Abc, Reg, UImm, Unused;
    Unreachable = "unreachable", Abx, Unused, Unused, Unused;
    Intr = "intr", Abx, Reg, Unused, Intr;
    PushProv = "pushprov", Abx, Reg, Unused, Prov;
    PopProv = "popprov", Abx, Unused, Unused, Unused;
    HostCall = "hostcall", Abx, Reg, Unused, UImm;
    MkClo = "mkclo", Abx, Reg, Unused, UImm;
    CallClo = "callclo", Abx, Reg, Unused, UImm;
    Ext = "ext", Abx, Unused, Unused, Payload;
}

impl Op {
    /// The opcode with the given numeric value, if there is one.
    pub fn from_u8(value: u8) -> Option<Op> {
        Op::ALL.get(usize::from(value)).copied()
    }

    /// The opcode with the given mnemonic, if there is one. `ext` is not an assembler mnemonic.
    pub fn from_name(name: &str) -> Option<Op> {
        Op::ALL
            .iter()
            .copied()
            .find(|op| op.info().name == name && *op != Op::Ext)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn numeric_values_match_the_table_order() {
        for (index, op) in Op::ALL.iter().enumerate() {
            assert_eq!(Op::from_u8(index as u8), Some(*op));
            assert_eq!(*op as u8 as usize, index);
        }
        assert!(Op::ALL.len() <= 256);
    }

    #[test]
    fn mnemonics_are_unique() {
        for op in Op::ALL {
            let name = op.info().name;
            assert_eq!(Op::ALL.iter().filter(|o| o.info().name == name).count(), 1);
        }
    }

    #[test]
    fn abx_and_sj_have_no_b_operand() {
        for op in Op::ALL {
            let info = op.info();
            if !info.format.has_b() {
                assert_eq!(info.b, Kind::Unused, "{}", info.name);
            }
            if !info.format.has_a() {
                assert_eq!(info.a, Kind::Unused, "{}", info.name);
            }
        }
    }
}
