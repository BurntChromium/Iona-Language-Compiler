//! Instruction words: decoding and encoding one instruction, with its `EXT` prefix.
//!
//! **Choice (not in the design).** The design says `EXT` "extends the next instruction's last
//! operand" without saying how. Here an `EXT` word carries 16 payload bits, which become the
//! high bits of the next instruction's `x` operand: the value is `payload << width | low`, where
//! `width` is the field's width (8, 16 or 24). A signed operand is sign-extended from the wider
//! width. So the widest `x` is 40 bits, a `Jump` included. At most one `EXT` may precede an
//! instruction, and it may precede only an instruction whose `x` operand is extensible.
//!
//! **Choice.** Unused fields must be zero. A nonzero unused field is a malformed word, so random
//! bytes are rejected instead of being read as an instruction with ignored operands.

use crate::op::{Format, Kind, Op};

/// The width of the payload an `EXT` word adds to an operand.
pub const EXT_PAYLOAD_BITS: u32 = 16;

/// A decoded instruction. Operands the opcode does not use are zero.
///
/// `x` is the operand after `A` and `B`: `C` for `Abc` opcodes, `Bx` for `Abx` and `sJ` for
/// `Sj`. Signed operands are sign-extended. In a verified unit the `x` of a jump is the index of
/// the target instruction, not the offset; see [`crate::verify::Verified`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Insn {
    pub op: Op,
    pub a: u8,
    pub b: u8,
    pub x: i64,
}

impl Insn {
    /// An instruction with the given operands.
    pub fn new(op: Op, a: u8, b: u8, x: i64) -> Insn {
        Insn { op, a, b, x }
    }
}

/// Why a word or pair of words is not an instruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WordError {
    /// The opcode byte is not in the table.
    UnknownOp(u8),
    /// An unused field is nonzero.
    UnusedField(&'static str),
    /// An `EXT` word is the last word of the code.
    ExtDangling,
    /// An `EXT` word precedes an opcode whose `x` operand cannot be widened, or another `EXT`.
    ExtNotExtensible(Op),
}

/// Why an instruction cannot be encoded.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EncodeError {
    /// The operand does not fit its field, even with an `EXT` word.
    OperandRange { op: Op, value: i64 },
    /// An unused field is nonzero, or an operand the opcode does not take is set.
    UnusedField(Op, &'static str),
    /// The opcode cannot take an `EXT` word, and its operand does not fit its field.
    NotExtensible(Op),
}

fn mask(bits: u32) -> u64 {
    if bits >= 64 {
        u64::MAX
    } else {
        (1u64 << bits) - 1
    }
}

fn sign_extend(raw: u64, bits: u32) -> i64 {
    let shift = 64 - bits;
    ((raw << shift) as i64) >> shift
}

/// Decodes the instruction that starts at word `index` of `code`.
///
/// Returns the instruction and the number of words it occupies, one or two. `index` must be
/// less than `code.len()`.
pub fn decode_at(code: &[u32], index: usize) -> Result<(Insn, usize), WordError> {
    let word = code[index];
    let op = Op::from_u8(word as u8).ok_or(WordError::UnknownOp(word as u8))?;
    if op != Op::Ext {
        return Ok((decode_base(word, None)?, 1));
    }
    if (word >> 8) & 0xff != 0 {
        return Err(WordError::UnusedField("a"));
    }
    let payload = word >> 16;
    let next = *code.get(index + 1).ok_or(WordError::ExtDangling)?;
    let base = Op::from_u8(next as u8).ok_or(WordError::UnknownOp(next as u8))?;
    if !base.info().x.is_extensible() {
        return Err(WordError::ExtNotExtensible(base));
    }
    Ok((decode_base(next, Some(payload))?, 2))
}

/// Decodes one word that is not `EXT`, with the payload of the `EXT` word before it, if any.
fn decode_base(word: u32, payload: Option<u32>) -> Result<Insn, WordError> {
    let op = Op::from_u8(word as u8).ok_or(WordError::UnknownOp(word as u8))?;
    let info = op.info();
    if info.x == Kind::Payload {
        return Err(WordError::ExtNotExtensible(op));
    }
    let (a, b, mut raw, mut width) = match info.format {
        Format::Abc => (
            ((word >> 8) & 0xff) as u8,
            ((word >> 16) & 0xff) as u8,
            u64::from(word >> 24),
            info.format.x_width(),
        ),
        Format::Abx => (
            ((word >> 8) & 0xff) as u8,
            0,
            u64::from(word >> 16),
            info.format.x_width(),
        ),
        Format::Sj => (0, 0, u64::from(word >> 8), info.format.x_width()),
    };
    if info.format.has_a() && info.a == Kind::Unused && a != 0 {
        return Err(WordError::UnusedField("a"));
    }
    if info.format.has_b() && info.b == Kind::Unused && b != 0 {
        return Err(WordError::UnusedField("b"));
    }
    if info.x == Kind::Unused && raw != 0 {
        return Err(WordError::UnusedField("x"));
    }
    if let Some(high) = payload {
        if !info.x.is_extensible() {
            return Err(WordError::ExtNotExtensible(op));
        }
        raw |= u64::from(high) << width;
        width += EXT_PAYLOAD_BITS;
    }
    let x = if info.x.is_signed() {
        sign_extend(raw, width)
    } else {
        raw as i64
    };
    Ok(Insn { op, a, b, x })
}

/// The low bits of `x` that go in the word, and the `EXT` payload if the operand needs one.
fn split(insn: &Insn) -> Result<(u32, Option<u32>), EncodeError> {
    let op = insn.op;
    let info = op.info();
    if (!info.format.has_a() || info.a == Kind::Unused) && insn.a != 0 {
        return Err(EncodeError::UnusedField(op, "a"));
    }
    if (!info.format.has_b() || info.b == Kind::Unused) && insn.b != 0 {
        return Err(EncodeError::UnusedField(op, "b"));
    }
    if info.x == Kind::Unused || info.x == Kind::Payload {
        if insn.x != 0 {
            return Err(EncodeError::UnusedField(op, "x"));
        }
        return Ok((0, None));
    }
    let width = info.format.x_width();
    let signed = info.x.is_signed();
    let fits = |bits: u32| -> bool {
        if signed {
            let limit = 1i64 << (bits - 1);
            insn.x >= -limit && insn.x < limit
        } else {
            insn.x >= 0 && (insn.x as u64) < (1u64 << bits)
        }
    };
    if fits(width) {
        let low = (insn.x as u64 & mask(width)) as u32;
        return Ok((low, None));
    }
    if !info.x.is_extensible() {
        return Err(EncodeError::NotExtensible(op));
    }
    if !fits(width + EXT_PAYLOAD_BITS) {
        return Err(EncodeError::OperandRange { op, value: insn.x });
    }
    let raw = insn.x as u64 & mask(width + EXT_PAYLOAD_BITS);
    let low = (raw & mask(width)) as u32;
    let high = (raw >> width) as u32;
    Ok((low, Some(high)))
}

/// The number of words the instruction occupies when encoded: one, or two with an `EXT` word.
pub fn words_needed(insn: &Insn) -> Result<usize, EncodeError> {
    Ok(if split(insn)?.1.is_some() { 2 } else { 1 })
}

/// Appends the words of one instruction to `out`.
pub fn encode_insn(insn: &Insn, out: &mut Vec<u32>) -> Result<(), EncodeError> {
    let (low, high) = split(insn)?;
    let op = insn.op;
    if let Some(high) = high {
        out.push(Op::Ext as u32 | (high << 16));
    }
    let word = match op.info().format {
        Format::Abc => op as u32 | u32::from(insn.a) << 8 | u32::from(insn.b) << 16 | low << 24,
        Format::Abx => op as u32 | u32::from(insn.a) << 8 | low << 16,
        Format::Sj => op as u32 | low << 8,
    };
    out.push(word);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn roundtrip(insn: Insn) -> Vec<u32> {
        let mut words = Vec::new();
        encode_insn(&insn, &mut words).expect("encodes");
        let (back, used) = decode_at(&words, 0).expect("decodes");
        assert_eq!(used, words.len());
        assert_eq!(back, insn);
        words
    }

    #[test]
    fn narrow_and_wide_operands_round_trip() {
        roundtrip(Insn::new(Op::Add, 1, 2, 3));
        roundtrip(Insn::new(Op::AddI, 1, 2, -128));
        roundtrip(Insn::new(Op::LoadI, 7, 0, -32768));
        roundtrip(Insn::new(Op::LoadK, 7, 0, 65535));
        assert_eq!(roundtrip(Insn::new(Op::LoadK, 7, 0, 65536)).len(), 2);
        assert_eq!(roundtrip(Insn::new(Op::AddI, 1, 2, 200)).len(), 2);
        assert_eq!(roundtrip(Insn::new(Op::Jmp, 0, 0, -(1 << 23) - 5)).len(), 2);
        roundtrip(Insn::new(Op::Jmp, 0, 0, (1 << 23) - 1));
    }

    #[test]
    fn unused_fields_must_be_zero() {
        let word = Op::Mov as u32 | 1 << 24;
        assert_eq!(decode_at(&[word], 0), Err(WordError::UnusedField("x")));
        let mut out = Vec::new();
        assert!(encode_insn(&Insn::new(Op::Mov, 1, 2, 3), &mut out).is_err());
    }

    #[test]
    fn ext_needs_an_extensible_follower() {
        let ext = Op::Ext as u32;
        assert_eq!(decode_at(&[ext], 0), Err(WordError::ExtDangling));
        let add = Op::Add as u32;
        assert_eq!(
            decode_at(&[ext, add], 0),
            Err(WordError::ExtNotExtensible(Op::Add))
        );
        assert_eq!(
            decode_at(&[ext, ext], 0),
            Err(WordError::ExtNotExtensible(Op::Ext))
        );
    }
}
