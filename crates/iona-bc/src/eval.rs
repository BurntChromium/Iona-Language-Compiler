//! What each bytecode operator computes, on 64-bit words.
//!
//! This module is the one definition of the operators. The VM's step calls these functions, and
//! no other crate restates them. The test oracles in `iona-mir/tests` compute their own values
//! and do not call this module.
//!
//! Every operator is total. Integer operators wrap. Division and remainder by zero are defined
//! (`x / 0 = 0`, `x % 0 = x`), and the minimum integer divided by `-1` wraps to itself, which keeps
//! `x = (x / y) * y + x % y`. A shift takes its count modulo 64. Float to integer conversion
//! saturates, and NaN converts to 0; Rust's `as` conversion already does both. A float is its bit
//! pattern, and a comparison is the word 0 or 1.
//!
//! Each function takes the opcode and selects its operator with a match. The functions are
//! `#[inline]`, so a caller that passes a constant opcode compiles to that operator alone.

use crate::op::Op;

/// The operators of two word operands: integer, bit, shift, comparison and float. Any other
/// opcode is a caller's bug, since the VM dispatches only these to it.
#[inline]
pub fn binary(op: Op, x: u64, y: u64) -> u64 {
    match op {
        Op::Add => x.wrapping_add(y),
        Op::Sub => x.wrapping_sub(y),
        Op::Mul => x.wrapping_mul(y),
        Op::Div => div(x as i64, y as i64) as u64,
        Op::Rem => rem(x as i64, y as i64) as u64,
        Op::And => x & y,
        Op::Or => x | y,
        Op::Xor => x ^ y,
        Op::Shl => x << (y & 63),
        Op::Shr => x >> (y & 63),
        Op::Sar => ((x as i64) >> (y & 63)) as u64,
        Op::Eq => u64::from(x == y),
        Op::Ne => u64::from(x != y),
        Op::Lt => u64::from((x as i64) < (y as i64)),
        Op::Le => u64::from((x as i64) <= (y as i64)),
        Op::Ltu => u64::from(x < y),
        Op::Leu => u64::from(x <= y),
        Op::FAdd => from_float(float(x) + float(y)),
        Op::FSub => from_float(float(x) - float(y)),
        Op::FMul => from_float(float(x) * float(y)),
        Op::FDiv => from_float(float(x) / float(y)),
        Op::FEq => u64::from(float(x) == float(y)),
        Op::FLt => u64::from(float(x) < float(y)),
        Op::FLe => u64::from(float(x) <= float(y)),
        _ => unreachable!("{op:?} is not a two-operand operator"),
    }
}

/// The operators of one word operand: negation, complement and the float conversions. Any other
/// opcode is a caller's bug, since the VM dispatches only these to it.
#[inline]
pub fn unary(op: Op, x: u64) -> u64 {
    match op {
        Op::Neg => (x as i64).wrapping_neg() as u64,
        Op::Not => !x,
        Op::FNeg => from_float(-float(x)),
        Op::I2F => from_float(x as i64 as f64),
        Op::F2I => (float(x) as i64) as u64,
        _ => unreachable!("{op:?} is not a one-operand operator"),
    }
}

/// `addi`: a word plus a signed immediate, wrapping.
#[inline]
pub fn add_immediate(x: u64, immediate: i64) -> u64 {
    (x as i64).wrapping_add(immediate) as u64
}

/// The operators that report overflow: the wrapped result, and whether the exact result did not
/// fit. Any other opcode is a caller's bug, since the VM dispatches only these to it.
#[inline]
pub fn overflow(op: Op, x: u64, y: u64) -> (u64, bool) {
    let (x, y) = (x as i64, y as i64);
    let (value, flag) = match op {
        Op::AddO => x.overflowing_add(y),
        Op::SubO => x.overflowing_sub(y),
        Op::MulO => x.overflowing_mul(y),
        _ => unreachable!("{op:?} is not an overflow-reporting operator"),
    };
    (value as u64, flag)
}

/// Division with `x / 0 = 0` and wrapping at the minimum divided by `-1`.
#[inline]
fn div(x: i64, y: i64) -> i64 {
    if y == 0 { 0 } else { x.wrapping_div(y) }
}

/// Remainder with `x % 0 = x` and `MIN % -1 = 0`.
#[inline]
fn rem(x: i64, y: i64) -> i64 {
    if y == 0 { x } else { x.wrapping_rem(y) }
}

/// A float from its bit pattern.
#[inline]
fn float(bits: u64) -> f64 {
    f64::from_bits(bits)
}

/// The bit pattern of a float.
#[inline]
fn from_float(value: f64) -> u64 {
    value.to_bits()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn div(x: i64, y: i64) -> i64 {
        binary(Op::Div, x as u64, y as u64) as i64
    }

    fn rem(x: i64, y: i64) -> i64 {
        binary(Op::Rem, x as u64, y as u64) as i64
    }

    #[test]
    fn division_is_total_and_keeps_the_identity() {
        assert_eq!(div(7, 0), 0);
        assert_eq!(rem(7, 0), 7);
        assert_eq!(div(i64::MIN, -1), i64::MIN);
        assert_eq!(rem(i64::MIN, -1), 0);
        for x in [-9i64, -1, 0, 1, 7, i64::MIN, i64::MAX] {
            for y in [-3i64, -1, 0, 1, 2, i64::MIN] {
                assert_eq!(
                    div(x, y).wrapping_mul(y).wrapping_add(rem(x, y)),
                    x,
                    "{x} {y}"
                );
            }
        }
    }

    #[test]
    fn shifts_take_their_count_modulo_64() {
        assert_eq!(binary(Op::Shl, 1, 64), 1);
        assert_eq!(binary(Op::Shl, 1, 65), 2);
        assert_eq!(binary(Op::Shr, u64::MAX, 127), 1);
        assert_eq!(binary(Op::Sar, -8i64 as u64, 65) as i64, -4);
    }

    #[test]
    fn comparisons_are_words_zero_or_one() {
        assert_eq!(binary(Op::Lt, -1i64 as u64, 0), 1);
        assert_eq!(binary(Op::Ltu, -1i64 as u64, 0), 0);
        assert_eq!(binary(Op::Leu, 3, 3), 1);
        assert_eq!(binary(Op::Ne, 3, 3), 0);
    }

    #[test]
    fn overflow_reports_the_wrapped_value_and_the_flag() {
        assert_eq!(
            overflow(Op::AddO, i64::MAX as u64, 1),
            (i64::MIN as u64, true)
        );
        assert_eq!(overflow(Op::SubO, 5, 3), (2, false));
        assert_eq!(
            overflow(Op::MulO, i64::MIN as u64, -1i64 as u64),
            (i64::MIN as u64, true)
        );
    }

    #[test]
    fn conversions_saturate_and_map_nan_to_zero() {
        assert_eq!(unary(Op::F2I, f64::NAN.to_bits()), 0);
        assert_eq!(unary(Op::F2I, f64::INFINITY.to_bits()) as i64, i64::MAX);
        assert_eq!(unary(Op::I2F, -2i64 as u64), (-2.0f64).to_bits());
    }

    #[test]
    fn negation_and_complement_wrap() {
        assert_eq!(unary(Op::Neg, i64::MIN as u64), i64::MIN as u64);
        assert_eq!(unary(Op::Not, 0), u64::MAX);
        assert_eq!(add_immediate(i64::MAX as u64, 1), i64::MIN as u64);
    }
}
