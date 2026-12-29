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

// ---------------------------------------------------------------------------
// Tagged 63-bit signed `Int` fast path (LSB = 1 -> unboxed i63, LSB = 0 -> BigInt ptr)
// ---------------------------------------------------------------------------

use crate::bigint::{I63_MAX, I63_MIN};

/// Returns `true` when `word` holds an unboxed signed 63-bit integer (LSB = 1).
#[inline]
pub fn is_tagged_int(word: u64) -> bool {
    (word & 1) == 1
}

/// Encodes a signed 63-bit integer (`[I63_MIN, I63_MAX]`) as a tagged word, or `None` if out of
/// range.
#[inline]
pub fn tag_i63(value: i64) -> Option<u64> {
    if (I63_MIN..=I63_MAX).contains(&value) {
        Some(((value as u64) << 1) | 1)
    } else {
        None
    }
}

/// Decodes a tagged word back to a sign-extended `i64` in `[I63_MIN, I63_MAX]`.
/// Returns `None` if `word` is not a tagged integer (LSB = 0).
#[inline]
pub fn untag_i63(word: u64) -> Option<i64> {
    is_tagged_int(word).then_some((word as i64) >> 1)
}

/// Fast-path tagged `Int` addition: returns `Some(tagged_sum)` when both operands are unboxed and
/// the exact result fits in `[I63_MIN, I63_MAX]`.
#[inline]
pub fn add_i63(x: u64, y: u64) -> Option<u64> {
    let a = untag_i63(x)?;
    let b = untag_i63(y)?;
    a.checked_add(b).and_then(tag_i63)
}

/// Fast-path tagged `Int` subtraction.
#[inline]
pub fn sub_i63(x: u64, y: u64) -> Option<u64> {
    let a = untag_i63(x)?;
    let b = untag_i63(y)?;
    a.checked_sub(b).and_then(tag_i63)
}

/// Fast-path tagged `Int` multiplication.
#[inline]
pub fn mul_i63(x: u64, y: u64) -> Option<u64> {
    let a = untag_i63(x)?;
    let b = untag_i63(y)?;
    a.checked_mul(b).and_then(tag_i63)
}

/// Fast-path tagged `Int` negation.
#[inline]
pub fn neg_i63(x: u64) -> Option<u64> {
    let a = untag_i63(x)?;
    a.checked_neg().and_then(tag_i63)
}

/// Fast-path tagged `Int` truncating division. Returns `None` if either operand is not tagged,
/// `y == 0`, or the result overflows `i63` (`I63_MIN / -1`).
#[inline]
pub fn div_i63(x: u64, y: u64) -> Option<u64> {
    let a = untag_i63(x)?;
    let b = untag_i63(y)?;
    if b == 0 {
        return None;
    }
    a.checked_div(b).and_then(tag_i63)
}

/// Fast-path tagged `Int` truncating remainder. Returns `None` if either operand is not tagged or
/// `y == 0`.
#[inline]
pub fn rem_i63(x: u64, y: u64) -> Option<u64> {
    let a = untag_i63(x)?;
    let b = untag_i63(y)?;
    if b == 0 {
        return None;
    }
    a.checked_rem(b).and_then(tag_i63)
}

/// Fast-path tagged `Int` equality: returns `Some(0 | 1)` when both operands are unboxed `i63`.
#[inline]
pub fn eq_i63(x: u64, y: u64) -> Option<u64> {
    if (x & y & 1) == 1 {
        Some(u64::from(x == y))
    } else {
        None
    }
}

/// Fast-path tagged `Int` signed less-than: returns `Some(0 | 1)` when both operands are unboxed
/// `i63`. The tagging map `v -> (v << 1) | 1` is strictly order-preserving on `[I63_MIN, I63_MAX]`.
#[inline]
pub fn lt_i63(x: u64, y: u64) -> Option<u64> {
    if (x & y & 1) == 1 {
        Some(u64::from((x as i64) < (y as i64)))
    } else {
        None
    }
}

/// Fast-path tagged `Int` signed less-than-or-equal: returns `Some(0 | 1)` when both operands are
/// unboxed `i63`.
#[inline]
pub fn le_i63(x: u64, y: u64) -> Option<u64> {
    if (x & y & 1) == 1 {
        Some(u64::from((x as i64) <= (y as i64)))
    } else {
        None
    }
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

    #[test]
    fn tagged_i63_roundtrip_and_overflow_fallback() {
        for v in [
            I63_MIN,
            I63_MIN + 1,
            -42,
            -1,
            0,
            1,
            42,
            I63_MAX - 1,
            I63_MAX,
        ] {
            let t = tag_i63(v).unwrap();
            assert!(is_tagged_int(t));
            assert_eq!(untag_i63(t), Some(v));
        }
        assert!(!is_tagged_int(0));
        assert_eq!(untag_i63(0), None);
        assert_eq!(tag_i63(I63_MAX + 1), None);
        assert_eq!(tag_i63(I63_MIN - 1), None);

        let one = tag_i63(1).unwrap();
        let neg_one = tag_i63(-1).unwrap();
        let max = tag_i63(I63_MAX).unwrap();
        let min = tag_i63(I63_MIN).unwrap();
        assert_eq!(add_i63(max, one), None);
        assert_eq!(sub_i63(min, one), None);
        assert_eq!(neg_i63(min), None);
        assert_eq!(div_i63(min, neg_one), None);
        assert_eq!(div_i63(one, tag_i63(0).unwrap()), None);
        assert_eq!(
            add_i63(tag_i63(20).unwrap(), tag_i63(22).unwrap()),
            tag_i63(42)
        );
        assert_eq!(
            mul_i63(tag_i63(-6).unwrap(), tag_i63(7).unwrap()),
            tag_i63(-42)
        );
        assert_eq!(eq_i63(tag_i63(5).unwrap(), tag_i63(5).unwrap()), Some(1));
        assert_eq!(eq_i63(tag_i63(5).unwrap(), tag_i63(-5).unwrap()), Some(0));
        assert_eq!(eq_i63(0, tag_i63(0).unwrap()), None);
        assert_eq!(lt_i63(min, max), Some(1));
        assert_eq!(lt_i63(max, min), Some(0));
        assert_eq!(lt_i63(one, one), Some(0));
        assert_eq!(le_i63(one, one), Some(1));
        assert_eq!(le_i63(neg_one, one), Some(1));
        assert_eq!(le_i63(one, neg_one), Some(0));
    }

    #[test]
    fn float_nan_comparisons_are_false() {
        let nan = f64::NAN.to_bits();
        let one = 1.0f64.to_bits();
        assert_eq!(binary(Op::FEq, nan, nan), 0);
        assert_eq!(binary(Op::FEq, nan, one), 0);
        assert_eq!(binary(Op::FLt, nan, one), 0);
        assert_eq!(binary(Op::FLt, one, nan), 0);
        assert_eq!(binary(Op::FLe, nan, one), 0);
        assert_eq!(binary(Op::FLe, one, nan), 0);
    }
}
