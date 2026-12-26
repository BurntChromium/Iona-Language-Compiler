//! The total operators of the specification, on 64-bit words.
//!
//! Every operator is total. Integer operators wrap. Division and remainder by zero are defined
//! (`x / 0 = 0`, `x % 0 = x`), and the minimum integer divided by `-1` wraps to itself, which keeps
//! `x = (x / y) * y + x % y`. A shift takes its count modulo 64. Float to integer conversion
//! saturates, and NaN converts to 0; Rust's `as` conversion already does both.

/// Division with `x / 0 = 0` and wrapping at the minimum divided by `-1`.
pub fn div(x: i64, y: i64) -> i64 {
    if y == 0 { 0 } else { x.wrapping_div(y) }
}

/// Remainder with `x % 0 = x` and `MIN % -1 = 0`.
pub fn rem(x: i64, y: i64) -> i64 {
    if y == 0 { x } else { x.wrapping_rem(y) }
}

/// Left shift by the count modulo 64.
pub fn shl(x: u64, count: u64) -> u64 {
    x << (count & 63)
}

/// Logical right shift by the count modulo 64.
pub fn shr(x: u64, count: u64) -> u64 {
    x >> (count & 63)
}

/// Arithmetic right shift by the count modulo 64.
pub fn sar(x: i64, count: u64) -> i64 {
    x >> (count & 63)
}

/// A float from its bit pattern.
pub fn float(bits: u64) -> f64 {
    f64::from_bits(bits)
}

/// The bit pattern of a float.
pub fn bits(value: f64) -> u64 {
    value.to_bits()
}

#[cfg(test)]
mod tests {
    use super::*;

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
        assert_eq!(shl(1, 64), 1);
        assert_eq!(shl(1, 65), 2);
        assert_eq!(shr(u64::MAX, 127), 1);
        assert_eq!(sar(-8, 65), -4);
    }
}
