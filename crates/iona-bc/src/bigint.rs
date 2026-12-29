//! Arbitrary-precision signed integers for cold-path `Int` promotion.
//!
//! `Int` uses a 63-bit tagged unboxed fast path (`[-2^62, 2^62 - 1]`) in registers and falls back
//! to `BigInt` when arithmetic overflows that range. This module is self-contained, safe, and has
//! zero external dependencies.
//!
//! Representation invariant:
//! - `limbs` stores little-endian base-2^64 magnitude words.
//! - There are no trailing zero limbs.
//! - Zero is uniquely represented as `neg == false && limbs.is_empty()`.

use std::cmp::Ordering;
use std::fmt;

/// Minimum signed 63-bit integer that fits unboxed in a tagged word (`-2^62`).
pub const I63_MIN: i64 = -(1i64 << 62);
/// Maximum signed 63-bit integer that fits unboxed in a tagged word (`2^62 - 1`).
pub const I63_MAX: i64 = (1i64 << 62) - 1;

/// An arbitrary-precision signed integer in canonical signed-magnitude form.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BigInt {
    neg: bool,
    limbs: Vec<u64>,
}

impl Default for BigInt {
    fn default() -> Self {
        Self::zero()
    }
}

impl fmt::Display for BigInt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.to_decimal())
    }
}

impl BigInt {
    /// Returns `0`.
    pub fn zero() -> Self {
        BigInt {
            neg: false,
            limbs: Vec::new(),
        }
    }

    /// Returns `true` when the value is `0`.
    pub fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    /// Returns `true` when the value is strictly negative.
    pub fn is_negative(&self) -> bool {
        self.neg
    }

    /// Constructs a `BigInt` from a signed 64-bit integer.
    pub fn from_i64(value: i64) -> Self {
        if value == 0 {
            return Self::zero();
        }
        let neg = value < 0;
        let mag = value.unsigned_abs();
        BigInt {
            neg,
            limbs: vec![mag],
        }
    }

    pub fn from_u64(value: u64) -> Self {
        if value == 0 {
            return Self::zero();
        }
        BigInt {
            neg: false,
            limbs: vec![value],
        }
    }

    /// Constructs a `BigInt` from a signed 128-bit integer.
    pub fn from_i128(value: i128) -> Self {
        if value == 0 {
            return Self::zero();
        }
        let neg = value < 0;
        let mag = value.unsigned_abs();
        let lo = mag as u64;
        let hi = (mag >> 64) as u64;
        let limbs = if hi == 0 { vec![lo] } else { vec![lo, hi] };
        BigInt { neg, limbs }
    }

    /// Converts to an unboxed signed 63-bit integer if in `[I63_MIN, I63_MAX]`.
    pub fn to_i63(&self) -> Option<i64> {
        match self.limbs.as_slice() {
            [] => Some(0),
            [lo] => {
                if self.neg {
                    let max_neg = (1u64) << 62;
                    if *lo <= max_neg {
                        Some((*lo as i64).wrapping_neg())
                    } else {
                        None
                    }
                } else if *lo <= I63_MAX as u64 {
                    Some(*lo as i64)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Converts to a signed 64-bit integer if in `[i64::MIN, i64::MAX]`.
    pub fn to_i64(&self) -> Option<i64> {
        match self.limbs.as_slice() {
            [] => Some(0),
            [lo] => {
                if self.neg {
                    let max_neg = 1u64 << 63;
                    if *lo <= max_neg {
                        Some((*lo as i64).wrapping_neg())
                    } else {
                        None
                    }
                } else if *lo <= i64::MAX as u64 {
                    Some(*lo as i64)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    /// Returns the lowest 8 bits in two's-complement representation (`self mod 256`).
    pub fn low_byte(&self) -> u8 {
        match self.limbs.first().copied() {
            None => 0,
            Some(lo) => {
                let b = (lo & 0xff) as u8;
                if self.neg { b.wrapping_neg() } else { b }
            }
        }
    }

    /// Low 64 bits in two's complement (matching wrapping `u64` truncation).
    pub fn low_u64(&self) -> u64 {
        match self.limbs.first().copied() {
            None => 0,
            Some(lo) => {
                if self.neg {
                    lo.wrapping_neg()
                } else {
                    lo
                }
            }
        }
    }

    /// Parses a base-10 signed integer string (optional leading `+` or `-`).
    pub fn from_decimal(text: &str) -> Option<Self> {
        if text.is_empty() {
            return None;
        }
        let (neg, digits) = if let Some(rest) = text.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = text.strip_prefix('+') {
            (false, rest)
        } else {
            (false, text)
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        let mut limbs = Vec::new();
        for chunk in digits.as_bytes().chunks(18) {
            let mut pow = 1u64;
            let mut acc = 0u64;
            for &b in chunk {
                pow *= 10;
                acc = acc * 10 + u64::from(b - b'0');
            }
            mul_add_small(&mut limbs, pow, acc);
        }
        Some(from_parts(neg, limbs))
    }

    /// Formats the integer in base 10.
    pub fn to_decimal(&self) -> String {
        if self.is_zero() {
            return "0".to_string();
        }
        const BASE: u64 = 1_000_000_000_000_000_000; // 10^18
        let mut mag = self.limbs.clone();
        let mut groups = Vec::new();
        while !mag.is_empty() {
            let rem = div_rem_small(&mut mag, BASE);
            groups.push(rem);
        }
        let mut out = String::new();
        if self.neg {
            out.push('-');
        }
        if let Some((&last, rest)) = groups.split_last() {
            out.push_str(&last.to_string());
            for &g in rest.iter().rev() {
                use std::fmt::Write;
                let _ = write!(out, "{g:018}");
            }
        }
        out
    }

    /// Returns `-self`.
    pub fn negate(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            BigInt {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }

    /// Compares magnitudes of two `BigInt` values.
    pub fn cmp_magnitude(&self, other: &Self) -> Ordering {
        cmp_mag(&self.limbs, &other.limbs)
    }

    /// Computes `self + other`.
    pub fn add(&self, other: &Self) -> Self {
        match (self.neg, other.neg) {
            (false, false) => from_parts(false, add_mag(&self.limbs, &other.limbs)),
            (true, true) => from_parts(true, add_mag(&self.limbs, &other.limbs)),
            (false, true) => sub_signed(&self.limbs, &other.limbs),
            (true, false) => sub_signed(&other.limbs, &self.limbs),
        }
    }

    /// Computes `self - other`.
    pub fn sub(&self, other: &Self) -> Self {
        match (self.neg, other.neg) {
            (false, true) => from_parts(false, add_mag(&self.limbs, &other.limbs)),
            (true, false) => from_parts(true, add_mag(&self.limbs, &other.limbs)),
            (false, false) => sub_signed(&self.limbs, &other.limbs),
            (true, true) => sub_signed(&other.limbs, &self.limbs),
        }
    }

    /// Computes `self * other`.
    pub fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let neg = self.neg != other.neg;
        from_parts(neg, mul_mag(&self.limbs, &other.limbs))
    }

    /// Computes truncating `(quotient, remainder)` matching `x == q * y + r`.
    /// Returns `None` if `other` is zero.
    pub fn div_rem(&self, other: &Self) -> Option<(Self, Self)> {
        if other.is_zero() {
            return None;
        }
        let (q_mag, r_mag) = div_rem_mag(&self.limbs, &other.limbs);
        let q = from_parts(self.neg != other.neg, q_mag);
        let r = from_parts(self.neg, r_mag);
        Some((q, r))
    }

    /// Encodes the integer as `[sign: u8 (0 = non-neg, 1 = neg), little-endian u64 limbs...]`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(1 + self.limbs.len() * 8);
        out.push(u8::from(self.neg));
        for &limb in &self.limbs {
            out.extend_from_slice(&limb.to_le_bytes());
        }
        out
    }

    /// Decodes a `BigInt` encoded by [`BigInt::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (&sign, rest) = bytes.split_first()?;
        let (chunks, rem) = rest.as_chunks::<8>();
        if sign > 1 || !rem.is_empty() {
            return None;
        }
        let mut limbs = Vec::with_capacity(chunks.len());
        for &chunk in chunks {
            limbs.push(u64::from_le_bytes(chunk));
        }
        Some(from_parts(sign == 1, limbs))
    }
}

impl Ord for BigInt {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            (false, false) => cmp_mag(&self.limbs, &other.limbs),
            (true, true) => cmp_mag(&other.limbs, &self.limbs),
        }
    }
}

impl PartialOrd for BigInt {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn from_parts(neg: bool, mut limbs: Vec<u64>) -> BigInt {
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    let neg = if limbs.is_empty() { false } else { neg };
    BigInt { neg, limbs }
}

fn cmp_mag(a: &[u64], b: &[u64]) -> Ordering {
    a.len().cmp(&b.len()).then_with(|| {
        for (&x, &y) in a.iter().rev().zip(b.iter().rev()) {
            match x.cmp(&y) {
                Ordering::Equal => continue,
                ord => return ord,
            }
        }
        Ordering::Equal
    })
}

fn add_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n + 1);
    let mut carry = 0u128;
    for i in 0..n {
        let av = u128::from(*a.get(i).unwrap_or(&0));
        let bv = u128::from(*b.get(i).unwrap_or(&0));
        let sum = av + bv + carry;
        out.push(sum as u64);
        carry = sum >> 64;
    }
    if carry != 0 {
        out.push(carry as u64);
    }
    out
}

/// Assumes `cmp_mag(a, b) != Ordering::Less`.
fn sub_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = Vec::with_capacity(a.len());
    let mut borrow = 0i128;
    for (i, &av) in a.iter().enumerate() {
        let bv = i128::from(*b.get(i).unwrap_or(&0));
        let mut diff = i128::from(av) - bv - borrow;
        if diff < 0 {
            diff += 1i128 << 64;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out.push(diff as u64);
    }
    debug_assert_eq!(borrow, 0);
    while out.last() == Some(&0) {
        out.pop();
    }
    out
}

fn sub_signed(a: &[u64], b: &[u64]) -> BigInt {
    match cmp_mag(a, b) {
        Ordering::Equal => BigInt::zero(),
        Ordering::Greater => from_parts(false, sub_mag(a, b)),
        Ordering::Less => from_parts(true, sub_mag(b, a)),
    }
}

fn mul_mag(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut out = vec![0u64; a.len() + b.len()];
    for (i, &av) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &bv) in b.iter().enumerate() {
            let prod = u128::from(av) * u128::from(bv) + u128::from(out[i + j]) + carry;
            out[i + j] = prod as u64;
            carry = prod >> 64;
        }
        if carry != 0 {
            out[i + b.len()] = out[i + b.len()].wrapping_add(carry as u64);
        }
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    out
}

fn mul_add_small(limbs: &mut Vec<u64>, mul: u64, add: u64) {
    let mut carry = u128::from(add);
    for limb in limbs.iter_mut() {
        let prod = u128::from(*limb) * u128::from(mul) + carry;
        *limb = prod as u64;
        carry = prod >> 64;
    }
    if carry != 0 {
        limbs.push(carry as u64);
    }
}

fn div_rem_small(limbs: &mut Vec<u64>, div: u64) -> u64 {
    let d = u128::from(div);
    let mut rem = 0u128;
    for limb in limbs.iter_mut().rev() {
        let cur = (rem << 64) | u128::from(*limb);
        *limb = (cur / d) as u64;
        rem = cur % d;
    }
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    rem as u64
}

fn div_rem_mag(a: &[u64], b: &[u64]) -> (Vec<u64>, Vec<u64>) {
    debug_assert!(!b.is_empty());
    match cmp_mag(a, b) {
        Ordering::Less => return (Vec::new(), a.to_vec()),
        Ordering::Equal => return (vec![1], Vec::new()),
        Ordering::Greater => {}
    }
    if b.len() == 1 {
        let mut q = a.to_vec();
        let r = div_rem_small(&mut q, b[0]);
        let r_limbs = if r == 0 { Vec::new() } else { vec![r] };
        return (q, r_limbs);
    }
    // Bitwise long division: simple, exact, and panic-free for arbitrary multi-limb divisors.
    let total_bits = a.len() * 64;
    let mut q = vec![0u64; a.len()];
    let mut rem: Vec<u64> = Vec::new();
    for bit_idx in (0..total_bits).rev() {
        // rem = (rem << 1) | bit(a, bit_idx)
        let limb_idx = bit_idx / 64;
        let bit_off = bit_idx % 64;
        let bit = (a[limb_idx] >> bit_off) & 1;
        let mut carry = bit;
        for r in rem.iter_mut() {
            let next_carry = *r >> 63;
            *r = (*r << 1) | carry;
            carry = next_carry;
        }
        if carry != 0 {
            rem.push(carry);
        }
        while rem.last() == Some(&0) {
            rem.pop();
        }
        if cmp_mag(&rem, b) != Ordering::Less {
            rem = sub_mag(&rem, b);
            q[limb_idx] |= 1u64 << bit_off;
        }
    }
    while q.last() == Some(&0) {
        q.pop();
    }
    (q, rem)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn i63_roundtrip_and_boundaries() {
        for v in [I63_MIN, I63_MIN + 1, -1, 0, 1, I63_MAX - 1, I63_MAX] {
            let b = BigInt::from_i64(v);
            assert_eq!(b.to_i63(), Some(v));
        }
        assert_eq!(BigInt::from_i64(I63_MIN - 1).to_i63(), None);
        assert_eq!(BigInt::from_i64(I63_MAX + 1).to_i63(), None);
        assert_eq!(BigInt::from_i64(i64::MIN).to_i63(), None);
        assert_eq!(BigInt::from_i64(i64::MAX).to_i63(), None);
    }

    #[test]
    fn arithmetic_across_word_boundaries() {
        let a = BigInt::from_i64(I63_MAX);
        let b = BigInt::from_i64(1);
        let sum = a.add(&b);
        assert_eq!(sum.to_i63(), None);
        assert_eq!(sum.sub(&b), a);

        let neg_max = BigInt::from_i64(I63_MIN);
        let prod = neg_max.mul(&neg_max);
        let expected = BigInt::from_decimal("21267647932558653966460912964485513216").unwrap();
        assert_eq!(prod, expected);
        assert_eq!(prod.div_rem(&neg_max), Some((neg_max, BigInt::zero())));
    }

    #[test]
    fn decimal_roundtrip() {
        let samples = [
            "0",
            "1",
            "-1",
            "1234567890123456789012345678901234567890",
            "-99999999999999999999999999999999999999999999",
        ];
        for s in samples {
            let b = BigInt::from_decimal(s).unwrap();
            assert_eq!(b.to_decimal(), s);
        }
        assert_eq!(BigInt::from_decimal("-0"), Some(BigInt::zero()));
        assert_eq!(BigInt::from_decimal(""), None);
        assert_eq!(BigInt::from_decimal("12a"), None);
    }

    #[test]
    fn bytes_roundtrip() {
        for s in [
            "0",
            "1",
            "-1",
            "21267647932558653966460912964485513216",
            "-99999999999999999999999999999999",
        ] {
            let b = BigInt::from_decimal(s).unwrap();
            let enc = b.to_bytes();
            assert_eq!(BigInt::from_bytes(&enc), Some(b));
        }
        assert_eq!(BigInt::from_bytes(&[]), None);
        assert_eq!(BigInt::from_bytes(&[2]), None);
        assert_eq!(BigInt::from_bytes(&[0, 1, 2]), None);
    }
}
