//! The runtime's intrinsics: the operations the VM implements itself. This table is the one place
//! that names them and says which words each takes and returns. The back end declares a call from
//! it, the unit records each intrinsic's [`Runtime`] id, and the VM dispatches on that id.

/// One word of a runtime signature. The element word is the representation of the buffer's element
/// type, which is an integer or a pointer and is fixed by the instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Word {
    Int,
    Ptr,
    Elem,
}

/// The words an intrinsic takes and returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Signature {
    pub params: &'static [Word],
    pub results: &'static [Word],
}

/// A runtime intrinsic. The discriminant is its code in the bytecode, and 0 is no intrinsic.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum Runtime {
    BufNew = 1,
    BufCapacity = 2,
    BufLen = 3,
    BufSlot = 4,
    BufPush = 5,
    BufPop = 6,
    BufGrow = 7,
    BufDelete = 8,
    BufAt = 9,
    /// Swaps two elements of a slice given as buffer, start and length, if both indices are in range.
    SliceSwap = 10,
    /// Copies the elements of one slice into another of the same length, if the lengths agree.
    SliceCopy = 11,
    /// Compares the bytes of two slices in order, as unsigned values, then by length: negative, zero
    /// or positive as the first is less than, equal to or greater than the second.
    BytesCompare = 12,
    /// Arbitrary-precision tagged `Int` addition (`LSB = 1` fast path, `BigInt` heap promotion).
    IntAdd = 13,
    /// Arbitrary-precision tagged `Int` subtraction.
    IntSub = 14,
    /// Arbitrary-precision tagged `Int` multiplication.
    IntMul = 15,
    /// Arbitrary-precision tagged `Int` truncating division (zero divisor faults).
    IntDiv = 16,
    /// Arbitrary-precision tagged `Int` truncating remainder (zero divisor faults).
    IntRem = 17,
    /// Arbitrary-precision tagged `Int` negation.
    IntNeg = 18,
    /// Arbitrary-precision tagged `Int` equality (borrows operands, returns raw `0`/`1`).
    IntEq = 19,
    /// Arbitrary-precision tagged `Int` signed `<` (borrows operands, returns raw `0`/`1`).
    IntLt = 20,
    /// Arbitrary-precision tagged `Int` signed `<=` (borrows operands, returns raw `0`/`1`).
    IntLe = 21,
    /// Encodes a raw signed 64-bit integer as tagged `i63` or heap `BigInt` (`rc == 1`).
    IntFromI64 = 22,
    /// Converts a tagged `Int` (borrowed) to a raw unsigned byte (`0..=255`).
    IntToByte = 23,
    /// Converts a tagged `Int` (borrowed) to `(fits_flag, raw_i64)`.
    IntToI64 = 24,
    /// Clamps a tagged `Int` (borrowed) to raw `[0, len]`.
    IntClampLen = 25,
    /// Perceus retain for a tagged `Int` (no-op when `LSB = 1`, else `heap.retain`).
    IntRetain = 26,
    /// Perceus release for a tagged `Int` (no-op when `LSB = 1`, else `heap.release`/free).
    IntRelease = 27,
    /// Converts a tagged `Int` or heap `BigInt` (borrowed) to raw low 64 bits (`u64`).
    IntToU64 = 28,
    /// Encodes a raw unsigned 64-bit integer (`u64`) as tagged `i63` or heap `BigInt` (`rc == 1`).
    IntFromU64 = 29,
    /// 64×64→128-bit multiply folded by XOR of low and high 64-bit halves (for FoldHash/WyRand).
    U64FoldMul = 30,
    /// Spawns a child task with a closure and returns parent endpoint `Chan[S]`.
    ChanSpawn = 31,
    /// Sends a value word over `Chan[!T.S]`, returning continuation `Chan[S]`.
    ChanSend = 32,
    /// Receives a value word from `Chan[?T.S]`, returning `(val, Chan[S])`.
    ChanRecv = 33,
    /// Sends a static constructor tag on `Chan[⊕E{...}]`, returning continuation `Chan[S_c]`.
    ChanChoose = 34,
    /// Receives a constructor tag on `Chan[&E{...}]`, returning `(tag, Chan[S_c])`.
    ChanOffer = 35,
    /// Closes a `Chan[end]` endpoint.
    ChanClose = 36,
    /// Creates a one-shot timer channel firing after `duration_ms` milliseconds.
    TimerNew = 37,
    /// Multi-channel/timer wait returning `(chosen_idx, tag_or_val, chan_endpoint)`.
    ChanSelect = 38,
    /// Formats a tagged `Int` or heap `BigInt` (borrowed) as a decimal ASCII byte buffer (`Buf[Byte]`).
    IntToBytes = 39,
}

use Word::{Elem, Int, Ptr};

/// Every runtime intrinsic, with its name and signature. A buffer is a pointer; its elements are
/// words; `buf_push` and `buf_pop` return a flag and the word given back.
pub const TABLE: &[(Runtime, &str, Signature)] = &[
    (
        Runtime::BufNew,
        "buf_new",
        Signature {
            params: &[Int, Int],
            results: &[Ptr],
        },
    ),
    (
        Runtime::BufCapacity,
        "buf_capacity",
        Signature {
            params: &[Ptr],
            results: &[Int],
        },
    ),
    (
        Runtime::BufLen,
        "buf_len",
        Signature {
            params: &[Ptr],
            results: &[Int],
        },
    ),
    (
        Runtime::BufSlot,
        "buf_slot",
        Signature {
            params: &[Ptr, Int],
            results: &[Elem],
        },
    ),
    (
        Runtime::BufPush,
        "buf_push",
        Signature {
            params: &[Ptr, Elem],
            results: &[Int, Elem],
        },
    ),
    (
        Runtime::BufPop,
        "buf_pop",
        Signature {
            params: &[Ptr],
            results: &[Int, Elem],
        },
    ),
    (
        Runtime::BufGrow,
        "buf_grow",
        Signature {
            params: &[Ptr, Int],
            results: &[],
        },
    ),
    (
        Runtime::BufDelete,
        "buf_delete",
        Signature {
            params: &[Ptr],
            results: &[Int],
        },
    ),
    (
        Runtime::BufAt,
        "buf_at",
        Signature {
            params: &[Ptr, Int],
            results: &[Int, Ptr],
        },
    ),
    (
        Runtime::SliceSwap,
        "slice_swap",
        Signature {
            params: &[Ptr, Int, Int, Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::SliceCopy,
        "slice_copy",
        Signature {
            params: &[Ptr, Int, Int, Ptr, Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::BytesCompare,
        "bytes_compare",
        Signature {
            params: &[Ptr, Int, Int, Ptr, Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntAdd,
        "int_add",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntSub,
        "int_sub",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntMul,
        "int_mul",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntDiv,
        "int_div",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntRem,
        "int_rem",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntNeg,
        "int_neg",
        Signature {
            params: &[Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntEq,
        "int_eq",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntLt,
        "int_lt",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntLe,
        "int_le",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntFromI64,
        "int_from_i64",
        Signature {
            params: &[Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntToByte,
        "int_to_byte",
        Signature {
            params: &[Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntToI64,
        "int_to_i64",
        Signature {
            params: &[Int],
            results: &[Int, Int],
        },
    ),
    (
        Runtime::IntClampLen,
        "int_clamp_len",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntRetain,
        "int_retain",
        Signature {
            params: &[Int],
            results: &[],
        },
    ),
    (
        Runtime::IntRelease,
        "int_release",
        Signature {
            params: &[Int],
            results: &[],
        },
    ),
    (
        Runtime::IntToU64,
        "int_to_u64",
        Signature {
            params: &[Int],
            results: &[Int],
        },
    ),
    (
        Runtime::IntFromU64,
        "int_from_u64",
        Signature {
            params: &[Int],
            results: &[Int],
        },
    ),
    (
        Runtime::U64FoldMul,
        "u64_fold_mul",
        Signature {
            params: &[Int, Int],
            results: &[Int],
        },
    ),
    (
        Runtime::ChanSpawn,
        "chan_spawn",
        Signature {
            params: &[Ptr],
            results: &[Ptr],
        },
    ),
    (
        Runtime::ChanSend,
        "chan_send",
        Signature {
            params: &[Ptr, Int],
            results: &[Ptr],
        },
    ),
    (
        Runtime::ChanRecv,
        "chan_recv",
        Signature {
            params: &[Ptr],
            results: &[Int, Ptr],
        },
    ),
    (
        Runtime::ChanChoose,
        "chan_choose",
        Signature {
            params: &[Ptr, Int],
            results: &[Ptr],
        },
    ),
    (
        Runtime::ChanOffer,
        "chan_offer",
        Signature {
            params: &[Ptr],
            results: &[Int, Ptr],
        },
    ),
    (
        Runtime::ChanClose,
        "chan_close",
        Signature {
            params: &[Ptr],
            results: &[],
        },
    ),
    (
        Runtime::TimerNew,
        "timer_new",
        Signature {
            params: &[Int],
            results: &[Ptr],
        },
    ),
    (
        Runtime::ChanSelect,
        "chan_select",
        Signature {
            params: &[Ptr, Int],
            results: &[Int, Int, Ptr],
        },
    ),
    (
        Runtime::IntToBytes,
        "int_to_bytes",
        Signature {
            params: &[Int],
            results: &[Ptr],
        },
    ),
];

impl Runtime {
    /// The row of this intrinsic in [`TABLE`].
    fn row(self) -> &'static (Runtime, &'static str, Signature) {
        TABLE
            .iter()
            .find(|row| row.0 == self)
            .expect("every runtime intrinsic has a row in TABLE")
    }

    /// The name the assembly and the diagnostics use.
    pub fn name(self) -> &'static str {
        self.row().1
    }

    /// The words the intrinsic takes and returns.
    pub fn signature(self) -> Signature {
        self.row().2
    }

    /// The intrinsic a name denotes, if the runtime has one of that name.
    pub fn from_name(name: &str) -> Option<Runtime> {
        TABLE.iter().find(|row| row.1 == name).map(|row| row.0)
    }

    /// The code of the intrinsic in the bytecode.
    pub fn code(self) -> u8 {
        self as u8
    }

    /// The intrinsic with a code, if there is one.
    pub fn from_code(code: u8) -> Option<Runtime> {
        TABLE
            .iter()
            .find(|row| row.0.code() == code)
            .map(|row| row.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn every_row_round_trips() {
        for &(rt, name, _) in TABLE {
            assert_eq!(rt.name(), name);
            assert_eq!(Runtime::from_name(name), Some(rt));
            assert_eq!(Runtime::from_code(rt.code()), Some(rt));
        }
        assert_eq!(Runtime::from_code(0), None);
        assert_eq!(Runtime::from_name("print"), None);
    }
}
