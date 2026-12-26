//! Pointers: 64-bit words with a table index, a generation and a byte offset.
//!
//! The layout is `index:28 | generation:8 | offset:28`, defined only here. The index names a
//! slot of the heap's handle table, or one of the reserved indices. The generation is the
//! table entry's generation when the pointer was made, so a pointer to a freed object no longer
//! matches its entry, and is detected as stale until the generation wraps (256 frees of that
//! index). A stack-slot pointer's generation is its frame's serial instead, which the VM checks
//! the same way. The offset is a byte offset within the object, or within the stack-slot area.
//!
//! **Choice (not in the design).** The design gives a 32-bit handle and a 32-bit offset, with
//! handles that are never reused. That grows the handle table with every allocation ever made.
//! Reusing indices with generation tags keeps the table as large as the peak number of live
//! objects, at the cost of detecting a stale pointer only until its index's generation wraps.
//! Objects are limited to `OFFSET_MAX` bytes by the offset field, and live objects to the index
//! field.

/// Bits of the table index.
pub const INDEX_BITS: u32 = 28;
/// Bits of the generation.
pub const GENERATION_BITS: u32 = 8;
/// Bits of the byte offset.
pub const OFFSET_BITS: u32 = 28;

/// The largest byte offset, and so the largest object or slot area.
pub const OFFSET_MAX: u64 = (1 << OFFSET_BITS) - 1;
/// The largest table index.
pub const INDEX_MAX: u32 = (1 << INDEX_BITS) - 1;

/// The index of the null pointer. The null pointer is the all-zero word.
pub const NULL_INDEX: u32 = 0;
/// The index of the task's stack-slot area.
pub const SLOT_INDEX: u32 = 1;
/// The first index a heap object may have.
pub const FIRST_HEAP_INDEX: u32 = 2;

const GENERATION_SHIFT: u32 = OFFSET_BITS;
const INDEX_SHIFT: u32 = OFFSET_BITS + GENERATION_BITS;

/// A pointer from its index, generation and offset. The offset must be at most `OFFSET_MAX`.
pub fn make(index: u32, generation: u8, offset: u32) -> u64 {
    debug_assert!(u64::from(offset) <= OFFSET_MAX);
    (u64::from(index) << INDEX_SHIFT)
        | (u64::from(generation) << GENERATION_SHIFT)
        | u64::from(offset)
}

/// The table index of a pointer.
pub fn index(pointer: u64) -> u32 {
    (pointer >> INDEX_SHIFT) as u32
}

/// The generation of a pointer.
pub fn generation(pointer: u64) -> u8 {
    (pointer >> GENERATION_SHIFT) as u8
}

/// The byte offset of a pointer within its object or the slot area.
pub fn offset(pointer: u64) -> u32 {
    (pointer & OFFSET_MAX) as u32
}

/// A pointer with the same index and generation and a new offset, if the offset fits.
pub fn with_offset(pointer: u64, offset: u64) -> Option<u64> {
    (offset <= OFFSET_MAX).then(|| make(index(pointer), generation(pointer), offset as u32))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fields_round_trip_at_their_limits() {
        let p = make(INDEX_MAX, 255, OFFSET_MAX as u32);
        assert_eq!(index(p), INDEX_MAX);
        assert_eq!(generation(p), 255);
        assert_eq!(offset(p), OFFSET_MAX as u32);
        assert_eq!(make(0, 0, 0), 0);
        assert_eq!(with_offset(p, OFFSET_MAX + 1), None);
    }
}
