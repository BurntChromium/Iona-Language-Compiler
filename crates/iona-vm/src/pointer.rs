//! Pointers: 64-bit words with an arena id, a table index, a generation and a byte offset.
//!
//! The layout is `arena:7 | index:24 | generation:8 | offset:25`, defined only here.
//! - `arena` names the owning arena: `0` is reserved for [`NULL_INDEX`] and [`SLOT_INDEX`],
//!   `1..=126` name OS worker arenas, and `127` ([`SHARED_ARENA`]) names promoted atomic-RC
//!   objects in the shared store.
//! - `index` names a slot of that arena's handle table (or a reserved index in arena `0`).
//! - `generation` is the table entry's generation when the pointer was made, so a pointer to a
//!   freed object no longer matches its entry until the generation wraps (256 frees of that
//!   index). A stack-slot pointer's generation is its frame's serial instead.
//! - `offset` is a byte offset within the object, or within the stack-slot area (up to 32 MiB).
//!
//! When `offset == 0`, the pointer's LSB is `0`, preserving the `LSB = 1` tag bit used for
//! unboxed `i63` integers in `iona_bc::eval`.

/// Bits of the arena identifier.
pub const ARENA_BITS: u32 = 7;
/// Bits of the table index.
pub const INDEX_BITS: u32 = 24;
/// Bits of the generation.
pub const GENERATION_BITS: u32 = 8;
/// Bits of the byte offset.
pub const OFFSET_BITS: u32 = 25;

/// The largest arena identifier.
pub const ARENA_MAX: u8 = (1 << ARENA_BITS) - 1;
/// The largest byte offset, and so the largest object or slot area (32 MiB - 1).
pub const OFFSET_MAX: u64 = (1 << OFFSET_BITS) - 1;
/// The largest table index per arena.
pub const INDEX_MAX: u32 = (1 << INDEX_BITS) - 1;

/// Arena reserved for `NULL_INDEX` and per-task `SLOT_INDEX` pointers.
pub const LOCAL_META_ARENA: u8 = 0;
/// First arena identifier assigned to an OS worker thread.
pub const FIRST_WORKER_ARENA: u8 = 1;
/// Last arena identifier assigned to an OS worker thread.
pub const MAX_WORKER_ARENA: u8 = ARENA_MAX - 1;
/// Arena identifier for promoted cross-task objects managed with atomic reference counts.
pub const SHARED_ARENA: u8 = ARENA_MAX;

/// The index of the null pointer. The null pointer is the all-zero word.
pub const NULL_INDEX: u32 = 0;
/// The index of the task's stack-slot area.
pub const SLOT_INDEX: u32 = 1;
/// The first index a heap object may have.
pub const FIRST_HEAP_INDEX: u32 = 2;

const GENERATION_SHIFT: u32 = OFFSET_BITS;
const INDEX_SHIFT: u32 = OFFSET_BITS + GENERATION_BITS;
const ARENA_SHIFT: u32 = OFFSET_BITS + GENERATION_BITS + INDEX_BITS;

/// A pointer from its arena, index, generation and offset.
///
/// The arena must fit in [`ARENA_BITS`] bits, the index in [`INDEX_BITS`] bits, and the offset
/// must be at most [`OFFSET_MAX`].
pub fn make_in(arena: u8, index: u32, generation: u8, offset: u32) -> u64 {
    debug_assert!(arena <= ARENA_MAX);
    debug_assert!(index <= INDEX_MAX);
    debug_assert!(u64::from(offset) <= OFFSET_MAX);
    (u64::from(arena) << ARENA_SHIFT)
        | (u64::from(index) << INDEX_SHIFT)
        | (u64::from(generation) << GENERATION_SHIFT)
        | u64::from(offset)
}

/// A pointer in [`LOCAL_META_ARENA`] from its index, generation and offset.
pub fn make(index: u32, generation: u8, offset: u32) -> u64 {
    make_in(LOCAL_META_ARENA, index, generation, offset)
}

/// The arena identifier of a pointer.
pub fn arena(pointer: u64) -> u8 {
    ((pointer >> ARENA_SHIFT) as u8) & ARENA_MAX
}

/// The table index of a pointer.
pub fn index(pointer: u64) -> u32 {
    ((pointer >> INDEX_SHIFT) as u32) & INDEX_MAX
}

/// The generation of a pointer.
pub fn generation(pointer: u64) -> u8 {
    (pointer >> GENERATION_SHIFT) as u8
}

/// The byte offset of a pointer within its object or the slot area.
pub fn offset(pointer: u64) -> u32 {
    (pointer & OFFSET_MAX) as u32
}

/// A pointer with the same arena, index and generation and a new offset, if the offset fits.
pub fn with_offset(pointer: u64, offset: u64) -> Option<u64> {
    (offset <= OFFSET_MAX).then(|| {
        make_in(
            arena(pointer),
            index(pointer),
            generation(pointer),
            offset as u32,
        )
    })
}

/// Whether a word is the null pointer.
#[inline]
pub fn is_null(pointer: u64) -> bool {
    pointer == 0
}

/// Whether a pointer names a task's stack-slot area.
#[inline]
pub fn is_slot(pointer: u64) -> bool {
    arena(pointer) == LOCAL_META_ARENA && index(pointer) == SLOT_INDEX
}

/// Whether a pointer names a promoted object in [`SHARED_ARENA`].
#[inline]
#[cfg_attr(not(test), allow(dead_code))]
pub fn is_shared(pointer: u64) -> bool {
    arena(pointer) == SHARED_ARENA
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fields_round_trip_at_their_limits() {
        assert_eq!(ARENA_BITS + INDEX_BITS + GENERATION_BITS + OFFSET_BITS, 64);
        let p = make_in(ARENA_MAX, INDEX_MAX, 255, OFFSET_MAX as u32);
        assert_eq!(arena(p), ARENA_MAX);
        assert_eq!(index(p), INDEX_MAX);
        assert_eq!(generation(p), 255);
        assert_eq!(offset(p), OFFSET_MAX as u32);
        assert_eq!(make(0, 0, 0), 0);
        assert!(is_null(0));
        assert!(!is_null(p));
        assert!(is_shared(p));
        assert!(!is_slot(p));
        assert_eq!(with_offset(p, OFFSET_MAX + 1), None);

        let slot_ptr = make(SLOT_INDEX, 7, 16);
        assert!(is_slot(slot_ptr));
        assert!(!is_shared(slot_ptr));
        assert_eq!(arena(slot_ptr), LOCAL_META_ARENA);
        assert_eq!(index(slot_ptr), SLOT_INDEX);
        assert_eq!(generation(slot_ptr), 7);
        assert_eq!(offset(slot_ptr), 16);

        let worker_ptr = make_in(FIRST_WORKER_ARENA, FIRST_HEAP_INDEX, 3, 0);
        assert_eq!(worker_ptr & 1, 0, "object pointers must keep LSB = 0");
        assert_eq!(arena(worker_ptr), FIRST_WORKER_ARENA);
        assert_eq!(index(worker_ptr), FIRST_HEAP_INDEX);
        assert_eq!(generation(worker_ptr), 3);
        assert_eq!(offset(worker_ptr), 0);
    }
}
