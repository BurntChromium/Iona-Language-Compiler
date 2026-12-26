//! Pointers: a 64-bit word holding a 32-bit handle and a 32-bit byte offset.
//!
//! Handle 0 is the null pointer and handle 1 is the task's stack-slot area. Every heap object
//! has a handle of two or more. A pointer is checked at each access, so a word that was never a
//! pointer, or a pointer whose object is gone, faults instead of reading memory.

/// The handle of the null pointer.
pub const NULL_HANDLE: u32 = 0;
/// The handle of the stack-slot area of the task.
pub const SLOT_HANDLE: u32 = 1;
/// The first handle given to a heap object.
pub const FIRST_HEAP_HANDLE: u32 = 2;

/// A pointer from its handle and offset.
pub fn make(handle: u32, offset: u32) -> u64 {
    (u64::from(handle) << 32) | u64::from(offset)
}

/// The handle of a pointer.
pub fn handle(pointer: u64) -> u32 {
    (pointer >> 32) as u32
}

/// The byte offset of a pointer within its object or the slot area.
pub fn offset(pointer: u64) -> u32 {
    pointer as u32
}
