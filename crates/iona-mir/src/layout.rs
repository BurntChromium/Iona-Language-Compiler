//! The layout of a heap object, as the builder writes it and the driver reads it back: word 0 is
//! the constructor's tag, and field `k` is the word after the tag's, at `8 * (k + 1)`. A tag is
//! the constructor's index in its data type.

/// The byte offset of the tag word.
pub const TAG_OFFSET: u32 = 0;

/// The byte offset of field `index` in a heap object.
pub fn field_offset(index: usize) -> u32 {
    8 * (index as u32 + 1)
}
