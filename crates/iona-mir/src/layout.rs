//! The layout of a heap object, as the builder writes it and the VM reads it back. The definition
//! is in the bytecode format, where the VM's printer reads it: word 0 is the constructor's tag,
//! and field `k` is at `8 * (k + 1)`. A tag is the constructor's index in its data type.

pub use iona_bc::unit::{TAG_OFFSET, field_offset};
