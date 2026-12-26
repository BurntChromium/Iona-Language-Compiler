//! The back end's limits that a program can reach. Each is defined here once. The front end
//! checks a program against them and reports an overflow as a user diagnostic at the source span,
//! so the back end is never asked to build a frame that does not fit.

/// The registers in a frame. A register operand is one byte, so a frame has at most 256.
pub const FRAME_REGISTERS: usize = 256;

/// The scratch registers the emitter keeps above a function's parameters.
pub const SCRATCH_REGISTERS: usize = 4;

/// The most parameters a function may have: its frame holds the parameters, the scratch
/// registers and at least one result.
pub const MAX_PARAMS: usize = FRAME_REGISTERS - SCRATCH_REGISTERS - 1;

/// Whether a function with `params` parameters has room for a call window of `width` registers
/// (the widest argument list of its calls, intrinsics, tail calls and returns). A function
/// always has room for its one result, so a width below one counts as one.
pub fn frame_fits(params: usize, width: usize) -> bool {
    params + SCRATCH_REGISTERS + width.max(1) <= FRAME_REGISTERS
}

/// The deepest nesting of the surface syntax: parentheses, blocks, lambdas, matches, unary
/// operators and types, each counted once per level. The parser reports deeper input as
/// `nesting-too-deep` rather than growing the Rust stack.
pub const MAX_SYNTAX_NESTING: usize = 256;

/// The deepest nesting of constructor patterns: the top pattern of an arm or a `let` is one
/// level, and each constructor inside it adds one. The core reader reports a deeper pattern as
/// `match-too-complex`, whether or not the match has a catch-all arm, so the later passes can
/// recurse over patterns within the Rust stack.
pub const MAX_PATTERN_DEPTH: usize = 256;
