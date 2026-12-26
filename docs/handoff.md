# Working agreement and handoff log

## How the work runs

Haiku subagents write and build. The supervisor reviews, decides design questions from the
Lean model and the implementation reference, and merges accepted work to `main`.

- **Escalation.** A stronger subagent, or the supervisor's own fix, is allowed but used
  sparingly. First look for the gap in the brief that made Haiku miss, and close it.
- **Changing the implementation reference.** Allowed with care. Strike through the original
  text (`~~old~~`) and put the new text right after it, and log the change below. A theoretical
  change with a small proof is proved in Lean (by Haiku). A practical change is tested, without
  pinning unstable internals.
- **Unsafe code.** Safe Rust first, then benchmark; `unsafe` only if that shows a problem.
- **How far.** Continue down the roadmap until the next step needs a commitment to surface
  syntax.

## At the stopping point

1. Write a syntax constraints document: what the semantics require of any surface syntax.
   Ownership should be as close to invisible as it can be made. No syntax is chosen.
2. Audit the compiler against the [architecture's rules](iona-architecture.md#rules), each of
   which answers an IsoRev failure: facts recomputed, data not passed along, and whether the
   result is clean, modular and easy to maintain.

## Changes to the implementation reference

- Branches and joins: a local one arm moved and another left owned is released once after the join, not dropped in each arm; the interpreter empties it when the match ends.
- Branches and joins: kills are replayed at their original times, not at the join time, and the cause is the latest kill.
- Branches and joins: a binding keeps the creation time of the reference it takes from its value.
- Provenance: a gone entry and each kill keep their span and kind (moved, dropped or written).
- Residue: the drops are a list of releases per match and per scope, not per arm.
- Speculation: a value consumed in only one arm is released when the match ends, not dropped in the other arm.
- Own table: `drops` is per match and per scope, not per arm.
- Interpreter, heap: pointers are generation-tagged: a 28-bit table index, an 8-bit generation and a 28-bit offset, defined in `pointer.rs`. Freeing bumps the index's generation, so a stale pointer faults; freed indices are reused first in, first out. Memory is bounded by peak live objects, not allocations. Objects over 2^28 - 1 bytes and more than 2^28 - 2 live objects are stops. A stale pointer is detected until its index has been reused 256 times. (The pointer and slab bullets are struck in the Heap section of `iona-implementation.md`.)
- Interpreter, drops: a drop function does not `free`; the VM frees the storage when it returns, and a drop that keeps a reference faults.
- Bytecode: `EXT` widens the `x` operand as `payload << width | low`, with sign extension for signed operands; one `EXT` at most, and only before an extensible operand.
- Bytecode: `FREE`, `RETAIN` and `RELEASE` name an object by its start; `FREE` needs a count of one.
- SIR: `release LOCAL` is a statement, for a local a match leaves maybe-full. The verifier tracks full, empty and maybe-full per place; a maybe-full place may only be released (`maybe-full` code). The match rule for places is the one in the verifier list: where arms differ, the place is maybe-full, not an error.
- SIR textual form: the implemented subset is in `iona-implementation.md` under SIR ("The implemented subset"). It has no `speculate`, closure, evidence or counted types yet.
- SIR: a write does not kill references (only a move, drop or release of a root does), so a view of one field and a write to a sibling field are both valid, and an edit through a reference leaves a second copy of it valid.
- SIR: a function may return a reference; its roots are the reference parameters named in an `of` clause, or all of them by default. A returned reference rooted in a local is rejected.
- SIR: a match on `Int` takes literal arms and a default arm last. The corpus uses it (`_` in `own_move_then_join_not_used` and others).
- MIR: a call in tail position becomes a MIR tail call (see "Building MIR from SIR" for the definition). A reference needs no release slot, since it owns nothing.
- MIR: locals are SSA, join parameters or stack slots by a planning pass (Building MIR from SIR). Heap types get generated `drop`, `copy` and `copy_into` functions with spine loops, and a moved field is nulled (Heap layout and generated glue).
- Stops: until hosts exist, a step budget is spent at calls, tail calls and backward jumps, and running out stops the run with `interrupted`.
- Bytecode: the assembly syntax is specified in a new subsection of "## Bytecode".
- MIR: the textual form has module-level declarations (`module`, `layout`, `intrinsic`, `entry`) and annotated results, and the entry block takes no parameters. These are struck and restated in the MIR grammar of `iona-implementation.md`.
- MIR: blocks have no span of their own, so an error about a block (unreachable, entry predecessor) points at the block's terminator.
- MIR: the verifier also rejects a slot-derived pointer that a function returns, not only one that a tail call or loop back-edge passes. The handoff note did not state it; it follows from the frame being gone after return.
- MIR: indirect and tail calls through a value are written with their signature after the arguments (`call %f(%a) : (i64) -> (i64)`), and the verifier checks arguments and results against it. The grammar is struck and restated in `iona-implementation.md`, MIR, Grammar.
- MIR: control flow must be reducible; an irreducible function is rejected (`irreducible`). Slot escape is exact and local: a slot-derived pointer is never returned, tail-passed or carried on a back edge, and a load is tainted only from a slot-derived address in a function that stores a tainted pointer. Frames over 256 registers are rejected (`frame`). All three are in "Checks the verifier makes".
- MIR: liveness is per value, not per block. A hull ends at the last loop in the definition's dominator subtree or the outermost loop containing the definition, so it covers loops laid out after a use. The bound is conservative, not exact.
- MIR: the bytecode unit's `interface_hash` is 0 and entries carry no atoms until linking and effect rows exist; intrinsic hashes are FNV-1a of the name and signature.

## Notes for later stages

- **10d, deep trees.** Dropping or copying a deep tree whose recursion goes through fields that are not the spine (the last field of its own type) uses VM frames in proportion to the depth, and can reach the stack limit. Lists are iterated along the spine and use constant frames; trees are not. A tree that deep needs an explicit stack in its glue, or a stack that grows, before the limit is hit.

- **10c, dangling slots.** A call that passes a reference to a local (or to anything in the
  caller's frame) must not be a tail call, and must not become a loop back-edge that reuses that
  slot. The VM does not detect every dangling slot pointer: it checks a slot pointer against the
  current top of the slot stack, so a pointer whose frame has returned is caught only while the
  slot area has not been reused.
- **10c, byte offsets and element width.** MIR memory offsets are bytes; bytecode indexes by
  element width. The emitter uses `PADD` when an offset is not a multiple of the width. `PADD`
  faults outside the offset range, which only a compiler bug can reach.
- **Tasks stage, reclamation.** Reclaiming a stopped task tree by marking through layout pointer
  maps is not implemented. The pointer maps are carried in the unit and are unused by the VM.
