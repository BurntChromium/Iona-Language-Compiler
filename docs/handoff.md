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

## Where the work stopped (2026-12-26)

Done and on `main`: roadmap 8, 9, 10 (10a to 10e), 10g; the one-shot closure model; a buffer
core model (part of 7a); the [architecture audit](audit.md) and its fixes; the
[syntax constraints](syntax-constraints.md). Programs in the textual core form are
ownership-checked, compiled through SIR and MIR to bytecode and run on the VM with a leak
check. The ownership checker agrees with the Lean oracle on 20,000 generated programs.

Audit result: the IsoRev failures had started to reappear (intrinsics matched by name, facts
derived twice, two quadratic paths, two ways to reach "compiler bug" from a valid program).
Those are fixed. Left open: operator semantics are written both in the VM and beside the
emitter (finding 12), and a parallel move is quadratic but bounded by 256 registers (14).

Not done, and why:
- **10f** waits for the closure answer below.
- **11** needs a decision first: the VM has one heap and one thread, so parallel execution
  means redesigning the heap (locks per object, per-task heaps with transfer, or `unsafe`).
  Buffers are also not built in the compiler.
- **12** depends on what users annotate and how use modes are inferred, which is where the
  syntax commitment starts.
- **7a** remains: core paths, sums returned from calls, non-integer elements.

## Waiting for the user

- **How use modes are inferred** ([syntax constraints](syntax-constraints.md)): the first
  thing syntax design needs.
- **Parallel execution (roadmap 11).** Is it wanted before the front end, and what heap design?
  The supervisor's suggestion is to leave it until after syntax: nothing else depends on it.
- **Closures passed to functions (roadmap 10f).** When a function such as `map` calls a
  closure it cannot see into, what may it assume about the closure's captured references?
  - *Assume the worst*: they may alias its reference parameters. No annotations and nothing
    new to prove beyond many parameters, but calling the closure ends the function's references
    into its own arguments, so mapping over a list by reference is rejected.
  - *Assume they are separate, and check that at each call site* (the specification's open
    "inferred separateness"). Far more programs are accepted and users write nothing. It needs
    a fixed point over recursive functions, a representation that is not quadratic, a proof,
    and errors about a requirement the user never wrote.

  The second fits "ownership should be invisible", and is the supervisor's suggestion. Closures
  wait for this answer.
- **Recursive types are owned.** A recursive data type such as a list cannot be copied
  implicitly. Allowing an automatic deep copy later would only accept more programs; it would
  make ownership less visible and hide an allocation.

## Changes to the implementation reference

- Frame size: the front end decides it. A function's parameters and the widest argument list of its calls must fit beside four scratch registers in 256 registers; the reader reports the overflow as the `frame` diagnostic at the function or the call. The verifier used to count the parameters twice, so 126 parameters were rejected as a bug; it now uses the same rule. A zero-argument tail call named a base register outside its frame, now fixed. The limits are defined once, in `iona-base/src/limits.rs` (audit 2).
- SIR data types carry their tag flag as a column, sealed once when the type is defined (`Module::seal_data`); `is_tag_type` reads it and the verifier checks it. Match distinctness in `is_flat` uses hash sets, so a match of N arms costs N, not N squared (audit 3, 4).
- The heap object layout (tag at word 0, field `k` at `8 * (k + 1)`) is `iona_mir::layout`; the builder, the glue and the driver's renderer read it from there. A stop's surface name comes from an exhaustive match on `StopCode`, and a constructor for a tag is `ctors[tag]`, checked (audit 5, 6).
- Match routes and tail positions are each decided once. The reader records each match's route in `Body::flat` (`decide_routes`), and SIR lowering reads it; the flat lowering's shape errors are now compiler bugs, since the route already excluded them. Tail positions are a column on each SIR function, sealed by `Module::seal` (`iona-sir/src/tail.rs`); the MIR builder reads it and no longer re-derives it (audit 7, 8).
- Reference types nest without recursion in SIR lowering, so a type of any depth lowers (audit 2).
- The benchmark and the driver share one read and check (`pipeline::read_and_check`). A form that passes every check and cannot be lowered is a compiler bug (exit 101): diagnostics have only user errors and bugs. Stage names are printed once, by the pipeline (audit 13, 16).
- Tests that pinned the verifier's problem variants or a body's node count assert the observable result instead (audit 15).
- The check's crate comment states the residue it writes back; the workspace table lists the crates that exist; the docs say no crate contains `unsafe` code, and the shared interner is marked as not implemented (audit D1, D4, D5).
- Intrinsics: the set the compiler implements is one closed table (`iona-core/src/intrinsic.rs`), checked by the reader. A wrong name, arity or type is a user diagnostic, not a compiler bug; the MIR builder selects each operation by its primitive id. This is the audit's finding 1 (`docs/audit.md`).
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

- Capabilities: decided once, on the core, from the declaration. Recursive data types are owned (for the user to confirm: recursive types are owned; allowing implicit deep copy later would only accept more programs). A non-recursive type is the meet over its fields, plain when all are plain; a type containing an owned type is owned. Own's copy rule reads the flag, lowering carries it to the SIR `owned` flag, and the SIR verifier only checks that the flag agrees with the capability. Corpus effect: `long_list_copy.core` now expects `not-copyable` (copying a recursive list); `long_list_drop.core` is the move-only version. The property generator's types (`Point`, `Opt`) are not recursive, so no generated shape changed acceptance.
- Own residue: `drops` per match, `scope_drops` per scope (with the function's parameters at its end), `assigns_full` (an assignment into a held value is a replacement and a drop of the old value), `node_roots` for every reference-valued node and binder, and `returns`. Lowering reads these; it computes no roots or drops of its own.
- Own scope end: a local a scope ends is unbound from then on, recorded as a change, so the join of a match's arms does not drop a binder that a nested let declared.
- Own origin cap: origins merge per root into the lowest common ancestor, grouped in one sort; past eight roots everything merges into the summary every kill reaches. The checker rejects more than it must there (corpus: `join_origins_past_cap_write.core`).
- Own recursive types: a step whose type repeats on the path is now a summary at its own node, not at its parent (`Store::extend`). Before, a list's tail covered its head, so `inc` (assign the head, then recurse on the tail, or the reverse) was rejected with use-after-kill. The summary covers the place and all below it; nothing is extended past it, so the trie stays finite. No implementation text stated the parent rule (only the code comment did), so nothing is struck; the new rule is in [Recursive types in the trie](iona-implementation.md#recursive-types-in-the-trie). Corpus: `list_map_recurse_first.core`, `list_map_assign_first.core`, `tree_update_both_subtrees.core`, `list_tail_write_kills_below.core`, `list_head_survives_tail_write.core`, `join_fields_at_cap_write_below.core`. Mutations: a summary that ignores its own node's writes is caught by `list_tail_write_kills_below.core`; a summary that ignores kills below it is caught by `join_fields_at_cap_write_below.core`.
- Own write into a moved local's field: `Dead(None)` is set only after a diagnostic for the local, so the silent arm of `assign` is only reached in a rejected program. Probes `join_arm_move_then_field_write.core` (moved in one arm, written after the match) and a direct move both report use-after-move.
- Own calls: a call whose callee's contract has no origins yet gives a reference with no origins, not an error; a recursive component's contracts grow from there (`recursive_component` in the bench).
- Lowering: one forward pass per function. A tail-position node writes `_0` directly, so a call there is a tail call. A copy reads the referent of a reference, as a view does; a move takes the reference. A moved reference matched by reference is released after the match. Each operand read is taken where it is evaluated, so a later operand's effects do not change it.
- SIR verifier: arms record only the locals they change (linear in the size of a deep nest); flat roots are cached per local and sorted for a search.
- Patterns: a match that is not a single switch on tags or integers lowers as a chain. Each arm opens a block (`block`), its pattern is walked with views to test (a failed test is `exit` to the block) and then in the match's mode to bind, and its body is emitted once. A `let` with a constructor pattern walks a temporary the same way; the reader accepts it only for a type with one constructor.
- SIR: labelled blocks (`block LABEL { ... }`) and `exit LABEL;`; a data match may end in a `_` arm that takes the constructors no other arm names. The parser, printer, verifier and `sir_property` interpreter know both.
- Reader: exhaustiveness is decided on the core, once per body (`reader/exhaust.rs`). Its diagnostics are `non-exhaustive-match`, `refutable-let` and `match-too-complex`; an inexhaustive match is no longer a fault (`match_not_exhaustive.core`).
- MIR: an exit is a jump to its block's join, made by the first path that reaches it. Tail position follows exits to a block that ends the function, so a recursive call inside a chain's arm is still a tail call (`match_nested_tail_call_is_constant_stack.core`).
- SIR verifier, pattern chains: a block tracks the locals it changed, and a join leaves out locals whose region closed. Before, a chain's arms carried each other's temporaries, and the verifier was quadratic in the arms (`wide-nested-arms` in the bench).
- Own: unchanged. The adversarial cases from the roadmap (a write through the scrutinee two constructors deep, a by-move sibling dropped once, a binder catch-all whose view a move kills, a literal arm before a binder arm) are corpus programs that Own already rejects or accepts correctly.
- MIR tail calls: a plain release (of a local holding no heap value) after the result does not stop a tail call; statements after a tail call on the same path are skipped.
- Bytecode: the function record's slot count is 32 bits (it was 16, and a function with 65536 slots wrapped to zero). This changes the unit format.
- Interpreter: `iona-eval` was deleted after the differential run: 20000 generated programs and the corpus. Of the 20000, 12313 were accepted, and all ran to a value on both engines; 7687 were rejected. The corpus agreed except `tail_loop_million.core`, which the interpreter cannot run (no tail calls, so it stops at its frame limit) and the VM runs in constant frames. No corpus expectation was changed to make the VM pass.
- Stops: `iona run` exits 0 with the value, 2 with a stop (named by its surface name, `stack-depth-exceeded` for the VM's `stack-exhausted`), and 101 for a fault or a compiler bug.
- Leak check: applied only to runs that return; a stopped or faulted run may leave objects, which the VM does not reclaim yet.
- Bench: the run phase is the VM, with lowering and whole-pipeline phases; every phase passes the scaling check at ratio 20.

- **10a/10e, known gaps.** Own accepts a write into a field of a local that is already moved (`Dead(None)`); the lowering does not yet handle nested or refutable `let` patterns, constructor and literal patterns in a `let`, a catch-all arm of a data match, or a match on a reference that is not a place; the VM does not reclaim the objects of a stopped run; rendering uses the SIR module's types rather than the unit's type descriptors.
- **Precision of the origin summary.** Past eight roots a write to any local kills every live reference (`join_origins_past_cap_write.core`). Keeping root identity past the cap would need a different summary, and is the next thing to measure if it matters.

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
- **Precision, recursive types.** A write through a reference summarized at a recursion point
  ends that reference too: Own cannot tell it from a deeper one at the same node. It is sound
  and rejects some programs that would be safe.
