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
