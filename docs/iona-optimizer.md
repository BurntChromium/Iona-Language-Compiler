# Iona optimizer and hints (design, for approval)

Covers roadmap item 17a and what it owes to 16 (effects), 17 (termination), 27 (`Secret[T]`) and
the later native back end. Nothing here is built.

**(V)** marks a claim checked in this repository's code or docs, by running the compiler, or in
the cited source. **(M)** marks a claim from memory. Everything else is a proposal.

## Before any optimizer: a defect worth 1.4x to 3.5x

**Fixed since** (findings 1 and 7). The recorded benchmark run has the new times.

`Own` records every local still held at a scope's end, `Int`s included. Build MIR then gives each
such local a stack slot and a run-time "still full" flag, although dropping an `Int` does nothing.
References are already exempt in `plan` and `release` (`crates/iona-mir/src/build/func.rs`);
integers and tags are not. **(V)**

I extended that exemption to every type that is not a heap object, in a scratch copy (two
conditions changed). The `iona` and `iona-mir` tests still pass. Medians of five whole-process runs,
with the same results: **(V)**

| Program | Before | After | Speedup |
| --- | --- | --- | --- |
| fib | 2.13 s | 0.61 s | 3.5x |
| list | 2.44 s | 1.13 s | 2.2x |
| tree | 0.93 s | 0.46 s | 2.0x |
| expr | 0.41 s | 0.25 s | 1.6x |
| mergesort | 3.22 s | 2.09 s | 1.5x |
| nbody | 3.97 s | 2.89 s | 1.4x |

This is a lowering fix, not a pass. Do it first, or every pass will be measured against an inflated
baseline.

## Decisions for you

Since this was written:

- **Decided (5):** one `@hint[…]` list, not a name for each hint, and so no `@check[…]` form.
- **Decided (6):** `Cold` is named `UncommonBranch`, on branches only for now.
- **Decided (8):** option A.
- **Recommended instead of (7):** no annotation. A recursive call written in last position that
  cannot be a tail call gets a warning that says why. Tail calls within a recursive group are
  already guaranteed.

### 1. What may an optimization change?

Results and host effects are obviously fixed. The open part is stops (out of memory, stack or
budget), since removing an allocation can remove a stop.

- **A. Stops are exact.** No allocation can be removed and little can be inlined.
- **B. The optimized run may go further (recommended).** It performs the same host effects in the
  same order and returns the same value. Where the unoptimized run stops, it may stop later or not
  at all. So a pass may remove or delay an allocation, but never move one ahead of a host effect.
- **C. Stops are unconstrained.** A stop could hide output that the unoptimized run printed.

B has one exception: inlining makes frames larger, so a deep recursion may reach the register or
slot limit earlier. The inliner bounds the growth. Counters such as `--stats` are not part of a
program's meaning.

### 2. Levels and defaults

- **A. Three levels (recommended).** `0`: no passes. `1`: the cheap passes. `2`: level 1 plus larger
  inlining budgets and anything measured to be slow to compile. `run`, `test` and the REPL use 1;
  release builds use 2.
- **B. On or off.** Simpler, but the first slow pass would hurt the REPL.

Guaranteed tail calls are not a pass and happen at every level. Compile-time evaluation always uses
one fixed level: it runs under a step budget, and calls and backward jumps spend it **(V)**, so
otherwise the level could decide whether a program compiles.

### 3. May any pass run on SIR?

The architecture leaves this open. **(V)**

- **A. MIR only.** MIR no longer knows which pointer is an owner **(V)**, so turning copies into moves
  or references would have to rediscover ownership there.
- **B. Ownership passes on SIR, everything else on MIR (recommended).** SIR already spells out each
  copy, move, drop and reference root, and has a verifier for them.

### 4. Build most of 17a earlier?

17a comes after 16 and 17, but only removing, merging or moving *calls* needs those
([build order](#build-order)). I recommend building steps 0 to 6 as soon as you like, and the rest
after 16 and 17. The first pass should be one the roadmap does not list: promoting stack slots to
values. The other passes see little until locals are out of memory.

### 5. Hint syntax

`@` is unused: the lexer rejects it today. **(V)**

| Option | Example | For | Against |
| --- | --- | --- | --- |
| **A. `@hint[…]` (recommended)** | `@hint[NoInline] fn f …` | Your sketch. One new form, and the word says it does not change meaning | Longer |
| B. A name each | `@no_inline fn f …` | Short | Hints share one namespace with every future attribute |
| C. A word, like `lang "bool"` | `hint NoInline fn f …` | No new token | Inside an expression, `hint x` is already a function call |

Grammar for A, with two places to attach:

```ebnf
hint = "@" "hint" "[" UPPER { "," UPPER } "]" ;
item = { hint SEP? } [ "lang" STRING ] [ "pub" [ "opaque" ] ] decl | impl | tests ;
expr = [ hint SEP? ] pipe [ ":=" pipe ] ;
```

I checked this against the grammar. **(V)**

- The parser sees `@` first, which its single forward pass needs.
- `@` never follows a value, so it cannot be confused with type arguments or the planned `v[i]`.
- A newline after `]` is a separator today, hence the `SEP?`.
- A hint covers the whole expression after it. Inside an operand it needs parentheses:
  `1 + (@hint[Inline] f x)`.
- A doc comment goes above the hint, because docs attach to the next token.

### 6. Which hints?

| Your list | Recommendation |
| --- | --- |
| `NoOptimize` | Keep, on functions, as a **guarantee** |
| `BlackBox` | Make it an ordinary function, `hint.black_box x`, as a **guarantee** |
| `OptimizeForSpeed`, `OptimizeForSize` | Keep as **requests** on functions, once two passes have a size trade-off. A package-wide choice belongs in the manifest |
| `BranchUncommon` | Keep as a **request**, named `Cold`, on an expression or a function |
| Inlining | Add `NoInline` (**guarantee**) and `Inline` (**request**) |
| Types | None yet: no pass would read one |

Left out: `Likely` (mark the other arms `Cold`), `Unpredictable` (useful only in native code), and
any "assume this is true" hint, since a wrong one would break a total language.

### 7. A checked tail call: `@check[TailCall]`

Loops are tail calls, so losing one silently turns a loop into stack growth. This program runs out
of stack today, because `q` belongs to the frame the call would replace: **(V)**

```
fn loopy (n : Int) (p : view P) -> Int = if n == 0 { p.x } else {
  let q = P { x = n, y = 1 }
  loopy (n - 1) q
}
```

Refusing the tail call is correct; saying nothing is the problem. I recommend `@check[TailCall]` on a
call, which is a compile error, with the reason, when the call cannot be a tail call. It has its own
word because it can reject a program and a hint cannot. The alternative is a warning on every lost
tail call in a recursive group, which needs no syntax but also fires on harmless recursion.

### 8. How strong is the `Secret[T]` promise?

- **A. Compiler promise everywhere, timing promise on native only (recommended).** No Iona pass adds a
  secret-dependent branch or removes a wipe, on either back end. Constant *time* is claimed only for
  native code, where we choose the instructions.
- **B. Claim constant time on the VM too.** The VM is Rust compiled by LLVM, and Rust's own
  documentation says no mechanism in the language gives that guarantee
  ([`black_box`](https://doc.rust-lang.org/nightly/std/hint/fn.black_box.html)) **(V)**.

## Framework

### Pass registry

A closed enum `PassId` and one static table. The pass manager, the command line, the cache key and
the benchmarks all read that table.

| Field | Meaning |
| --- | --- |
| `id`, `name`, `version` | Bump the version whenever the pass's output can change |
| `ir`, `scope` | SIR or MIR; one function, or one recursive group of instances |
| `needs` | Analyses: control flow, loops, use counts, callee summaries |
| `preserves` | Analyses still valid if the pass changed something; every other one is discarded |
| `level`, `enabled`, `note` | The first level that runs it, and the measurement behind disabling it |

A pass reports whether it changed anything. The manager computes an analysis when it is first
needed and keeps it until a pass invalidates it. `Cfg`, which holds dominators and loops, is already
built once and shared by the verifier and the emitter **(V)**; it becomes the first managed analysis.

### Order

One fixed list per level, with no repetition until nothing changes. Groups of instances are
processed callees first, so the inliner sees optimized callees, as the task graph already plans.
**(V)**

1. SIR: copies to moves, then read-only copies to references.
2. MIR: promote slots; simplify (constants, copies, dead branches).
3. MIR: self tail calls to loops; inline; simplify once more.
4. MIR: common subexpressions; loop-invariant motion; dead code.

### Verification

- Debug builds and tests verify after every pass, and recompute each analysis a pass claimed to
  preserve and compare. Release builds verify the first and last MIR; `--verify-passes` turns the
  rest on.
- This needs a per-function MIR verifier entry point. Today `verify` takes the whole module. **(V)**
- **The MIR verifier does not check ownership**, so a pass that frees twice or forgets a free passes
  it. The VM faults on a double free and reports leaks at exit **(V)**, but native code will do
  neither. So passes follow one rule: *allocations, frees, retains, releases and calls that consume a
  value are only touched by a named, argued rewrite, never by a general "unused" or "equal" rule.*

### Settings, caching and determinism

- `--opt=0|1|2`, then `--pass=-licm` or `--pass=+licm` to adjust. `--pass-limit=N` stops after N
  changes, to find a faulty pass by bisection.
- Settings resolve to one canonical text: the level, the enabled passes with versions, and the
  budgets. That text joins the back-end cache key as its "back-end options". Hints are part of the SIR
  body, so the body's hash already covers them. Summaries read from callees join the entry's list of
  inputs, beside inlined bodies.
- Budgets count instructions, never time. Passes walk arrays, and never iterate a hash map.

### Benchmarks

- `run.py` records a hard-coded `IONA_OPTIMIZATIONS = "none"` **(V)**. It should store the canonical
  text printed by the compiler.
- `run.py --ablate` runs each program with all passes, with none, and with each pass removed in turn.
  The settings are per run today **(V)**, so this needs a new table: program, settings, time,
  allocations, code size.
- Add a count of executed VM instructions to `--stats`. It is exact, so it shows gains smaller than
  timing noise. It is a benchmark figure, never a test expectation.

## Facts and who computes them

| Fact | Computed once by | Carried as | Today |
| --- | --- | --- | --- |
| Host effects | Infer (16) | Row, made concrete by monomorphization, then the MIR call class | Not built |
| Reads and writes through parameters | Own, in its contract | MIR call class | Computed, but not kept past Own **(V)** |
| Allocates, frees, returns a new object | Build MIR, per recursive group | MIR call class | Not built |
| Termination | Terminate (17) | Nothing: every accepted function terminates | Assumed |
| What a reference may point to | Own | SIR roots, then the MIR alias class | Roots reach SIR; every MIR class is empty **(V)** |
| Uniqueness | Own | An owned root is its own alias class | As above |
| Constants | The simplify pass | Rewritten into the code | Not built |
| Operator results | `iona_bc::eval` | Called by the folder, never restated | Built, for the VM **(V)** |
| Hints | The parser, checked in Resolve | Columns on core, SIR and MIR | Not built |

Three gaps in MIR to close first:

1. **Alias classes are names with no stated relation between them.** Give each function a list of its
   disjoint parameter pairs. An owned local is disjoint from everything else, and an unknown root
   aliases everything.
2. **`pure / reads / writes / host` cannot say "allocates" or "consumes".** Take a function that
   builds a list from an `Int`. It touches no caller path, so it looks pure, yet merging two calls
   would give one list two owners. The class needs *allocates*, *consumes* and *opaque* (for
   `black_box`).
3. **Intrinsics have no class at all** **(V)**. Put it in the intrinsic table.

Until a class is known it must be the most conservative one. Today that is `writes(heap)` **(V)**;
once host operations exist, it must be `host`.

### What linear types make easier than in LLVM

- **No undefined behavior.** Division by zero, shifts and overflow are defined **(V)**, so scalar
  arithmetic can be moved anywhere. LLVM must prove a divisor is nonzero first.
- **Lifetimes are explicit.** Two owned roots never overlap, and there is one place where each dies.
  LLVM has to infer both.
- **Calls are described.** Rows and contracts say what a call touches, nothing unwinds, and everything
  terminates.

What is **not** easier: edit references are not exclusive, so two reference parameters may be the
same place unless declared `disjoint`. I confirmed this with one record passed as both `edit` and
`view` **(V)**. Rust's `noalias` assumption would be wrong here.

## The passes

"Now" means it needs neither 16 nor 17. Every bound is in function size.

| # | Pass | When | Bound |
| --- | --- | --- | --- |
| 1 | Slot promotion | Now | Linear plus added block parameters, which are capped |
| 2 | Simplify: constants, copies, dead branches | Now | Linear: each value changes state at most twice |
| 3 | Dead code | Now; calls after 16 and 17 | Linear |
| 4 | Self tail call to loop | Now | Linear |
| 5 | Inlining | Now | Linear: callee size and total growth are capped |
| 6 | Last copy to move (SIR) | Now | Linear in uses and roots (at most 8 per reference) |
| 7 | Common subexpressions | Scalars now; loads after alias classes; calls after 16 | Expected linear, one hash lookup each |
| 8 | Loop-invariant motion | Scalars now; loads after alias classes; calls after 16 and 17 | Near linear, using the loop tree |
| 9 | Read-only copy to reference (SIR) | After alias classes | Linear per recursive group |

What can go wrong in each, in Iona specifically:

**1. Slot promotion.** Only for slots whose address is used by nothing but loads and stores. Inside
`speculate`, an abort restores slot memory but not promoted values. The planned log call takes the
slot's address **(V)**, so those slots are excluded automatically. That must stay true.

**2. Simplify.**
- Fold through `iona_bc::eval` only.
- No algebraic float rules: `x + 0.0` is not `x` for `-0.0`.
- Do not fold an operation whose result is NaN. Its bits are visible through `float_bits`, and Rust
  does not fix them **(M)**.
- Leave branches to `unreachable` alone. Reaching one is a fault that reports a compiler bug.
- Never thread a jump into a loop, since the verifier rejects loops with two entries. **(V)**

**3. Dead code.** An unused allocation goes only together with its stores and its free. An unused call
goes only if it is pure, terminates, returns no owned value and consumes none. Otherwise its
arguments would leak.

**4. Self tail call to loop.** The old entry block becomes the loop header under a new entry, since an
entry may not be jumped to **(V)**. The flags it clears are then cleared on every iteration. On a
hand-written `list` this saved a further 14% beyond removing slots. **(V)**

**5. Inlining.** It keeps every effect, so it needs no facts about them.
- Never inline within a recursive group.
- A callee's `tail` becomes a call plus a return, unless the call site is itself a tail call.
- Check the 256-register frame rule first. The front end guarantees it only for source functions.
  **(V)**
- Rename the callee's alias classes to those of the arguments.
- Inline only a logged instance into logged code.
- Record "inlined at" on spans, so a stop still names the right source line.

**6. Last copy to move.** Today a record of two `Int`s passed at its last use is copied, then the
original is dropped **(V)**. "Last use" must include uses of references rooted in the value.

**7. Common subexpressions.** Never merge anything that returns an owned value. The first version
forgets all loads at a join, which keeps it linear. Merging calls needs 16 but not 17: if the first
call returned, the second would too.

**8. Loop-invariant motion.** Hoist a load only if every path through the loop performs it. Reading a
`Cons` field from a `Nil` is out of bounds, because each constructor has its own size **(V)**. Hoist a
call under the same condition: even one that terminates may be slow. Never hoist an allocation or a
call past a host effect. `ptr.add` is not freely movable, because the VM faults when the offset
leaves its range **(V)**.

**9. Read-only copy to reference.** The callee gets a version that takes a reference, and the caller
drops the value afterwards. That drop would follow the call, so never do this at a tail call. It also
keeps the value alive longer, so measure peak memory. Sharing a boxed value instead would need
reference counting for it, so leave that until the counted types exist.

**Sessions.** Every session operation is ordered with respect to the others and to host effects. A
sent value belongs to the peer, so no load of it may move below the send.

**Reuse and speculation.** Any later pass that adds a store to an existing object, such as reusing a
freed cell, must skip logged instances, or an abort will not undo it.

### Build order

| Step | Work | Needs |
| --- | --- | --- |
| 0 | The scalar release fix; real entry points ([findings](#findings)); one shared "operands of an instruction" | — |
| 1 | Registry, settings, per-function verification, differential tests | — |
| 2 | Slot promotion, simplify, dead code | 1 |
| 3 | Self tail calls to loops | 2 |
| 4 | Inlining, with `Inline`, `NoInline`, `NoOptimize`, `black_box` | 2 |
| 5 | Last copy to move | 1 |
| 6 | Scalar common subexpressions and loop-invariant motion | 2, 3 |
| 7 | Alias classes from Own; loads in 6; read-only copies | Own's residue |
| 8 | Merge calls; then remove and hoist them | 16; then 17 |
| 9 | `Cold`, `Speed`, `Size` | 4; most useful with native code |

### Later memory passes

These build on the same ownership and capability facts, mostly in MIR (except TRMC, which is
better on SIR while constructors are still explicit). They pair with the existing
[per-worker arenas](iona-implementation.md#heap).

- **Unconditional reuse and drop-to-reuse fusion (MIR).** Extends Perceus
  (Reinking et al., PLDI 2021) and FP² (Lorenzen et al., ICFP 2023): because owned values
  without `Frozen` are statically unique, a `free` followed by a same-size allocation reuses the
  storage unconditionally (no `rc == 1` branch or fallback allocation). Inside loops, fuse
  `free` + `alloc` into in-place overwrite (and reset `Buf`/`Vec` length instead of dropping and
  reallocating). Skips `speculate`-logged instances (see *Reuse and speculation* above).
- **Tail recursion modulo context / TRMC (SIR).** Generalizes tail-recursion-modulo-cons using
  data structures with holes (Leijen & Lorenzen, POPL 2023 / JFP 2024), turning `map`, `filter`,
  and tree builders into constant-stack loops that pair directly with unconditional reuse.
- **Scratch bump arenas and cold-point free draining (MIR + runtime).** For pure memory-only
  drops (no strict fields, no host effects), deallocation timing is unobservable — unlike Rust's
  arbitrary `Drop`. Short-lived, non-escaping loop or task-turn temporaries can use a
  worker-local scratch bump arena reset in O(1) at a cold point (Tofte & Talpin, I&C 1997;
  request-private isolation as in Iso, Qiu & Blackburn, PLDI 2025, without Iso's write barrier
  since `spawn`/`Chan` sendability is static). Remaining pure `free`s in hot loops can sink to
  a cold block or a small deferred free buffer drained outside the loop, avoiding MLKit-style
  region bloat for long-lived values (complemented by ASAP-style exact `free`s; Proust,
  Cambridge TR-908, 2017).
- **Non-atomic → atomic RC promotion for `Frozen[T]` (MIR + runtime).** Following Lean 4's
  thread-partitioned RC (*Counting Immutable Beans*, Ullrich & de Moura, IFL 2019), a `Frozen`
  value uses non-atomic reference counts while worker-local and promotes to atomic RC only when
  it crosses a static `spawn`/`Chan` boundary.
- **Stack-tag / heap-shape verification (future native back end).** Linear-logic stack tags and
  heap-shape contracts (Jia et al., LICS 2005; Jia & Walker, GPCE 2006) are a natural fit for
  certifying slot promotion (pass 1) and in-place reuse in typed assembly.

## Hints in detail

| Hint | Attaches to | Meaning | Reliable? |
| --- | --- | --- | --- |
| `NoOptimize` | Function | No pass changes its body, it is never inlined, and callers use only its signature and summary | Yes |
| `NoInline` | Function | Never inlined; its body is still optimized | Yes |
| `Inline` | Function, call | Ignore the size budget; correctness limits still apply | No |
| `Cold` | Expression, function | Code that must evaluate it is laid out last and not inlined into | No |
| `Speed`, `Size` | Function | Chooses the inlining and later unrolling budgets | No |
| `hint.black_box x` | Ordinary call | `x` is computed, the result is unknown, and the call is never removed, merged or reordered with another `black_box` or a host effect | Yes, but not for security |

- `NoOptimize` does not stop a caller from deleting an unused pure call. Use `black_box` for that.
- A function that calls `black_box` is itself *opaque*, so its callers cannot delete it. That lives in
  the MIR call class and not in the user's effect row, so timing a pure function does not change its
  type.

**Through the IRs.** The set is closed. Names become an enum in Resolve, then columns on the core
function or node, the SIR function or statement, and the MIR function, block or call.

**With monomorphization and inlining.** Every instance inherits its function's hints. Inlined code
follows the caller's `Speed` or `Size`, and its cold blocks stay cold. `NoInline` and `NoOptimize`
keep a public function's body out of the code interface unless it is generic.

**Diagnostics.**

| Case | Result |
| --- | --- |
| Unknown name, wrong place, or a contradiction such as `Inline, NoInline` | Error, with a suggestion |
| Cannot have an effect: `Inline` on a recursive function; `Size` with `NoOptimize`; a repeat | Warning |
| `Inline` refused by a limit | A line in `iona build --opt-report`, never a diagnostic |

The last row follows from architecture rule 6: user diagnostics come from the front end **(V)**. It
also means warnings never depend on the optimization level.

`@check[TailCall]` meets the same rule. Tail calls are decided while lowering to SIR **(V)**, too late
for a user error. Move the decision into Own, which has the references, modes and recursive groups,
and let lowering read it.

### What others do

| Language | Copy | Avoid |
| --- | --- | --- |
| Rust | `cold_path()` marks a path, not a condition: stable, while `likely` and `unlikely` still are not in 1.100.1 **(V)**. Misplaced `inline` is an error **(V)** | Unclear semantics. `#[optimize(size\|speed\|none)]` became stable in [1.101](https://github.com/rust-lang/rust/issues/167162), on 24 December 2026 **(V)**. Yet the team is [still settling its meaning](https://github.com/rust-lang/rust/issues/166079): `none` is read as "no request", not "do not optimize", and does not imply "do not inline" **(V)** |
| Zig 0.17 | `@branchHint` inside the branch; the enum documents each value. Forced inlining is a compile error when impossible **(V)** | Five branch weights: more than our passes can use |
| C and C++ | Clang's `musttail` rejects a call that cannot be a tail call **(V)** | Clang 18 and GCC 13 only warn on unknown or conflicting attributes, then ignore them **(V)** |
| OCaml | `[@inlined]` and `[@tailcall]` [warn when not honored](https://ocaml.org/manual/5.3/attributes.html) **(V)** | A forum report says the same code warns or not depending on which optimizer the compiler was built with |
| Swift | [`@inline(always)`](https://github.com/swiftlang/swift-evolution/blob/main/proposals/0496-inline-always.md) limits its promise to direct calls, and rejects cycles **(V)** | — |
| Koka | `fip` checks that a function works in place without allocating **(V)**. A good later `@check[InPlace]` | — |

Rust was checked with the installed 1.100.1 compiler and the linked issues, Zig with the source in its
0.17.1 release, and Clang and GCC by running them. `doc.rust-lang.org`, `ziglang.org` and `ocaml.org`
were not reachable from this session, so claims resting on their pages come from search extracts.

## Guarantees no pass may break

These hold for bytecode and for native code.

1. The same value, and the same host effects in the same order. A stop may only come later
   (decision 1).
2. Every owned value is consumed exactly once. Nothing is freed twice, leaked or used after its free.
3. A tail call stays constant-space.
4. Session operations keep their order.
5. An aborted speculation restores everything written or consumed inside it.
6. A stop reports a source location in the code that caused it.
7. `NoInline`, `NoOptimize` and `black_box` do what they say at every level.
8. **Secrets:**
   - **Wiping is part of the free.** The layout carries a `wipe` flag, and freeing such an object
     clears it. There is no separate store that a pass could call dead.
   - **Comparison is one opaque intrinsic.** It is never expanded, folded or given an early exit, and
     each back end implements it directly.
   - **Secret memory stays put.** No pass keeps a secret load in a register, merges it, hoists it or
     flattens the object, and the allocation is never removed. Otherwise copies would escape the wipe.
   - **After `.reveal`** the value is ordinary and none of this applies. The documentation must say so.
   - Native code must also wipe spilled registers.

LLVM shows the risk: it needed a dedicated [constant-time
selection](https://blog.trailofbits.com/2025/12/02/introducing-constant-time-support-for-llvm-to-protect-cryptographic-code/)
primitive because ordinary code patterns do not survive its passes **(V)**.

## Testing

Tests compare behavior between settings and never look at IR.

- **Differential runs.** The corpus and the existing random program generators run at level 0, at
  level 2, and with a random subset of passes, whose seed is printed. They compare the value, the host
  effects through a recording provider, and leaks. If level 0 stops, the optimized run must have the
  same effects up to that point.
- **Each pass alone,** and all passes but one, over the corpus in the full tier.
- **Stop tests** run at level 0, unless the stop is unavoidable, such as memory that is really in use.
- **Checked facts.** In a test mode the VM reports a fault if a call classed as pure writes, frees or
  performs a host effect. This catches a wrong summary even when no pass used it.
- **Guarantees.** Constant space: a ten-million-step loop under a small stack limit. Wiping: inspect
  VM memory after the free. Hints: programs give the same result with and without each one.
- **Scaling.** Each pass joins the existing 8x scaling checks, with deep loops, wide matches and long
  call chains.
- **Does a pass do anything?** Differential tests cannot tell. The ablation benchmark can, and a pass
  with no measured gain is disabled in the registry with its numbers.

## Findings

Problems found in the spec or compiler while writing this. All **(V)**; nothing was changed.

1. **Scalars get slots and flags**, as described at the top.
2. **Every function is an entry point.** Build MIR adds an entry for each SIR function, so a fully
   inlined function can never be removed. Only `main`, tests and REPL cells should be entries.
3. **MIR's alias and effect facts are placeholders.** The reference describes both, but the builder
   emits no alias class and marks every call `writes(heap)`.
4. **The effect classes cannot express allocation or consumption**, and intrinsics have none
   ([facts](#facts-and-who-computes-them)).
5. **"Every operator is total" is not true of `ptr.add`**, which the VM can fault on. A comment in
   `machine.rs` already says this departs from the design.
6. **The copy rule is too narrow.** The specification has the optimizer turn a last copy into a move
   only for counted types. A plain record is a heap object today, so its copies allocate too.
7. **Dumped MIR does not parse.** Generated names such as `List[Int].Nil` and `P.drop` are rejected by
   MIR's own reader, so a real program's MIR cannot become a test.
8. **"Operands of an instruction" is written twice,** in `verify.rs` and `emit/alloc.rs`. Every pass
   would want a third copy.
9. **Stale text.** The workspace table says monomorphization is not implemented. The crate comments
   say `iona-sir` has no dependencies and `iona-mir` depends only on `iona-bc`.
