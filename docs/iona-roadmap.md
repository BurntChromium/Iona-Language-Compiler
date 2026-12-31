# Iona roadmap

Proofs come first where the idea is new, because a failure there changes the design.
Formalizing known results can wait. The compiler is built from the core outward: the back
end first, from a textual form of the typed core, then the front end down to that core, then
the features that need both.

Phase A (Demo v0) is complete: Iona is usable end to end for small, self-contained programs.
The old Phase A/B distinction is retired. Completed milestones are summarized below without
reserving item numbers; open work is grouped into thematic collections and numbered from 1.

## Open work

### Language & compiler polish

Leftovers from the core pipeline, V2 cutover, type checker, traits, buffers, and audits.

- [x] **1. Known compiler bugs.**
  - Fixed `for`-loop depth tracking in `find_dead_value_match_scrutinees` and
    `promote_last_use_copies` ([`decide.rs`](../crates/iona-check/src/own/modes/decide.rs)) so
    outer `Cap::Value` locals are not moved or consumed inside a `for` body (`buf_at_edit` + `for`
    + `match` on `S[K, V] { | E | T | O U64 K V }` now preserves all probe fields;
    `std/containers/map.iona` keeps its parallel SoA buffers for compact probing).
  - Fixed `Kind::CallValue` reference parameter context propagation in `slot_ctx` and operand
    temporary wrapping in `expand` ([`context.rs`](../crates/iona-check/src/own/modes/context.rs))
    so `Op::CallClo` passes `ref view T` / `ref mut T` arguments as references without faulting.
- [x] **2. Remove remaining V1 `Contract` SCC loop and kill analysis (V2 cutover).**
  Removed the recursive-SCC `Contract` fixed-point loop, `callers`/`queued` tables,
  `MAX_CONTRACT_DEPTH`, always-`true` `report` flag, `Store::record_kill`/`Store::dead` kill
  trie, `Contract::writes`, and `Val::Ref.local` across [`own/mod.rs`](../crates/iona-check/src/own/mod.rs),
  [`own/store.rs`](../crates/iona-check/src/own/store.rs), and `own/walk/`.
  Enforced V2 `BorrowTrie` exclusivity (`has_borrow_conflict` / `has_other_borrow_conflict` with
  multi-origin `active_borrows`, `BorrowTrie::add_borrow` for derived reborrows, released-owner
  checks at match joins, and `endBorrow` via `release_active_borrow` on final copy reads of
  reference locals). `Contract::returns` remains solely for cross-function return provenance
  (`reference-escapes`). *Follow-up:* register anonymous `Val::Ref` operand-stack temporaries in
  `BorrowTrie` while evaluating later sibling arguments of the same call
  (`bad_later_argument_kills_earlier.core`).
- [ ] **3. Remaining generics, arithmetic, error-union, and syntax polish.**
  - Explicit type arguments on values, generic type aliases, generic intrinsics, generic
    constructors/patterns/methods, generic error-union members, and type equality constraints.
  - *Done:* Non-contiguous error-union widening pairs now emit inline `Rvalue::Widen` with
    tag-remap runs (`Module::tag_remaps`, lowered to an inline branch chain in
    [`func.rs`](../crates/iona-mir/src/build/func.rs)); the helper function in
    [`unions.rs`](../crates/iona-sir/src/lower/unions.rs) is removed.
  - Fixed-width `I64`, `U64`, `I32`, and `Byte` polish; floats and non-`Int` literal patterns;
    symmetric widening and type patterns (*done:* error-union aliases and nested union alias
    flattening).
  - Call/bracket disambiguation
    (*done:* piping into function values, pipe resolution fix — functions in scope beat methods,
    `///` doc comments).
- [ ] **4. Remaining trait features and cleanup.**
  - Trait type parameters, bounds on projections, projections in data fields, matching on a value
    of projection type in generic code, and `derives`.
  - GAT projection bounds decoupled from strict Paterson checks.
  - Fix quadratic cost on long supertrait chains (`Program::type_trait_methods` already makes
    method lookup `O(1)`).
  - Represent `Self` by id rather than by text and parameter-0 convention.
- [ ] **5. Remaining buffer, byte, and string work.**
  - String-literal byte conversions and a checked `Int -> Option[Byte]` helper.
  - String constant pool (literals are currently built at run time).
  - String and byte literal patterns.
- [ ] **6. Tail-call drops and early-exit cleanup.**
  - `plan_shared` ([`tailcall.rs`](../crates/iona-sir/src/lower/tailcall.rs)) uses binary-lifting
    LCA (`O(N log N)` worst case), but two corner cases remain super-linear: a recursive group
    whose members tail-call many different functions while holding many values, and callees with
    reference parameters (which drop at each call site).
  - `release_exit` skips non-heap temporaries, but heap temporaries pending at an exit are still
    released per exit.
- [ ] **7. Audit & docs cleanup.**
  - Deduplicate the index-id macro and two small printing helpers.
  - Unify lang-item shape checks between `iona-resolve` and `iona-core`
    ([`lang.rs`](../crates/iona-base/src/lang.rs)).
  - Share the driver's pipeline order with `iona-bench`
    ([`pipeline.rs`](../crates/iona/src/pipeline.rs),
    [`surface.rs`](../crates/iona-bench/src/surface.rs)).
  - Move test-outcome constructor tags out of the runner and unify printability checks
    ([`main.rs`](../crates/iona/src/main.rs), [`print.rs`](../crates/iona-vm/src/print.rs)).
  - Update integration tests that call `iona_check` directly
    ([`termination.rs`](../crates/iona/tests/termination.rs),
    [`reference_rules.rs`](../crates/iona/tests/reference_rules.rs),
    [`limits.rs`](../crates/iona/tests/limits.rs)) so they do not pin the reporting phase.
  - Fix stale doc comment in [`terminate.rs`](../crates/iona-check/src/terminate.rs#L20-L24)
    (claims `ENFORCED` is off, while line 24 sets `true`).
  - Remove broken links to deleted Lean files in [iona-semantics.md](iona-semantics.md) and
    [iona-ir-requirements.md](iona-ir-requirements.md).
  - Update pre-renumbering roadmap item references in [iona-optimizer.md](iona-optimizer.md),
    [iona-implementation.md](iona-implementation.md), `crates/iona-desugar/` `unsupported(...)`
    calls, [`code.rs`](../crates/iona-base/src/code.rs#L327-L328), and comments across `crates/`.

### Effects, totality & security

- [ ] **8. Statically narrowed capability handles, row polish & comptime `Index`.**
  - Syntax, desugar, and inference support for scoped handles like `file.dir["./docs"]` where
    opening the handle carries `file.read["./docs/**"]` and handle methods discharge against the
    scoped static effect row instead of unindexed `file.*`. Depends on `Index.parse` (trait static
    functions, item 4) and full comptime evaluation of user `Index` impls (item 9).
  - Remaining row-system gaps: `!!` on a trait method, row aliases and row alias entries, open row
    tails on top-level declarations, and rows as type arguments.
- [ ] **9. Termination & compile-time evaluation.**
  Total-only compile-time evaluation, non-name patterns in `for` loops, and Par-style
  deadlock/livelock freedom for tasks holding a live `Chan[S]`.
- [ ] **10. Permissions, grants & auditing.**
  A dependency reaches files, the network, or the environment only if it is granted, and what was
  granted can be audited. Base of the supply-chain story.
- [ ] **11. `Secret[T]`.**
  For personal data, keys, and the like. The value is read only through an explicit `.reveal`.
  Every serialization redacts it, through traits. Comparison is constant-time for types that allow
  it (byte sequences and arrays of equal size).
- [ ] **12. Foreign function interface.**
  The compiler cannot verify what a foreign call does, so it defaults to the top effect (all
  effects). Declarations may state a narrower `trusted` effect row, which `iona audit` prominently
  flags as trusted/unverified rather than forcing `*` grants for every C library dependency.

### Optimizer & performance

Optimizations ranked against the Pareto frontier (**T1** = ready now, linear, high payoff;
**T2** = moderate complexity, strong next wave; **Defer** = poor cost/benefit on the VM right now),
grouped under the **enablers** that unblock them. Ownership/RC/value passes stay in **MIR** (or
**SIR** for TRMC); dispatch and encoding tricks stay in **bytecode**.

```text
Ready now (existing IR facts suffice)
├── [done: MIR] Same-block retain-to-move (`rc-cancel`)
│   │   (still open: SIR last-copy-to-move / cross-block)
│   ├── [done: same-block] Drop-to-reuse fusion (`drop-reuse` + `MatchMode::Move` reuse pool + runtime `Op::Reuse`)
│   │   (still open: cross-call / cross-block `pending_reuse` for `nbody`, loop reuse)
│   └── [T2] TRMC — tail recursion modulo context (SIR; pairs with reuse)
├── [T1] Multi-word unboxed returns & ephemeral `Option`/`Result` scalar replacement (MIR)
│        (extends `join-unbox` / `alloc-elide`; targets `nbody`, `iter`, `hashmap`)
├── [T1] Copy propagation + bounded constant-branch folding fixpoint (MIR `simplify`; constant `Switch` folding [done])
│   ├── [done: per-block] Scalar CSE (`cse`; pure, non-allocating ops only; global GVN still open)
│   ├── [T2] Simple scalar LICM (pure, total ops; no calls, allocs, or `ptr.add`)
│   └── [T2] Canonical-loop bounds-check elimination (`for i in 0..len`, non-resizing)
└── [T1] Bytecode peephole & 5–10 profiled superinstructions (`iona-bc` / VM only)
         (targets `fib` and `sieve` dispatch overhead without complicating MIR)

Enablers (not optimizations themselves — unblock later passes)
├── [enabler] `Own` exports alias classes & param read/write summaries to MIR
│   ├── [T2] Read-only retain-to-borrow (Pass 9; watch peak live memory)
│   └── [Defer] Alias-aware load elimination & memory LICM
├── [enabler] Effects (8) + termination (9) + MIR call class
│   └── [Defer] Interprocedural pure-call removal / hoisting
├── [enabler] Differentiate `O1` vs `O2` pass selection + benchmark runs vs `-O0`
└── [enabler] Static `spawn`/`Chan` boundary metadata (item 15)
    └── [T2] Non-atomic → atomic RC promotion (worker-local arenas vs shared store)

Deferred (dominated on the VM / wait for native back end)
├── [Defer] Full interprocedural escape analysis / region inference
├── [Defer] Heavy loop transforms (unrolling, vectorization, software pipelining)
└── [Defer] General SMT / range-widening bounds-check elimination
```

- [ ] **13. Remaining MIR/SIR optimization groundwork.**
  - *Done:* Per-block pure scalar CSE ([`cse.rs`](../crates/iona-mir/src/opt/cse.rs)), constant
    `Term::Switch` folding ([`simplify.rs`](../crates/iona-mir/src/opt/simplify.rs)), same-block
    `Retain`/`Release` cancellation ([`rc_cancel.rs`](../crates/iona-mir/src/opt/rc_cancel.rs)),
    compile-time `MatchMode::Move` freed-slot reuse ([`func.rs`](../crates/iona-mir/src/build/func.rs)),
    and runtime `Op::Reuse` opcode + same-block trivial `Release`+`Alloc` fusion
    ([`drop_reuse.rs`](../crates/iona-mir/src/opt/drop_reuse.rs)). Cut allocations by 50.0% in
    `list` (4.0M → 2.0M), 32.1% in `mergesort` (5.2M → 3.5M), and 25.0% in `sieve` (799K → 599K).
  - Multi-block slot promotion, copy propagation, SIR last-copy-to-move, and benchmark runs vs `-O0`.
  - Multi-word unboxed returns and ephemeral `Option`/`Result` scalar replacement (before full
    escape analysis) to eliminate the remaining allocations profiled in `iter` and `hashmap`.
    (`Inline` is registered in [`opt/mod.rs`](../crates/iona-mir/src/opt/mod.rs) with
    `MAX_CALLER_GROWTH = 256`; `join-unbox` and `alloc-elide` already cut allocations by 57.9% in
    `iter` and 61.7% in `hashmap`.)
  - Cross-call / cross-block `pending_reuse` in `drop-reuse` (for `nbody`) and loop drop-to-reuse;
    `iona-bc` peephole / profiled superinstructions.
  - Differentiate `O1` vs `O2` pass selection (currently all 10 passes share
    `min_level: OptLevel::O1` and `O2` only adjusts pass-internal budgets).
- [ ] **14. Full optimizer passes, enablers & hints.**
  Export `Own` alias classes and parameter read/write summaries to MIR to unblock read-only
  retain-to-borrow (Pass 9 in [iona-optimizer.md](iona-optimizer.md)) and later alias-aware load
  passes. Global CSE/GVN, loop-invariant code motion, and canonical-loop
  bounds-check elimination. A call may be removed or moved only when its effects (8) and
  termination (9) show that this is unobservable. No pass may break the constant-time or erasure
  guarantees of secret values (11).
  - *Optimization hints (syntax decided):* one `@hint[…]` list (`NoOptimize`, `NoInline`,
    `Inline`, `Speed`, `Size`, `UncommonBranch` on branches) plus `hint.black_box` as an ordinary
    call ([hints in detail](iona-optimizer.md#hints-in-detail)).

### Concurrency & runtime

- [ ] **15. Sessions and tasks.**
  Finish lowering for multi-channel linear `select` with timers (preserving tree-topology CP/GV
  deadlock freedom), session intrinsics ([Sessions and tasks](iona-implementation.md#sessions-and-tasks)),
  and static `spawn`/`Chan` boundary checking (ownership transfer and non-atomic → atomic RC
  promotion for cross-task `value` objects). Channels carry values by zero-copy ownership transfer
  (move or copy, never references); cross-worker frees use batched remote-free queues.
  - *Proofs:* deferred — M:N scheduling, per-worker arenas with remote-free queues, and atomic
    refcounts apply known runtime techniques. Only distinct-endpoint commutation is genuinely new
    ground (see [Later formalization](#later-formalization)).
- [ ] **16. Supervision and lending recovery.**
  Local `spawn` stays shared-fate so local `Chan[S]` operations stay total; an explicit
  supervision boundary (`isolate`, returning `Result[T, Stop]`) isolates OOM and stack stops,
  reclaiming only the stopped task tree and cancelling sessions across the boundary. Lending is a
  protocol that sends a value and receives it back, and must specify what a crashed borrower loses.
  A stopped task tree's memory is reclaimed by marking from the surviving roots through the
  layouts' pointer maps ([Stops](iona-implementation.md#stops)).

### Standard library

- [ ] **17. Remaining standard library.**
  Containers beyond `List`, `Vec`, maps, and sets (trees, B-trees, queues); remaining host effects
  (network, system randomness); and small dense arrays stored inline.

### Developer tools

- [ ] **18. Core developer tools & the [REPL](iona-implementation.md#repl).**
  A formatter, stack traces and source maps, and an interactive REPL for trying the language.
- [ ] **19. In-language benchmark harness (`benchmarks { ... }` / `iona bench`).**
  Mirrors `test` / `tests { ... }` using the same semantic pattern with benchmark names and runner
  reporting (separate from the Rust-side Criterion harness in `crates/iona-bench`).
- [ ] **20. Testing framework.**
  - Mock host effects in tests using `with` blocks.
  - Collect and report multiple test failures in a single run instead of stopping at the first.
  - Later: Antithesis-style deterministic fault-injection testing (allocation failures, grey/failing
    disks, etc.) — first in the runtime/harness for programs written in Iona, and much later for
    the compiler itself (see [Later, order not decided](#later-order-not-decided)).
- [ ] **21. Advanced developer tools.**
  A language server, documentation generation, a debugger, and a profiler.

### Scale & ecosystem

- [ ] **22. Packages, interfaces and incremental compilation.**
  Modules checked against their dependencies' interfaces
  ([architecture rule 8](iona-architecture.md#rules)),
  [parallel](iona-implementation.md#parallel-compilation) and
  [incremental](iona-implementation.md#incremental-compilation) compilation, and several packages
  with their own manifests.
- [ ] **23. Automatic parallelism.**
  Scheduling of commuting subterms (proven for V2 disjoint `view`, exclusive `mut`, and `splitMut`
  in [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean)), on the same M:N work-stealing
  pool ([Tasks and host calls](iona-implementation.md#tasks-and-host-calls)) and
  [per-worker arenas](iona-implementation.md#heap) as item 15 — scoped borrows on fork, no input
  copies. Uses the proposed
  [cost model](iona-implementation.md#effects-beyond-host-capabilities): static work tier in MIR,
  lazy task creation via work-stealing, dynamic size/depth cutoff, and hard opt-outs for
  `Secret[T]` and explicit sequential hints ([optimizer hints](iona-optimizer.md#hints-in-detail)).
  - *Proofs:* deferred for the scheduler and cost model; soundness prerequisites are V2
    `view`/exclusive `mut`/`splitMut` commutation (`Iona/V2/Resolution.lean`) and distinct-endpoint
    commutation (below).
- [ ] **24. Distribution of libraries.**
  The library system and dependency management, with permissions part of what a dependency declares
  and is granted, and language versioning.
- [ ] **25. Signed packages, dependencies & reproducible builds.**
  So that a package's author is known and its build can be checked against its source.

## Later, order not decided

- Native code, with our own lowering from MIR to assembly
  ([back ends](iona-architecture.md#back-ends)).
- Advanced optimization: peephole passes, the passes of LLVM and GCC that benchmarks justify,
  profile-guided and link-time optimization.
- Better memory and code generation ([later memory passes](iona-optimizer.md#later-memory-passes)):
  unconditional owned reuse (Perceus/FP² without runtime uniqueness checks), TRMC, loop/task
  scratch bump arenas and cold-point free draining, non-atomic → atomic RC promotion for
  cross-task `value` objects, optimized register allocation, better heap layouts.
- Running a program across a network
  ([remote peers](iona-implementation.md#remote-peers)).
- Matrices and tensors in the library, with automatic GPU parallelism.
- Compile time and compiler memory, parallel compilation included.
- A fast regular-expression library.
- Standard file formats: plain text, CSV and TSV, a SQLite driver, a standard log format.
- Antithesis-style deterministic fault-injection testing for the compiler itself (allocation
  failures, grey/failing disks, etc.), after the runtime/harness support for Iona programs
  (item 20).
- [Higher-kinded types and GATs](iona-implementation.md#higher-kinded-types-and-gats).

## Later formalization

Standard results, or extensions of what is proven, to formalize once the compiler exists.

- [ ] **Adversarial semantic model testing in Lean.** Construct adversarial scenarios designed to
  break the V2 memory model ([`Iona/V2/`](../formalization/Iona/V2/))—combining borrows, `splitMut`,
  CoW slices, closures, `strict` resources, early exits, and `opaque`/generic boundaries—and patch
  any holes found in the specification, proofs, or checker.
- [ ] **Effects, categorically.** An older Iona repository (the last before IsoRev) has a
  categorical semantics of ROI effects. Bring it in, with the foreign call as the top effect.
- [ ] **Recursion.** A function table with each body checked once, recursive calls and any number
  of parameters.
- [ ] **Sessions.** Fidelity and deadlock freedom for tree topologies (CP/GV results), with
  buffered sends; that operations on distinct endpoints of one task commute; then exceptional
  asynchronous sessions ([concurrency and sessions](iona-semantics.md#concurrency-and-sessions)).
- [ ] **Runtime scheduler and allocator.** Mechanizing the M:N work-stealing scheduler,
  per-worker arenas with batched remote-free queues, and atomic refcounts for cross-task `value`
  objects (deferred because these apply known runtime techniques).
- [ ] **Termination.** Soundness of the size-change check with size contracts, and productivity of
  processes on iterative sessions ([totality](iona-semantics.md#totality),
  [implementation](iona-implementation.md#termination)).

## Completed

Closed milestones kept for history without reserving roadmap numbers.

### Proofs & V2 memory model

- **V2 unified memory model** ([`Iona/V2/`](../formalization/Iona/V2/): `Syntax`, `Heap`, `Typing`,
  `Eval`, `HeapLemmas`, `Soundness`, `Resolution`; zero `sorry`s, zero custom `axiom`s). 3-tier
  capability lattice (`plain`, `value`, `strict`), Perceus RC with CoW buffers and first-class
  `Slice[T]`, zero-RC scoped `view` borrows, exclusive path-disjoint `mut`/`edit` borrows with
  `splitMut`, strict linear resources (`res`), capability-only generics and `opaque` types,
  first-class value-capturing closures, and `blk`/`exit` early exit. Proves unified soundness
  (`veval_sound`), zero-copy CoW fast path (`mut_cow_zero_copy_when_uniq`), strict linear no-leak
  (`strict_linear_no_leak`), capability-only parametricity (`hasVCmd_subst`), early-exit
  borrow-escape and cleanup safety (`blk_exit_forbids_escaping_borrow`, `blk_strict_res_no_leak`),
  disjoint commutation (`disjoint_mut_commute`, `view_referential_transparency`), and resolution of
  all V1 audit and compound counterexamples.
- **V1 foundational proofs** (superseded by `Iona/V2/`; removed files archived in git history):
  store lemmas, first-order core soundness, by-reference match, calls and callee aliasing, joins,
  multi-origin references, reference-capturing closures, reads, commutation, splitting buffers,
  buffers in the core, and audit/compound counterexamples.
- **Speculation (dropped):** `speculate` and its V1 proofs were dropped in favor of O(1) Perceus
  value snapshots ([design revisions](iona-design-revisions.md#dropped-features)).

### Core, back end & front end

- **IR specification & reference interpreter (retired):** typed core, SIR, MIR, and bytecode
  specified in [iona-ir-requirements.md](iona-ir-requirements.md) and
  [iona-implementation.md](iona-implementation.md); bridge interpreter deleted once VM ran core.
- **Ownership checker (`Own`), SIR, MIR, bytecode & VM:** verifiers, lowering from typed core to
  SIR/MIR/bytecode, leak check, pattern compilation (`non-exhaustive-match` in `Infer`,
  `match-too-complex` past 256 levels), `Unit`/`Bool` lang items, shared `iona-bc` operator
  semantics, linear parallel move, iterative worklist glue, frame serials on slot pointers, and
  type-descriptor printing without SIR.
- **Surface front end:** single-pass lexer and parser with error recovery and positional doc
  comments; single-package module resolution (`Type.member`, aliases, `pub`, `opaque`, private
  `tests` scope, `lang` markers); desugaring of `if`, `and`, `or`, `?`, pipes, blocks, and `let`
  patterns.

### Phase A — Demo v0

- **Type inference, generics, methods & test runner:** bidirectional type inference with kinds,
  distinct types/aliases, monomorphized generics (limit 20,000 instances), methods and pipes,
  `Never`, `?` on `Result` and error unions, one type checker with `intrinsic` table checks,
  [`iona-bench`](../crates/iona-bench/src/) surface and runtime benchmarks, and `iona test`.
- **Traits (slices 1–4):** trait declarations, impls, coherence/orphan rules, `where` bounds,
  generic impls, supertraits, default methods, operator traits (`Eq`, `Ord`, `Add`, …) over
  arbitrary-precision `Int`, and associated types of kind `Type`. Shared `MAX_PROJECTION_DEPTH` and
  `assoc_subst_env`.
- **Buffers, `Vec`, `Byte` & `String`:** owned `Buf[T]`, `Vec[T]` ([`std/vec.iona`](../std/vec.iona)),
  `v[i]` index syntax, first-class CoW `Slice[T]` and `split_mut` (`ea45be2`), `Byte` primitive,
  `String` ([`std/prelude.iona`](../std/prelude.iona)), `Bytes` ([`std/string.iona`](../std/string.iona)),
  `opaque` field hiding, and `Eq`/`Ord`/`Add`. (`Frozen[T]` retired in V2.)
- **V2 cutover:** spec/IR sync with `mut` and optional `unique`/`local` qualifiers; 3-tier
  capabilities (`plain`/`value`/`strict`) and `Strict`/`Plain`/`Send`/`Wire` bounds;
  `speculate`/`TokenKind::Edit`/`Frozen[T]` removed; `iona-core::capability` deduplication;
  iterative last-use `Value` `Copy`→`Move` (`5c4abc3`); `local_uniq` residue column; Perceus CoW
  runtime with `Op::Cow` elision; in-house `BigInt` (`iona-bc/src/bigint.rs`) with tagged `i63`
  arithmetic/comparisons across VM and `NonZeroInt` (`362887d`).
- **Termination (demo slice):** contextual `partial fn` with cross-SCC enforcement, `Evidence::Impl`/
  `Evidence::Param` Paterson precision, total `for p in start..end` loops, non-recursive
  `Vec.push`/`string_push`, and `terminate::ENFORCED = true`.
- **Effects, resources & closures (demo slice):** host-only effect rows, per-SCC `!!` inference,
  `CoveredSet` (`O(1)` amortized covering), `resource` declarations, scoped `with` provider
  overrides end-to-end, open function-value rows `{ℓ₁ | e}` / `Ty::Fn` / first-class closures
  (`mkclo`/`callclo`), default `HostBackend` fallback (`26db8b2`), ROI index domains (`PathGlob`,
  `NetAddr`, `UrlPrefix`), `commute`, `std.effects` (`Index`/`IoError`), `std.console`,
  `SandboxedHostBackend`, static `manifest.iona` parsing, and runtime-contained `DirHandle`.
- **Standard library (demo slice):** `U64` primitive and bitwise intrinsics (`std/internals/bits.iona`),
  `std/prng.iona`, `std/hash.iona`, `std/containers/{map,set}.iona`, `std/io.iona`/`std/console.iona`,
  `std/fs.iona`, `std/os.iona`, `std/iter.iona`, and `LinuxHostBackend` / `UnsupportedHostBackend`.
- **Optimizer (demo slice):** `iona-mir::opt` registry (`O0`/`O1`/`O2`, post-pass `verify()`),
  `-O0`/`-O1`/`-O2` CLI flags, single-block `SlotPromote`, `Simplify`, pure `DeadCode`,
  `SelfTailLoop`, `join-unbox`, and `alloc-elide` (`57.9%` allocation reduction in `iter`, `61.7%`
  in `hashmap`).
- **Sessions & scheduler groundwork:** session declarations, `dual`, choice validation, and M:N
  work-stealing scheduler/arena/channel groundwork (`iona-bench` runtime workloads and stress tests).
