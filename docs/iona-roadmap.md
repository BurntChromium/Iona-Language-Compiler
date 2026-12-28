# Iona roadmap

Proofs come first where the idea is new, because a failure there changes the design.
Formalizing known results can wait. The compiler is built from the core outward: the back
end first, from a textual form of the typed core, then the front end down to that core, then
the features that need both. One item is worked on at a time, in this order.

## Proven

- [x] **P0a Store lemmas.** On value-tree stores: a write of π's static type keeps
  the store well typed, leaves every incomparable path unchanged and every prefix
  of π resolving at its type; a consume at π leaves every incomparable path
  unchanged. Counterexamples show both kill rules are necessary.
- [x] **P0b Core soundness, first order.** Preservation and progress for let, move,
  copy, borrow, read, assign, drop, construct and match over records and sums, with
  a store-typing invariant: every valid reference resolves at its type.
- [x] **P0c By-reference match.** A view or edit match on a sum binds a reference to
  the payload, scoped to its arm; a write at any prefix of the scrutinee kills it.
- [x] **P1a Calls and callee aliasing.** A body checked against abstract, possibly
  aliasing parameter roots is safe for every instantiation and changes caller state
  only within its declared writes. The `call` command substitutes argument paths,
  checks `disjoint`, and composes under nesting. A call may return a reference rooted
  in its parameters. The core's calls are not recursive, take two references and one
  owned value, and carry the callee body inline, so it is checked at each call site.

## Next

- [x] **1. Proof: joins.** After a match, a reference the arms disagree on is dead and
  an owned entry must agree. Without this, a reference bound inside an arm makes the
  match ill typed.
- [x] **2. Proof: a reference with several origins.** `if c then a.x else b.y` as a
  reference: it carries a set of paths and dies when any of them would kill it.
- [x] **3. Proof: closures that capture references.** A function such as `map`, checked
  once against a contract (the captured references a closure may write, and at what
  types), is safe with every closure that meets it. A closure is its code and captured
  references, and invoking it is a call. It cannot be stored, and the model captures at
  most two references.
- [x] **4. Proof: reads.** Every access of a command is on a name it mentions or at a
  caller path its row allows, and a call's accesses are bounded by its declared reads
  and writes without consulting its body. Results depend only on what is accessed
  (item 5). The static independence check built on this is conservative: two calls may
  not share any name, including a reference both only read.
- [x] **5. Proof: commutation (P4).** Two terms whose runs are independent (neither
  writes a path comparable with one the other reads or writes) give the same state in
  either order. A move, consume or binding counts as a write. Disjoint write sets are
  not enough (`order_write_then_read`). Item 4 decides independence from rows.
  Host labels are not modelled, and calls with inline bodies conflict when they share
  callee names.
- [x] **6. Proof: splitting buffers (P2).** Parts that take different sides of one split
  have disjoint indices wherever the split falls, so writes to them commute. Parts of
  two different splits may overlap, and a resize moves parts, so it must kill them.
  This is a model of its own: splitting is not yet a command of the core.
- [x] **7. Design: IR forms.** The typed core, the SIR, the MIR and the bytecode are
  specified, starting from [what the proofs require them to carry](iona-ir-requirements.md),
  in the [implementation reference](iona-implementation.md), which the build stages work
  from. Its queue holds questions that no build stage before sessions depends on.
- [ ] **7a. Proof: buffers in the core.** Buffer paths (`π[*]`, the parts `π⟨L⟩` and
  `π⟨R⟩`), a split that kills the earlier parts of the same place, writes through parts that
  reach the parent's elements, and returned sums of references matched at once. This connects
  the split theorem ([`Split.lean`](../formalization/Iona/Buffer/Split.lean)) to core paths
  ([buffers](iona-implementation.md#buffers)). Done:
  - [`Live.lean`](../formalization/Iona/Buffer/Live.lean): under the kill rules, live parts
    form a tree, so two live parts are nested or separate; a write through a part is seen only
    through parts nested with it, which the kill rule reaches; and writes through parts that are
    not nested commute.
  - [`CoreSound.lean`](../formalization/Iona/Buffer/CoreSound.lean): the rules as commands of a
    small language of integer buffers, with split, element access, resize and a pending sum of a
    reference that must be matched at once, sound against a store.
  - [`Owned.lean`](../formalization/Iona/Buffer/Owned.lean): owned elements.
  - [`Alias.lean`](../formalization/Iona/Buffer/Alias.lean): aliasing parameters, writes inside
    a value, sequences and references returned from calls.
  - *Remaining:* joining these to the core's paths, to each other and to the split-part rules of
    [`Live.lean`](../formalization/Iona/Buffer/Live.lean); declared effects covering a callee's
    writes; the match-at-once rule; moves and drops with references.
- [x] **8. Build: typed core and reference interpreter.** The core representation and
  interning of the [architecture](iona-architecture.md), a plain textual form of the
  typed core for tests (not the language's syntax), and an interpreter that runs it.
  It follows the IR specification.
  The interpreter is a bridge until the back end runs programs. It stays minimal, and test
  programs state only what they expect, so they move to the VM unchanged.
- [x] **9. Build: ownership checker.** The `Own` pass over the typed core, one case
  per Lean rule, with differential tests against the model. The tests cover what the model
  has; records, scope end and recursion are checked only by the compiler's own tests.
- [x] **10. Build: SIR, verifier, MIR and bytecode,** for the first-order core, built from
  the back end up so that each piece runs and is tested from its textual form.
  - [x] **10a.** `Own` records the drops and reference roots that lowering reads.
  - [x] **10b.** The bytecode format, its textual assembly, the loader and the VM.
  - [x] **10c.** MIR, its textual form and verifier, and the bytecode emitter.
  - [x] **10d.** SIR, its textual form and verifier, and building MIR from it.
  - [x] **10e.** Lowering the typed core to SIR. The test programs run on the VM with its
    leak check, and item 8's interpreter is deleted: one way to run programs.
- [ ] **10f. Build: closures and speculation,** in the core, `Own` and the back end
  ([speculation](iona-implementation.md#speculation)). They come after item 10 so that they are
  built once. A closure is either reusable, capturing only references and copyable values, or
  one-shot, which may own what it captures. Its function type records the call kind, with room
  for further kinds, and a reusable closure is accepted where a one-shot one is expected.
  - *Proven:* one-shot owning captures ([`OneShot.lean`](../formalization/Iona/Closure/OneShot.lean));
    alias kill over any number of roots including hidden closure captures
    ([`HiddenRoots.lean`](../formalization/Iona/Closure/HiddenRoots.lean)); and view calls
    ([`ViewCall.lean`](../formalization/Iona/Closure/ViewCall.lean)), showing a call whose
    declaration writes nothing kills nothing while a call writing an argument aliasing a view
    capture does kill it (`viewCall_typed`). What a receiving function may assume is the
    closure's [capture kind](iona-semantics.md#typing-judgment).
  - *Remaining proofs:* capability-aware copy and drop of closures, and calls with more than two
    reference arguments.
  - *Remaining from reference-rule review:* closure captures are not yet covered by the
    compiler's reference rules ([`reference_rules.rs`](../crates/iona/tests/reference_rules.rs)).
- [x] **10g. Build: pattern compilation.** Nested patterns, catch-all arms and constructor or literal patterns in `let` compile without
  duplicating an arm's body. A match that is not a single switch on tags or integers is tried
  arm by arm in source order: each arm's test selects on tags and integers only, and the arm's
  binders are bound after it is selected, in the match's mode. A `let` with a constructor pattern
  needs a type with one constructor; any other refutable `let` pattern is a user diagnostic. A
  match whose arms do not cover every value is the diagnostic `non-exhaustive-match`, decided once
  after types are known, in `Infer` ([`iona_core::exhaust`](../crates/iona-core/src/exhaust.rs));
  a pattern nested past 256 levels is
  `match-too-complex` whether or not its match has a catch-all arm; a catch-all arm fixes only a
  check over its budget.
- [x] **10h. Build: finish the first-order back end.** What items 10 and 10g left open.
  - `Unit` and `Bool` are marked `lang` in the prelude, and the reader resolves them once into a
    table on `Program`. Other library types go through the same table when they arrive.
  - `iona-bc` defines what each operator computes and the VM calls it.
  - The parallel move is linear.
  - The glue walks each recursive group with a loop and keeps an explicit worklist of pending
    subtrees in heap cells, so its frames are constant for every shape
    ([generated glue](iona-implementation.md#heap-layout-and-generated-glue)). A drop of a
    branching structure allocates worklist cells, so it can stop with heap-exhausted.
  - A slot pointer carries its frame's serial, as a heap pointer carries its generation, and the
    serial changes on each frame entry and tail call ([Heap](iona-implementation.md#heap)).
  - The driver prints from the unit's type descriptors, as the
    [REPL](iona-implementation.md#grants-and-printing) does, so running a unit needs no SIR.
- [x] **11. Build: lexer and parser** for the [surface syntax](iona-implementation.md#surface-syntax).
  Tokens and separators, positional doc comments, and the postorder
  [parse tree](iona-implementation.md#parse-tree) with its introducers, built in one pass with
  error recovery. Syntax errors are diagnostics with spans. Tests are programs with their
  expected diagnostics.
- [x] **12. Build: resolution and modules,** for one package. Each file is a module, imports
  build the module graph, and every name becomes an id
  ([Resolution](iona-implementation.md#resolution)), including the members of a type's body,
  `Type.member` paths, aliases, `pub`, `opaque` and the private scope of `tests`. Lang items are
  found by their `lang` marker, as item 10h finds them in the textual core form.
- [x] **13. Build: desugaring to the core.** `if`, `and`, `or`, `?`, pipes into functions, blocks
  and `let` patterns become core forms, each operand mentioned once
  ([rules](iona-implementation.md#rules-beyond-the-grammar)). Method calls and pipes into methods
  stay for item 14. The textual core form stays as the test language of the layers below.
  Two parts of this need types or a core change and move to item 14: `?` must leave the
  function early, which the [core](iona-implementation.md#core) has no node for (without one,
  the rest of the function would be copied into a branch), and `?` needs the generic `Result`.
- [ ] **14. Build: type inference and use modes,** in slices. The first runs surface programs
  end to end with functions, records, sums, `match` and `Int`, and no generics, methods or
  closures; the benchmarks start with it. Then generics, methods and pipes, error unions and
  `?`. Types of the core
  ([Type checking](iona-implementation.md#type-checking)): bidirectional, with kinds, distinct
  types and aliases, generic functions over types without bounds, method and pipe lookup,
  [error unions](iona-semantics.md#types-and-paths) and their widening. `Own` then infers each use's mode from its
  position and binds temporaries for references ([Use modes](iona-semantics.md#use-modes)), where the test form
  wrote modes. From here, surface programs run end to end. With real programs to measure, check
  how often `Own` rejects a safe program through its two summaries: the origin cap (past eight
  roots, a write to any local kills every live reference) and recursion points (a write through a
  reference summarized there ends that reference too). Either one is made more precise if it
  rejects programs people write ([The origin cap](iona-implementation.md#the-origin-cap),
  [Recursive types in the trie](iona-implementation.md#recursive-types-in-the-trie)).
  - *`Int` operators* (`+ - * / %` and the comparisons) are built in here, so that programs can
    be written before traits exist. Item 15's operator trait families replace them.
  - *Benchmarks.* End-to-end compiler benchmarks over surface programs (source to result, and
    each stage), with the linear-scaling check ([`iona-bench`](../crates/iona-bench/src/)).
    Runtime benchmarks of the VM (time, and memory: peak live bytes and allocations) over a few
    programs, each with a Python program of the same behavior written as idiomatic Python, not as
    a transliteration. Both sets grow as features land.
  - *First slice done:* `iona run` takes surface programs.
  - *Generics done:* type parameters on functions and data types, without bounds, monomorphized
    on SIR ([`mono.rs`](../crates/iona-sir/src/mono.rs)). A program may have at most 20000 generic
    instances. Left: type-parameter bounds (they need syntax and item 15), explicit type arguments
    on values, references as type arguments, and generic aliases.
  - *Tail-call drops are still super-linear* in three corner cases: a recursive group whose
    members tail-call many different functions of the group while holding many values;
    callees with reference parameters, which drop at each call site; and the placement of the
    shared blocks, which walks the block tree once per callee
    ([`tailcall.rs`](../crates/iona-sir/src/lower/tailcall.rs)).
  - *Lending chains:* `Own` follows a chain of reference-returning calls once per link without
    memoizing, so a chain costs its length squared. The parser's nesting limit bounds it.
  - *Methods and pipes done:* `x.f` calls a method that takes only `self`. `edit self` on a
    temporary is allowed and the write is dropped with it.
  - *`Never`* ([rules](iona-implementation.md#rules-beyond-the-grammar)): the unconstrained
    type parameter. Built ([review notes](iona-review.md)).
  - *`?` on `Result` and error unions:* built. Temporaries pending at an exit are still
    released per exit (cost grows with the nesting depth, not the function).
  - *One type checker:* done. Left from it: the check of an `intrinsic` declaration against the
    table ([`intrinsic.rs`](../crates/iona-core/src/intrinsic.rs)) runs for textual programs
    only; it should cover the standard library too.
  - *Open from audits (4, 5, 6, 7) and reference-rule review:*
    - Widening emits one function per pair of unions, so many distinct pairs cost more than
      linear, and SIR lowering works out again what inference widened
      ([`unions.rs`](../crates/iona-sir/src/lower/unions.rs), [`iona-infer`](../crates/iona-infer/src/)).
    - Checking a call in `Own` scans every earlier write for each argument and clones the
      callee's contract ([`calls.rs`](../crates/iona-check/src/own/walk/calls.rs)).
    - "This type holds a reference" is decided in both `Own` and SIR (and `Own` recomputes it at
      each use); "a local's declared type without its reference" is worked out in several places.
    - The index-id macro and two small printing helpers are written twice; `iona-resolve` and
      `iona-core` each check the shape of a lang item, by different rules
      ([`lang.rs`](../crates/iona-base/src/lang.rs)).
    - `iona-bench` copies the driver's pipeline order
      ([`pipeline.rs`](../crates/iona/src/pipeline.rs), [`surface.rs`](../crates/iona-bench/src/surface.rs)).
  - *Later, in the optimizer:* where a copy of a large value is only read, pass a reference
    or share a boxed value instead. It changes no program's meaning, and is worth doing once
    the runtime benchmarks show copies that cost something.
- [x] **14a. Build: a test runner** for the grammar's `test` declarations and `tests` blocks
  (`iona test`). It comes early: it helps debug programs written in the language, and the
  standard library will need it.
  - *Open from audits (6, 8):*
    - The test outcome's constructor tags are copied into the runner, and printability is decided
      in two places ([`main.rs`](../crates/iona/src/main.rs), [`print.rs`](../crates/iona-vm/src/print.rs)).
    - Several integration tests call `iona_check` directly (e.g.
      [`termination.rs`](../crates/iona/tests/termination.rs),
      [`reference_rules.rs`](../crates/iona/tests/reference_rules.rs),
      [`limits.rs`](../crates/iona/tests/limits.rs)), which pins the reporting phase.
- [ ] **15. Build: traits and monomorphization.** The [solver](iona-implementation.md#traits),
  bounds and `where` clauses, associated types,
  [higher-kinded types and GATs](iona-implementation.md#higher-kinded-types-and-gats), trait
  methods with a dot, the operator trait families and
  [arithmetic modes](iona-implementation.md#arithmetic-modes), `derives` through the generic shape
  of a data type ([Deriving](iona-implementation.md#what-the-compiler-provides)), and generic code
  instantiated by monomorphization.
  - *First slice done:* traits with methods, implementations for data types, coherence and the
    orphan rule, `where` bounds, evidence chosen once by inference and substituted by
    monomorphization.
  - *Second slice done:* generic implementations, supertraits, default method bodies; calls with
    bounds are tail calls. Left: associated types, trait type parameters, operator traits,
    `derives`.
  - *Third slice done:* operator traits (`Eq`, `Ord`, `Add` and the rest), in `wrap` mode only.
  - *Fourth slice done:* associated types of kind `Type`. Left: trait type parameters, bounds on
    projections, projections in data fields, matching on
    a value of projection type in generic code, `derives`.
  - *Open from audits (6, 7, 8):*
    - A long supertrait chain and a type with many implementations both cost quadratic time.
    - `Self` is found by its text, and is parameter 0 by convention.
    - Projection normalization is written three times (core, inference, monomorphization —
      [`projection.rs`](../crates/iona-infer/src/check/projection.rs),
      [`mono.rs`](../crates/iona-sir/src/mono.rs)).
    - A call through a trait takes every implementation's contract, not the receiver's own.
      Planned, with no new annotations: a known receiver type uses its implementation's inferred
      contract; a call through a bound takes the worst case the signature allows (a `view`
      parameter is not written, an `edit` one may be rewritten, a returned reference may point
      into any parameter that can hold it). If that proves too strict, a generic function's
      summary can record "what `T`'s method does" for its callers to fill in.
- [ ] **15a. Build: buffers,** and on them `Vec`, strings and string literals
  ([buffers](iona-implementation.md#buffers),
  [data representation](iona-implementation.md#data-representation)). The proof (7a) is
  finished first.
  - *Index syntax:* `v[i]` desugars to `v.get i`, so it gives an `Option`. A `[` after a local
    is an index; after a field, the receiver's type decides between an index and type arguments.
  - *First slice done:* owned `Buf[T]` in `std.internals.buffers`: create, push, pop, length,
    capacity, grow, delete and drop. Left: slices, `Frozen`, `Vec`, strings, index syntax.
  - *Second slice done:* element reads (`buf_at`, `buf_at_edit`) through references in returned
    sums, matched at once, including forwarding accessors. References as type arguments exist
    only there. Left: the rest of the list above but element reads.
  - *Third slice done:* `Vec[T]` in [`std/vec.iona`](../std/vec.iona) as library code, and
    `v[i]` for `v.get i`. Left: slices, `Frozen`, strings.
  - *Fourth slice done:* `Slice[T]` without split: borrow, length, element reads, swap, copy.
    Left: split (needs tuples), `Frozen`, strings.
  - *Fifth slice done:* `Frozen[T]`: `freeze` and `frozen_slice`. Left: `freeze` accepts an
    element type that is not plain (the checker should reject it), split, strings.
  - *`Byte` done:* the primitive, one byte per buffer element, and `bytes_compare`. A literal
    is a `Byte` only where the expected type is already known. Left: conversions to and from
    `Int`, `String`, `Bytes`, string literals.
  - *Strings done:* `String` and `Bytes` in [`std/string.iona`](../std/string.iona), literals,
    length, byte at an index, compare, concatenation, printing. `opaque` now hides fields. Left:
    the constant pool (a literal is built at run time), substrings, literal patterns, `String` in
    the prelude. `Eq`, `Ord` and `Add` are done.
  - *Open from audit 8 and reference-rule review:*
    - An owned `Slice[T]` return type is still not checked.
    - A buffer's element type is worked out in `Own` (before monomorphization), in SIR (after
      monomorphization), and again in MIR ([`iona-mir`](../crates/iona-mir/src/)).
    - Split parts and strict owners are not yet covered by the reference rules
      ([`reference_rules.rs`](../crates/iona/tests/reference_rules.rs)).
  - *Open compiler bug:* in [`std/string.iona`](../std/string.iona), writing `Add::add` as the
    tail call `self.concat other` fails MIR verification (`slot-escape`: a tail call passes a
    pointer into the function's own slots) in every program that imports `std.string`. It is
    written with a `let` for now. A small user program with the same shape did not reproduce it.
- [ ] **16. Build: effects and resources.** Effect rows, `!!` inferred per strongly connected
  component, and containment of each inferred row in the declared one. `resource` declarations,
  index domains through `Index` with their literals parsed at compile time, `commute`, and grants
  read from the [manifest](iona-implementation.md#manifest-and-grants) and checked at load.
  - *First slice done:* effect rows, `!!` inferred per component, containment
    ([`iona-infer/src/effects.rs`](../crates/iona-infer/src/effects.rs),
    [`iona-core/src/effects.rs`](../crates/iona-core/src/effects.rs)). Left: resource
    declarations (so labels can't be written in source yet), an implementation's row checked
    against its trait method's, rows of function values and generic calls, the rest of 16.
  - *Second slice done:* `resource` declarations, operations called as `resource.op args`, and a
    trait method's row as its contract ([`iona-desugar/src/effects.rs`](../crates/iona-desugar/src/effects.rs)).
    Running a resource call reports not-supported-yet. Left: index domains, `commute`, grants and
    the manifest, rows of function values.
  - *Open from audit 8:* the effect check is quadratic in labels per call.
- [ ] **17. Build: termination.** The [size-change check](iona-implementation.md#termination) per
  strongly connected component, with size contracts, and productivity of processes. Until it
  runs, totality is assumed rather than checked.
  - *First slice done, switched off:* the size-change check for structural descent
    ([`terminate::ENFORCED`](../crates/iona-check/src/terminate.rs)). It flags 29 of 220
    programs, mostly `Int` countdowns, which need the `int_pred` measure; also a merge that
    shrinks either argument, and growth up to a capacity.
- [ ] **17a. Build: the optimizer** ([proposed design](iona-optimizer.md), awaiting approval). A
  framework and registry for passes over [MIR](iona-implementation.md#mir): each pass declares
  what it needs and preserves, passes are switched on by level and by name, and each is verified
  after it runs and benchmarked. Then the basic passes: constant folding and propagation, dead
  code elimination, common subexpression elimination, inlining, and loop-invariant code motion.
  Loops are tail recursion, so self tail calls become loop headers first. A call may be removed
  or moved only when its effects (16) and termination (17) show that this is unobservable. No pass
  may break the constant-time or erasure guarantees of secret values (27).
  - *Open from audit 6:* MIR decides twice which intrinsic view arguments are read at the call
    ([`iona-mir`](../crates/iona-mir/src/)).
  - *Found by the design pass, and fixed:* scalar locals had stack slots and drop flags, and
    dumped MIR did not parse back.
  - *Design pass first: optimization hints,* something like `@hint[…]`, telling the optimizer
    what not to do (`NoOptimize`, `BlackBox`) or what to favor (`OptimizeForSpeed`,
    `OptimizeForSize`, `BranchUncommon`). The list and the syntax are to be designed
    ([hints in detail](iona-optimizer.md#hints-in-detail)).
- [ ] **18. Build: sessions and tasks,** from the literature. Session declarations, `Chan` and
  the session intrinsics ([Sessions and tasks](iona-implementation.md#sessions-and-tasks)), run
  on the unified M:N work-stealing scheduler ([Tasks and host calls](iona-implementation.md#tasks-and-host-calls))
  with [per-worker arenas](iona-implementation.md#heap). Channels carry values by zero-copy
  ownership transfer (move or copy, never references); cross-worker frees use batched
  remote-free queues. Lending is a protocol that sends a value and receives it back, and it must
  say what a crashed borrower loses. A stopped task tree's memory is reclaimed by marking from
  the surviving roots through the layouts' pointer maps ([Stops](iona-implementation.md#stops)).
  The unit already carries the maps.
  - *Open from reference-rule review:* task boundaries are not yet covered by the reference rules.
  - *Proofs:* deferred — M:N scheduling, per-worker arenas with remote-free queues, and atomic
    refcounts for `Frozen` apply known runtime techniques (formalized later if desired). Only
    distinct-endpoint commutation (`P6` below) is genuinely new ground.
- [ ] **19. Build: packages, interfaces and incremental compilation.** Modules checked against
  their dependencies' interfaces ([architecture rule 8](iona-architecture.md#rules)),
  [parallel](iona-implementation.md#parallel-compilation) and
  [incremental](iona-implementation.md#incremental-compilation) compilation, and several
  packages with their own manifests.
- [ ] **20. Build: automatic parallelism.** Scheduling of commuting subterms
  ([`Commute.lean`](../formalization/Iona/Core/Commute.lean)), including parts of a split buffer
  (item `7a`), on the same M:N work-stealing pool
  ([Tasks and host calls](iona-implementation.md#tasks-and-host-calls)) and
  [per-worker arenas](iona-implementation.md#heap) as item 18 — scoped borrows on fork, no input
  copies. Uses the proposed
  [cost model](iona-implementation.md#effects-beyond-host-capabilities): static work tier in
  MIR, lazy task creation via work-stealing, dynamic size/depth cutoff, and hard opt-outs for
  `Secret[T]` and explicit sequential hints ([optimizer hints](iona-optimizer.md#hints-in-detail)).
  - *Proofs:* deferred for the scheduler and cost model (lazy task creation and cutoffs are
    performance heuristics over commuting work, preserving sequential meaning by construction).
    The soundness prerequisites are split buffers in core paths (`7a`) and distinct-endpoint
    commutation (`P6`).
- [ ] **21. Build: permissions, grants and auditing.** A dependency reaches files, the network
  or the environment only if it is granted, and what was granted can be audited. This is the
  base of the supply-chain story.
- [ ] **22. Build: developer tools.** A formatter, a language server, documentation
  generation, stack traces and source maps, a debugger and a profiler.
- [ ] **23. Build: a foreign function interface.** The compiler cannot verify what a
  foreign call does, so it is typed with the top effect, all effects, as an upper bound.
  Granting it (21) grants everything, and an audit says so. Open: whether a declaration may
  claim a narrower effect, which the audit would then list as trusted, not checked.
- [ ] **24. Build: distribution of libraries.** The library system and dependency management,
  with permissions part of what a dependency declares and is granted, and language versioning.
- [ ] **25. Build: signed packages and dependencies, and reproducible builds,** so that a
  package's author is known and its build can be checked against its source.
- [ ] **26. Build: the standard library.** Fuller methods on the core types; containers beyond
  `List` and `Vec` (trees, B-trees, maps, sets, queues); the host effects still missing
  (network, files, environment, console, system randomness); a first iterator library; small
  dense arrays stored inline.
- [ ] **27. Build: `Secret[T]`** for personal data, keys and the like. The value is read only
  through an explicit `.reveal`. Every serialization redacts it, through traits. Comparison is
  constant-time for types that allow it (byte sequences and arrays of equal size).

## After 27, order not decided

- Native code, with our own lowering from MIR to assembly
  ([back ends](iona-architecture.md#back-ends)).
- Advanced optimization: peephole passes, the passes of LLVM and GCC that benchmarks justify,
  profile-guided and link-time optimization.
- Better memory and code generation ([later memory passes](iona-optimizer.md#later-memory-passes)):
  unconditional owned reuse (Perceus/FP² without runtime uniqueness checks), TRMC, loop/task
  scratch bump arenas and cold-point free draining, non-atomic → atomic RC promotion for
  `Frozen[T]`, optimized register allocation, better heap layouts.
- The [REPL](iona-implementation.md#repl).
- Running a program across a network
  ([remote peers](iona-implementation.md#remote-peers)).
- Matrices and tensors in the library, with automatic GPU parallelism.
- Compile time and compiler memory, parallel compilation included.
- A fast regular-expression library.
- Standard file formats: plain text, CSV and TSV, a SQLite driver, a standard log format.

## Later formalization

Standard results, or extensions of what is proven, to formalize once the compiler
exists.

- [ ] **Effects, categorically.** An older Iona repository (the last before IsoRev) has a
  categorical semantics of ROI effects. Bring it in, with the foreign call as the top effect.
- [ ] **Early exit in the main development.**
  [`EarlyExit.lean`](../formalization/Iona/Exit/EarlyExit.lean) proves, over a
  reduced calculus of owned values, that a labelled block and `exit` leave early and drop each
  value once. References, calls and speculation are not covered.
- [ ] **Recursion.** A function table with each body checked once, recursive calls and
  any number of parameters.
- [ ] **P3 Linear soundness.** Every strict owner is consumed exactly once, and no
  reference outlives its root ([soundness](iona-semantics.md#soundness)).
- [ ] **P5 Speculation.** Restoring the written and consumed paths returns the entry
  store on those paths and leaves the rest unchanged ([speculation](iona-semantics.md#speculation)).
- [ ] **P6 Sessions.** Fidelity and deadlock freedom for tree topologies (CP/GV
  results), with buffered sends; that operations on distinct endpoints of one task commute;
  then exceptional asynchronous sessions ([concurrency and sessions](iona-semantics.md#concurrency-and-sessions)).
- [ ] Generics, stored references, counted objects.
- [ ] **Runtime scheduler and allocator.** Mechanizing the M:N work-stealing scheduler,
  per-worker arenas with batched remote-free queues, and atomic refcounts for `Frozen` (deferred
  because these apply known runtime techniques).
- [ ] **Termination.** Soundness of the size-change check with size contracts, and
  productivity of processes on iterative sessions ([totality](iona-semantics.md#totality),
  [implementation](iona-implementation.md#termination)).
