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
- [x] **Audit & compound counterexamples.** Formalized historical audit failures
  ([`Failures.lean`](../formalization/Iona/Audit/Failures.lean), 4 theorems) and compound
  composition counterexamples ([`Compound.lean`](../formalization/Iona/Audit/Compound.lean),
  10 theorems) demonstrating the soundness and modularity defects of V1 aliasable `edit` and
  type-based alias kills.
- [x] **V2 unified memory model.** Formalized and proved in
  [`Iona/V2/`](../formalization/Iona/V2/) (`Syntax`, `Heap`, `Typing`, `Eval`, `HeapLemmas`,
  `Soundness`, `Resolution`; zero `sorry`s, zero custom `axiom`s): 3-tier capability lattice
  (`plain`, `value`, `strict`), Perceus RC with CoW buffers and first-class `Slice[T]`,
  zero-RC scoped `view` borrows, exclusive path-disjoint `mut`/`edit` borrows with `splitMut`,
  strict linear resources (`res`), capability-only generics and `opaque` types, first-class
  closures, and `blk`/`exit` early exit. Proves unified soundness (`veval_sound`), zero-copy
  CoW fast path (`mut_cow_zero_copy_when_uniq`), strict linear no-leak (`strict_linear_no_leak`),
  capability-only parametricity (`hasVCmd_subst`), and resolution of all 4 audit failures and
  all 10 compound failures.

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
- [x] **7a. Proof: buffers in the core (superseded by [`Iona/V2/`](../formalization/Iona/V2/)).**
  The V1 buffer files ([`Live.lean`](../formalization/Iona/Buffer/Live.lean),
  [`CoreSound.lean`](../formalization/Iona/Buffer/CoreSound.lean),
  [`Owned.lean`](../formalization/Iona/Buffer/Owned.lean),
  [`Alias.lean`](../formalization/Iona/Buffer/Alias.lean)) stay as historical artifacts. Buffers,
  first-class CoW `Slice[T]`, disjoint `splitMut`, and ownership are now unified directly in
  `Iona/V2/*`, and V1 alias-kill/pending-ref-sum integration is dropped.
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
- [ ] **10f. Build: closures (speculate dropped; folded into `15b`).** `speculate` (along with VM
  trail-logging intrinsics and plain/logged dual-monomorphization) is dropped in favor of O(1)
  Perceus value snapshots ([design revisions](iona-design-revisions.md#dropped-features)). Under V2,
  first-class reusable closures capture non-strict values (no reference-capture alias kills),
  while one-shot closures may own what they capture; implementation completes under item `15b`.
  - *Proven:* unified value-capturing closures in [`Iona/V2/`](../formalization/Iona/V2/)
    (`hof_view_closure_safe` in [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean)),
    superseding V1 [`ViewCall.lean`](../formalization/Iona/Closure/ViewCall.lean) and
    [`HiddenRoots.lean`](../formalization/Iona/Closure/HiddenRoots.lean).
    [`OneShot.lean`](../formalization/Iona/Closure/OneShot.lean) stays as the model for
    one-shot owning captures.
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
  methods with a dot, the operator trait families (manifest arithmetic modes are dropped in favor
  of one fixed `Int` meaning; see `15b` and [design revisions](iona-design-revisions.md#dropped-features)),
  `derives` through the generic shape of a data type
  ([Deriving](iona-implementation.md#what-the-compiler-provides)), and generic code instantiated
  by monomorphization.
  - *First slice done:* traits with methods, implementations for data types, coherence and the
    orphan rule, `where` bounds, evidence chosen once by inference and substituted by
    monomorphization.
  - *Second slice done:* generic implementations, supertraits, default method bodies; calls with
    bounds are tail calls. Left: associated types, trait type parameters, operator traits,
    `derives`.
  - *Third slice done:* operator traits (`Eq`, `Ord`, `Add` and the rest), currently in `wrap`
    mode only (replaced by tagged arbitrary-precision `Int` in `15b`).
  - *Fourth slice done:* associated types of kind `Type`. Left: trait type parameters, bounds on
    projections, projections in data fields, matching on
    a value of projection type in generic code, `derives`.
  - *Open from audits (6, 7, 8):*
    - A long supertrait chain and a type with many implementations both cost quadratic time.
    - `Self` is found by its text, and is parameter 0 by convention.
    - Projection normalization is written three times (core, inference, monomorphization —
      [`projection.rs`](../crates/iona-infer/src/check/projection.rs),
      [`mono.rs`](../crates/iona-sir/src/mono.rs)).
    - The V1 trait-call alias-contract over-approximation disappears under V2 exclusive borrows
      and capability-only polymorphism (`15b`).
- [ ] **15a. Build: buffers,** and on them `Vec`, strings and string literals
  ([buffers](iona-implementation.md#buffers),
  [data representation](iona-implementation.md#data-representation)). The proof (`7a`) is
  superseded by [`Iona/V2/`](../formalization/Iona/V2/).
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
  - *Resolved in `15b`:* first-class CoW `Slice[T]` (replacing the unchecked owned `Slice[T]`
    return), buffer element-type deduplication across `Own`/SIR/MIR, split-part and strict-owner
    reference rules, and the `std/string.iona` `slot-escape` bug in `Add::add`.
- [ ] **15b. Cutover: V2 memory model and accepted language revisions.** Cuts the compiler and
  specification over to the proven [`Iona/V2/`](../formalization/Iona/V2/) model and the accepted
  revisions in [iona-design-revisions.md](iona-design-revisions.md).
  1. *Spec & IR sync:* update [iona-semantics.md](iona-semantics.md),
     [iona-ir-requirements.md](iona-ir-requirements.md), and
     [iona-implementation.md](iona-implementation.md) once the `edit` vs `mut` keyword and
     optional `unique`/`local` boundary syntax are confirmed.
  2. *3-tier capabilities & remove V1 alias-kill machinery:* collapse the 4-tier lattice to
     3-tier (`plain`, `value`, `strict`), allow `Option`, `Result`, `Vec`, and `Buf` to hold
     `strict` types, add `Strict`/`Plain`/`Send`/`Wire` bounds, and remove aliasable `edit`,
     type-based alias kill sets, origin-cap summaries, `disjoint`/`from`, pending match-at-once
     reference sums, and `speculate`.
  3. *V2 `Own` pass:* scoped zero-RC `view`, exclusive path-disjoint `mut`/`edit` with
     `splitMut`, static uniqueness (`uniq`/`shared`), Perceus `retain`/`drop` insertion, and
     value-capturing closures — closing V1 audit findings (`calls.rs` quadratic scan,
     lending-chain quadratic walk, `Own`/SIR ref duplication, trait contract over-approximation,
     and `std/string.iona` `slot-escape`).
  4. *Perceus CoW runtime & first-class `Slice`:* SIR/MIR/VM refcount checks (`rc == 1` in-place,
     `rc > 1` CoW copy on `Buf` mutations), first-class `Slice[T]`, and O(1) value snapshots.
  5. *Arithmetic & syntax revisions:* tagged arbitrary-precision `Int` (63-bit unboxed fast path
     with cold `BigInt` promotion), `NonZeroInt` for total `/` and `%`, fixed-width
     `I64`/`U64`/`I32`/`Byte`, `Float` `Ord`/`PartialOrd` NaN fix, error-union aliases,
     symmetric widening and type patterns, `///` doc comments, pipe resolution fix, call/bracket
     disambiguation, and GAT projection bounds decoupled from strict Paterson checks.
- [ ] **16. Build: effects and resources.** Host-only effect rows (`! { ... }`, no `host.` prefix
  and no `Div` or internal path effects mixed in), `!!` inferred per strongly connected component,
  Koka-style open function values (`{ℓ₁ | ?r}` on callback values while unannotated `pub fn` stays
  pure), containment of each inferred row in the declared one, `resource` declarations, index
  domains through `Index` with their literals parsed at compile time, scoped capability handles
  (e.g., `fs.dir["./docs"]`), dynamic-path sandbox fallback returning `Err Denied`, scoped provider
  overrides (`with clock = FakeClock { ... } { ... }`), `commute`, and grants read from the
  [manifest](iona-implementation.md#manifest-and-grants) and checked at load.
  - *First slice done:* effect rows, `!!` inferred per component, containment
    ([`iona-infer/src/effects.rs`](../crates/iona-infer/src/effects.rs),
    [`iona-core/src/effects.rs`](../crates/iona-core/src/effects.rs)). Left: resource
    declarations (so labels can't be written in source yet), an implementation's row checked
    against its trait method's, rows of function values and generic calls, the rest of 16.
  - *Second slice done:* `resource` declarations, operations called as `resource.op args`, and a
    trait method's row as its contract ([`iona-desugar/src/effects.rs`](../crates/iona-desugar/src/effects.rs)).
    Running a resource call reports not-supported-yet. Left: index domains, `commute`, grants and
    the manifest, Koka-style open function values, scoped handles, dynamic-path `Err Denied`,
    scoped provider overrides.
  - *Open from audit 8:* the effect check is quadratic in labels per call.
- [ ] **17. Build: termination.** Stratified termination
  ([design revisions](iona-design-revisions.md#totality-termination-concurrency-and-failure)):
  built-in total iteration over finite ranges and collections (`for`/`fold`/ranges, replacing
  `int_pred` boilerplate), structural recursion on ADTs (with non-recursive `Vec.push`),
  `partial fn` as an orthogonal qualifier (not a host effect) for general recursion, total-only
  compile-time evaluation, and Par-style deadlock/livelock freedom for tasks holding a live
  `Chan[S]`. Until it runs, totality is assumed rather than checked.
  - *First slice done, switched off:* the size-change check for structural descent
    ([`terminate::ENFORCED`](../crates/iona-check/src/terminate.rs)). It flags 29 of 220
    programs, mostly `Int` countdowns (to be handled by total `for`/`fold`/ranges and `partial fn`).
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
- [ ] **18. Build: sessions and tasks,** from the literature. Session declarations, `Chan`,
  multi-channel linear `select` with timers (preserving tree-topology CP/GV deadlock freedom),
  and the session intrinsics ([Sessions and tasks](iona-implementation.md#sessions-and-tasks)),
  run on the unified M:N work-stealing scheduler ([Tasks and host calls](iona-implementation.md#tasks-and-host-calls))
  with [per-worker arenas](iona-implementation.md#heap). Channels carry values by zero-copy
  ownership transfer (move or copy, never references); cross-worker frees use batched
  remote-free queues. Local `spawn` stays shared-fate so local `Chan[S]` operations stay total;
  an explicit supervision boundary (`isolate`, returning `Result[T, Stop]`) isolates OOM and
  stack stops, reclaiming only the stopped task tree and cancelling sessions across the boundary
  (resolving the contradiction in [iona-implementation.md](iona-implementation.md)).
  Lending is a protocol that sends a value and receives it back, and it must say what a crashed
  borrower loses. A stopped task tree's memory is reclaimed by marking from the surviving roots
  through the layouts' pointer maps ([Stops](iona-implementation.md#stops)). The unit already
  carries the maps.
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
  (proven for V2 disjoint `view`, exclusive `mut`, and `splitMut` in
  [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean)), on the same M:N work-stealing
  pool ([Tasks and host calls](iona-implementation.md#tasks-and-host-calls)) and
  [per-worker arenas](iona-implementation.md#heap) as item 18 — scoped borrows on fork, no input
  copies. Uses the proposed
  [cost model](iona-implementation.md#effects-beyond-host-capabilities): static work tier in
  MIR, lazy task creation via work-stealing, dynamic size/depth cutoff, and hard opt-outs for
  `Secret[T]` and explicit sequential hints ([optimizer hints](iona-optimizer.md#hints-in-detail)).
  - *Proofs:* deferred for the scheduler and cost model (lazy task creation and cutoffs are
    performance heuristics over commuting work, preserving sequential meaning by construction).
    The soundness prerequisites are V2 `view`/exclusive `mut`/`splitMut` commutation
    (`Iona/V2/Resolution.lean`) and distinct-endpoint commutation (`P6`).
- [ ] **21. Build: permissions, grants and auditing.** A dependency reaches files, the network
  or the environment only if it is granted, and what was granted can be audited. This is the
  base of the supply-chain story.
- [ ] **22. Build: developer tools.** A formatter, a language server, documentation
  generation, stack traces and source maps, a debugger and a profiler.
- [ ] **23. Build: a foreign function interface.** The compiler cannot verify what a
  foreign call does, so it defaults to the top effect (all effects). Declarations may state a
  narrower `trusted` effect row, which `iona audit` prominently flags as trusted/unverified
  rather than forcing `*` grants for every C library dependency.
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
- [x] **Early exit in the main development.** Unified `blk`/`exit` with borrow-escape checks
  and strict resource cleanup is now proven in
  [`Iona/V2/`](../formalization/Iona/V2/) (`blk_exit_forbids_escaping_borrow`,
  `blk_strict_res_no_leak` in [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean)).
  [`EarlyExit.lean`](../formalization/Iona/Exit/EarlyExit.lean) stays as the earlier reduced
  model.
- [ ] **Recursion.** A function table with each body checked once, recursive calls and
  any number of parameters.
- [x] **P3 Linear soundness.** Every strict owner is consumed exactly once, no reference
  outlives its root, and no active borrow escapes a block (`strict_linear_no_leak` in
  [`Soundness.lean`](../formalization/Iona/V2/Soundness.lean); `blk_exit_forbids_escaping_borrow`
  and `blk_strict_res_no_leak` in [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean)).
- [~] **P5 Speculation (dropped).** Removed with `speculate`
  ([design revisions](iona-design-revisions.md#dropped-features)); replaced by O(1) Perceus value
  snapshots.
- [ ] **P6 Sessions.** Fidelity and deadlock freedom for tree topologies (CP/GV
  results), with buffered sends; that operations on distinct endpoints of one task commute;
  then exceptional asynchronous sessions ([concurrency and sessions](iona-semantics.md#concurrency-and-sessions)).
- [x] **Capability-only generics and counted objects.** Proven in
  [`Iona/V2/`](../formalization/Iona/V2/) (`hasVCmd_subst` in
  [`Typing.lean`](../formalization/Iona/V2/Typing.lean), `generic_parametric_no_dichotomy` and
  `nested_buf_slice_cow_safe` in [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean),
  `mut_cow_zero_copy_when_uniq` in [`Soundness.lean`](../formalization/Iona/V2/Soundness.lean)).
  Stored references are dropped in V2.
- [ ] **Runtime scheduler and allocator.** Mechanizing the M:N work-stealing scheduler,
  per-worker arenas with batched remote-free queues, and atomic refcounts for `Frozen` (deferred
  because these apply known runtime techniques).
- [ ] **Termination.** Soundness of the size-change check with size contracts, and
  productivity of processes on iterative sessions ([totality](iona-semantics.md#totality),
  [implementation](iona-implementation.md#termination)).
