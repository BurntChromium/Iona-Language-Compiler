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
- [x] **P0c By-reference match (V1; superseded by V2).** A view or edit match on a sum bound a
  reference to the payload, scoped to its arm; a write at any prefix of the scrutinee killed it.
  Replaced by V2 exclusive borrows in [`Iona/V2/`](../formalization/Iona/V2/).
- [x] **P1a Calls and callee aliasing (V1; superseded by V2).** Checked bodies against abstract,
  possibly aliasing parameter roots with `disjoint` clauses, returned references rooted in
  parameters, and inline callee bodies. Replaced by V2 exclusive `mut`/`splitMut` and
  capability-only generics in [`Iona/V2/`](../formalization/Iona/V2/).
- [x] **Audit & compound counterexamples (removed from tree; archived in git history).**
  Historical V1 proofs (`Audit/Failures.lean`, 4 theorems; `Audit/Compound.lean`, 10 theorems)
  demonstrating the soundness and modularity defects of V1 aliasable `edit` and type-based alias
  kills. Resolved by V2 below.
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

- [x] **1. Proof: joins (V1; superseded by V2).** V1 arm-disagreement reference kills; replaced
  by V2 `join_contexts` / `BelowV` joins in [`Iona/V2/`](../formalization/Iona/V2/).
- [x] **2. Proof: a reference with several origins (V1; superseded by V2).** V1 multi-origin
  reference sets; removed in V2 (replaced by first-class `Slice[T]` and Perceus RC).
- [x] **3. Proof: closures that capture references (V1; superseded by V2).** V1 contract-based
  non-storable reference captures (max two refs); replaced by V2 value-capturing first-class
  closures (`hof_view_closure_safe` in [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean)).
- [x] **4. Proof: reads (V1; superseded by V2).** V1 row-based read/write alias model; replaced
  by V2 exclusive `mut` and referentially transparent `view` borrows.
- [x] **5. Proof: commutation (P4; V1, memory commutation superseded by V2).** Two independent
  terms give the same state in either order. Memory commutation is now proved via
  `disjoint_mut_commute` and `view_referential_transparency` in
  [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean).
- [x] **6. Proof: splitting buffers (P2; V1, superseded by V2).** Standalone V1 split model
  where resize killed parts; replaced by `splitMut` and CoW `cowBuf` in
  [`Iona/V2/`](../formalization/Iona/V2/).
- [x] **7. Design: IR forms.** The typed core, the SIR, the MIR and the bytecode are
  specified, starting from [what the proofs require them to carry](iona-ir-requirements.md),
  in the [implementation reference](iona-implementation.md), which the build stages work
  from. Its queue holds questions that no build stage before sessions depends on.
- [x] **7a. Proof: buffers in the core (superseded by [`Iona/V2/`](../formalization/Iona/V2/)).**
  The V1 buffer files (`Buffer/Live.lean`, `CoreSound.lean`, `Owned.lean`, `Alias.lean`) were
  removed from the tree (archived in git history). Buffers, first-class CoW `Slice[T]`, disjoint
  `splitMut`, and ownership are now unified directly in `Iona/V2/*`, and V1
  alias-kill/pending-ref-sum integration is dropped.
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
- [~] **10f. Build: closures (speculate dropped; folded into `15b`).** `speculate` (along with VM
  trail-logging intrinsics and plain/logged dual-monomorphization) is dropped in favor of O(1)
  Perceus value snapshots ([design revisions](iona-design-revisions.md#dropped-features)). Under V2,
  first-class reusable closures capture non-strict values (no reference-capture alias kills),
  while one-shot closures may own what they capture; implementation completes under item `15b`.
  - *Proven:* unified value-capturing closures in [`Iona/V2/`](../formalization/Iona/V2/)
    (`hof_view_closure_safe` in [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean)),
    superseding removed V1 files (`Closure/ViewCall.lean`, `HiddenRoots.lean`, `OneShot.lean`,
    archived in git history).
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
  position and binds temporaries for references ([Use modes](iona-semantics.md#use-modes-borrows-and-uniqueness)), where the test form
  wrote modes. From here, surface programs run end to end. (V1's origin cap and trie recursion
  summaries were later superseded by V2's per-root borrow-count path trie in item `15b`; see
  [Ownership checking](iona-implementation.md#ownership-checking).)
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
    on values, and generic aliases. (References as type arguments were dropped in V2.)
  - *Tail-call drops:* `plan_shared` now uses binary-lifting LCA and `nearest_ok` (`O(N log N)`
    worst case) ([`tailcall.rs`](../crates/iona-sir/src/lower/tailcall.rs)). Still super-linear in
    two corner cases: a recursive group whose members tail-call many different functions while
    holding many values, and callees with reference parameters (which drop at each call site).
  - *Methods and pipes done:* `x.f` calls a method that takes only `self`. `mut self` (formerly
    `edit self`) on a temporary is allowed and the write is dropped with it.
  - *`Never`* ([rules](iona-implementation.md#rules-beyond-the-grammar)): the unconstrained
    type parameter. Built ([review notes](iona-review.md)).
  - *`?` on `Result` and error unions:* built. `release_exit` now skips non-heap temporaries;
    heap temporaries pending at an exit are still released per exit.
  - *One type checker:* done (including `intrinsic` table checking for stdlib declarations in
    [`decls.rs`](../crates/iona-desugar/src/decls.rs)).
  - *Open from audits (4, 5, 6, 7) and reference-rule review:*
    - Contiguous error-union widenings now emit inline `Rvalue::Widen` without per-pair helper
      functions ([`unions.rs`](../crates/iona-sir/src/lower/unions.rs)); non-contiguous union
      pairs still emit a helper function.
    - The index-id macro and two small printing helpers are written twice; `iona-resolve` and
      `iona-core` each check the shape of a lang item, by different rules
      ([`lang.rs`](../crates/iona-base/src/lang.rs)).
    - `iona-bench` copies the driver's pipeline order
      ([`pipeline.rs`](../crates/iona/src/pipeline.rs), [`surface.rs`](../crates/iona-bench/src/surface.rs)).
    - (V1 `Own` lending-chain walk, `calls.rs` contract cloning, and "holds a reference"
      duplication are retired/replaced by `own::borrow` in `15b`.)
  - *Later, in the optimizer:* where a retained `value` is only read, pass a zero-RC `view`/`local`
    borrow instead (Pass 9 in [iona-optimizer.md](iona-optimizer.md)).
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
  bounds and `where` clauses, associated types, trait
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
  - *Third slice done:* operator traits (`Eq`, `Ord`, `Add` and the rest) now operate on
    arbitrary-precision tagged `i63` / Perceus-RC'd heap `BigInt` `Int` values (off `wrap` mode).
  - *Fourth slice done:* associated types of kind `Type`. Left: trait type parameters, bounds on
    projections, projections in data fields, matching on
    a value of projection type in generic code, `derives`.
  - *Open from audits (6, 7, 8):*
    - A long supertrait chain still costs quadratic time; method lookup across a type's trait
      implementations is now O(1) via `Program::type_trait_methods`.
    - `Self` is found by its text, and is parameter 0 by convention.
    - Projection depth limit (`MAX_PROJECTION_DEPTH`) and parameter substitution
      (`assoc_subst_env`) are now shared across core, inference, and monomorphization
      ([`program.rs`](../crates/iona-core/src/program.rs),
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
    capacity, grow, delete and drop.
  - *Second slice done (V1; replaced in `15b`):* element reads (`buf_at`, `buf_at_edit`) through
    references in returned sums, matched at once, including forwarding accessors. (Dropped in V2
    in favor of first-class CoW `Slice[T]` and `mut`/`view` borrows.)
  - *Third slice done:* `Vec[T]` in [`std/vec.iona`](../std/vec.iona) as library code, and
    `v[i]` for `v.get i`.
  - *Fourth slice done:* `Slice[T]`: borrow, length, element reads, swap, copy, and
    `slice_split_mut` returning `Split[T]` (`ea45be2`).
  - *Fifth slice done (V1; retired in V2):* `Frozen[T]` (`freeze` and `frozen_slice`). V2 has no
    separate `Frozen[T]` capability tier; an immutable buffer is simply a shared `Buf[T]`/`Slice[T]`
    under Perceus RC.
  - *`Byte` done:* the primitive, one byte per buffer element, `bytes_compare`, and
    `byte_to_int`/`byte_from_int`. A literal is a `Byte` only where the expected type is already
    known. Left: string-literal byte conversions and checked `Int -> Option[Byte]` helper.
  - *Strings done:* `String` (now in [`std/prelude.iona`](../std/prelude.iona)) and `Bytes` in
    [`std/string.iona`](../std/string.iona), literals, length (`String.len`, `Bytes.length`),
    `byte_at`, `as_bytes`, `substring`, compare, concatenation, printing. `opaque` now hides
    fields. Left: the constant pool (a literal is built at run time) and literal patterns. `Eq`,
    `Ord` and `Add` are done.
  - *Resolved in `15b`:* first-class CoW `Slice[T]` (replacing the unchecked owned `Slice[T]`
    return), buffer element-type deduplication across `Own`/SIR/MIR, split-part and strict-owner
    reference rules, and the `std/string.iona` `slot-escape` bug in `Add::add`.
### Phase A — Demo v0 (usable experimental release for feedback)

- [ ] **15b. Cutover: V2 memory model and accepted language revisions.** Cuts the compiler and
  specification over to the proven [`Iona/V2/`](../formalization/Iona/V2/) model and the accepted
  revisions in [iona-design-revisions.md](iona-design-revisions.md).
  1. *Spec & IR sync (done):* [iona-semantics.md](iona-semantics.md),
     [iona-ir-requirements.md](iona-ir-requirements.md),
     [iona-architecture.md](iona-architecture.md), [iona-optimizer.md](iona-optimizer.md), and
     [iona-implementation.md](iona-implementation.md) are synced to V2 with `mut` exclusive borrows
     and optional `unique`/`local` boundary qualifiers (FQ1 & FQ2 approved).
  2. *3-tier capabilities & remove V1 leftovers (mostly done):* 3-tier lattice (`plain`, `value`,
     `strict`), `Strict`/`Plain`/`Send`/`Wire` bounds in `where` clauses (checked at instantiation
     in `iona-infer`), `speculate` removed, `TokenKind::Edit` → `TokenKind::Mut`, and `Frozen[T]`
     removed (`std/string.iona` migrated to Perceus-RC'd `Buf[Byte]`). Left: full removal of
     V1 `Contract` SCC loop (non-recursive singletons now skip the pre-pass; recursive SCCs still
     use `Contract::writes`/`returns` for kill tracking in `own::walk::calls`).
  3. *V2 `Own` pass (mostly done):* `Uniq` and `BoundaryQual` deduplicated into
     `iona-core::capability`, contextual `unique`/`local` parameter qualifiers lowered into
     `Named::qual` with call-site (`accepts_uniq`) and escape (`may_escape`) diagnostics (`804580d`),
     Perceus `Value` types retainable via `copyable_in` (keeping `Cap::Strict` move-only and
     `SliceCopy` `Plain`), iterative last-use `Value` `Copy`→`Move` (`5c4abc3`, cutting `string_run`
     from 177s to 0.51s), and O(N) `local_uniq` residue column carried on `Body`. Left: removing
     the V1 `Contract` SCC loop once `Terminate` reads call matrices directly.
  4. *Perceus CoW runtime, first-class `Slice`, & `split_mut` (done):* `Buf[T]` uses O(1) `Retain`
     (`frozen_copy_into`), `BufDelete` uses `heap.release`, `sir::Data::strict` distinguishes
     `Cap::Strict` from retainable `Cap::Value`, `sir::Function::uniq_locals` elides `Op::Cow` in
     MIR for statically unique receivers (`mut_cow_zero_copy_when_uniq`), and `Split[T]` +
     `slice_split_mut` lower to two zero-copy disjoint slice headers retaining the buffer (`ea45be2`).
  5. *Core arithmetic revisions (done):* in-house `BigInt` (`iona-bc/src/bigint.rs`) with byte
     serialization, `LSB = 1` tagged `i63` arithmetic and comparisons (`eval::*_i63`), `Heap`
     cold-path `BigInt` storage with `retain_int`/`release_int` Perceus RC, runtime intrinsics
     (`Runtime::IntAdd..IntRelease`), whole-VM tagged `i63` cutover across MIR lowering/glue
     (operators, `for` loops, `match`, buffer/slice/byte boundaries, `Operand::Const` typed by
     `Int` vs `Byte`), `DescTy::Byte` and `print.rs` decoding, `std/nonzero.iona`
     (`lang "non_zero_int"` `NonZeroInt.new`/`get`), and nonzero integer literal typing for
     `Lang::NonZeroInt` (`362887d`). `Float` NaN comparisons return `0` in `iona_bc::eval`.
- [x] **17. Build: termination (demo slice).** Stratified termination
  ([design revisions](iona-design-revisions.md#totality-termination-concurrency-and-failure)):
  built-in total iteration over finite ranges and collections (`for`/`fold`/ranges, replacing
  `int_pred` boilerplate), structural recursion on ADTs (with non-recursive `Vec.push`), and
  `partial fn` as an orthogonal qualifier (not a host effect) for general recursion. (Comptime and
  `Chan[S]` parts in Phase B `17 (rest)`.)
  - *`partial fn` & cross-SCC checking done:* contextual `partial fn` in surface syntax
    (top-level, type members, traits, impls), `(partial (fn ...))` in the textual core reader,
    `Def::partial` lowered in `iona-desugar` (with test wrappers marked `partial`), and
    `iona-check` rejecting total-calls-partial both within and across SCCs.
  - *Evidence & Paterson precision done:* `Own` resolves concrete trait method calls using carried
    `Evidence::Impl` (fixing false cycles in `std/string.iona`) and skips cycle edges for
    `Evidence::Param` per the Paterson conditions.
  - *Total `for` / range loops done:* `..` (`TokenKind::DotDot`) and `for p in start..end { body }`
    across `iona-syntax`, `iona-core`, `iona-resolve`, `iona-desugar`, `iona-infer`, `iona-check`,
    `iona-sir`, and `iona-mir` (counted loop, O(1) stack, terminating by construction).
  - *Library migration & enforcement done:* `std/vec.iona` `Vec.push` and `std/string.iona`
    `string_push` are non-recursive, `std/string.iona` `copy_run` uses `for k in i..n`, test
    countdown helpers are marked `partial fn`, and `terminate::ENFORCED = true`.
- [x] **16. Build: effects and resources (demo slice).** Host-only effect rows (`! { ... }`, no
  `host.` prefix and no `Div` or internal path effects mixed in), `!!` inferred per strongly
  connected component, Koka-style open function values (`{ℓ₁ | ?e}` on callback values while
  unannotated `pub fn` stays pure), containment of each inferred row in the declared one,
  `resource` declarations, and scoped provider overrides
  (`with clock = FakeClock { ... } { ... }`). (Index domains, scoped handles, dynamic-path
  `Err Denied`, `commute`, and manifest grants in Phase B `16 (rest)`.)
  - *First slice done:* effect rows, `!!` inferred per component, containment
    ([`iona-infer/src/effects.rs`](../crates/iona-infer/src/effects.rs),
    [`iona-core/src/effects.rs`](../crates/iona-core/src/effects.rs)).
  - *Second slice done:* `resource` declarations, operations called as `resource.op args`, and a
    trait method's row as its contract ([`iona-desugar/src/effects.rs`](../crates/iona-desugar/src/effects.rs)).
  - *Third slice done:* scoped provider overrides (`with clock = FakeClock { ... } { ... }`)
    end-to-end across syntax, resolve, core (`ResourceDef`/`ResourceOpInfo`/`Kind::With`/
    `Body::with_methods`), desugar, infer (provider method resolution + signature checking +
    O(N) effect discharge), own (`Tree::with_methods` remapping), SIR (`Stmt::WithProvider`/
    `Rvalue::HostCall`), MIR (`Op::PushProv`/`PopProv`/`HostCall` with provider slot window),
    bytecode (`pushprov`/`popprov`/`hostcall` + `PROVIDERS` section), and VM dynamic provider
    stack with frame-return unwinding and `Fault::NoProvider`. Generic call row propagation and
    discharge under `with` are tested.
  - *Fourth slice done (open function-value rows `{ℓ₁ | e}`, `Ty::Fn`, and first-class closures):*
    Phase 1 added `RowId`/`RowTail`/`EffRow`, `FnSigId`/`FnSig`/`Ty::Fn`, `Kind::FnRef`/
    `Kind::Closure`/`Kind::CallValue`, `Cap::Value`/`Cap::Strict` for `Ty::Fn`, open row tail syntax
    `{ℓ₁ | e}` in `iona-syntax`, lambda lifting and `TyFn` desugaring in `iona-desugar`, and
    Rémy–Leijen `RowVars` unification + open-tail instantiation + indirect-call effect propagation
    (with `with` discharge) in `iona-infer`. Phase 2 added V2 capture checks in `iona-check::own`,
    `Ty::Fn`/`Rvalue::MakeClosure`/`Rvalue::CallValue` in `iona-sir`, `Op::MakeClosure`/
    `Op::CallClo` in `iona-mir`, `mkclo`/`callclo` opcodes in `iona-bc`, and closure execution in
    `iona-vm`, with end-to-end VM tests in `crates/iona/tests/closures.rs`.
  - *Audit 8 fixed:* `CoveredSet` in `iona-core::effects` makes effect covering O(1) amortized
    per atom, with `EffectRow::union`/`is_covered_by` and equivalence tests (`1461a74`, `640c689`).
- [x] **26. Build: the standard library (demo slice).** `U64` plain primitive and bitwise/wrapping
  intrinsics (`std/internals/bits.iona`, `3cd2c26`), pure seeded WyRand PRNG (`std/prng.iona`) and
  FoldHash (`std/hash.iona`, `4f70617`), open-addressing `HashMap`/`HashSet` with metadata byte
  buffer (`std/containers/{map,set}.iona`, `d845e5a`), platform-agnostic host effects (`std/io.iona`,
  `std/fs.iona`, `std/os.iona`) plus `LinuxHostBackend` / non-Linux `UnsupportedHostBackend` in
  `iona-vm::host` (`129bd99`), and `RangeIter`/`SliceIter` + counted-loop combinators
  (`std/iter.iona`, `9d719ef`). (Remaining containers, network, and dense inline arrays in Phase B
  `26 (rest)`.)
  - *Open compiler bugs found during Phase 26 (punted — non-trivial):*
    - `buf_at_edit` + `for` + `match` on a 3-variant generic sum (`S[K, V] { | E | T | O U64 K V }`)
      writes `O 0 0 0` on the second probe step (`HashMap` uses parallel `states : Buf[Byte]`,
      `hashes : Buf[U64]`, and `entries : Buf[Option[Entry[K, V]]]` instead).
    - `Op::CallClo` with a `ref view T` argument (from `slice_at`) faults at runtime with
      `InvalidAccess(Null)` (`std/iter.iona` pulls owned values via `SliceIter.next` instead).
    - *(Fixed)* `iona-resolve`: a module and an imported resource of the same name (`import std.console with console` / `import std.env with env`) now resolve `resource.op` via the resource in [`walk.rs`](../crates/iona-resolve/src/walk.rs).
- [ ] **17a. Build: the optimizer (demo slice)** ([proposed design](iona-optimizer.md), awaiting
  approval). A framework and registry for passes over [MIR](iona-implementation.md#mir): each pass
  declares what it needs and preserves, passes are switched on by level and by name, and each is
  verified after it runs and benchmarked. Then the cheap demo passes: slot promotion, constant
  folding and propagation, dead code elimination, self tail calls to loop headers, and last retain
  to move. (CSE, inlining, LICM, read-only borrows, and hints in Phase B `17a (rest)`.)
  - *Framework & demo passes done (`1461a74`, `ead5865`):* `iona-mir::opt` registry (`PassId`,
    `PASSES`, `OptLevel` `O0`/`O1`/`O2`, post-pass `verify()`), `-O0`/`-O1`/`-O2` CLI flags
    (default `-O1`), single-block `SlotPromote`, `Simplify` (via `iona_bc::eval`), pure `DeadCode`
    with value compaction, and `SelfTailLoop`, with differential `O0` vs `O1` tests. Left:
    multi-block slot promotion, copy propagation, SIR last-copy-to-move, and benchmark runs vs `-O0`.
  - *Audit 6 fixed:* shared `is_intrinsic_int_view_param` helper in `iona-mir::build` (`1461a74`).
  - *Found by the design pass, and fixed:* scalar locals had stack slots and drop flags, and
    dumped MIR did not parse back.
  - *Found by Phase 26 profiling (`iter`: 9.4× Python, `hashmap`: 25.8× Python; `-O1` within ~6–11%
    of `-O0`):*
    - Ephemeral heap-boxed `Option`/`Result` values account for 99.99% of allocations in `iter`
      (475,040 allocs / 8.79 MB for 50k elements with only 8 peak live objects: `buf_push`
      `Result[Unit, T]`, `slice_at` `Option[view T]`, `SliceIter.next` `Option[T]`) and the bulk of
      `hashmap` (636,361 allocs / 11.07 MB for 10k keys). Needs inlining + scalar replacement /
      unboxed `Option`/`Result` return values + escape analysis.
    - Lack of inlining leaves hot wrappers (`read_state`, `read_hash`, `buf_at`, `u64_from_pair`,
      `Hasher` methods) and `Runtime::U64FoldMul` paying full call overhead per step.
  - *Unboxing passes done (`join-unbox`, `alloc-elide`):* `iona-mir::opt::join_unbox` unboxes
    non-escaping `Op::Alloc` boxes merged at join block parameters (e.g. `Option`/`Result` from
    `buf_push`/`buf_at`/`slice_at`) into scalar `(tag, payload)` block params;
    `iona-mir::opt::alloc_elide` eliminates single-block and dominating-block immutable non-escaping
    `Op::Alloc` boxes with trivial drops. Eliminated **57.9%** of heap allocations in `iter`
    (`475,040 → 200,009`) and **61.7%** in `hashmap` (`674,511 → 258,477`). Remaining allocations
    require cross-function inlining / multi-word unboxed returns.
- [ ] **18. Build: sessions and tasks (demo slice),** from the literature. Session declarations,
  `Chan`, multi-channel linear `select` with timers (preserving tree-topology CP/GV deadlock
  freedom), and the session intrinsics ([Sessions and tasks](iona-implementation.md#sessions-and-tasks)),
  run on the unified M:N work-stealing scheduler ([Tasks and host calls](iona-implementation.md#tasks-and-host-calls))
  with [per-worker arenas](iona-implementation.md#heap). Channels carry values by zero-copy
  ownership transfer (move or copy, never references); cross-worker frees use batched
  remote-free queues. (`isolate` supervision and lending crash semantics in Phase B `18 (rest)`.)
  - *Open:* static `spawn`/`Chan` boundary checking (ownership transfer and non-atomic → atomic RC
    promotion for cross-task `value` objects).
  - *Proofs:* deferred — M:N scheduling, per-worker arenas with remote-free queues, and atomic
    refcounts for cross-task `value` objects apply known runtime techniques (formalized later if
    desired). Only distinct-endpoint commutation (`P6` below) is genuinely new ground.
- [ ] **22. Build: developer tools (demo slice) & the [REPL](iona-implementation.md#repl).** A
  formatter, stack traces and source maps, and an interactive REPL for trying the language. (LSP,
  documentation generation, debugger, and profiler in Phase B `22 (rest)`.)

### Phase B — Differentiators & depth (after initial feedback)

- [ ] **15b (polish). Remaining arithmetic, error-union, and syntax revisions:** fixed-width
  `I64`/`U64`/`I32`/`Byte`, error-union aliases, symmetric widening and type patterns, `///` doc
  comments, pipe resolution fix, call/bracket disambiguation, and GAT projection bounds decoupled
  from strict Paterson checks.
- [ ] **16 (rest). Remaining effects and resources:** index domains through `Index` with their
  literals parsed at compile time, scoped capability handles (e.g., `fs.dir["./docs"]`),
  dynamic-path sandbox fallback returning `Err Denied`, `commute`, and grants read from the
  [manifest](iona-implementation.md#manifest-and-grants) and checked at load.
  - *Default host backend fallback done (`26db8b2`):* `iona-vm::host::HostBackend`
    (`LinuxHostBackend` / `UnsupportedHostBackend`) is wired as the fallback in `Op::HostCall`
    via load-time `ResourceDesc` / `HostCtor` resolution across all 11 canonical `HostOp`s
    (`console`, `file`, `env`, `rand`) when no dynamic `with` provider is active.
  - *ROI index domains, `commute`, `std.effects`, and manifest grants done (`f0682d8`, `c1ed4fb`):*
    shared `iona-base::index` (`PathGlob`, `NetAddr`, `UrlPrefix`, `parse_atom_str`),
    `lang "index" pub trait Index` + `IoError` in `std/effects.iona`, `std/io.iona` renamed to
    `std/console.iona` (fixing module/resource shadowing in `iona-resolve`), resource `index` and
    `commute` clauses, `SandboxedHostBackend` returning `PermissionDenied`, and static
    `manifest.iona` parsing (`--manifest` on `iona run`).
  - *Runtime-contained `DirHandle` done:* `std.fs.open_dir` / `DirHandle` (`read`, `write`, `list`,
    `metadata`) rejects escaping/absolute relative paths with `Err PermissionDenied` before calling
    `file.*`.
  - *Follow-up — statically narrowed capability handles:* syntax/desugar/infer support for
    `file.dir["./docs"]` where opening the handle carries `file.read["./docs/**"]` and handle
    methods discharge against the handle's scoped static effect row instead of unindexed `file.*`
    (alongside `Index.parse` once trait static functions land in Item 15, and full comptime
    evaluation of user `Index` impls in Item 17 rest).
- [ ] **17 (rest). Remaining termination:** total-only compile-time evaluation, and Par-style
  deadlock/livelock freedom for tasks holding a live `Chan[S]`.
- [ ] **17a (rest). Remaining optimizer passes and hints:** common subexpression elimination,
  inlining, loop-invariant code motion, and read-only retain-to-borrow. A call may be removed or
  moved only when its effects (16) and termination (17) show that this is unobservable. No pass may
  break the constant-time or erasure guarantees of secret values (27).
  - *Optimization hints (syntax decided):* one `@hint[…]` list (`NoOptimize`, `NoInline`,
    `Inline`, `Speed`, `Size`, `UncommonBranch` on branches) plus `hint.black_box` as an ordinary
    call ([hints in detail](iona-optimizer.md#hints-in-detail)).
- [ ] **18 (rest). Supervision and lending recovery:** local `spawn` stays shared-fate so local
  `Chan[S]` operations stay total; an explicit supervision boundary (`isolate`, returning
  `Result[T, Stop]`) isolates OOM and stack stops, reclaiming only the stopped task tree and
  cancelling sessions across the boundary (resolving the contradiction in
  [iona-implementation.md](iona-implementation.md)). Lending is a protocol that sends a value and
  receives it back, and it must say what a crashed borrower loses. A stopped task tree's memory is
  reclaimed by marking from the surviving roots through the layouts' pointer maps
  ([Stops](iona-implementation.md#stops)). The unit already carries the maps.
- [ ] **21. Build: permissions, grants and auditing.** A dependency reaches files, the network
  or the environment only if it is granted, and what was granted can be audited. This is the
  base of the supply-chain story.
- [ ] **22 (rest). Remaining developer tools:** a language server, documentation generation, a
  debugger, and a profiler.
- [ ] **22a. Build: an in-language benchmark harness (`benchmarks { ... }` / `iona bench`).**
  Mirrors `test` / `tests { ... }` (`14a`) using the same semantic pattern with benchmark names
  and runner reporting (separate from the Rust-side Criterion harness in `crates/iona-bench`).
- [ ] **26 (rest). Remaining standard library:** containers beyond `List`, `Vec`, maps, and sets
  (trees, B-trees, queues); remaining host effects (network, system randomness); and small dense
  arrays stored inline.
- [ ] **27. Build: `Secret[T]`** for personal data, keys and the like. The value is read only
  through an explicit `.reveal`. Every serialization redacts it, through traits. Comparison is
  constant-time for types that allow it (byte sequences and arrays of equal size).
- [ ] **23. Build: a foreign function interface.** The compiler cannot verify what a
  foreign call does, so it defaults to the top effect (all effects). Declarations may state a
  narrower `trusted` effect row, which `iona audit` prominently flags as trusted/unverified
  rather than forcing `*` grants for every C library dependency.

### Phase C — Scale & ecosystem (after users exist)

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
- [ ] **24. Build: distribution of libraries.** The library system and dependency management,
  with permissions part of what a dependency declares and is granted, and language versioning.
- [ ] **25. Build: signed packages and dependencies, and reproducible builds,** so that a
  package's author is known and its build can be checked against its source.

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
- [Higher-kinded types and GATs](iona-implementation.md#higher-kinded-types-and-gats) (moved out of
  item 15).

## Later formalization

Standard results, or extensions of what is proven, to formalize once the compiler
exists.

- [ ] **Effects, categorically.** An older Iona repository (the last before IsoRev) has a
  categorical semantics of ROI effects. Bring it in, with the foreign call as the top effect.
- [x] **Early exit in the main development.** Unified `blk`/`exit` with borrow-escape checks
  and strict resource cleanup is now proven in
  [`Iona/V2/`](../formalization/Iona/V2/) (`blk_exit_forbids_escaping_borrow`,
  `blk_strict_res_no_leak` in [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean)).
  (The earlier reduced model `Exit/EarlyExit.lean` was removed from the tree; archived in git
  history.)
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
  per-worker arenas with batched remote-free queues, and atomic refcounts for cross-task `value`
  objects (deferred because these apply known runtime techniques).
- [ ] **Termination.** Soundness of the size-change check with size contracts, and
  productivity of processes on iterative sessions ([totality](iona-semantics.md#totality),
  [implementation](iona-implementation.md#termination)).
