# Iona language specification (V2)

Iona's semantics, stated precisely enough to implement and mechanize. The Lean 4 development under
[`formalization/Iona/V2/`](../formalization/Iona/V2/) is the executable authority for the V2 memory
model; the V1 counterexamples it supersedes live under
[`formalization/Iona/Audit/`](../formalization/Iona/Audit/).
[The compiler architecture](iona-architecture.md) describes how the compiler is layered, and
[the implementation reference](iona-implementation.md) specifies each representation, algorithm,
and handoff.

## Overview

To users, Iona looks like a normal functional programming language with effects. Underneath, it
combines a 3-tier capability lattice, Perceus reference counting with copy-on-write (CoW) buffers,
inferred zero-RC scoped borrows, exclusive path-disjoint `mut` borrows, strict linear session
endpoints, and least-privilege host effects. There is no garbage collector, no runtime lock
acquisition for normal code, and no lifetime annotations.

Effects enforce least privilege. A function's effect row (`! { ... }`) states every external host
authority it can use, so a dependency cannot reach the file system, the network, the clock, or
remote nodes unless its signature says so and the project manifest grants it.

Iona retains the functional style of the original Iona and the sessions, host effects, and surface
shape of IsoRev, while dropping IsoRev's reversibility, aliasable `edit` references, type-based
alias kill sets, second-class stored references, manifest arithmetic dialects, and `speculate`
(replaced by O(1) Perceus value snapshots).

## Lean formalization map

Implementers should cross-check every memory-model rule against these verified Lean 4 modules (zero
`sorry`s, zero custom `axiom`s):

| Module | Contents |
| --- | --- |
| [`V2/Syntax.lean`](../formalization/Iona/V2/Syntax.lean) | `Cap` (`plain`, `value`, `strict`), `Cap.join`, `VTy`, `capOf`, `capOf_subst`, `VStep` (`fst`, `snd`, `splitL`, `splitR`), `VPath`, `VPath.comp`, `split_incomp`, `Uniq` (`uniq`, `shared`), `VEntry`, `VCmd` |
| [`V2/Heap.lean`](../formalization/Iona/V2/Heap.lean) | `Heap`, `HCell`, `HObj` (`buf`, `res`), `Val`, `incVal`, `decVal`, `decAddr`, `cowBuf`, `ValTy`, `HeapTyped`, `RankOk`, `AllRcOne`, `NoStrictPtrs` |
| [`V2/Typing.lean`](../formalization/Iona/V2/Typing.lean) | `HasMutConflict`, `HasAnyBorrowConflict`, `BelowV`, `VReaches`, `VDone`, `joinUniq`, `HasVCmd`, `hasVCmd_subst`, `hasVCmd_no_alias_kill` |
| [`V2/Eval.lean`](../formalization/Iona/V2/Eval.lean) | `BTarget`, `BorrowEnv`, `getSteps`, `setSteps`, `CloTable`, computable evaluator `veval` |
| [`V2/HeapLemmas.lean`](../formalization/Iona/V2/HeapLemmas.lean) | `plain_incVal_eq`, `plain_decVal_eq`, `HeapOk`, `incVal`/`decVal`/`cowBuf` preservation lemmas |
| [`V2/Soundness.lean`](../formalization/Iona/V2/Soundness.lean) | `VInv`, `CloTableOk`, `veval_sound`, `strict_linear_no_leak`, `mut_cow_zero_copy_when_uniq` |
| [`V2/Resolution.lean`](../formalization/Iona/V2/Resolution.lean) | Concrete resolution of all 4 audit failures and all 10 compound failures |
| [`Audit/Failures.lean`](../formalization/Iona/Audit/Failures.lean) | 4 historical V1 soundness counterexamples |
| [`Audit/Compound.lean`](../formalization/Iona/Audit/Compound.lean) | 10 V1 composition/modularity counterexamples |

## Totality

Iona is total in the sense that a well-typed program never panics: every operation is defined for
every input it can receive, inspired by Par.

- **Partial operations return values.** Indexing, parsing, checked conversions, and fallible host
  operations return `Option` or `Result`. Matches are exhaustive.
- **Arithmetic and comparisons.** Default `Int` is tagged arbitrary-precision: values in
  `[-2^62, 2^62 - 1]` are unboxed single machine words (tag bit `0 = 0`), with cold refcounted
  `BigInt` heap promotion on overflow (tag bit `0 = 1`). `+`, `-`, and `*` never wrap, never
  panic, and never require `?`. Manifest arithmetic modes (`wrap`, `saturate`, `checked`) are
  dropped; operators have one fixed meaning across every Iona file.
  - Fixed-width numeric types (`I64`, `U64`, `I32`, `Byte`) live in `std` with explicit
    `.wrapping_*`, `.checked_*`, and `.saturating_*` methods for binary formats, cryptography,
    packed buffers, and FFI.
  - Division and remainder are total via `NonZeroInt` (`NonZeroInt.new : Int -> Option[NonZeroInt]`).
    Nonzero integer literals coerce directly to `NonZeroInt`, so `n / 2` and `x % 16` return `Int`
    with zero `?` and zero runtime check. Runtime divisors use `NonZeroInt.new y?` or
    `div_checked -> Option[Int]`. Silent `x / 0 = 0` is eliminated.
  - Floats follow IEEE 754; float-to-`Int` conversion saturates with `NaN` converting to `0`.
    `PartialOrd` (with `partial_cmp -> Option[Ordering]` and `lt`/`le`/`gt`/`ge`) is separated
    from total `Ord` (or `Ord` uses IEEE 754 `totalOrder`) so `NaN > 1.0` is never `True`.
- **Stops and supervision.** Resource limits and unmodelled host failures (heap exhausted, stack
  depth exhausted, buffer limit, interrupt) produce a *stop* from a closed code set. Local `spawn`
  shares fate within its supervision scope so local `Chan[S]` operations stay total. An explicit
  supervision boundary `isolate : (once fn () -> T) -> Result[T, Stop]` catches stops for servers
  and REPL cells, reclaiming only the stopped task tree and cancelling sessions that cross the
  boundary. Programs cannot catch a stop inside a non-isolated task.
- **Faults.** A compiler or VM bug is a *fault*, never language behavior.
- **Stratified termination.**
  - Built-in total iteration (`for` / `fold` over finite ranges and collections) terminates by
    construction without `int_pred` countdown boilerplate.
  - Structural recursion on inductive ADTs stays checked by size-change descent; `Vec.push` is
    non-recursive.
  - General recursion (QuickSort, graph search, parsers, fixed-point solvers) is written with the
    orthogonal function qualifier `partial fn` (like `once fn`, **not** a host effect). Total `fn`
    is accepted wherever `partial fn` is expected (`fn <: partial fn`).
  - Compile-time evaluation requires total `fn` (still bounded by a step and memory budget).
  - Tasks holding a live `Chan[S]` preserve Par-style deadlock and livelock freedom: each loop
    iteration over a recursive session takes a session step (`stepped`), and `partial` calls are
    disallowed while a `Chan` is live (or propagate `partial` explicitly).

The compiler's termination check is in the [implementation reference](iona-implementation.md#termination).

## Values and capabilities

Every type has one capability in the 3-tier lattice `plain ≤ value ≤ strict`
([`Cap`](../formalization/Iona/V2/Syntax.lean#L28)):

| Capability | Copy / Retain | Drop | Runtime behavior | Examples |
| --- | --- | --- | --- | --- |
| `plain` | bits (no-op) | trivial (no-op) | zero RC traffic (`plain_incVal_eq`, `plain_decVal_eq`) | `Int` fast path, `I64`, `U64`, `I32`, `Byte`, `Float`, `Bool`, non-recursive plain records/sums |
| `value` | O(1) retain (`incVal`) | eager release (`decVal`) | Perceus RC; branchless in-place mutation/CoW when `rc == 1` (`mut_cow_zero_copy_when_uniq`), copy only when `rc > 1` | `Buf[T]` (non-strict `T`), first-class `Slice[T]`, `String`, `Bytes`, `Vec[T]`, closures, recursive ADTs, records/sums holding any `value` |
| `strict` | none (linear) | none (must close) | consumed exactly once by its protocol/close op (`strict_linear_no_leak`) | `Chan[S]`, `Remote[S]`, `Buf[T]` (strict `T`), records/sums/`Option`/`Result`/`Vec` holding any `strict` |

- **Capability join** ([`Cap.join`](../formalization/Iona/V2/Syntax.lean#L35)): a record or sum's
  capability is the join of its fields (`strict` dominates `value`, which dominates `plain`).
- **Recursive types and buffers** ([`capOf`](../formalization/Iona/V2/Syntax.lean#L76)):
  recursive ADTs are `value` (or `strict` if any field is `strict`). `Buf[T]` is `value` when `T`
  is non-strict and `strict` when `T` is `strict`. First-class `Slice[T]` requires non-strict `T`
  and is always `value`.
- **Generic bounds and opaque types.** Unbounded type parameters default to `≤ value` (non-strict).
  Explicit capability/property bounds are `Plain`, `Strict`, `Send`, and `Wire`. `Option[T]`,
  `Result[T, E]`, `Vec[T]`, and `Buf[T]` accept `Strict` elements. Both `opaque` types and generic
  type variables expose **only** their `Cap`, never their interior representation
  ([`hasVCmd_subst`](../formalization/Iona/V2/Typing.lean#L327),
  [`hasVCmd_no_alias_kill`](../formalization/Iona/V2/Typing.lean#L594)).
- **Sendability.** `Send` holds for types with no escaping borrows (`local`); `Wire` holds for
  `Send` types containing no closures and no `Chan[S]`.

## Use modes, borrows, and uniqueness

Normal Iona code writes no borrow keyword on read parameters and no lifetime annotations anywhere:

- **Default parameters `(x : T)`:** the compiler infers either a zero-RC scoped `view` borrow
  (`VEntry.view` — touching only `BorrowEnv`, zero heap writes and zero RC traffic) or an owned
  move/retain depending on how the callee uses `x`.
- **Exclusive mutable parameters `(x : mut T)`:** `mut` borrows (`VEntry.mut`) are genuinely
  exclusive and path-disjoint. No active `view` or `mut` borrow may overlap the path being
  borrowed mutably (`HasAnyBorrowConflict`), and no `mut` borrow may overlap an active `view`
  borrow (`HasMutConflict`).
- **Disjoint buffer splitting (`split_mut`):** splitting a `mut` buffer borrow produces two
  incomparable child borrows tagged `splitL id` and `splitR id` (`split_incomp` in
  [`V2/Syntax.lean`](../formalization/Iona/V2/Syntax.lean)). Both halves can be mutated or passed
  to `mut` closures simultaneously without `disjoint` or `from` annotations
  ([`splitMut_disjoint_safe`](../formalization/Iona/V2/Resolution.lean#L852)).
- **Static uniqueness (`uniq` vs `shared`):** [`Uniq`](../formalization/Iona/V2/Syntax.lean)
  tracks whether a live `value` binding is statically known to have `rc == 1` (`AllRcOne` in
  [`V2/Heap.lean`](../formalization/Iona/V2/Heap.lean)). `retainCopy` and `makeSlice` degrade
  non-`plain` sources to `shared` (O(1) RC bump). `mut` buffer operations use `cowBuf`, which is a
  branchless in-place update when `rc == 1` ([`mut_cow_zero_copy_when_uniq`](../formalization/Iona/V2/Soundness.lean#L3654))
  and copies only when `rc > 1`.
- **Optional OxCaml-style boundary annotations (FQ1):** normal code leaves these omitted; they are
  opt-in on performance-critical library boundaries where a type-checked guarantee beats a silent
  hint:
  - `unique T`: requires static `Uniq.uniq` (`rc == 1`) at the boundary, guaranteeing branchless
    in-place mutation or reuse. One-way subtyping `unique T <: T` degrades smoothly to Perceus
    `shared` when a value is aliased.
  - `local T`: guarantees a zero-RC scoped `view` borrow that cannot escape into heap data, return
    values, or escaping closures (`VDone`). One-way subtyping `T <: local T` accepts any value with
    zero RC traffic.
- **No last-use annotations and no second-class stored references.** Slices (`Slice[T]`), closures,
  and strings are ordinary first-class `value` types. Returning a value from a function or storing
  it in a record or `Option`/`Result` works uniformly via Perceus RC.

## Types and paths

```
τ ::= Int | I64 | U64 | I32 | Byte | Float | NonZeroInt
    | D[τ̄] | Buf[τ] | Slice[τ] | (τ̄) →ε τ | Chan[S] | Remote[S]
    | α | opaque id c
m ::= view | mut
q ::= unique | local                                 (optional boundary qualifiers)
s ::= fst | snd | splitL id | splitR id              (VStep in V2/Syntax.lean)
π ::= x · s*                                         (VPath in V2/Syntax.lean)
```

- **Path comparability (`VPath.comp`):** two paths are comparable when they share the same root `x`
  and one step list is a prefix of the other (`stepsPref`). Because `splitL id` and `splitR id`
  differ at the split position, they are incomparable (`split_incomp`) — disjointness is purely
  syntactic. Product projection steps (`fst`, `snd`) navigate runtime values (`getSteps`,
  `setSteps`); split steps only refine borrow ranges (`BTarget.range`).
- **Error unions.** `E₁ | E₂` is commutative and idempotent with capability `Cap.join` over its
  members. `alias` declarations may name error unions. Both constructors and variables widen
  symmetrically into a superset union. Matches support type/subset patterns
  (`| e : IoError -> ... | rest -> Err rest`) in addition to constructor patterns.
- **Surface parameter modes.** Normal value parameters omit `view`; writable parameters use `mut`
  (`(self : mut Self)`). Optional `unique` and `local` qualify parameter or result boundaries.

## Borrow exclusivity and Perceus transitions

Instead of V1's `Write`/`Consume` timestamp kills and type-based alias kill sets, V2 enforces
safety through four simple predicates in [`V2/Typing.lean`](../formalization/Iona/V2/Typing.lean):

- **`HasMutConflict Γ p`:** true when some live `mut` entry in `Γ` has a path comparable with `p`.
  Guards `borrowView`, `retainCopy`, `makeSlice`, `sliceGet`, and `callClo` on the callee.
- **`HasAnyBorrowConflict Γ p`:** true when some live `view` or `mut` entry in `Γ` has a path
  comparable with `p`. Guards `borrowMut`, `move`, `drop`, `pair`/`unpair`/`inl`/`inr`/`case`,
  `bufPush` (on the pushed element), `writeMut` (on the written value), `closeRes`, `wrapOpaque`,
  `mkClo` (on the captured value), and `callCloVal` (on the argument).
- **`BelowV Γ' Γ`:** branch-join and early-exit context ordering. Entries either agree, record
  `gone` joining `none`/`gone`, or degrade a non-strict `uniq` value to `shared` (zero runtime
  work). One-sided consumption of a `value` inserts an explicit `drop`; one-sided consumption of a
  `strict` value is a type error.
- **`VDone d Γ`:** block-exit obligation for `blk d c` and `exit`. Destination `d` holds a `val`
  (never a `view` or `mut` borrow), and every other variable is `none` or `gone` — guaranteeing zero
  escaping borrows and zero leaked `strict` resources.

There are **no** alias kill sets, **no** origin sets, **no** 8-origin cap, and **no** inspection of
`opaque` or generic `tvar` interiors.

## Typing judgment

`HasVCmd Ex Γ c o` ([`V2/Typing.lean`](../formalization/Iona/V2/Typing.lean#L92)) maps an input
context `Γ : Var → Option VEntry` (`val u τ`, `view root p τ`, `mut root p τ`, or `gone`) and
exit postcondition `Ex` to an optional output context `o` (`none` when execution always exits via
`exit`). Key rule groups:

- **Values (`lit`, `pair`, `unpair`, `inl`, `inr`, `move`, `wrapOpaque`):** consuming a source
  requires `¬ HasAnyBorrowConflict` and sets the source to `gone`. `pair` sets result uniqueness to
  `joinUniq ua ub`. `wrapOpaque` records only `capOf τ`.
- **Perceus fallback & drop (`retainCopy`, `drop`):** both forbid `capOf τ == .strict`. For `plain`
  values, `retainCopy` keeps the source `uniq` and produces a `uniq` copy with zero RC work; for
  `value` types, it bumps RC (`incVal`) and degrades both source and copy to `shared`. `drop`
  requires `¬ HasAnyBorrowConflict` and releases via `decVal`.
- **Buffers & first-class slices (`newBuf`, `bufPush`, `bufPop`, `bufResize`, `makeSlice`, `sliceGet`):**
  `bufPush`, `bufPop`, and `bufResize` require a non-split `mut` borrow on the buffer and run
  through `cowBuf` (in-place when `rc == 1`, CoW clone when `rc > 1`). `makeSlice` bumps the
  buffer's RC, degrades the buffer to `shared`, and returns a first-class `shared Slice[e]` (for
  non-strict `e`). `sliceGet` reads safely through that retained backing buffer, returning
  `Option[e]` (`inl elem` with `incVal` or `inr 0`) even after the outer buffer is mutated or
  resized ([`nested_buf_slice_cow_safe`](../formalization/Iona/V2/Resolution.lean#L421)).
- **Strict resources (`newRes`, `closeRes`):** `newRes` creates a `uniq .res` (`strict`). Only
  `closeRes` (requiring `¬ HasAnyBorrowConflict`) consumes it; `drop`, `retainCopy`, `mkClo`,
  `makeSlice`, `sliceGet`, `readView`, and `writeMut` all forbid `strict`.
- **Borrows (`borrowView`, `borrowMut`, `splitMut`, `endBorrowView`, `endBorrowMut`, `readView`, `writeMut`):**
  `borrowView` steps through products (`prodOnly`) and checks `¬ HasMutConflict`. `borrowMut` steps
  through products and checks `¬ HasAnyBorrowConflict`. `splitMut` replaces a `mut` buffer borrow
  with two incomparable `splitL id` and `splitR id` borrows. `endBorrow` touches only `BorrowEnv`
  (zero heap writes, zero RC traffic). `readView` yields a `uniq` copy for `plain` or retains and
  degrades root/result to `shared` for `value`. `writeMut` requires a non-split `mut` borrow and
  replaces the target (decrementing the old value).
- **Closures (`mkClo`, `callCloVal`, `callCloMut`):** reusable closures capture non-strict values
  (no reference-capture alias kills); `once fn` closures may own `strict` captures
  ([`OneShot.lean`](../formalization/Iona/Closure/OneShot.lean)). `callCloVal` checks
  `¬ HasMutConflict` on the closure and `¬ HasAnyBorrowConflict` on the argument; `callCloMut`
  passes a `mut` borrow directly without consuming it.
- **Control flow & early exit (`case`, `blk`, `exit`):** `case` joins arms via `BelowV` (`VReaches`).
  `exit` checks `Ex Γ` and yields `none`. `blk d c` instantiates `Ex` to `BelowV Γ'` and checks
  `VReaches Γ' o` and `VDone d Γ'`.

## Soundness

The operational evaluator [`veval`](../formalization/Iona/V2/Eval.lean#L65) runs over a
refcounted heap (`Heap`), environment (`Env`), and borrow table (`BorrowEnv`). The invariant
[`VInv`](../formalization/Iona/V2/Soundness.lean) maintains:

- **`HeapOk`:** every live cell has exact RC matching environment + heap references (`liveRefs`),
  every `.res` cell has `rc == 1`, and every `Buf` of `strict` elements has `rc == 1`.
- **`HeapTyped` & `RankOk`:** buffer elements are well-typed and acyclic (so `decVal` terminates).
- **`AllRcOne`:** every pointer inside a `uniq` value has `rc == 1` and appears at most once.
- **Borrow invariants:** active `view`/`mut` borrows resolve to valid subtrees at their static
  types, no `mut` overlaps any comparable borrow (`mut_excl`), and live splits on the same root
  carry disjoint ranges (`split_disj`).

Key proven theorems (zero `sorry`s, zero custom `axiom`s):

- [`veval_sound`](../formalization/Iona/V2/Soundness.lean#L980): well-typed commands never get stuck
  and preserve `VInv`.
- [`strict_linear_no_leak`](../formalization/Iona/V2/Soundness.lean#L3612): exiting a block clears
  `BorrowEnv`, leaves zero live `.res` cells when the result is non-strict, and leaves an empty heap
  when the result is `plain`.
- [`mut_cow_zero_copy_when_uniq`](../formalization/Iona/V2/Soundness.lean#L3654): mutating a `uniq`
  buffer runs completely in-place with zero allocation and zero element copying.
- [`hasVCmd_subst`](../formalization/Iona/V2/Typing.lean#L327) &
  [`hasVCmd_no_alias_kill`](../formalization/Iona/V2/Typing.lean#L594): capability-only
  parametricity and zero opaque abstraction leaks.
- **All 4 audit failures and 10 compound failures resolved** in
  [`Resolution.lean`](../formalization/Iona/V2/Resolution.lean):
  `nested_buf_slice_cow_safe`, `mut_excludes_inner_borrow`, `generic_parametric_no_dichotomy`,
  `opaque_rep_swap_preserves_caller`, `hof_view_closure_safe`, `blk_exit_forbids_escaping_borrow`,
  `blk_strict_res_no_leak`, `splitMut_disjoint_safe`, `view_referential_transparency`, and
  `disjoint_mut_commute`.

## Effects

An effect row (`! { ... }`) lists **host authority only** (e.g., `fs.read["./docs/**"]`,
`net.send["api.example.com"]`, `node.spawn`). No `host.` prefix is used, and neither divergence
(`partial fn`) nor internal path/session labels appear in `! { ... }`.

- **Open function values (Koka rule).** Unannotated `pub fn` stays strictly pure (`! {}`). When a
  function with a closed row `! {ℓ₁}` is used as a value (callback argument, branch arm), it
  instantiates with an open tail `{ℓ₁ | ?r}` so pure and effectful callbacks mix without general
  subtyping. `Row` kind is inferred from `! E` position in signatures.
- **Scoped capability handles.** Handles such as `let docs = fs.dir["./docs"]` carry the static
  effect `fs.read["./docs/**"]`; `docs.read rel_path` enforces containment dynamically at the
  handle boundary without widening the static row.
- **Dynamic-path sandbox fallback.** Unindexed calls with runtime user paths are checked at run
  time against manifest bounds, returning `Err Denied` (a domain `Result`, not a stop) when out of
  bounds, and flagged explicitly by `iona audit`.
- **Scoped provider overrides.** `with clock = FakeClock { ... } { ... }` swaps a host provider
  vtable for a block's extent (non-resumable, no delimited continuations), enabling pure tests
  without OS grants.
- **Manifest grants and narrow FFI claims.** Only the project manifest grants authority (separately
  for Build, Test, Run, and Audit). FFI declarations default to top effect (`*`) but may claim a
  narrower `trusted` effect row, prominently flagged as trusted/unverified by `iona audit`.

## Concurrency and sessions

Evaluation is sequential left to right. Concurrency uses binary linear session types:

```
S ::= !τ.S | ?τ.S | ⊕{ℓ : S} | &{ℓ : S} | end | rec X.S | X
```

- **Local tasks and `select`.** `spawn` creates a task and fresh channel pair on a shared M:N
  work-stealing scheduler with tree topologies (CP/GV deadlock freedom). Multi-channel linear
  `select` across ready receive/offer endpoints and timer channels preserves tree-topology
  deadlock freedom while enabling timeouts, cancellation, and fan-in. Sends are asynchronous
  (buffered with backpressure); values transfer by move or O(1) retain (never `local` borrows).
  Local `spawn` shares fate within its enclosing `isolate` boundary (or top-level invocation) so
  local `Chan[S]` operations stay total.
- **Supervision (`isolate`).** `isolate : (once fn () -> T) -> Result[T, Stop]` isolates OOM and
  stack stops, reclaiming only the stopped task tree and cancelling sessions crossing the boundary.
- **Remote peers.** `Remote[S]` models partial failure with exceptional asynchronous session types
  returning `Result[_, Cancelled]`; `cancel` abandons an endpoint mid-protocol. Values crossing
  nodes must satisfy `Wire`.
- **Automatic parallelism.** Independent subterms commute when neither mutates a path comparable
  with one the other reads or mutates, licensed by
  [`view_referential_transparency`](../formalization/Iona/V2/Resolution.lean#L911),
  [`disjoint_mut_commute`](../formalization/Iona/V2/Resolution.lean#L921), and
  [`splitMut_disjoint_safe`](../formalization/Iona/V2/Resolution.lean#L852), plus declared host
  `commute` rules.

## Speculation (dropped)

`speculate` is dropped. Under V2 Perceus value semantics, an O(1) snapshot binding replaces
transactional rollback without VM trail logging or plain/logged dual-monomorphization, and
supports arbitrary error payloads (`String`, error unions, structured values).

## Compiler pipeline

Source is lexed, parsed, resolved, and desugared into the postorder core. `Infer` decides types,
trait evidence, Koka open effect rows, and match exhaustiveness. `Own` runs one linear pass per
function (using a per-root borrow-count path trie, matching `HasVCmd` in `V2/Typing.lean`) to decide
use modes, uniqueness (`uniq`/`shared`), scoped `view`/exclusive `mut` borrows, Perceus retains and
drops, and size relations. `Terminate` checks stratified termination per recursive SCC, and
`Effects` checks host-row containment. Lowering emits SIR, monomorphization specializes generics,
and Build MIR expands capabilities into SSA instructions and Perceus RC/CoW operations for the
bytecode VM (and later native code). See [architecture](iona-architecture.md) and
[implementation reference](iona-implementation.md).

## Open decisions

- **Shared servers.** Sessions beyond tree topologies need priorities for deadlock freedom; deferred.
- **Delegation across nodes.** Sending a `Remote[S]` endpoint across a remote channel; deferred.
- **Recursion through higher-order functions.** Sized parameters (e.g., `size t = 1 + sum (map size t.children)`) are deferred; until then use `partial fn`.
