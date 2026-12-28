# What the proofs require of the IRs (V2)

Lists the facts that the proven V2 model ([`formalization/Iona/V2/`](../formalization/Iona/V2/))
consumes and produces, which the typed core, SIR, and MIR must carry, and what remains outside the
V2 proofs. The rules are in [iona-semantics.md](iona-semantics.md), the layers in
[iona-architecture.md](iona-architecture.md), and the exact algorithms and encodings in
[iona-implementation.md](iona-implementation.md).

## Facts to carry

Each fact is decided once by one layer and carried forward as data.

| Fact | Content | Lean anchor | Why |
| --- | --- | --- | --- |
| Capability | `plain \| value \| strict`, computed via `Cap.join` | `V2/Syntax.lean`: `Cap`, `capOf`, `capOf_subst` | Decides copy/retain/drop expansion, `Buf` capability, and `strict` restrictions without inspecting `opaque` or `tvar` interiors |
| Uniqueness | `uniq \| shared` per `value` binding/op | `V2/Syntax.lean`: `Uniq`; `V2/Heap.lean`: `AllRcOne` | Allows branchless in-place mutation/CoW and reuse when statically `uniq`, falling back to `rc == 1` when `shared` |
| Borrow kind & path | `view` or `mut`, root local, steps (`fst`, `snd`, `splitL id`, `splitR id`) | `V2/Syntax.lean`: `VEntry`, `VStep`, `VPath`, `VPath.comp` | Enforces `HasMutConflict` / `HasAnyBorrowConflict` in `Own`; SIR verifies lexical borrow scoping (`end_borrow`) |
| Boundary qualifier | optional `mut`, `unique`, or `local` on parameter/result signatures | `V2/Typing.lean`: `VDone`, `Uniq.uniq` | Checks caller exclusivity (`mut`), static uniqueness (`unique`), and non-escape (`local`) across module/call boundaries |
| Join result | `BelowV`: agreement, `gone` join, or `uniq ⊓ shared = shared`, plus explicit one-sided drops | `V2/Typing.lean`: `BelowV`, `VReaches` | Keeps branch joins linear with zero leaks and rejects mismatched `strict` values |
| Block exit | `VDone`: destination holds a `val`, all other locals `none`/`gone`, zero active borrows | `V2/Typing.lean`: `VDone`; `V2/Resolution.lean`: `blk_exit_forbids_escaping_borrow` | Ensures `blk`/`exit` (and `?` early return) never leaks `strict` values or escapes borrows |
| Perceus actions | explicit `retain`, `drop`, `release`, `cow_buf` | `V2/Heap.lean`: `incVal`, `decVal`, `cowBuf` | MIR lowers `value` ops directly to refcount traffic and CoW without re-deriving ownership |
| Commutation facts | disjoint `view` / exclusive `mut` / `splitMut` + declared host `commute` | `V2/Resolution.lean`: `view_referential_transparency`, `disjoint_mut_commute`, `splitMut_disjoint_safe` | Licenses MIR reordering and automatic parallelism on independent subterms |

## Rules an IR must not lose

- **Capabilities never leak interiors.** Generic `tvar` and `opaque` types carry only their `Cap`
  (`hasVCmd_subst`, `hasVCmd_no_alias_kill`). No IR may depend on alias-kill type sets or private
  representations.
- **No V1 alias-kill machinery.** Type-based alias kills, origin sets, the 8-origin cap, type
  buckets, `disjoint`/`from` signature clauses, pending match-at-once reference sums, and
  `speculate` trails are removed.
- **Exclusive `mut` and referentially transparent `view`.** A live `mut` borrow excludes every
  comparable `view` or `mut` borrow; a live `view` borrow excludes every comparable `mut` borrow.
  An active inner borrow blocks whole-owner `borrowMut` (`mut_excludes_inner_borrow`).
- **Disjoint splits are syntactic.** `split_mut` yields incomparable `splitL id` and `splitR id`
  paths (`split_incomp`); runtime `BTarget.range` bounds enforce disjoint index slices.
- **First-class CoW buffers and slices.** `Buf` mutations go through `cowBuf` (no-op when `rc == 1`,
  clone when `rc > 1`). `makeSlice` retains the backing buffer so first-class `Slice[T]` survives
  outer buffer mutation/resizing (`nested_buf_slice_cow_safe`).
- **Strict linearity across exits.** `drop`, `retain`, `makeSlice`, `sliceGet`, `readView`,
  `writeMut`, and reusable `mkClo` forbid `strict`. Every `blk`/`exit` satisfies `VDone`.
- **Evaluation order is left to right** unless commutation proves two operations independent.

## Choices for the design

- **Per-root borrow-count path trie in `Own`.** Instead of V1's origin-set trie with kill
  timestamps and type buckets, `Own` maintains per-root borrow counts (`view_count`, `mut_count`,
  `subtree_views`, `subtree_muts`) along field and split steps. Conflict checks and borrow
  add/remove cost `O(path depth)`, giving strictly linear `O(N)` checking per function with no
  origin cap.
- **SIR verifies lexical borrow scoping, not path conflicts.** `Own` judges path exclusivity once;
  SIR records `end_borrow` and checks initialization, `strict` consumption, and `VDone` at region
  and block exits (rule 1 of [architecture](iona-architecture.md#rules)).
- **Static `uniq` elides runtime RC checks.** Carrying `Uniq` from `Own` through SIR to MIR lets
  `cow_buf` and reuse skip the `rc == 1` branch whenever uniqueness is statically proven
  (`mut_cow_zero_copy_when_uniq`), keeping the dynamic check only for `shared` values.

## Covered vs. not yet covered by V2 proofs

**Now unified and proven in [`formalization/Iona/V2/`](../formalization/Iona/V2/):**

- 3-tier capability lattice (`plain`, `value`, `strict`) and capability-only generics/`opaque`.
- Perceus RC (`incVal`, `decVal`), CoW buffers (`cowBuf`), and first-class `Slice[T]`.
- Scoped zero-RC `view`, exclusive path-disjoint `mut`, and disjoint `splitMut`.
- First-class reusable value-capturing closures (`mkClo`, `callCloVal`, `callCloMut`).
- Strict linear resources (`res`) and `blk`/`exit` early exit (`VDone`, `strict_linear_no_leak`).
- Resolution of all 4 audit failures (`Audit/Failures.lean`) and 10 compound failures
  (`Audit/Compound.lean`).

**Not yet mechanized in `Iona/V2/`:**

- Recursive function tables (each body checked once, arbitrary arity, mutual recursion).
- One-shot owning closures (still in [`Iona/Closure/OneShot.lean`](../formalization/Iona/Closure/OneShot.lean))
  and optional `unique`/`local` surface qualifier checking beyond `Uniq`/`VDone`.
- Stratified termination (`for`/`fold`/ranges, `partial fn`, session productivity).
- Multi-channel linear `select`, `isolate` supervision, distinct-endpoint commutation (`P6`), and
  exceptional asynchronous `Remote[S]` sessions.
- Runtime M:N work-stealing scheduler, per-worker arenas, remote-free queues, and atomic RC
  promotion for cross-task `value` objects.
- Host effect rows, Koka open function values, dynamic-path sandbox checks, and `with` provider
  overrides.
