# Iona language design revisions

Tracks accepted design changes from the critical review before merging them into
[iona-semantics.md](iona-semantics.md), [iona-implementation.md](iona-implementation.md), and
[iona-roadmap.md](iona-roadmap.md). Until memory semantics is settled, those documents remain
unchanged.

## Guiding goals

1. **"Rust without lifetime annotations."** A normal functional programming language (not a
   systems language) whose compiler aggressively infers ownership, borrowing, and uniqueness,
   falling back safely to Perceus reference counting where static proof would otherwise demand
   annotations.
2. **Totality means no runtime panics and no deadlocks.** Inspired by Par, adapted so
   general-purpose programs do not need fuel hacks or artificial restructurings.
3. **Host effects for supply-chain security.** Including build and test phases, closing the
   build-script attack vector without polluting host effect rows with theoretical effects.
4. **Panic-free, bug-free integer arithmetic without `?` tedium on every `+`.**

## Dropped features

- **Drop `speculate`.** Remove `speculate` as a core language primitive, its VM trail-logging
  intrinsics, and plain/logged dual-monomorphization of functions and closures. Under Perceus
  value semantics, an O(1) snapshot binding replaces transactional rollback cleanly and supports
  arbitrary error payloads (including `String` and error unions).
- **Drop manifest arithmetic dialects.** Remove the manifest `wrap` / `saturate` / `checked` mode
  switch. Arithmetic operators have one fixed meaning and static type across every Iona file.

## Totality, termination, concurrency, and failure

- **Domain totality stays universal.** Well-typed programs never panic: matches are exhaustive,
  and partial operations return `Option` or `Result`.
- **Stratified termination:**
  - Add built-in total iteration over finite ranges and collections (`for` / `fold` / ranges) so
    count-up loops terminate by construction without `int_pred` boilerplate.
  - Keep structural recursion on ADTs, and write `Vec.push` non-recursively.
  - Add `partial fn` as an orthogonal function qualifier (like `once fn`, **not** a host effect)
    for general recursion (QuickSort, graph search, parsers, fixed-point solvers). A total `fn` is
    accepted wherever a `partial fn` is expected.
  - Compile-time evaluation requires total `fn` (still bounded by a step budget).
  - Preserve Par-style deadlock and livelock freedom for session protocols: tasks holding a live
    `Chan[S]` follow total steps or coinductive session steps (either disallowing `partial` calls
    while a `Chan` is live or requiring explicit `partial` propagation).
- **Multi-channel linear `select` and timers.** Add non-deterministic `select` across multiple
  ready receive/offer endpoints plus timer channels. On tree topologies, waiting for whichever
  independent child sends first preserves CP/GV deadlock freedom while unlocking timeouts,
  cancellation signals, and worker fan-in.
- **Stops and supervision (`isolate`).** Resolve the contradiction in
  [iona-implementation.md](iona-implementation.md) between surviving-task cancellation after a stop
  (line 1681) and shared-fate local tasks (line 2108). Local `spawn` stays shared-fate so local
  `Chan[S]` operations stay total, and an explicit supervision boundary (`isolate`, returning
  `Result[T, Stop]`) isolates OOM and stack stops for servers and REPL cells—reclaiming only the
  stopped task tree and cancelling sessions across the isolation boundary.

## Host effects and supply-chain security

- **Host-only effect rows (`! { ... }`).** Reserve `! { ... }` strictly for external host
  authority—no `host.` prefix, and no `Div` or internal path effects mixed into host rows.
  Manifest grants across Build, Test, Run, and Audit, sandboxed build scripts, and the
  `iona audit` CycloneDX BOM remain intact.
- **Open function values for effect polymorphism (Koka rule).** Unannotated `pub fn` remains
  strictly pure (`! {}`). When a function with a closed row `! {ℓ₁}` is used as a value (callback
  argument, branch arm), instantiate it with an open tail `{ℓ₁ | ?r}` so pure and effectful
  callbacks mix seamlessly without general subtyping. Infer `Row` kind from `! E` position in
  signatures.
- **ROI indices vs. runtime values:**
  - **Scoped capability handles:** e.g., `let docs = fs.dir["./docs"]` carries the static effect
    `fs.read["./docs/**"]`; `docs.read rel_path` enforces containment dynamically at the handle
    boundary without widening the static effect row.
  - **Dynamic-path sandbox fallback:** Unindexed calls with runtime user paths are checked at
    run time against manifest bounds, returning `Err Denied` (a domain `Result`, not a stop)
    when out of bounds, and flagged explicitly by `iona audit` as dynamic-path access.
- **Scoped resource provider overrides.** Add non-resumable dynamic provider substitution
  (`with clock = FakeClock { ... } { ... }`), swapping the host provider vtable for a block's
  extent without delimited continuations, so tests can mock host resources in pure Iona without
  OS grants.
- **Audited narrow FFI claims.** Allow FFI declarations to state a narrower `trusted` effect row
  (prominently flagged as trusted/unverified in `iona audit`), rather than forcing `*` grants for
  every C library dependency.

## Arithmetic and comparisons

- **Tagged arbitrary-precision `Int`.** Default `Int` uses a 63-bit-tagged fast path: values in
  `[-2^62, 2^62 - 1]` are unboxed single machine words with cold heap promotion to `BigInt` on
  overflow. `+`, `-`, and `*` never overflow, never silently wrap, never panic, and never require
  `?`.
- **Fixed-width numeric types in `std`.** Provide `I64`, `U64`, `I32`, and `Byte` with explicit
  `.wrapping_*`, `.checked_*`, and `.saturating_*` methods (or explicit operators) for binary
  formats, cryptography, packed buffers, and FFI.
- **Total division via `NonZeroInt`.** Introduce `NonZeroInt`
  (`NonZeroInt.new : Int -> Option[NonZeroInt]`) and accept nonzero integer literals directly as
  `NonZeroInt`. Literal divisions (`n / 2`, `x % 16`) return `Int` directly with zero `?` and zero
  runtime check; runtime divisors use `div_checked -> Option[Int]` or `NonZeroInt.new y?`.
  Eliminates silent `x / 0 = 0`.
- **IEEE 754 `Float` vs. `Ord`.** Fix `Ord` desugaring (either separate `PartialOrd` with its own
  `lt`/`le`/`gt`/`ge` or `partial_cmp -> Option[Ordering]`, or specify IEEE 754 `totalOrder`
  explicitly) so `NaN > 1.0` is never `True`.

## Type system and syntax cleanups

Details to finalize during the merge into [iona-semantics.md](iona-semantics.md) and
[iona-implementation.md](iona-implementation.md):

- Add explicit capability/property bounds syntax (`Strict`, `Plain`, `Send`, `Wire`), and allow
  `Option`, `Result`, `Vec`, and `Buf` to hold `strict` types.
- Complete error unions: allow `alias` of unions, symmetric widening for variables as well as
  constructors, and a subset/type pattern (`| e : IoError -> ... | rest -> Err rest`).
- Use `///` for doc comments instead of positional `//`.
- Fix pipe resolution so upstream method additions cannot silently hijack local functions (either
  resolve functions in scope before methods, or require explicit `.method` syntax in pipes).
- Resolve call syntax and bracket ambiguity (`v[Red]`, `f (-1)`, juxtaposition without currying):
  choose between `f(a, b)` call syntax vs. real partial application plus a distinct type-argument
  token such as `f.[Int]`.
- Decouple GAT projection bounds (`where S.Item : Eq`) from strict Paterson conditions so
  iterator adapters are not blocked.

## Open: memory system scope

Under active discussion; the current 4-tier capability and aliasable `edit` rules in
[iona-semantics.md](iona-semantics.md) remain intact until this is settled. Three questions frame
the decision:

1. How much does linear/uniqueness typing + Perceus buy over vanilla Perceus?
2. How much does advanced borrow checking and inference (group borrowing, GhostCell, second-class
   references) buy over (1)?
3. How much can be inferred without (many) user annotations?
