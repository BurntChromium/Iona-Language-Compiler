# Iona Formalization Reference

A compact, precise technical reference collecting the exact definitions, judgments, theorems, IR
invariants, and runtime representations across the Lean 4 development
([`formalization/Iona/V2/`](../formalization/Iona/V2/)), the language specification
([`iona-semantics.md`](iona-semantics.md)), the implementation spec
([`iona-implementation.md`](iona-implementation.md)), and the realized Rust compiler (`crates/`).

Intended as the source-of-truth working document for writing a compact PLDI-style paper / RFC.
Every claim below is tagged by provenance where ambiguity could arise:

- **[Lean]** — mechanized and verified in `formalization/Iona/V2/` (zero `sorry`s, zero custom `axiom`s).
- **[Rust]** — implemented in `crates/`.
- **[Spec]** — specified in `docs/` and planned, not yet mechanized or not yet fully implemented.

---

## 1. Scope & Authority Matrix

| Area | Lean 4 (`Iona.V2`) | Rust compiler (`crates/`) | Status / notes |
| --- | --- | --- | --- |
| 3-tier capability lattice (`plain ≤ value ≤ strict`) | **Yes** (`V2/Syntax.lean`) | **Yes** (`iona-core::capability`) | Exact match; `CapBound` adds `Send`/`Wire` in Rust |
| Capability-only generics & `opaque` types | **Yes** (`hasVCmd_subst`, `hasVCmd_no_alias_kill`) | **Yes** (`iona-core`, `iona-infer`, `iona-sir`) | No alias-kill predicates in typing |
| Perceus RC & CoW buffers (`incVal`/`decVal`/`cowBuf`) | **Yes** (`V2/Heap.lean`, `V2/Soundness.lean`) | **Yes** (`iona-mir`, `iona-vm::heap`) | Static `uniq` elides `Op::Cow` in MIR |
| Scoped `view`, exclusive `mut`, disjoint `splitMut` | **Yes** (`V2/Syntax.lean`, `V2/Typing.lean`) | **Yes** (`iona-check::own::borrow`) | Single-pass `BorrowTrie` enforced; kill trie & SCC loop removed (§5.3) |
| First-class reusable closures (`mkClo`/`callClo`) | **Yes** (`V2/Typing.lean`, `V2/Eval.lean`) | **Yes** (`iona-infer`, `iona-mir`, `iona-vm`) | `once fn` owning captures not yet in `V2/` |
| Strict linear resources & `blk`/`exit` (`VDone`) | **Yes** (`strict_linear_no_leak`) | **Yes** (`iona-check`, `iona-sir`) | Early `?` return lowers through `Exit` |
| Optional `unique`/`local` boundary qualifiers | Partially (`Uniq.uniq`, `VDone`) | **Yes** (`BoundaryQual` in `iona-core::capability`) | `accepts_uniq` / `may_escape` enforced in `Own` |
| Recursive function tables & mutual recursion | **No** | **Yes** (`iona-infer`, `iona-check`, `iona-sir`) | Listed under open formalization |
| Stratified termination (`for`/`..`, `partial fn`, size-change) | **No** | **Yes** (`iona-check::terminate`) | `ENFORCED = true`; comptime eval & session steps pending |
| Host-only effect rows, open fn values, `with` overrides | **No** | **Yes** (`iona-core::effects`, `iona-infer::rows`, `iona-vm::host`) | Scoped static handles (`file.dir[...]`) still open |
| Tagged `i63` / `BigInt` arithmetic & `NonZeroInt` | **No** (unbounded `Int` in Lean) | **Yes** (`iona-bc::bigint`, `iona-vm`) | Exact `I63_MIN..I63_MAX` fast path |
| Binary session types, channels, M:N scheduler | **No** | Partial (`iona-core::types::SessionTy`, `iona-vm::{task,channel,scheduler}`) | Surface `select` lowering still `NotSupportedYet` |
| Supervision (`isolate`) & remote peers (`Remote[S]`) | **No** | Hook only (`Task::isolate_id = 0`) | Specified in `iona-semantics.md` |

---

## 2. Core Calculus & Memory Model **[Lean]**

All definitions in this section come directly from `formalization/Iona/V2/` (built under the
toolchain pinned in [`formalization/lean-toolchain`](../formalization/lean-toolchain)).

### 2.1 Capability Lattice (`V2/Syntax.lean`)

```lean
inductive Cap where | plain | value | strict
```

Ordering `plain ≤ value ≤ strict` (`Cap.le`), with join (`Cap.join`) proven commutative and
associative (`Cap.join_comm`, `Cap.join_assoc`).

| Tier | Copy / Retain | Drop | Runtime representation |
| --- | --- | --- | --- |
| `plain` | bitwise (no-op) | trivial (no-op) | zero RC traffic (`plain_incVal_eq`, `plain_decVal_eq`) |
| `value` | O(1) `incVal` | eager `decVal` | Perceus RC; in-place CoW when `rc = 1` |
| `strict` | forbidden | forbidden | linear; must be consumed by `closeRes` |

### 2.2 Types & Capability-Only Substitution (`V2/Syntax.lean`)

```lean
inductive VTy where
  | int
  | prod (a b : VTy)
  | sum  (a b : VTy)
  | buf  (e : VTy)                       -- value if capOf e ≠ strict, else strict
  | slice (e : VTy)                      -- always value (requires non-strict e)
  | res                                  -- strict linear resource
  | opaque (id : Nat) (c : Cap)          -- exposes ONLY c
  | tvar   (id : Nat) (c : Cap)          -- bounded ONLY by c
  | clo    (arg ret : VTy) (mutArg : Bool) -- always value (non-strict captures)
```

`capOf : VTy → Cap` inspects only the public shape and capability tags:
- `capOf .int = .plain`
- `capOf (.prod a b) = capOf (.sum a b) = Cap.join (capOf a) (capOf b)`
- `capOf (.buf e) = if capOf e == .strict then .strict else .value`
- `capOf (.slice _) = capOf (.clo _ _ _) = .value`
- `capOf .res = .strict`
- `capOf (.opaque _ c) = capOf (.tvar _ c) = c`

**Theorem (`capOf_subst`, `V2/Syntax.lean:98`):** For any substitution `σ : Nat → Cap → VTy`
satisfying `∀ id c, capOf (σ id c) = c`, we have `∀ τ, capOf (τ.subst σ) = capOf τ`.

### 2.3 Paths & Syntactic Disjointness (`V2/Syntax.lean`)

```lean
inductive VStep where | fst | snd | splitL (id : Nat) | splitR (id : Nat)
structure VPath where root : Var; steps : List VStep
```

- `stepsPref` checks list prefix equality.
- `VPath.pref p q := (p.root = q.root) && stepsPref p.steps q.steps`.
- `VPath.comp p q := VPath.pref p q || VPath.pref q p`.
- `hasSplit` is true iff `steps` contains `splitL _` or `splitR _`.
- `prodOnly` (`V2/Typing.lean:49`) is true iff `steps` contains only `fst` and `snd`.
- **Proven properties:** `VPath.pref_refl`, `VPath.comp_refl`, `VPath.comp_comm`,
  `VPath.comp_ext_distinct`, `fst_snd_incomp`, and:
  - `split_incomp` (`V2/Syntax.lean:177`):
    `VPath.comp (p.ext (.splitL id)) (p.ext (.splitR id)) = false`.

Disjointness of buffer splits is therefore purely syntactic in the type system; runtime index
bounds live separately in `BTarget.range` (§3.1).

### 2.4 Contexts, Uniqueness, & Commands (`V2/Syntax.lean`, `V2/Typing.lean`)

```lean
inductive Uniq where | uniq | shared
inductive VEntry where
  | val  (u : Uniq) (τ : VTy)
  | view (root : Var) (p : VPath) (τ : VTy)
  | mut  (root : Var) (p : VPath) (τ : VTy)
  | gone
abbrev VCtx := Var → Option VEntry
```

`joinUniq` returns `.uniq` iff both inputs are `.uniq`, otherwise `.shared`.

Commands (`VCmd`, 30 constructors):
- Control: `skip`, `seq`, `blk d c`, `exit`
- Scalars/ADTs: `lit`, `pair`, `unpair`, `inl`, `inr`, `case`
- Ownership: `move`, `retainCopy`, `drop`, `wrapOpaque`
- Buffers/slices: `newBuf`, `bufPush`, `bufPop`, `bufResize`, `makeSlice`, `sliceGet`
- Linear resources: `newRes`, `closeRes`
- Borrows: `borrowView`, `borrowMut`, `splitMut`, `endBorrow`, `readView`, `writeMut`
- Closures: `mkClo`, `callClo`

### 2.5 Exclusivity, Join, & Block-Exit Predicates (`V2/Typing.lean`)

Four predicates govern borrow exclusivity, branch joins, and block exits:

1. **`HasMutConflict Γ p` (`L57`):** `∃ z root q τ, Γ z = some (.mut root q τ) ∧ VPath.comp p q = true`.
2. **`HasAnyBorrowConflict Γ p` (`L61`):** `∃ z root q τ, (Γ z = some (.view root q τ) ∨ Γ z = some (.mut root q τ)) ∧ VPath.comp p q = true`.
3. **`BelowV Γ' Γ` (`L70`):** pointwise for all `z`, one of:
   - `Γ' z = Γ z`,
   - `Γ' z = some .gone ∧ (Γ z = none ∨ Γ z = some .gone)` (one-sided drops stay explicit),
   - `∃ τ, Γ' z = some (.val .shared τ) ∧ Γ z = some (.val .uniq τ) ∧ capOf τ ≠ .strict` (silent `uniq → shared` degradation).
   `VReaches Γ' o := ∀ Γf, o = some Γf → BelowV Γ' Γf`.
4. **`VDone d Γ` (`L80`):** `(∃ u τ, Γ d = some (.val u τ)) ∧ ∀ z, z ≠ d → Γ z = none ∨ Γ z = some .gone`.

### 2.6 Typing Judgment `HasVCmd` (`V2/Typing.lean:92`)

Form: `HasVCmd Ex Γ c o`, where `Ex : VCtx → Prop` is the exit postcondition and
`o : Option VCtx` is `none` when execution always exits via `exit`.

| Rule group | Constructors | Key guards | Context / uniqueness effect |
| --- | --- | --- | --- |
| Sequencing | `skip`, `seq`, `seqDead` | — | `seqDead` propagates `none` |
| Values / ADTs | `lit`, `pair`, `unpair`, `inl`, `inr`, `move`, `wrapOpaque` | `¬ HasAnyBorrowConflict` on consumed vars | Consumed vars → `gone`; `pair` uses `joinUniq ua ub`; `wrapOpaque` records only `capOf τ` |
| Perceus / drop | `retainCopy`, `drop` | `capOf τ ≠ .strict`; `retainCopy`: `¬ HasMutConflict`; `drop`: `¬ HasAnyBorrowConflict` | `plain` `retainCopy` yields `uniq` (zero RC); `value` `retainCopy` degrades both to `shared` |
| Buffers | `newBuf`, `bufPush`, `bufPop`, `bufResize` | `bufPush`/`bufPop`/`bufResize` require `mut` with `hasSplit p.steps = false`; `bufPush`: `¬ HasAnyBorrowConflict` on element; `bufResize`: `capOf e ≠ .strict` | `newBuf` binds `.uniq`; `bufPush` consumes element; `bufPop` returns `.shared (.sum e .int)` |
| Slices | `makeSlice`, `sliceGet` | `capOf e ≠ .strict`; `¬ HasMutConflict` on buffer/slice | `makeSlice` degrades buffer to `shared`, binds `shared (.slice e)`; `sliceGet` returns `shared (.sum e .int)` |
| Strict resources | `newRes`, `closeRes` | `closeRes`: `¬ HasAnyBorrowConflict` | `newRes` binds `.uniq .res`; `closeRes` sets `gone` |
| Borrows | `borrowView`, `borrowMut`, `splitMut`, `endBorrowView`, `endBorrowMut` | `borrowView`: `prodOnly`, `¬ HasMutConflict`; `borrowMut`: `prodOnly`, `¬ HasAnyBorrowConflict` | `splitMut` consumes parent `mut`, binds incomparable `splitL id` and `splitR id` |
| Deref / write | `readView`, `writeMut` | `capOf τ ≠ .strict`; `writeMut`: `hasSplit p.steps = false`, `¬ HasAnyBorrowConflict` on rhs | `readView` keeps `uniq` for `plain`, degrades root & result to `shared` for `value`; `writeMut` updates root to `joinUniq ur uy` |
| Closures | `mkClo`, `callCloVal`, `callCloMut` | `mkClo`: `capOf τcap ≠ .strict`, `¬ HasAnyBorrowConflict` on capture; calls: `¬ HasMutConflict` on callee; `callCloVal`: `¬ HasAnyBorrowConflict` on arg | `mkClo` preserves `ucap`; calls yield `.shared cret`; `callCloMut` preserves active `mut` borrow |
| Control / exit | `case`, `exit`, `blk` | `case`: `¬ HasAnyBorrowConflict` on scrutinee, joins via `VReaches`; `exit`: `Ex Γ`; `blk`: `VReaches Γ' o ∧ VDone d Γ'` | `blk d c` instantiates `Ex := BelowV Γ'`, exits with `some Γ'` |

**Metatheorems (`V2/Typing.lean`):**
- `hasVCmd_subst` (`L327`): capability-preserving substitutions preserve `HasVCmd` derivations
  identically (parametricity).
- `hasVCmd_no_alias_kill` (`L594`): `HasVCmd` takes no representation map and contains no
  alias-kill predicate, so swapping any `opaque` type's private interior (preserving `capOf`)
  leaves every derivation unchanged.

---

## 3. Dynamic Semantics & Soundness Theorems **[Lean]**

### 3.1 Heap, Perceus Operations, & Borrow Table (`V2/Heap.lean`, `V2/Eval.lean`)

- **Runtime values:** `Val` (integers, pairs, sums, `bufPtr`, `slice`, `resPtr`, `opaque`, `clo`).
- **Heap objects:** `HObj` = `.buf e xs` | `.res`. Each `HCell` stores `rc : Nat` and `obj : HObj`.
- **Reference counting:** `liveRefs H env maxV a = envRefs env maxV a + heapRefs H a`.
  - `incVal`/`incAddr`: no-op on `plain` (`plain_incVal_eq`); increments `rc` otherwise.
  - `decVal`/`decAddr`: fuel-bounded recursive decrement freeing cells at `rc = 0` (`plain_decVal_eq`).
  - `cowBuf H a`: returns `(a, H)` unchanged when `rc = 1` (`cowBuf_of_rc_one`), otherwise allocates
    a fresh copy and decrements the old buffer.
- **Borrow table:** `BTarget` holds `root : Var`, `steps : List VStep`, and
  `range : Option (Nat × Nat)` (for split buffer halves). `projSteps` strips split steps when
  navigating runtime values via `getSteps`/`setSteps`.
- **Evaluator:** computable `veval (ct : CloTable) (H : Heap) (env : Env) (B : BorrowEnv) : VCmd → Option (Heap × Env × BorrowEnv × Bool)` where the `Bool` flags early `exit`.

### 3.2 Invariant `VInv` (`V2/Soundness.lean:386`)

`VInv H env B Γ maxV cloSig rank` requires:
1. **`heap_ok` (`HeapOk`):** every live cell has `rc = liveRefs`, every `.res` cell has `rc = 1`,
   and every `.buf` of `strict` elements has `rc = 1`.
2. **`heap_typed` (`HeapTyped`):** all heap objects match `cloSig`.
3. **`rank_ok` (`RankOk`):** strict acyclic rank ordering (guarantees `decVal` terminates).
4. **`ctx_bound`:** variables `≥ maxV` are `none` or `gone`.
5. **`val_ok`:** every `.val u τ` binding has `B x = none`, `ValTy`, and `u = .uniq → AllRcOne H v`.
6. **`view_ok` / `mut_ok`:** active borrows have `env r = none`, matching `BTarget`, valid
   `stepTy`/`getSteps`/`ValTy`; split `mut` borrows carry valid `lo ≤ hi ≤ xs.length` ranges.
7. **`gone_ok`:** `none`/`gone` bindings have `env x = none ∧ B x = none`.
8. **`mut_excl`:** no active `mut` borrow is `VPath.comp`-comparable with any other active `view` or `mut` borrow.
9. **`split_disj`:** two active split `mut` borrows on the same root/projection have disjoint
   ranges (`hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁`).

### 3.3 Core Soundness & Resolution Theorems

| Theorem | File & Line | Formal Statement / Guarantee |
| --- | --- | --- |
| `veval_sound` | `V2/Soundness.lean:980` | Well-typed `c` under `CloTableOk`, `varsBounded`, `CloBound`, and `VInv` executes with `veval = some (H', env', B', exited)` and preserves `VInv` (at `Γ'` on normal return, or `Ex Γe` on exit). |
| `strict_linear_no_leak` | `V2/Soundness.lean:3612` | Exiting `.blk d c` with `Γ' d = some (.val u τ)` leaves `B' = emptyBorrow`, zero `.res` cells when `capOf τ ≠ .strict`, and an empty heap (`∀ a, H'.cells a = none`) when `capOf τ = .plain`. |
| `mut_cow_zero_copy_when_uniq` | `V2/Soundness.lean:3654` | For `Γ x = some (.val .uniq (.buf e))`, `veval ... (.borrowMut r x []) = some (H, env, B.set r ..., false)` with **unchanged heap `H`**. |
| `nested_buf_slice_cow_safe` | `V2/Resolution.lean:421` | First-class `Slice[T]` survives outer `Buf[T]` mutation/resize via CoW. |
| `mut_excludes_inner_borrow` | `V2/Resolution.lean:513` | Active inner borrow blocks whole-owner `borrowMut`. |
| `generic_parametric_no_dichotomy` | `V2/Resolution.lean:548` | Generic code over capability-bounded `tvar` compiles once without interior inspection. |
| `opaque_rep_swap_preserves_caller` | `V2/Resolution.lean:596` | Swapping an `opaque` representation preserving `Cap` preserves caller typing. |
| `hof_view_closure_safe` | `V2/Resolution.lean:686` | First-class value-capturing closures compose safely with scoped `view` borrows. |
| `blk_exit_forbids_escaping_borrow` | `V2/Resolution.lean:792` | `VDone` rejects any `blk`/`exit` returning an active `view`/`mut` borrow. |
| `blk_strict_res_no_leak` | `V2/Resolution.lean:804` | `blk` cannot exit with an unconsumed `.res` cell. |
| `splitMut_disjoint_safe` | `V2/Resolution.lean:852` | Disjoint `splitL`/`splitR` halves mutate simultaneously safely. |
| `view_referential_transparency` | `V2/Resolution.lean:911` | Scoped `view` borrows do not mutate heap state or conflict with each other. |
| `disjoint_mut_commute` | `V2/Resolution.lean:921` | Disjoint `mut` updates commute operationally. |

---

## 4. Realized Surface Language, Types, & Effects **[Rust]**

### 4.1 Totality, Arithmetic, & Exhaustiveness

- **Default `Int`:** tagged arbitrary-precision integer (`crates/iona-bc/src/bigint.rs`).
  - Fast path: unboxed `i63` in `[I63_MIN, I63_MAX]` = `[-(1 << 62), (1 << 62) - 1]`, tagged with
    `LSB = 1`.
  - Cold path: refcounted heap `BigInt { neg: bool, limbs: Vec<u64> }` (zero external dependencies)
    under reserved layout `BIGINT_LAYOUT = u32::MAX` (`LSB = 0`).
  - `+`, `-`, `*` never wrap, never panic, and never require `?`. No manifest arithmetic dialects.
- **Total division:** `std/nonzero.iona` (`Lang::NonZeroInt`). Nonzero integer literals coerce
  directly to `NonZeroInt`; runtime divisors use `NonZeroInt.new : Int -> Option[NonZeroInt]`.
- **Fixed-width primitives:** `U64` (`Lang::U64`, `std/internals/bits.iona`) and `Byte`
  (`Lang::Byte`). (**[Spec]:** `I64`, `I32`, and IEEE 754 `Float` / `PartialOrd` polish remain open.)
- **Match exhaustiveness (`crates/iona-core/src/exhaust.rs`):** Maranget's algorithm over finalized
  patterns, run in `iona-infer` after typing and `capability::compute`. Caps:
  `BUDGET = 1 << 20`, `MAX_PATTERN_DEPTH = 256` (`crates/iona-base/src/limits.rs`).

### 4.2 Core Types, Capabilities, & Lang Items (`crates/iona-core/src/`)

- **Typed 32-bit IDs (`ids.rs`, `types.rs`, `effects.rs`):** `DefId`, `TypeId`, `SymbolId`,
  `NodeId`, `LocalId`, `FnSigId`, `SessionId`, `AtomId`, `RowId`.
- **`Ty` (`types.rs`):** `Int`, `Data(DefId)`, `Param { index: u32, name: SymbolId }`,
  `Apply(TypeId, TypeId)`, `Ref(RefMode, TypeId)` (`RefMode::{View, Mut}`),
  `Proj { trait_def, slot, name, of }`, `Union(u32)` (sorted, deduplicated member `DefId`s;
  `number_unions` assigns contiguous tags), `Fn(FnSigId)`, `Session(SessionId)`, `Unknown`.
- **`FnSig`:** `{ params: Box<[TypeId]>, ret: TypeId, row: RowId, once: bool, partial: bool }`.
- **`SessionTy` (iso-recursive, de Bruijn):** `Send(TypeId, SessionId)`, `Recv(TypeId, SessionId)`,
  `Choose(DefId, Box<[(u32, SessionId)]>)`, `Offer(DefId, Box<[(u32, SessionId)]>)`, `End`,
  `Rec(SessionId)`, `Var(u32)`. `Types::dual` is memoized and involutive.
- **`capability.rs`:** `Cap::{Plain, Value, Strict}`, `CapBound::{Plain, Strict, Send, Wire}`,
  `Uniq::{Uniq, Shared}` (default `Shared`), `BoundaryQual::{None, Unique, Local}` (`accepts_uniq`,
  `may_escape`). Computed via iterative Tarjan SCC (`capability::compute`, and incremental
  `capability::extend` for monomorphization):
  - `Int | Ref | Session | Unknown => Plain`
  - `Param | Proj => Value`
  - `Fn => if once { Strict } else { Value }`
  - `Chan => Strict`
  - `Buf[T] => if T is Strict { Strict } else { Value }`
  - `Slice => Value`
  - Recursive ADTs: `Value.join(field_join)`; `Union`: `join` of members.
  - `is_send` forbids `Ty::Ref`; `is_wire` additionally forbids `Ty::Fn` and `Lang::Chan`.
- **`Lang` (13 roles, `lang.rs`):** `Unit`, `Bool`, `Never`, `Result`, `Option`, `Buf`, `Slice`,
  `Byte`, `String`, `NonZeroInt`, `Split`, `U64`, `Chan`.

### 4.3 Inference & Traits (`crates/iona-infer/src/`)

Execution order in `infer(program: &mut Program)` (`lib.rs:141-200`):
1. `st.vars.exact = program.form == Form::Textual`
2. `decl::signatures`
3. `order::bottom_up` (call-graph SCCs) → `check::body` (postorder pass + bidirectional
   expected-type pass in `check/expect.rs`; wake queues for deferred `Member`, `PendingCall`,
   and `Projection` nodes)
4. `check::finish`
5. `decl::write_results`
6. `effects::resolve_with_providers` (fills `Body::with_methods`)
7. `effects::check` (bottom-up SCC union checked via `CoveredSet`, including trait method contracts)
8. `decl::impl_supers`
9. `iona_core::capability::compute(program)`
10. `iona_core::exhaust::check_body(program, body)`

Key limits & structures:
- **Associated type projections (`check/projection.rs`):** `MAX_PROJECTION_DEPTH = 64`
  (`iona-core/src/program.rs:645`).
- **Evidence:** recorded as `Evidence::Param(u32) | Impl { implementation, args, subs }` in
  `Body::evid` / `Body::extra`.
- **Method lookup:** `O(1)` via `Program::type_trait_methods` (long supertrait chains remain
  quadratic).

### 4.4 Host-Only Effects, Open Rows, & Sandboxing

- **`effects.rs` (`iona-core`):**
  - `Atom { resource: SymbolId, op: Option<SymbolId>, index: Option<String> }` with
    `covered_by` / `covered_by_domain` (via `iona-base::index` domains: `PathGlob`, `NetAddr`,
    `UrlPrefix`).
  - `RowTail::{Closed, Param { index: u32, name: SymbolId }}`;
    `EffRow { atoms: Box<[AtomId]>, tail: RowTail }` interned as `RowId`.
  - `Declared::{Empty, Written(EffectRow), Inferred}` (`!!`).
  - `CoveredSet`: `O(1)` amortized covering check across unindexed/wildcard/exact atoms.
- **Rémy–Leijen row unification (`iona-infer/src/rows.rs`):** `RowVars` union-find over
  `RowTerm::Row { atoms, tail }` and `RowTerm::Param { index, name }`, with trailing
  (`begin_trail` / `commit_trail` / `rollback_trail`) for atomic rollback on mismatch and path
  halving otherwise.
- **Dynamic provider overrides:** `with clock = FakeClock { ... } { ... }` lowers to
  `Stmt::WithProvider` / `Rvalue::HostCall` → MIR `PushProv`/`PopProv`/`HostCall` → bytecode
  `pushprov`/`popprov`/`hostcall` with frame-return unwinding and `Fault::NoProvider`.
- **Host backend & grants (`iona-vm/src/host.rs`, `grants.rs`):** 11 canonical `HostOp`s
  (`ConsoleReadLine`, `ConsoleWrite`, `ConsoleWriteLine`, `FileRead`, `FileWrite`, `FileList`,
  `FileMetadata`, `EnvGet`, `EnvArgs`, `RandU64`, `RandBytes`). `HostBackend` implemented by
  `LinuxHostBackend`, `UnsupportedHostBackend`, and `SandboxedHostBackend` (enforcing `GrantSet`
  parsed from `manifest.iona`). `std.fs.open_dir` / `DirHandle` enforces runtime path containment.

---

## 5. Static Analyses: Ownership & Termination **[Rust]**

### 5.1 Borrow-Count Path Trie (`crates/iona-check/src/own/borrow.rs`)

- `VStep`: `Field { ctor: u32, field: u32 } | SplitL(u32) | SplitR(u32)` (`has_split`, `prod_only`).
- `VPath { root: u32, steps: Vec<VStep> }`.
- `BorrowTrie`: per-root trie nodes carrying `view_count`, `mut_count`, `subtree_views`,
  `subtree_muts`.
  - `has_mut_conflict(root, steps)` checks strict ancestors for `mut_count > 0`, and the target
    node for `mut_count > 0 || subtree_muts > 0` — **`O(path depth)`**.
  - `has_any_borrow_conflict(root, steps)` checks strict ancestors for `view_count + mut_count > 0`,
    and the target node for `view_count + mut_count + subtree_views + subtree_muts > 0` —
    **`O(path depth)`**.
  - Undo log (`mark`/`rollback`) rolls back both `Γ` and trie counts across match arms.
- Re-exports `BoundaryQual`, `Uniq`, `JoinOutcome`, `PerceusAction`, `V2Error`, `VEntry`,
  `check_vdone`, and `join_contexts`.

### 5.2 Residue Written to `Body`

`own/modes/` (`decide_program`) assigns `UseMode` (`Move | Copy | View | Mut`) and `MoveWhy`.
`analyze` writes back: `local_temporary`, `local_uniq`, `drops`, `scope_drops`, `exit_locals`,
`node_roots`, `returns`, and `assigns_full`. Lowering reads these columns once.

### 5.3 Single-Pass V2 Borrow Checking

`crates/iona-check/src/own/mod.rs` checks every function body **exactly once**:

- The V1 `Contract` SCC fixed-point loop, `MAX_CONTRACT_DEPTH`, `Store::record_kill` /
  `Store::dead` kill trie, and `Contract::writes` are removed.
- Borrow exclusivity is enforced directly via `own::borrow::BorrowTrie` (`has_borrow_conflict` /
  `has_other_borrow_conflict` with multi-origin `active_borrows`, `BorrowTrie::add_borrow` for
  derived reborrows, released-owner checks at match joins, and `endBorrow` on final copy reads of
  reference locals).
- `Contract::returns` is retained solely for cross-function return provenance
  (`reference-escapes`). Recursive SCC members are seeded in `O(params)` from their signatures.
- *Known gap:* anonymous `Val::Ref` temporaries on the operand stack are not yet registered in
  `BorrowTrie` while evaluating later sibling arguments of the same call.

### 5.4 Stratified Termination (`crates/iona-check/src/terminate.rs`)

- Total iteration: `for p in start..end { body }` lowers to a counted loop with `O(1)` stack.
- Opt-in general recursion: contextual `partial fn` (`Def::partial`); total-calls-partial is
  rejected within and across SCCs.
- Structural recursion: Lee–Jones–Ben-Amram size-change principle over `Matrix` (`Unknown` or
  `Cells` with `UNRELATED = 0`, `LE = 1`, `LT = 2`). Closure capped at `BUDGET = 4096`.
- Trait evidence precision: `Evidence::Impl` resolves concrete callees; `Evidence::Param` edges
  are skipped per Paterson conditions.
- **Note:** `pub const ENFORCED: bool = true;` (`terminate.rs:24`), though its doc comment on lines
  20–23 still claims enforcement is off.

---

## 6. Compiler Architecture & Intermediate Representations **[Rust]**

### 6.1 Workspace Dependency DAG (Enforced by `crates/iona/tests/architecture.rs`)

```text
iona-base
 ├── iona-bc ── iona-vm
 ├── iona-syntax
 ├── iona-core
 ├── iona-resolve  (deps: base, syntax)
 ├── iona-desugar  (deps: base, core, resolve, syntax)
 ├── iona-infer    (deps: base, core)
 ├── iona-check    (deps: base, core)
 ├── iona-sir      (deps: base, core)
 └── iona-mir      (deps: base, bc, sir)
iona       (all 11 crates above)
iona-bench (all 12 crates above + criterion; excluded from default-members)
```

`architecture.rs` enforces both `DEPENDENCIES` and `RAISERS` (exact owning crate(s) per
diagnostic `Code`). Limits (`iona-base/src/limits.rs`): `FRAME_REGISTERS = 256`,
`SCRATCH_REGISTERS = 4`, `MAX_PARAMS = 251`, `MAX_SYNTAX_NESTING = 256`, `MAX_PATTERN_DEPTH = 256`.

### 6.2 Core IR (`crates/iona-core/src/program.rs`)

Flat parallel postorder arrays on `Body` (`kind`, `payload`, `size`, `origin`, `ty`, `inst`, `mode`,
`extra`, `literals`, `evid`, `flat`, plus `Infer` and `Own` residue columns). 26 `Kind` variants:
`Lit`, `Local`, `Field`, `Call`, `Construct`, `Member`, `Method`, `PipeName`, `CtorChoice`,
`LetIntro`, `Let`, `Assign`, `Seq`, `ArmIntro`, `Arm`, `Match`, `Exit`, `For`, `With`, `FnRef`,
`Closure`, `CallValue`, `PVar`, `PLit`, `PCtor`, `PCtorChoice`.

### 6.3 SIR (`crates/iona-sir/src/`)

- Flat arrays with `Range { start, len }`.
- `Data`: carries `owned: bool`, **`strict: bool`** (`Cap::Strict` vs `Cap::Value`), `group: DataId`,
  `tag: bool` (all-nullary enum), `lang: Option<Lang>`.
- `Function`: carries **`uniq_locals: Vec<bool>`** (copied from Core's `local_uniq` at
  `lower.rs:2058-2065`).
- Tail calls (`lower/tailcall.rs`): `plan_shared` (`L365`) uses binary-lifting LCA (`O(N log N)`
  worst case) to share tail blocks when multiple calls target the same shareable callee in the
  caller's recursive group.
- Error unions (`lower/unions.rs`): contiguous widenings emit inline `Rvalue::Widen`;
  non-contiguous pairs emit helper functions.
- Monomorphization (`mono.rs`): worklist eliminating `Param`, `Apply`, `Proj`, and witnesses;
  calls `capability::extend`. Hard limit: **`INSTANCE_LIMIT = 20_000`** (`mono.rs:33`).

### 6.4 MIR & Optimizer (`crates/iona-mir/src/`)

- Key ops (`model.rs:400-490`): `Const`, `FuncAddr`, `Bin`, `Ovf`, `Un`, `PtrAdd`, `SlotAddr`,
  `Load`, `Store`, `Alloc(LayoutId)`, `Free`, `Retain`, **`Cow(ValueId)`** (omitted in
  `build/func.rs:604` when the local is in `uniq_locals`), `Release { value, drop }`, `Call`,
  `Intrinsic`, `PushProv`, `PopProv`, `HostCall`, `MakeClosure`, `CallClo`.
- Optimizer (`opt/mod.rs`), run in order at `OptLevel::O1` (default) and `O2` (larger pass budgets;
  `O0` skips all passes), with post-pass `verify()` enabled in debug builds:
  1. `Inline` (`"inline"`, `MAX_CALLER_GROWTH = 256`)
  2. `SlotPromote` (`"slot-promote"`)
  3. `Simplify` (`"simplify"`, reuses `iona_bc::eval`)
  4. `JoinUnbox` (`"join-unbox"`, unboxes non-escaping `Alloc` merged at join block params)
  5. `AllocElide` (`"alloc-elide"`, removes dominating immutable non-escaping `Alloc` with trivial drop)
  6. `DeadCode` (`"dce"`)
  7. `SelfTailLoop` (`"self-tail-loop"`)

### 6.5 Bytecode & VM (`crates/iona-bc/src/`, `crates/iona-vm/src/`)

- **Instruction encoding (`iona-bc/src/op.rs`):** 32-bit words in three formats —
  `Abc` (`op:8 A:8 B:8 C:8`), `Abx` (`op:8 A:8 Bx:16`), `Sj` (`op:8 sJ:24`), widened via `Ext`.
- **Key opcodes:** `Mov`, `LoadK`, `LoadI`, `Func`, `AddO`/`SubO`/`MulO`, narrow loads/stores
  (`Ld8U..Ld64`, `St8..St64`), `PAdd`, `Slot`, `Alloc`, `Free`, `Retain`, `Release`, `Cow`,
  `Jmp`/`Jt`/`Jf`/`Switch`, `Call`/`CallR`/`Tail`/`TailR`/`Ret`, `Unreachable`, `Intr`,
  `PushProv`, `PopProv`, `HostCall`, `MkClo`, `CallClo`, `Ext`.
- **64-bit pointer encoding (`iona-vm/src/pointer.rs`):**
  `arena:7 | index:24 | generation:8 | offset:25`
  - Arenas: `LOCAL_META_ARENA = 0`, `FIRST_WORKER_ARENA = 1`, `MAX_WORKER_ARENA = 126`,
    `SHARED_ARENA = 127`.
  - Indices: `NULL_INDEX = 0`, `SLOT_INDEX = 1`, `FIRST_HEAP_INDEX = 2`.
  - Max offset: `32 MiB - 1`. Stack-slot pointers stamp frame `serial: u8` into `generation`
    (bumped on frame entry and tail call).
- **Special layouts:** `BIGINT_LAYOUT = u32::MAX`, `CLOSURE_LAYOUT = u32::MAX - 1`.
- **Per-worker `Heap` (`heap.rs`):** direct-indexed `slots: Vec<Slot>` (`live`, `generation: u8`,
  `Object { layout, count: u32, bytes: Vec<u8> }`), FIFO `free: VecDeque<u32>`, payload buckets
  `[16, 32, 64, 128, 256, 512, 1024]` (`BUCKET_CAP = 256`).
- **Cross-task sharing (`shared.rs`):** `SharedStore` (`SHARED_ARENA = 127`) promotes `rc > 1`
  objects zero-copy with `AtomicU32` refcounts (`RwLock<SharedTable>` + per-worker `SharedCache`).
- **Concurrency groundwork (`task.rs`, `channel.rs`, `scheduler.rs`):** movable `Task` green
  threads, bounded FIFO `ChannelRegistry` with atomic `SelectWait` claim guards, and `Scheduler`.

---

## 7. Known Gaps, Divergences, & Limitations

Important for the paper's *Implementation*, *Evaluation*, and *Limitations / Threats to Validity*
sections:

1. **Anonymous call-argument borrows:** The V1 `Contract` SCC loop, kill trie, and
   `Contract::writes` are removed; `BorrowTrie` enforces V2 exclusivity for bound locals,
   reborrows, and match joins. Anonymous `Val::Ref` temporaries on the operand stack are not yet
   registered in `BorrowTrie` while evaluating later sibling arguments of the same call
   (`bad_later_argument_kills_earlier.core`).
2. **Stale doc comments/links:** `terminate.rs:20-23` describes `ENFORCED` as off when line 24 sets
   `true`; `iona-semantics.md` and `iona-ir-requirements.md` still link removed Lean files; several
   docs and `crates/` diagnostics/comments still reference pre-renumbering roadmap item IDs
   (tracked in roadmap item 7).
3. **Unimplemented surface forms (`NotSupportedYet` / `LowerError::Unsupported`):**
   - `select` expressions in surface syntax (VM `SelectWait` exists).
   - Matching on associated type projections (`CoreTy::Proj` in `iona-sir/src/lower/matches.rs:84`).
   - Floats & non-`Int` literal patterns, generic values/type aliases/intrinsics/methods/union
     members, trait type parameters, bounds on projections/non-`Self`, projection fields, `derives`,
     row aliases, open top-level row tails, `!!` on trait methods, non-name `for` patterns, piping
     into function values.
   - `INSTANCE_LIMIT = 20_000` in monomorphization.
   - Non-Linux host backend (`UnsupportedHostBackend`).
4. **Optimizer `O1` vs `O2`:** all 7 passes share `min_level: OptLevel::O1`; `O2` only tunes
   pass-internal budgets.
5. **Known runtime bugs (roadmap item 1):** `buf_at_edit` + `for` + `match` on a 3-variant generic
   sum; `Op::CallClo` with a `ref view T` argument.
6. **Supervision:** `Task::isolate_id` is a hook only (`0` = root); `isolate` and lending recovery
   are not implemented.
7. **Mechanization gaps:** recursive function tables, `once fn` owning captures, stratified
   termination, effect rows/provider overrides, `Chan[S]`/`select`/`Remote[S]` sessions, and the
   M:N scheduler/allocator/atomic RC are not yet mechanized in `Iona.V2`.

---

## 8. Paper Claim → Evidence Index

| Candidate paper claim | Primary authority |
| --- | --- |
| 3-tier capability lattice with parametricity & zero opaque leaks | `V2/Syntax.lean`: `Cap`, `capOf_subst`; `V2/Typing.lean`: `hasVCmd_subst`, `hasVCmd_no_alias_kill` |
| Unified soundness of Perceus RC + CoW + `view`/`mut`/`splitMut` + strict linear resources + `blk`/`exit` | `V2/Soundness.lean`: `VInv`, `veval_sound`, `strict_linear_no_leak` |
| Zero-copy in-place mutation when statically unique | `V2/Soundness.lean`: `mut_cow_zero_copy_when_uniq`; `iona-sir`: `uniq_locals`; `iona-mir`: `Op::Cow` elision |
| Concrete safety & modularity properties (CoW slice survival, `mut` exclusivity, opaque rep swap, HOF `view` closures, non-escaping borrows, disjoint splits, commutation) | `V2/Resolution.lean` (10 named theorems) |
| `O(path depth)` borrow exclusivity checking without alias-kill sets | `iona-check/src/own/borrow.rs`: `BorrowTrie` (`has_mut_conflict`, `has_any_borrow_conflict`) |
| Single-owner IR layers & automated architecture conformance | `crates/iona/tests/architecture.rs` (`DEPENDENCIES`, `RAISERS`) |
| Panic-free default `Int` with unboxed `i63` fast path | `iona-bc/src/bigint.rs` (`I63_MIN..I63_MAX`), `std/nonzero.iona` |
| Host-only least-privilege effects with Koka open rows & sandboxing | `iona-core/src/effects.rs` (`CoveredSet`), `iona-infer/src/rows.rs` (`RowVars`), `iona-vm/src/host.rs` (`SandboxedHostBackend`) |
| Allocation reduction from MIR unboxing passes | `iona-mir/src/opt/{join_unbox,alloc_elide}.rs` (57.9% in `iter`, 61.7% in `hashmap` per roadmap notes) |
