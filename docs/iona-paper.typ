// Linear Iona: Technical Paper & Architecture RFC (Working Draft)
// Compile with: typst compile docs/iona-paper.typ

#set document(
  title: "Linear Iona: Capability-Indexed Ownership, Reference Counting, and Verified Soundness without Lifetime Annotations",
  author: "Linear Iona Project",
)

#set page(
  paper: "us-letter",
  margin: (x: 0.68in, y: 0.72in),
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 7.5pt, fill: luma(100))
      #grid(
        columns: (1fr, auto),
        align: (left, right),
        [Linear Iona: Capability-Indexed Ownership and Verified Soundness],
        [Working Draft · Dec 2026],
      )
      #v(-4pt)
      #line(length: 100%, stroke: 0.35pt + luma(180))
    ]
  },
  footer: context [
    #set text(size: 7.5pt, fill: luma(100))
    #align(center)[#counter(page).display("1 / 1", both: true)]
  ],
)

#set text(size: 9.2pt, lang: "en")
#set par(justify: true, leading: 0.54em, spacing: 0.62em)
#set heading(numbering: "1.1")
#show heading.where(level: 1): it => block(above: 1.35em, below: 0.5em)[
  #set text(size: 11.5pt, weight: "bold")
  #it
]
#show heading.where(level: 2): it => block(above: 1.0em, below: 0.38em)[
  #set text(size: 9.8pt, weight: "bold")
  #it
]
#show heading.where(level: 3): it => block(above: 0.75em, below: 0.25em)[
  #set text(size: 9.1pt, weight: "bold", style: "italic")
  #it
]
#show raw.where(block: true): it => block(
  width: 100%,
  inset: (x: 7pt, y: 5pt),
  radius: 2pt,
  fill: luma(246),
  stroke: 0.4pt + luma(215),
)[#set text(size: 7.7pt); #it]
#show raw.where(block: false): it => text(size: 8.3pt)[#it]
#show table: set text(size: 8.1pt)
#set table(stroke: 0.4pt + luma(195), inset: (x: 5pt, y: 3.5pt))

// Provenance badges matching docs/iona-formalization-reference.md
#let badge(lbl, fg, bg, bd) = box(
  baseline: 0.08em,
  inset: (x: 3.2pt, y: 0.8pt),
  radius: 2pt,
  fill: bg,
  stroke: 0.4pt + bd,
  text(size: 6.5pt, weight: "bold", fill: fg)[#lbl],
)
#let lean = badge("Lean", rgb("#1b5e20"), rgb("#e8f5e9"), rgb("#81c784"))
#let rust = badge("Rust", rgb("#8d3b00"), rgb("#fff3e0"), rgb("#ffb74d"))
#let spec = badge("Spec", rgb("#4a148c"), rgb("#f3e5f5"), rgb("#ba68c8"))

// Inference rule helper (pure built-in table; zero external packages)
#let irule(name, prem, concl) = box(inset: (x: 3pt, y: 2pt))[
  #table(
    columns: (auto, auto),
    stroke: none,
    inset: (x: 2pt, y: 1.5pt),
    align: (center + bottom, left + horizon),
    [#prem],
    table.cell(rowspan: 2, align: left + horizon)[#text(size: 6.5pt, fill: luma(70))[#smallcaps(name)]],
    table.hline(start: 0, end: 1, stroke: 0.5pt + luma(30)),
    [#concl],
  )
]

#let callout(title, body) = block(
  width: 100%,
  inset: (x: 8pt, y: 5.5pt),
  radius: 2pt,
  fill: rgb("#f7f9fc"),
  stroke: (left: 2pt + rgb("#3b5b92"), rest: 0.35pt + rgb("#d0d9e8")),
  breakable: false,
)[
  #text(weight: "bold", size: 8.6pt, fill: rgb("#1f355c"))[#title.] #h(2pt)
  #body
]

// ─────────────────────────────────────────────────────────────────────────────
// TITLE BLOCK & ABSTRACT
// ─────────────────────────────────────────────────────────────────────────────

#align(center)[
  #text(size: 16pt, weight: "bold")[
    Linear Iona: Capability-Indexed Ownership, Reference Counting, \
    and Verified Soundness without Lifetime Annotations
  ]
  #v(5pt)
  #text(size: 9pt, fill: luma(70))[
    Working Draft · Technical Paper & Architecture RFC · December 2026 \
    #lean Mechanized in `formalization/Iona/V2/` #h(8pt)
    #rust Implemented in `crates/` #h(8pt)
    #spec Planned in `docs/`
  ]
]

#v(8pt)
#block(
  width: 100%,
  inset: (x: 12pt, y: 7pt),
  radius: 2pt,
  fill: luma(249),
  stroke: 0.45pt + luma(210),
)[
  #set text(size: 8.6pt)
  #text(weight: "bold")[Abstract.] #h(3pt)
  Linear Iona is a statically typed functional language designed for deterministic memory
  management without a tracing garbage collector and without surface lifetime annotations.
  Its core type system indexes every type by a three-tier capability lattice
  (`plain ≤ value ≤ strict`): `plain` data incurs zero reference-counting traffic, `value` data
  uses Perceus reference counting with copy-on-write (CoW) buffers and in-place mutation when
  uniquely owned, and `strict` resources are strictly linear and must be explicitly consumed.
  Scoped `view` borrows, exclusive `mut` borrows, and syntactically disjoint `splitMut` buffer
  splits are checked without alias-kill predicates or opaque representation leakage, preserving
  parametricity across capability-bounded generics and abstract types.

  We present (i) the core calculus `Iona.V2` and its mechanized Lean 4 soundness proof
  (`veval_sound`, `strict_linear_no_leak`, `mut_cow_zero_copy_when_uniq`, `hasVCmd_subst`, and
  ten property theorems in `Resolution.lean`, zero `sorry`s and zero custom axioms), and
  (ii) the realized 13-crate Rust compiler and bytecode VM, featuring an $O("path depth")$
  borrow-count path trie, stratified termination checking, Rémy–Leijen host-only effect rows
  with sandboxed capability grants, tagged `i63`/`BigInt` arithmetic, static `Op::Cow` elision,
  a seven-pass MIR optimizer, and a 64-bit generation-tagged pointer runtime. Throughout, we
  distinguish strictly between mechanized proofs #lean, implemented compiler components #rust,
  and open design or mechanization gaps #spec.
]

#v(6pt)
#text(weight: "bold")[Contributions.]
This paper makes the following contributions, tagged by provenance:
+ *Capability-indexed core calculus* #lean: A formal model (`Iona.V2`) unifying a three-tier
  capability lattice (`plain ≤ value ≤ strict`), Perceus RC with CoW buffers, scoped `view` /
  exclusive `mut` / disjoint `splitMut` borrows, first-class reusable closures, strict linear
  resources, and structured `blk`/`exit` unwinding—without lifetime annotations, alias-kill
  predicates, or opaque interior inspection (§2).
+ *Mechanized operational soundness and resolution properties* #lean: A computable evaluator
  `veval` and nine-clause invariant `VInv` proving progress/preservation (`veval_sound`), leak
  freedom for strict resources and empty heaps for `plain` exits (`strict_linear_no_leak`),
  zero-copy mutable borrows for unique owners (`mut_cow_zero_copy_when_uniq`), capability-only
  parametricity (`hasVCmd_subst`), structural opaque independence (`hasVCmd_no_alias_kill`),
  and ten concrete safety and modularity theorems in `Resolution.lean` (§3).
+ *Realized layered Rust compiler and VM* #rust: A 13-crate architecture with automated
  dependency and diagnostic-ownership enforcement (`crates/iona/tests/architecture.rs`), an
  $O("path depth")$ `BorrowTrie` for exclusivity checks, stratified termination via the
  size-change principle, host-only open effect rows with `SandboxedHostBackend`, panic-free
  tagged `i63`/`BigInt` arithmetic with `NonZeroInt`, SIR-to-MIR uniqueness propagation eliding
  `Op::Cow`, seven MIR optimization passes, and a 64-bit pointer-encoded VM with per-worker
  arenas and atomic `SharedStore` promotion (§4–§6).
+ *Explicit accounting of gaps and threats to validity* #rust #spec: A candid inventory of
  divergences between the core calculus and the compiler—most notably a remaining `Contract`
  SCC fixed-point loop in ownership checking, unmechanized language subsystems, unimplemented
  surface forms, and two known runtime bugs (§5.2, §7).

// ─────────────────────────────────────────────────────────────────────────────
// 1. INTRODUCTION & DESIGN GOALS
// ─────────────────────────────────────────────────────────────────────────────

= Introduction and Design Goals

Systems and server languages typically force a trade-off between memory safety with a tracing
garbage collector (which introduces stop-the-world pauses, unpredictable footprints, and weak
resource linearity) and manual borrow checking with explicit lifetime annotations (which
infects function signatures, complicates higher-order code, and entangles generic APIs with
aliasing structure). Linear Iona explores an intermediate point grounded in linear logic,
Perceus reference counting (RC), and capability indexing:

- *No GC and no lifetime annotations.* Every value's lifetime is governed locally by lexical
  ownership, Perceus RC, and copy-on-write (CoW) buffers. Scoped `view` and `mut` borrows
  cannot escape enclosing `blk`/`exit` boundaries, eliminating lifetime parameters from types
  and function signatures entirely.
- *Panic-free totality by default.* Default `Int` arithmetic is mathematically exact (unboxed
  `i63` fast path with refcounted `BigInt` overflow fallback), division requires `NonZeroInt`,
  pattern matches are checked for exhaustiveness via Maranget's algorithm, and recursion is
  checked for termination unless explicitly opted into via `partial fn`.
- *Capability-indexed parametricity.* Polymorphic code and abstract (`opaque`) types expose
  only their tier in the lattice `plain ≤ value ≤ strict`. Generic functions compile without
  inspecting type interiors or maintaining structural alias-kill tables; swapping an opaque
  type's representation at the same capability preserves caller typing and safety.
- *Least-privilege host-only effects.* Pure computation carries no effect annotations. All
  interaction with the external world passes through a closed vocabulary of host operations
  tracked by Rémy–Leijen open effect rows, overrideable locally with `with`, and mediated at
  runtime by manifest-derived `GrantSet` capabilities.

*Provenance convention.* Because Linear Iona spans a mechanized core calculus, an active Rust
compiler, and a broader language specification, every major claim in this document carries one
of three tags: #lean (mechanized in `formalization/Iona/V2/`, zero `sorry`s, zero custom
axioms), #rust (implemented in `crates/`), or #spec (specified in `docs/`, not yet mechanized
or not yet fully implemented). Table 1 summarizes the exact authority boundary.

#figure(
  table(
    columns: (1.55fr, 0.9fr, 1.05fr, 1.55fr),
    align: (left, left, left, left),
    table.header([*Area*], [*Lean 4 (`Iona.V2`)*], [*Rust (`crates/`)*], [*Status / Notes*]),
    [3-tier capability lattice (`plain ≤ value ≤ strict`)], [*Yes* (`Syntax.lean`)], [*Yes* (`iona-core::capability`)], [Exact match; Rust adds `CapBound::{Send, Wire}`],
    [Capability-only generics & `opaque` types], [*Yes* (`hasVCmd_subst`, `hasVCmd_no_alias_kill`)], [*Yes* (`iona-core`, `iona-infer`, `iona-sir`)], [No alias-kill predicates in typing],
    [Perceus RC & CoW buffers (`incVal`/`decVal`/`cowBuf`)], [*Yes* (`Heap.lean`, `Soundness.lean`)], [*Yes* (`iona-mir`, `iona-vm::heap`)], [Static `uniq` elides `Op::Cow` in MIR],
    [Scoped `view`, exclusive `mut`, disjoint `splitMut`], [*Yes* (`Syntax.lean`, `Typing.lean`)], [*Yes* (`iona-check::own::borrow`)], [`own/mod.rs` retains `Contract` SCC loop (§5.2)],
    [First-class reusable closures (`mkClo`/`callClo`)], [*Yes* (`Typing.lean`, `Eval.lean`)], [*Yes* (`iona-infer`, `iona-mir`, `iona-vm`)], [`once fn` owning captures not yet in `V2/`],
    [Strict linear resources & `blk`/`exit` (`VDone`)], [*Yes* (`strict_linear_no_leak`)], [*Yes* (`iona-check`, `iona-sir`)], [Early `?` return lowers through `Exit`],
    [Optional `unique`/`local` boundary qualifiers], [Partial (`Uniq.uniq`, `VDone`)], [*Yes* (`BoundaryQual`)], [`accepts_uniq` / `may_escape` enforced in `Own`],
    [Recursive function tables & mutual recursion], [*No*], [*Yes* (`iona-infer`, `iona-check`, `iona-sir`)], [Open mechanization item (§7)],
    [Stratified termination (`for`/`..`, `partial fn`, SCP)], [*No*], [*Yes* (`iona-check::terminate`)], [`ENFORCED = true`; comptime/session pending],
    [Host-only effect rows, open fn values, `with`], [*No*], [*Yes* (`effects`, `rows`, `vm::host`)], [Scoped static handles (`file.dir[...]`) open],
    [Tagged `i63`/`BigInt` & `NonZeroInt`], [*No* (math `Int`)], [*Yes* (`iona-bc::bigint`, `iona-vm`)], [Exact `I63_MIN..I63_MAX` fast path],
    [Binary session types, channels, M:N scheduler], [*No*], [Partial (`SessionTy`, `task`, `channel`, `scheduler`)], [Surface `select` lowering still `NotSupportedYet`],
    [Supervision (`isolate`) & `Remote[S]`], [*No*], [Hook only (`isolate_id = 0`)], [Specified in `iona-semantics.md`],
  ),
  caption: [Scope and authority matrix separating mechanized proofs (`Iona.V2`), realized Rust compiler passes (`crates/`), and open specification items.],
)

// ─────────────────────────────────────────────────────────────────────────────
// 2. CORE CALCULUS
// ─────────────────────────────────────────────────────────────────────────────

= Core Calculus (`Iona.V2`) #lean

The mechanized core calculus resides in `formalization/Iona/V2/`, pinned by
`formalization/lean-toolchain`, with zero `sorry`s and zero custom axioms. It models a
first-order imperative-functional kernel extended with CoW buffers, slices, strict linear
resources, path-indexed borrows, opaque wrappers, reusable closures, and structured block exits.

== Capability Lattice (`V2/Syntax.lean`)

Every type is classified by a three-element total order `Cap`:
#align(center)[
  `inductive Cap where | plain | value | strict` #h(16pt) with #h(8pt)
  $"plain" ≤ "value" ≤ "strict"$.
]
The ordering `Cap.le` induces a join semilattice `Cap.join`, proven commutative and associative
(`Cap.join_comm`, `Cap.join_assoc`). Table 2 summarizes the operational contract of each tier.

#figure(
  table(
    columns: (0.7fr, 0.95fr, 0.95fr, 2.2fr),
    table.header([*Tier*], [*Retain / Copy*], [*Drop*], [*Runtime Semantics*]),
    [`plain`], [Bitwise (no-op)], [Trivial (no-op)], [Zero RC traffic (`plain_incVal_eq`, `plain_decVal_eq`)],
    [`value`], [$O(1)$ `incVal`], [Eager `decVal`], [Perceus RC; in-place CoW mutation when `rc = 1`],
    [`strict`], [Forbidden], [Forbidden], [Linear; must be explicitly consumed by `closeRes`],
  ),
  caption: [Three-tier capability lattice and operational semantics in `Iona.V2`.],
)

== Types and Capability-Only Substitution (`V2/Syntax.lean`)

The type grammar `VTy` separates public capability metadata from private representations:
```lean
inductive VTy where
  | int                                 -- plain scalar
  | prod (a b : VTy) | sum (a b : VTy)  -- algebraic products & sums
  | buf (e : VTy)                       -- value if capOf e ≠ strict, else strict
  | slice (e : VTy)                     -- always value (requires non-strict e)
  | res                                 -- strict linear resource
  | opaque (id : Nat) (c : Cap)         -- exposes ONLY c
  | tvar (id : Nat) (c : Cap)           -- bounded ONLY by c
  | clo (arg ret : VTy) (mutArg : Bool) -- always value (non-strict captures)
```
The total function `capOf : VTy → Cap` inspects only the outer constructor and capability tags:
`capOf int = plain`; `capOf (prod a b) = capOf (sum a b) = join (capOf a) (capOf b)`;
`capOf (buf e) = strict` if `capOf e = strict` and `value` otherwise;
`capOf (slice _) = capOf (clo _ _ _) = value`; `capOf res = strict`; and
`capOf (opaque _ c) = capOf (tvar _ c) = c`. Note that `buf` propagates `strict` upward so
linear resources can live inside owned buffers without escaping Perceus RC, whereas `slice`
and `clo` always have capability `value` because their rules require non-strict elements and
captures.

*Theorem (`capOf_subst`, `V2/Syntax.lean:98`).* For any type substitution
$sigma : "Nat" → "Cap" → "VTy"$ satisfying $∀ "id", c. "capOf"(sigma("id", c)) = c$, every type
$tau$ satisfies $"capOf"(tau."subst"(sigma)) = "capOf"(tau)$.

== Paths and Syntactic Disjointness (`V2/Syntax.lean`)

Borrows target structured paths rooted at a local variable:
```lean
inductive VStep where | fst | snd | splitL (id : Nat) | splitR (id : Nat)
structure VPath where root : Var; steps : List VStep
```
List prefix equality (`stepsPref`) lifts to paths as
$"pref"(p, q) := (p."root" = q."root") ∧ "stepsPref"(p."steps", q."steps")$, and path
comparability (potential aliasing) is symmetric:
$"comp"(p, q) := "pref"(p, q) ∨ "pref"(q, p)$.
Two Boolean filters characterize path shapes: `hasSplit` holds iff `steps` contains `splitL _`
or `splitR _`, while `prodOnly` (`V2/Typing.lean:49`) holds iff every step is `fst` or `snd`.

The formalization proves reflexivity (`VPath.pref_refl`, `VPath.comp_refl`), symmetry
(`VPath.comp_comm`), extension preservation (`VPath.comp_ext_distinct`), pair disjointness
(`fst_snd_incomp`), and buffer-split disjointness:
- *Theorem (`split_incomp`, `V2/Syntax.lean:177`):*
  $"comp"(p."ext"("splitL"("id")), p."ext"("splitR"("id"))) = "false"$.

Crucially, disjointness of split buffer halves is purely syntactic in the type system: the
fresh split identifier `id` guarantees mutual incompatibility without integer range logic.
Runtime sub-range bounds are tracked separately in `BTarget.range` (§3.1) and proven disjoint
by `VInv.split_disj` (§3.2).

== Contexts, Uniqueness, and Commands (`V2/Syntax.lean`, `V2/Typing.lean`)

Typing contexts `VCtx := Var → Option VEntry` map variables to one of four entries, tagged
with an ownership uniqueness flag `Uniq ::= uniq | shared`:
- `val u τ` — an owned value of type `τ`; `u = uniq` statically guarantees all reachable heap
  cells have `rc = 1` (enabling zero-copy in-place mutation).
- `view root p τ` — an active shared borrow of path `p` rooted at `root`.
- `mut root p τ` — an active exclusive borrow of path `p` rooted at `root`.
- `gone` — a consumed or ended binding (distinct from `none`, an unbound variable, to keep
  one-sided drops explicit at branch joins).

The uniqueness join `joinUniq u₁ u₂` yields `uniq` iff both inputs are `uniq`, and `shared`
otherwise. The command language `VCmd` comprises *30 constructors* spanning seven groups:
control (`skip`, `seq`, `blk d c`, `exit`), scalars/ADTs (`lit`, `pair`, `unpair`, `inl`,
`inr`, `case`), ownership (`move`, `retainCopy`, `drop`, `wrapOpaque`), buffers/slices
(`newBuf`, `bufPush`, `bufPop`, `bufResize`, `makeSlice`, `sliceGet`), linear resources
(`newRes`, `closeRes`), borrows (`borrowView`, `borrowMut`, `splitMut`, `endBorrow`,
`readView`, `writeMut`), and closures (`mkClo`, `callClo`).

== Exclusivity, Join, and Block-Exit Predicates (`V2/Typing.lean`)

Four predicates govern borrow conflicts, control-flow joins, and non-escaping block exits:
1. *Mutable conflict (`L57`):*
   $"HasMutConflict"(Gamma, p) := ∃ z, r, q, tau. Gamma(z) = "some"("mut" r q tau) ∧ "comp"(p, q) = "true"$.
2. *Any-borrow conflict (`L61`):*
   $"HasAnyBorrowConflict"(Gamma, p) := ∃ z, r, q, tau. (Gamma(z) = "some"("view" r q tau) ∨ Gamma(z) = "some"("mut" r q tau)) ∧ "comp"(p, q) = "true"$.
3. *Context subsumption (`L70`):* $"BelowV"(Gamma', Gamma)$ holds pointwise for every $z$ when
   one of three cases holds: (a) $Gamma'(z) = Gamma(z)$; (b) $Gamma'(z) = "some"("gone")$ and
   $Gamma(z) ∈ {"none", "some"("gone")}$ (one-sided drops stay explicit rather than vanishing
   implicitly); or (c) $∃ tau. Gamma'(z) = "some"("val" "shared" tau) ∧ Gamma(z) = "some"("val" "uniq" tau) ∧ "capOf"(tau) ≠ "strict"$
   (silent `uniq → shared` degradation). We write
   $"VReaches"(Gamma', o) := ∀ Gamma_f. o = "some"(Gamma_f) → "BelowV"(Gamma', Gamma_f)$.
4. *Block exit (`L80`):*
   $"VDone"(d, Gamma) := (∃ u, tau. Gamma(d) = "some"("val" u tau)) ∧ ∀ z ≠ d. Gamma(z) ∈ {"none", "some"("gone")}$.
   Thus a block can return only an owned value in destination `d`; every other binding—including
   strict resources and active borrows—must be `none` or `gone`.

== Typing Judgment `HasVCmd` (`V2/Typing.lean:92`)

The judgment $E_x ⊢ Gamma : c ⇝ o$ (Lean: `HasVCmd Ex Γ c o`) relates an exit postcondition
$E_x : "VCtx" → "Prop"$, an input context $Gamma$, a command $c$, and an optional output
context $o : "Option VCtx"$ (`none` indicates that all paths exit early via `exit`). We
abbreviate context update `setV Γ x e` as $Gamma[x ↦ e]$, singleton path $⟨x, []⟩$ as $x_0$,
no-mutable-conflict as $not "MC"(Gamma, p)$, and no-any-borrow-conflict as $not "BC"(Gamma, p)$.
Representative core rules appear in Figure 1; Table 3 accounts for all 33 constructors of
`HasVCmd` (covering all 30 `VCmd` forms plus `seqDead`, `endBorrowView`/`endBorrowMut`, and
`callCloVal`/`callCloMut`).

#figure(
  block(
    width: 100%,
    inset: (x: 4pt, y: 5pt),
    stroke: 0.4pt + luma(210),
    radius: 2pt,
  )[
    #set text(size: 7.5pt)
    #align(center)[
      #irule("RetainCopy",
        [$Gamma(x) = "none"$ #h(5pt) $Gamma(y) = "some"("val" u tau)$ #h(5pt) $x ≠ y$ #h(5pt) $"capOf"(tau) ≠ "strict"$ #h(5pt) $not "MC"(Gamma, y_0)$],
        [$E_x ⊢ Gamma : "retainCopy" x y ⇝ "some"(Gamma_o)$ #h(6pt) where $Gamma_o = "if capOf"(tau) = "plain" "then" Gamma[x ↦ "val uniq" tau]$ \ $"else" Gamma[y ↦ "val shared" tau, x ↦ "val shared" tau]$])
      #v(2pt)
      #irule("Drop",
        [$Gamma(x) = "some"("val" u tau)$ #h(5pt) $"capOf"(tau) ≠ "strict"$ #h(5pt) $not "BC"(Gamma, x_0)$],
        [$E_x ⊢ Gamma : "drop" x ⇝ "some"(Gamma[x ↦ "gone"])$])
      #h(8pt)
      #irule("WrapOpaque",
        [$Gamma(x) = "none"$ #h(5pt) $x ≠ y$ #h(5pt) $Gamma(y) = "some"("val" u tau)$ #h(5pt) $"capOf"(tau) = c$ #h(5pt) $not "BC"(Gamma, y_0)$],
        [$E_x ⊢ Gamma : "wrapOpaque" x y "id" c ⇝ "some"(Gamma[y ↦ "gone", x ↦ "val" u ("opaque id" c)])$])
      #v(2pt)
      #irule("BorrowView",
        [$Gamma(r) = "none"$ #h(4pt) $r ≠ x$ #h(4pt) $Gamma(x) = "some"("val" u tau_0)$ #h(4pt) $"prodOnly"(s)$ #h(4pt) $"stepTy"(tau_0, s) = "some"(tau)$ #h(4pt) $not "MC"(Gamma, ⟨x, s⟩)$],
        [$E_x ⊢ Gamma : "borrowView" r x s ⇝ "some"(Gamma[r ↦ "view" x ⟨x, s⟩ tau])$])
      #v(2pt)
      #irule("BorrowMut",
        [$Gamma(r) = "none"$ #h(4pt) $r ≠ x$ #h(4pt) $Gamma(x) = "some"("val" u tau_0)$ #h(4pt) $"prodOnly"(s)$ #h(4pt) $"stepTy"(tau_0, s) = "some"(tau)$ #h(4pt) $not "BC"(Gamma, ⟨x, s⟩)$],
        [$E_x ⊢ Gamma : "borrowMut" r x s ⇝ "some"(Gamma[r ↦ "mut" x ⟨x, s⟩ tau])$])
      #v(2pt)
      #irule("SplitMut",
        [$Gamma(r) = "some"("mut" "root" p ("buf" e))$ #h(5pt) $Gamma(l) = Gamma(r') = "none"$ #h(5pt) $l, r', r$ pairwise distinct],
        [$E_x ⊢ Gamma : "splitMut" r l r' "id" ⇝ "some"(Gamma_o)$ #h(6pt) where \ $Gamma_o = Gamma[r ↦ "gone", l ↦ "mut root" (p."ext"("splitL id")) ("buf" e), r' ↦ "mut root" (p."ext"("splitR id")) ("buf" e)]$])
      #v(2pt)
      #irule("ReadView",
        [$Gamma(d) = "none"$ #h(4pt) $d ≠ "root"$ #h(4pt) $Gamma(r) = "some"("view root" p tau)$ #h(4pt) $Gamma("root") = "some"("val" u_r tau_0)$ #h(4pt) $"capOf"(tau) ≠ "strict"$],
        [$E_x ⊢ Gamma : "readView" d r ⇝ "some"(Gamma_o)$ #h(6pt) where $Gamma_o = "if capOf"(tau) = "plain" "then" Gamma[d ↦ "val uniq" tau]$ \ $"else" Gamma["root" ↦ "val shared" tau_0, d ↦ "val shared" tau]$])
      #v(2pt)
      #irule("WriteMut",
        [$Gamma(r) = "some"("mut root" p tau)$ #h(4pt) $not "hasSplit"(p)$ #h(4pt) $Gamma("root") = "some"("val" u_r tau_0)$ #h(4pt) $"capOf"(tau) ≠ "strict"$ \ $Gamma(y) = "some"("val" u_y tau)$ #h(4pt) $y ≠ "root"$ #h(4pt) $not "BC"(Gamma, y_0)$],
        [$E_x ⊢ Gamma : "writeMut" r y ⇝ "some"(Gamma[y ↦ "gone", "root" ↦ "val" ("joinUniq" u_r u_y) tau_0])$])
      #v(2pt)
      #irule("BufPush",
        [$Gamma(b) = "some"("mut root" p ("buf" e))$ #h(4pt) $not "hasSplit"(p)$ #h(4pt) $Gamma(y) = "some"("val" u_y e)$ #h(4pt) $y ≠ "root"$ #h(4pt) $not "BC"(Gamma, y_0)$],
        [$E_x ⊢ Gamma : "bufPush" b y ⇝ "some"(Gamma[y ↦ "gone"])$])
      #h(6pt)
      #irule("BufResize",
        [$Gamma(b) = "some"("mut root" p ("buf" e))$ #h(4pt) $not "hasSplit"(p)$ #h(4pt) $"capOf"(e) ≠ "strict"$],
        [$E_x ⊢ Gamma : "bufResize" b ⇝ "some"(Gamma)$])
      #v(2pt)
      #irule("MakeSlice",
        [$Gamma(s) = "none"$ #h(4pt) $s ≠ b$ #h(4pt) $Gamma(b) = "some"("val" u ("buf" e))$ #h(4pt) $"capOf"(e) ≠ "strict"$ #h(4pt) $not "MC"(Gamma, b_0)$],
        [$E_x ⊢ Gamma : "makeSlice" s b "lo" "hi" ⇝ "some"(Gamma[b ↦ "val shared" ("buf" e), s ↦ "val shared" ("slice" e)])$])
      #v(2pt)
      #irule("MkClo",
        [$Gamma(f) = "none"$ #h(4pt) $f ≠ "cap"$ #h(4pt) $Gamma("cap") = "some"("val" u_c tau_c)$ #h(4pt) $"capOf"(tau_c) ≠ "strict"$ #h(4pt) $not "BC"(Gamma, "cap"_0)$],
        [$E_x ⊢ Gamma : "mkClo" f "cap" "tag" "arg" "ret" "mutArg" ⇝$ \ $"some"(Gamma["cap" ↦ "gone", f ↦ "val" u_c ("clo arg ret mutArg")])$])
      #v(2pt)
      #irule("CallCloMut",
        [$Gamma(d) = "none"$ #h(4pt) $d ∉ {f, "root"}$ #h(4pt) $Gamma(f) = "some"("val" u_f ("clo" a r "true"))$ #h(4pt) $Gamma("arg") = "some"("mut root" p a)$ #h(4pt) $not "MC"(Gamma, f_0)$],
        [$E_x ⊢ Gamma : "callClo" d f "arg" ⇝ "some"(Gamma[d ↦ "val shared" r])$])
      #v(2pt)
      #irule("Exit",
        [$E_x(Gamma)$],
        [$E_x ⊢ Gamma : "exit" ⇝ "none"$])
      #h(10pt)
      #irule("Blk",
        [$Gamma(d) = "none"$ #h(5pt) $lambda Gamma_e. "BelowV"(Gamma', Gamma_e) ⊢ Gamma : c ⇝ o$ #h(5pt) $"VReaches"(Gamma', o)$ #h(5pt) $"VDone"(d, Gamma')$],
        [$E_x ⊢ Gamma : "blk" d c ⇝ "some"(Gamma')$])
    ]
  ],
  caption: [Selected inference rules of `HasVCmd` (`V2/Typing.lean:92-251`). Notice that `BufPush` permits `strict` elements (since moving into an owned buffer transfers linearity), while `BufResize`, `Drop`, `RetainCopy`, `ReadView`, `WriteMut`, `MakeSlice`, and `MkClo` require non-`strict` types.],
)

#figure(
  table(
    columns: (1.0fr, 1.45fr, 1.35fr, 1.45fr),
    table.header([*Group*], [*`HasVCmd` Rules (all 33)*], [*Key Guards*], [*Context / Uniqueness Effect*]),
    [Sequencing], [`skip`, `seq`, `seqDead`], [`seq` chains `some Γ₁`], [`seqDead` propagates `none`],
    [Scalars & ADTs], [`lit`, `pair`, `unpair`, `inl`, `inr`, `move`, `wrapOpaque`], [`¬BC` on consumed vars; fresh dst], [`lit` binds `uniq int`; consumed → `gone`; `pair` uses `joinUniq`],
    [Branching], [`case`], [`¬BC` on scrutinee; `VReaches` on both arms], [Binds `y` with scrutinee's `u`; requires `Γ' y ∈ {none, gone}`],
    [Perceus / drop], [`retainCopy`, `drop`], [`capOf ≠ strict`; `¬MC` (`retainCopy`), `¬BC` (`drop`)], [`plain` copy stays `uniq`; `value` copy degrades both to `shared`],
    [Buffers & slices], [`newBuf`, `bufPush`, `bufPop`, `bufResize`, `makeSlice`, `sliceGet`], [`mut` with `¬hasSplit` for mutating ops; `capOf e ≠ strict` except `newBuf`/`bufPush`/`bufPop`], [`newBuf` binds `uniq`; `bufPop` and `sliceGet` yield `shared (sum e int)`],
    [Strict resources], [`newRes`, `closeRes`], [`closeRes`: `¬BC`], [`newRes` binds `uniq res`; `closeRes` sets `gone`],
    [Borrows], [`borrowView`, `borrowMut`, `splitMut`, `endBorrowView`, `endBorrowMut`, `readView`, `writeMut`], [`prodOnly` on borrow creation; `¬hasSplit` on `writeMut`], [`endBorrow` sets `gone`; `readView` preserves `uniq` iff `plain`],
    [Closures], [`mkClo`, `callCloVal`, `callCloMut`], [`¬MC` on callee; `¬BC` on `cap` and `callCloVal` arg], [`mkClo` preserves `ucap`; calls yield `shared cret`; `callCloMut` keeps `mut`],
    [Control / exit], [`exit`, `blk`], [`exit`: `Ex Γ`; `blk`: `VReaches Γ' o ∧ VDone d Γ'`], [`blk` instantiates `Ex := BelowV Γ'`, exits with `some Γ'`],
  ),
  caption: [Complete rule summary of `HasVCmd` (`V2/Typing.lean:92-251`), covering all 30 `VCmd` constructors.],
)

*Structural metatheorems.* Two theorems establish parametricity and abstraction directly on
`HasVCmd`:
- *`hasVCmd_subst` (`V2/Typing.lean:327`):* For any $sigma$ with
  $∀ "id", c. "capOf"(sigma("id", c)) = c$, if `HasVCmd Ex Γ c o` and
  $∀ Gamma_e. E_x(Gamma_e) → E'_x(Gamma_e."subst"(sigma))$, then
  `HasVCmd Ex' (Γ.subst σ) (c.subst σ) (o.map (VCtx.subst σ))`. Every well-typed generic
  derivation remains well-typed under any capability-preserving instantiation without
  re-checking or structural alias tables.
- *`hasVCmd_no_alias_kill` (`V2/Typing.lean:594`):* Given two opaque representation maps
  `opaqueRep₁ opaqueRep₂ : Nat → VTy` agreeing on `capOf` for every `id`, the theorem yields
  `HasVCmd Ex Γ c o ∧ ∀ id, capOf (opaqueRep₁ id) = capOf (opaqueRep₂ id)`. This is a
  structural witness that `HasVCmd` accepts no representation map and contains no alias-kill
  predicate; the operational counterpart showing safe execution across distinct wrapped
  representations is `opaque_rep_swap_preserves_caller` (`Resolution.lean:596`, Table 4).

// ─────────────────────────────────────────────────────────────────────────────
// 3. OPERATIONAL SEMANTICS & SOUNDNESS
// ─────────────────────────────────────────────────────────────────────────────

= Operational Semantics and Soundness #lean

== Heap, Perceus Operations, and Borrow Table (`V2/Heap.lean`, `V2/Eval.lean`)

Runtime values `Val` comprise integers, pairs, sums, `bufPtr`, `slice`, `resPtr`, `opaqueVal`,
and `clo`. Heap objects are `HObj ::= buf e xs | res`, stored inside cells
`HCell := { rc : Nat, obj : HObj }`. Total live references to address `a` are defined as
$"liveRefs"(H, "env", "maxV", a) = "envRefs"("env", "maxV", a) + "heapRefs"(H, a)$.
- `incVal` / `incAddr` are exact identities on `plain` values (`plain_incVal_eq`) and
  increment `rc` otherwise.
- `decVal` / `decAddr` perform fuel-bounded recursive decrements, freeing cells when `rc = 0`
  (`plain_decVal_eq` proves zero heap modification for `plain` values).
- `cowBuf H a` returns `(a, H)` untouched when `rc = 1` (`cowBuf_of_rc_one`); when `rc > 1`,
  it allocates a fresh buffer copy and decrements the original cell.

The dynamic borrow table maps active borrow variables to
`BTarget := { root : Var, steps : List VStep, range : Option (Nat × Nat) }`, where `range`
records the `[lo, hi)` slice interval of a split buffer half. Value navigation (`getSteps`,
`setSteps`) strips split steps via `projSteps`. The computable evaluator
`veval (ct : CloTable) (H : Heap) (env : Env) (B : BorrowEnv) : VCmd → Option (Heap × Env × BorrowEnv × Bool)`
returns `none` on stuck states and signals early `exit` with the trailing Boolean flag.

== Semantic Invariant `VInv` (`V2/Soundness.lean:386`)

The preservation invariant `VInv H env B Γ maxV cloSig rank` conjoins nine clauses:
+ `heap_ok` (`HeapOk`): every live cell satisfies `rc = liveRefs`; every `res` cell has
  `rc = 1`; every `buf` storing `strict` elements has `rc = 1`.
+ `heap_typed` (`HeapTyped`): every heap object conforms to the closure signature `cloSig`.
+ `rank_ok` (`RankOk`): strict acyclic rank function over heap addresses (guaranteeing
  `decVal` fuel sufficiency and absence of reference cycles).
+ `ctx_bound`: all variables `≥ maxV` are `none` or `gone`.
+ `val_ok`: every `val u τ` binding has `B x = none`, a well-typed runtime value (`ValTy`),
  and `u = uniq → AllRcOne H v`.
+ `view_ok` / `mut_ok`: active borrows have `env r = none`, a matching `BTarget`, valid
  `stepTy`/`getSteps`/`ValTy`, and valid `lo ≤ hi ≤ xs.length` bounds for split `mut` borrows.
+ `gone_ok`: `none` and `gone` bindings satisfy `env x = none ∧ B x = none`.
+ `mut_excl`: no active `mut` borrow is `VPath.comp`-comparable with any other active `view`
  or `mut` borrow.
+ `split_disj`: any two active split `mut` borrows sharing the same root and projection have
  disjoint ranges (`hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁`).

== Core Soundness and Resolution Theorems

Three headline theorems in `V2/Soundness.lean` establish execution safety, leak freedom, and
zero-copy uniqueness:

- *`veval_sound` (`V2/Soundness.lean:980`):* Under `CloTableOk ct cloSig`,
  `HasVCmd Ex Γ c o`, `varsBounded maxV c`, `CloBound cloSig c`, and
  `VInv H env B Γ maxV cloSig rank`, there exist `H' env' B' exited rank'` such that
  `veval ct H env B c = some (H', env', B', exited)`; if `exited = false`, then
  `∃ Γ', o = some Γ' ∧ VInv H' env' B' Γ' maxV cloSig rank'`; if `exited = true`, then
  `∃ Γe, Ex Γe ∧ VInv H' env' B' Γe maxV cloSig rank'`.
- *`strict_linear_no_leak` (`V2/Soundness.lean:3612`):* For any well-typed block
  `HasVCmd Ex Γ (.blk d c) (some Γ')` returning `Γ' d = some (.val u τ)` under `VInv` and
  well-formedness preconditions, `veval` completes normally with `exited = false`,
  `B' = emptyBorrow`, zero `.res` cells anywhere in `H'` whenever `capOf τ ≠ strict`, and a
  completely empty heap (`∀ a, H'.cells a = none`) whenever `capOf τ = plain`.
- *`mut_cow_zero_copy_when_uniq` (`V2/Soundness.lean:3654`):* Whenever `VInv` holds and
  `Γ x = some (.val .uniq (.buf e))`, executing `.borrowMut r x []` succeeds with
  `some (H, env, B.set r (some ⟨x, [], none⟩), false)`—leaving the heap `H` *identically
  unchanged* (zero copies, zero RC traffic).

Table 4 catalogs all ten named property theorems mechanized in `V2/Resolution.lean`.

#figure(
  table(
    columns: (1.75fr, 0.72fr, 2.7fr),
    table.header([*Theorem*], [*Location*], [*Mechanized Guarantee*]),
    [`nested_buf_slice_cow_safe`], [`L421`], [A first-class `slice` survives outer `buf` mutation/resize via CoW; reads yield `inl (int 42)`.],
    [`mut_excludes_inner_borrow`], [`L513`], [Active inner `view`/`mut` borrow at `⟨x, [fst]⟩` makes `borrowMut m x []` untypeable.],
    [`generic_parametric_no_dichotomy`], [`L548`], [One generic derivation instantiates via `hasVCmd_subst` to `(buf int, int)`, `(sum (buf int) int, int)`, and `(prod int (buf int), int)`; `plain` incurs zero RC traffic.],
    [`opaque_rep_swap_preserves_caller`], [`L596`], [The same `opaqueCaller` executes safely via `veval_sound` across `buf int`, `prod int (buf int)`, and `sum (buf int) int` (all `capOf = value`).],
    [`hof_view_closure_safe`], [`L686`], [First-class value-capturing closures compose safely with scoped `view` borrows.],
    [`blk_exit_forbids_escaping_borrow`], [`L792`], [`VDone d Γ` rejects any context holding an active `view` or `mut` borrow (no escaping references).],
    [`blk_strict_res_no_leak`], [`L804`], [Concrete `blk` allocating and closing `.res` leaves `B' = emptyBorrow`, zero `.res` cells, and empty heap.],
    [`splitMut_disjoint_safe`], [`L852`], [Disjoint `splitL`/`splitR` halves pass `split_incomp` and mutate simultaneously safely.],
    [`view_referential_transparency`], [`L911`], [A live `view` borrow on `x` makes any comparable `borrowMut` untypeable (no aliasing mutation).],
    [`disjoint_mut_commute`], [`L921`], [Disjoint `writeMut` updates to `[fst]` and `[snd]` type in either order and produce identical states.],
  ),
  caption: [Ten end-to-end safety and modularity theorems verified in `formalization/Iona/V2/Resolution.lean`.],
)

// ─────────────────────────────────────────────────────────────────────────────
// 4. REALIZED SURFACE LANGUAGE, TYPES, & EFFECTS
// ─────────────────────────────────────────────────────────────────────────────

= Realized Surface Language, Types, and Host Effects #rust

While `Iona.V2` fixes the ownership kernel, the Rust compiler (`crates/`) realizes a full
functional language with algebraic data types, traits, associated types, unions, exact
arithmetic, pattern exhaustiveness, and least-privilege host effects.

== Totality, Tagged `i63`/`BigInt` Arithmetic, and Exhaustiveness

- *Default `Int` (`iona-bc/src/bigint.rs`).* Arithmetic on `Int` (`+`, `-`, `*`) never wraps,
  never panics, and never requires `?`. Values in `[I63_MIN, I63_MAX]` =
  $[-(2^62), 2^62 - 1]$ are unboxed `i63` integers tagged with `LSB = 1`. Overflow promotes to
  a zero-dependency, reference-counted heap `BigInt { neg: bool, limbs: Vec<u64> }` with
  reserved layout `BIGINT_LAYOUT = u32::MAX` (`LSB = 0`).
- *Total division and fixed-width types.* `std/nonzero.iona` defines `Lang::NonZeroInt`:
  nonzero literals coerce directly, while runtime divisors convert via
  `NonZeroInt.new : Int -> Option[NonZeroInt]`. Fixed-width `U64` (`std/internals/bits.iona`)
  and `Byte` are built in; `I64`, `I32`, and IEEE 754 `Float`/`PartialOrd` remain open #spec.
- *Exhaustiveness (`iona-core/src/exhaust.rs`).* Maranget's algorithm runs after inference and
  `capability::compute`, bounded by `BUDGET = 1 << 20` and `MAX_PATTERN_DEPTH = 256`
  (`iona-base/src/limits.rs`).

== Core Types, Capabilities, and Session Types (`iona-core`)

Every semantic entity uses a typed 32-bit identifier (`DefId`, `TypeId`, `SymbolId`, `NodeId`,
`LocalId`, `FnSigId`, `SessionId`, `AtomId`, `RowId`). `Ty` represents `Int`, `Data(DefId)`,
`Param`, `Apply`, `Ref(RefMode::{View, Mut}, TypeId)`, `Proj { trait_def, slot, name, of }`,
`Union(u32)` (sorted, deduplicated `DefId` members assigned contiguous tags by
`number_unions`), `Fn(FnSigId)`, `Session(SessionId)`, and `Unknown`. Function signatures carry
`{ params, ret, row, once: bool, partial: bool }`.

`iona-core/src/capability.rs` extends `Cap` with `CapBound::{Plain, Strict, Send, Wire}`,
`Uniq::{Uniq, Shared}` (default `Shared`), and `BoundaryQual::{None, Unique, Local}`
(enforcing `accepts_uniq` / `may_escape` in `Own`). Capabilities are computed by iterative
Tarjan SCC (`capability::compute`, plus incremental `capability::extend` during
monomorphization): `Int`, `Ref`, `Session`, and `Unknown` are `Plain`; `Param`, `Proj`, and
`Slice` are `Value`; `Fn` is `Strict` if `once` else `Value`; `Chan` is `Strict`; `Buf[T]`
propagates `Strict` from `T`; recursive ADTs compute `Value.join(field_join)`; and unions join
their members. `is_send` forbids `Ty::Ref`; `is_wire` additionally forbids `Ty::Fn` and
`Lang::Chan`. Thirteen `Lang` roles anchor built-in semantics: `Unit`, `Bool`, `Never`,
`Result`, `Option`, `Buf`, `Slice`, `Byte`, `String`, `NonZeroInt`, `Split`, `U64`, `Chan`.
For concurrency #spec, `SessionTy` encodes iso-recursive binary session types with de Bruijn
indices (`Send`, `Recv`, `Choose`, `Offer`, `End`, `Rec`, `Var`) and a memoized involutive
`Types::dual`.

== Bottom-Up Inference and Traits (`iona-infer`)

`infer(program)` (`iona-infer/src/lib.rs:141-200`) executes ten fixed stages: (1) set
`st.vars.exact` for textual programs; (2) collect `decl::signatures`; (3) walk call-graph SCCs
bottom-up (`order::bottom_up`) running `check::body` (postorder plus bidirectional expected
types in `check/expect.rs`, with wake queues for deferred `Member`, `PendingCall`, and
`Projection` nodes); (4) `check::finish`; (5) `decl::write_results`; (6) resolve `with`
providers (`effects::resolve_with_providers`); (7) check effect rows bottom-up with
`CoveredSet` (`effects::check`, including trait contracts); (8) `decl::impl_supers`;
(9) `capability::compute`; and (10) `exhaust::check_body`. Associated-type projections cap at
`MAX_PROJECTION_DEPTH = 64`. Trait evidence is stored once as `Evidence::Param(u32)` or
`Evidence::Impl { implementation, args, subs }`. Method lookup is $O(1)$ via
`Program::type_trait_methods` (though deep supertrait chains remain quadratic).

== Host-Only Effect Rows, Overrides, and Sandboxing

- *Effect rows (`iona-core/src/effects.rs`).* Atoms take the form
  `Atom { resource: SymbolId, op: Option<SymbolId>, index: Option<String> }` with domain-aware
  covering (`PathGlob`, `NetAddr`, `UrlPrefix` in `iona-base::index`). Rows pair atoms with
  `RowTail::{Closed, Param { index, name }}` and are interned as `RowId`. Declarations distinguish
  `Empty`, `Written(EffectRow)`, and `Inferred` (`!!`). `CoveredSet` checks covering in
  amortized $O(1)$ across unindexed, wildcard, and exact atoms.
- *Rémy–Leijen unification (`iona-infer/src/rows.rs`).* `RowVars` implements union-find over
  `RowTerm::{Row, Param}` with path halving and a rollback trail
  (`begin_trail` / `commit_trail` / `rollback_trail`) so failed unifications revert cleanly.
- *Dynamic provider overrides.* Scoped overrides such as `with clock = FakeClock { ... } { ... }`
  lower from `Stmt::WithProvider` / `Rvalue::HostCall` through MIR
  `PushProv`/`PopProv`/`HostCall` to matching bytecode instructions, unwinding cleanly on frame
  return and raising `Fault::NoProvider` when unprovided.
- *Host backends and grants (`iona-vm/src/{host,grants}.rs`).* Eleven canonical `HostOp`s
  define the host boundary: `ConsoleReadLine`, `ConsoleWrite`, `ConsoleWriteLine`, `FileRead`,
  `FileWrite`, `FileList`, `FileMetadata`, `EnvGet`, `EnvArgs`, `RandU64`, `RandBytes`.
  `HostBackend` ships three implementations: `LinuxHostBackend`, `UnsupportedHostBackend`
  (non-Linux), and `SandboxedHostBackend`, which enforces `GrantSet` permissions parsed from
  `manifest.iona`. Runtime path containment is additionally enforced by
  `std.fs.open_dir` / `DirHandle` (scoped static handle syntax `file.dir[...]` remains #spec).

// ─────────────────────────────────────────────────────────────────────────────
// 5. STATIC ANALYSES: OWNERSHIP & TERMINATION
// ─────────────────────────────────────────────────────────────────────────────

= Static Analyses: Ownership and Termination #rust

== Borrow-Count Path Trie (`iona-check/src/own/borrow.rs`)

To match `HasMutConflict` and `HasAnyBorrowConflict` without scanning all live borrows,
`BorrowTrie` maintains per-root path tries with `VStep ::= Field { ctor, field } | SplitL(u32) | SplitR(u32)`.
Each node stores four counters: `view_count`, `mut_count`, `subtree_views`, and `subtree_muts`.
- `has_mut_conflict(root, steps)` inspects strict ancestors for `mut_count > 0` and the target
  node for `mut_count > 0 || subtree_muts > 0` — *$O("path depth")$*.
- `has_any_borrow_conflict(root, steps)` inspects strict ancestors for
  `view_count + mut_count > 0` and the target node for
  `view_count + mut_count + subtree_views + subtree_muts > 0` — *$O("path depth")$*.
- An undo log (`mark` / `rollback`) restores both `Γ` and trie counters across match arms.

The module re-exports `BoundaryQual`, `Uniq`, `JoinOutcome`, `PerceusAction`, `V2Error`,
`VEntry`, `check_vdone`, and `join_contexts`. `own/modes/` (`decide_program`) assigns each use
site a `UseMode` (`Move | Copy | View | Mut`) and `MoveWhy`. Analysis writes its final residue
once onto `Body`: `local_temporary`, `local_uniq`, `drops`, `scope_drops`, `exit_locals`,
`node_roots`, `returns`, and `assigns_full`.

== Implementation Caveat: Remaining `Contract` SCC Loop

#callout("Divergence from `Iona.V2`")[
  Unlike the idealized single-pass formulation in `V2/Typing.lean`, the current implementation
  in `crates/iona-check/src/own/mod.rs:128-237` *still executes a `Contract` SCC fixed-point
  loop* for recursive SCCs (non-recursive singletons skip the pre-pass; depth is capped at
  `MAX_CONTRACT_DEPTH = 16` in `own/walk/mod.rs:120`), paired with a per-parameter `WriteSet`
  field-path trie (`own/walk.rs:76`). Eliminating this loop is tracked as roadmap item 2.
]

== Stratified Termination (`iona-check/src/terminate.rs`)

Termination checking uses three strata:
+ *Total iteration.* `for p in start..end { body }` lowers to a counted loop with $O(1)$ stack.
+ *Structural recursion.* Recursive SCCs are checked via the Lee–Jones–Ben-Amram size-change
  principle over `Matrix` values (`Unknown` or `Cells` with `UNRELATED = 0`, `LE = 1`,
  `LT = 2`), with transitive closure capped at `BUDGET = 4096`. For trait calls,
  `Evidence::Impl` resolves concrete callees while `Evidence::Param` edges are skipped under
  Paterson-style conditions.
+ *Opt-in general recursion.* Functions marked `partial fn` (`Def::partial`) bypass termination
  checking, and total functions are forbidden from calling partial functions within or across
  SCCs.

Note: `pub const ENFORCED: bool = true;` (`terminate.rs:24`), although the doc comment on lines
20–23 still describes enforcement as disabled (§7). Compile-time evaluation and session-step
termination remain pending #spec.

// ─────────────────────────────────────────────────────────────────────────────
// 6. COMPILER ARCHITECTURE, IRS, & RUNTIME
// ─────────────────────────────────────────────────────────────────────────────

= Compiler Architecture, IRs, and Runtime #rust

== Thirteen-Crate Layered Architecture

Every compiler fact is computed once and carried forward as data. The workspace comprises 13
crates arranged in a strict DAG enforced automatically by `crates/iona/tests/architecture.rs`,
which checks both `DEPENDENCIES` (allowed inter-crate edges) and `RAISERS` (the exact owning
crate(s) permitted to emit each diagnostic `Code`). Figure 2 depicts the layering.

#figure(
  block(
    width: 100%,
    inset: (x: 4pt, y: 6pt),
    stroke: 0.4pt + luma(210),
    radius: 2pt,
  )[
    #set text(size: 7.4pt)
    #align(center)[
      #let kbox(name, sub) = box(
        inset: (x: 6pt, y: 3.5pt),
        radius: 2pt,
        fill: luma(246),
        stroke: 0.5pt + luma(110),
      )[#align(center)[*#raw(name)* #if sub != "" [ \ #text(size: 6.2pt, fill: luma(80))[#sub]]]]

      #kbox("iona-base", "limits, diagnostics, index domains")
      #v(4pt)
      #text(size: 7pt, fill: luma(90))[↓ shared foundation (every layer below depends on `iona-base`) ↓]
      #v(4pt)
      #grid(
        columns: (auto, auto, auto, auto),
        column-gutter: 8pt,
        kbox("iona-syntax", "AST, parser"),
        kbox("iona-core", "Ty, Cap, EffRow, Body"),
        kbox("iona-bc", "32-bit ops, BigInt"),
        kbox("iona-resolve", "→ syntax"),
      )
      #v(4pt)
      #grid(
        columns: (auto, auto, auto, auto, auto),
        column-gutter: 6pt,
        kbox("iona-desugar", "→ core, resolve, syntax"),
        kbox("iona-infer", "→ core"),
        kbox("iona-check", "→ core"),
        kbox("iona-sir", "→ core"),
        kbox("iona-vm", "→ bc"),
      )
      #v(4pt)
      #grid(
        columns: (auto, auto, auto),
        column-gutter: 12pt,
        kbox("iona-mir", "→ bc, sir"),
        kbox("iona", "driver (all 11 crates)"),
        kbox("iona-bench", "all 12 + criterion"),
      )
    ]
  ],
  caption: [13-crate workspace dependency DAG enforced by `crates/iona/tests/architecture.rs`. `iona-bench` is excluded from default workspace members so regular builds skip Criterion. Core limits (`iona-base/src/limits.rs`): `FRAME_REGISTERS = 256`, `SCRATCH_REGISTERS = 4`, `MAX_PARAMS = 251`, `MAX_SYNTAX_NESTING = 256`, `MAX_PATTERN_DEPTH = 256`.],
)

== Core IR, SIR, and Monomorphization

- *Core IR (`iona-core/src/program.rs`).* `Body` stores parallel flat postorder arrays
  (`kind`, `payload`, `size`, `origin`, `ty`, `inst`, `mode`, `extra`, `literals`, `evid`,
  `flat`) plus `Infer` and `Own` residue columns across 26 `Kind` variants (`Lit`, `Local`,
  `Field`, `Call`, `Construct`, `Member`, `Method`, `PipeName`, `CtorChoice`, `LetIntro`,
  `Let`, `Assign`, `Seq`, `ArmIntro`, `Arm`, `Match`, `Exit`, `For`, `With`, `FnRef`,
  `Closure`, `CallValue`, `PVar`, `PLit`, `PCtor`, `PCtorChoice`).
- *SIR (`iona-sir`).* Flat arrays indexed by `Range { start, len }`. `Data` records `owned`,
  `strict` (`Cap::Strict` vs `Cap::Value`), `group`, `tag` (all-nullary enum), and
  `lang: Option<Lang>`. `Function` copies Core's `local_uniq` directly into
  `uniq_locals: Vec<bool>` (`lower.rs:2058-2065`). Tail-call lowering (`lower/tailcall.rs`,
  `plan_shared` at `L365`) uses binary-lifting LCA ($O(N log N)$ worst case) to share tail
  blocks across calls to the same shareable callee in a recursive group. Error unions widen
  inline via `Rvalue::Widen` when tags are contiguous and via helper functions otherwise.
  Worklist monomorphization (`mono.rs`) eliminates `Param`, `Apply`, `Proj`, and evidence
  witnesses while calling `capability::extend`, capped at `INSTANCE_LIMIT = 20_000`.

== MIR and Seven-Pass Optimizer (`iona-mir`)

MIR operations (`model.rs:400-490`) include `Const`, `FuncAddr`, `Bin`, `Ovf`, `Un`, `PtrAdd`,
`SlotAddr`, `Load`, `Store`, `Alloc(LayoutId)`, `Free`, `Retain`, `Cow(ValueId)`,
`Release { value, drop }`, `Call`, `Intrinsic`, `PushProv`, `PopProv`, `HostCall`,
`MakeClosure`, and `CallClo`. Directly realizing `mut_cow_zero_copy_when_uniq`,
`build/func.rs:604` *omits `Op::Cow`* whenever the target local is marked in `uniq_locals`.

At `OptLevel::O1` (default) and `O2` (larger pass budgets; `O0` skips optimization),
`opt/mod.rs` runs seven passes in sequence with post-pass `verify()` enabled in debug builds:
(1) `Inline` (`MAX_CALLER_GROWTH = 256`),
(2) `SlotPromote`,
(3) `Simplify` (reusing `iona_bc::eval`),
(4) `JoinUnbox` (unboxing non-escaping `Alloc`s merged at join-block parameters),
(5) `AllocElide` (removing dominating immutable non-escaping `Alloc`s with trivial drops),
(6) `DeadCode` (`dce`), and
(7) `SelfTailLoop`.
According to the project's roadmap notes recorded in `docs/iona-formalization-reference.md`
(not re-benchmarked for this draft), `JoinUnbox` and `AllocElide` eliminate 57.9% of
allocations in `iter` and 61.7% in `hashmap`.

== Bytecode, 64-Bit Pointer Encoding, and VM Runtime (`iona-bc`, `iona-vm`)

Instructions are 32-bit words (`iona-bc/src/op.rs`) in three formats—`Abc` (`op:8 A:8 B:8 C:8`),
`Abx` (`op:8 A:8 Bx:16`), and `Sj` (`op:8 sJ:24`)—widened via `Ext`. Opcodes cover moves and
constants (`Mov`, `LoadK`, `LoadI`, `Func`), overflowing arithmetic (`AddO`/`SubO`/`MulO`),
narrow loads/stores (`Ld8U..Ld64`, `St8..St64`), addressing (`PAdd`, `Slot`), Perceus memory ops
(`Alloc`, `Free`, `Retain`, `Release`, `Cow`), control (`Jmp`/`Jt`/`Jf`/`Switch`,
`Call`/`CallR`/`Tail`/`TailR`/`Ret`, `Unreachable`), effects (`Intr`, `PushProv`, `PopProv`,
`HostCall`), and closures (`MkClo`, `CallClo`).

Runtime pointers (`iona-vm/src/pointer.rs`) pack four fields into a single 64-bit word
(Figure 3). Stack-slot pointers stamp the frame's `serial: u8` into `generation` (bumped on
entry and tail call), catching stale references across frame reuse. Special layout IDs
reserve `BIGINT_LAYOUT = u32::MAX` and `CLOSURE_LAYOUT = u32::MAX - 1`.

#figure(
  block(width: 100%)[
    #table(
      columns: (7fr, 24fr, 8fr, 25fr),
      align: center + horizon,
      inset: (x: 3pt, y: 5pt),
      fill: (col, _) => (rgb("#e3f2fd"), rgb("#e8f5e9"), rgb("#fff3e0"), rgb("#f3e5f5")).at(col),
      [*`arena`* \ 7 bits (63..57)],
      [*`index`* \ 24 bits (56..33)],
      [*`generation`* \ 8 bits (32..25)],
      [*`offset`* \ 25 bits (24..0)],
    )
    #v(2pt)
    #set text(size: 7.4pt, fill: luma(65))
    #grid(
      columns: (1fr, 1fr, 1fr),
      column-gutter: 8pt,
      [*Arenas:* `0` local meta; `1..126` workers; `127` shared],
      [*Indices:* `0` null; `1` stack slot; `≥2` heap object],
      [*Offset:* max `32 MiB - 1` bytes per object],
    )
  ],
  caption: [64-bit tagged runtime pointer layout (`iona-vm/src/pointer.rs`).],
)

Each worker owns a direct-indexed `Heap` (`heap.rs`) storing `slots: Vec<Slot>`
(`live`, `generation: u8`, `Object { layout, count: u32, bytes: Vec<u8> }`), a FIFO freelist
`free: VecDeque<u32>`, and size-classed payload buckets `[16, 32, 64, 128, 256, 512, 1024]`
(`BUCKET_CAP = 256`). When an object with `rc > 1` crosses task boundaries, `SharedStore`
(`shared.rs`, `SHARED_ARENA = 127`) promotes it zero-copy to `AtomicU32` reference counting,
backed by `RwLock<SharedTable>` and a per-worker `SharedCache`.

== Concurrency Groundwork

The VM includes movable green threads (`Task`, `iona-vm/src/task.rs`), a bounded FIFO
`ChannelRegistry` with atomic `SelectWait` claim guards (`channel.rs`), and a `Scheduler`
(`scheduler.rs`). Surface `select` lowering and supervision (`isolate`) are not yet complete
(§7).

// ─────────────────────────────────────────────────────────────────────────────
// 7. LIMITATIONS, OPEN GAPS, & FUTURE WORK
// ─────────────────────────────────────────────────────────────────────────────

= Limitations, Open Gaps, and Future Work

For completeness and validity, we record seven known gaps separating the idealized formal
model, the realized compiler, and the full language specification:

+ *Remaining `Contract` SCC loop* #rust: `iona-check/src/own/mod.rs` still iterates a
  fixed-point loop for recursive SCCs (`MAX_CONTRACT_DEPTH = 16`; roadmap item 2), alongside a
  `WriteSet` field-path trie. Removing it will align ownership checking with the single-pass
  structure of `Iona.V2`.
+ *Known runtime bugs* #rust: Two bugs remain open under roadmap item 1: (a) `buf_at_edit`
  combined with `for` and `match` on a three-variant generic sum; and (b) `Op::CallClo` given
  a `ref view T` argument.
+ *Unimplemented surface forms (`NotSupportedYet` / `LowerError::Unsupported`)* #spec:
  surface `select` expressions (VM `SelectWait` exists); matching on associated-type
  projections (`CoreTy::Proj` in `iona-sir/src/lower/matches.rs:84`); floats and non-`Int`
  literal patterns; generic values, type aliases, intrinsics, methods, and union members; trait
  type parameters; bounds on projections or non-`Self`; projection fields; `derives`; row
  aliases; open top-level row tails; `!!` on trait methods; non-name `for` patterns; piping into
  function values; scoped static handles (`file.dir[...]`); non-Linux host backends
  (`UnsupportedHostBackend`); and monomorphization beyond `INSTANCE_LIMIT = 20_000`.
+ *Optimizer `O1` vs `O2`* #rust: All seven MIR passes currently share `min_level: OptLevel::O1`;
  `O2` adjusts only pass-internal budgets rather than enabling additional analyses.
+ *Supervision and distributed peers* #spec: `Task::isolate_id` is currently a placeholder hook
  (`0` = root); `isolate`, lending recovery, and `Remote[S]` are unimplemented.
+ *Stale documentation and comments* #rust: `terminate.rs:20-23` describes `ENFORCED` as false
  even though line 24 sets `true`; `iona-semantics.md` and `iona-ir-requirements.md` still link
  removed Lean files; and several comments/diagnostics retain pre-renumbering roadmap IDs
  (roadmap item 7).
+ *Mechanization gaps* #lean: `Iona.V2` does not yet formalize recursive function tables and
  mutual recursion, `once fn` owning captures, stratified termination, effect rows and `with`
  provider overrides, `Chan[S]` / `select` / `Remote[S]` session types, or the M:N scheduler,
  per-worker allocator, and atomic `SharedStore` RC. Extending the Lean proofs to cover
  `once fn`, recursion, and effect rows—and establishing a refinement link to SIR/MIR—are the
  highest-value next steps.

// ─────────────────────────────────────────────────────────────────────────────
// 8. CONCLUSION
// ─────────────────────────────────────────────────────────────────────────────

= Conclusion

Linear Iona demonstrates that a three-tier capability lattice (`plain ≤ value ≤ strict`) can
unify zero-cost plain values, Perceus reference counting with copy-on-write buffers,
non-escaping `view`/`mut`/`splitMut` borrows, first-class closures, and strict linear
resources—without tracing GC, lifetime annotations, or alias-kill tables. In Lean 4
(`formalization/Iona/V2/`), this core calculus enjoys mechanized proofs of progress and
preservation (`veval_sound`), leak freedom (`strict_linear_no_leak`), zero-copy unique borrows
(`mut_cow_zero_copy_when_uniq`), capability-only parametricity (`hasVCmd_subst`), structural
opaque independence (`hasVCmd_no_alias_kill`), and ten property theorems in `Resolution.lean`.
In Rust (`crates/`), a 13-crate architecture enforced by `crates/iona/tests/architecture.rs`
translates these principles into an $O("path depth")$ `BorrowTrie`, static `Op::Cow` elision,
panic-free `i63`/`BigInt` arithmetic, stratified termination, sandboxed Rémy–Leijen host
effects, a seven-pass MIR optimizer, and a 64-bit generation-tagged VM. Closing the remaining
`Contract` SCC loop, fixing the two open runtime bugs, and extending `Iona.V2` to recursion,
`once fn`, effects, and sessions are the concrete milestones toward full end-to-end fidelity.
