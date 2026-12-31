// Linear Iona: Technical Paper
// Compile with: typst compile docs/iona-paper.typ

#set document(
  title: "Linear Iona: Capability-Indexed Ownership, Reference Counting, and Verified Soundness without Lifetime Annotations",
  author: "Linear Iona Project",
)

#set page(
  paper: "us-letter",
  margin: (x: 0.85in, y: 0.85in),
  header: context {
    if counter(page).get().first() > 1 [
      #set text(size: 8pt, fill: luma(105), style: "italic")
      #grid(
        columns: (1fr, auto),
        align: (left, right),
        [Linear Iona: Capability-Indexed Ownership and Verified Soundness],
        [#counter(page).display("1")],
      )
      #v(-4pt)
      #line(length: 100%, stroke: 0.35pt + luma(190))
    ]
  },
  footer: context {
    if counter(page).get().first() == 1 [
      #set text(size: 8pt, fill: luma(105))
      #align(center)[1]
    ]
  },
)

#set text(
  font: "Libertinus Serif",
  size: 9.7pt,
  lang: "en",
  fill: luma(20),
)
#set par(justify: true, leading: 0.55em, spacing: 0.68em)
#set heading(numbering: "1.1")

#show heading.where(level: 1): it => block(above: 1.45em, below: 0.55em, sticky: true)[
  #set text(size: 11.8pt, weight: "bold", fill: luma(15))
  #it
]
#show heading.where(level: 2): it => block(above: 1.15em, below: 0.42em, sticky: true)[
  #set text(size: 10.3pt, weight: "bold", fill: luma(20))
  #it
]
#show heading.where(level: 3): it => block(above: 0.85em, below: 0.3em, sticky: true)[
  #set text(size: 9.7pt, weight: "bold", style: "italic", fill: luma(30))
  #it
]

#show raw.where(block: true): it => block(
  width: 100%,
  inset: (x: 9pt, y: 6pt),
  radius: 2pt,
  fill: luma(248),
  stroke: 0.4pt + luma(215),
)[#set text(font: "DejaVu Sans Mono", size: 8.1pt); #it]

#show raw.where(block: false): it => text(font: "DejaVu Sans Mono", size: 8.3pt)[#it]

#show table: set text(size: 8.5pt)
#set table(
  stroke: (_, y) => (
    top: if y == 0 { 0.9pt + luma(35) } else if y == 1 { 0.55pt + luma(70) } else { 0.25pt + luma(225) },
  ),
  inset: (x: 6pt, y: 4.5pt),
)

#show figure.caption: it => [
  #set text(size: 8.5pt, fill: luma(55))
  #it
]
#show figure: set block(above: 1.0em, below: 1.0em)

#let irule(name, prem, concl) = box(inset: (x: 3pt, y: 2.5pt))[
  #table(
    columns: (auto, auto),
    stroke: none,
    inset: (x: 2.5pt, y: 1.8pt),
    align: (center + bottom, left + horizon),
    [#prem],
    table.cell(rowspan: 2, align: left + horizon)[
      #text(size: 6.9pt, fill: luma(75))[#smallcaps(name)]
    ],
    table.hline(start: 0, end: 1, stroke: 0.55pt + luma(30)),
    [#concl],
  )
]

#let thm-counter = counter("theorem")
#let theorem(title, body) = {
  thm-counter.step()
  block(
    width: 100%,
    inset: (left: 8pt, right: 4pt, top: 4pt, bottom: 4pt),
    stroke: (left: 1.6pt + rgb("#2f4f7f")),
    above: 0.8em,
    below: 0.8em,
    breakable: false,
  )[
    #show raw: set text(style: "normal")
    #text(weight: "bold")[Theorem #context thm-counter.display("1") (#title).]
    #h(3pt)
    #emph(body)
  ]
}

// ─────────────────────────────────────────────────────────────────────────────
// TITLE BLOCK & ABSTRACT
// ─────────────────────────────────────────────────────────────────────────────

#align(center)[
  #text(size: 16.2pt, weight: "bold", fill: luma(15))[
    Linear Iona: Capability-Indexed Ownership, Reference Counting, \
    and Verified Soundness without Lifetime Annotations
  ]
  #v(6pt)
  #text(size: 9.8pt, fill: luma(55))[Linear Iona Project]
  #v(2pt)
  #text(size: 8.8pt, fill: luma(100), style: "italic")[Technical Report · December 2026]
]

#v(9pt)
#block(
  width: 100%,
  inset: (x: 14pt, y: 8.5pt),
  fill: luma(250),
  stroke: (top: 0.6pt + luma(175), bottom: 0.6pt + luma(175)),
)[
  #set text(size: 9.0pt)
  #set par(leading: 0.53em, spacing: 0.58em)
  #text(weight: "bold")[Abstract.] #h(4pt)
  Systems and server programming languages face a long-standing tension between ergonomics and
  control. Tracing garbage collectors keep surface types clean and higher-order code natural, but
  bring pause latency, over-provisioned heaps, and weak guarantees for non-memory resources.
  Borrow-checked languages eliminate garbage collection and provide deterministic cleanup, but
  expose explicit lifetime parameters that permeate function signatures, complicate higher-order
  abstractions, and couple generic interfaces to internal aliasing structure.

  Linear Iona explores a middle ground built on linear logic, Perceus reference counting, and
  *capability indexing*. Every type is classified in a three-tier lattice
  ($"plain" <= "value" <= "strict"$): `plain` data copies and drops with zero reference-counting
  traffic; `value` data uses Perceus reference counting with copy-on-write (CoW) buffers that
  mutate in place when uniquely owned; and `strict` resources are linear and must be explicitly
  consumed. Shared (`view`), exclusive (`mut`), and syntactically disjoint buffer-split
  (`splitMut`) borrows are confined to lexical scopes and checked without lifetime parameters,
  alias-kill predicates, or inspection of opaque representations—preserving parametricity across
  generic and abstract boundaries.

  We formalize this ownership discipline in the core calculus `Iona.V2` and mechanize its
  metatheory in Lean 4 (with zero `sorry`s and zero custom axioms), proving operational soundness,
  leak freedom for linear resources and empty heaps on `plain` exits, zero-copy mutable borrows
  under static uniqueness, capability-only parametricity, representation independence for opaque
  types, and ten end-to-end safety properties. We then show how this core integrates into a
  complete functional language and compiler featuring panic-free totality (exact `i63`/`BigInt`
  arithmetic, total division, exhaustive matching, and size-change termination), host-only
  Rémy–Leijen effect rows with capability sandboxing, $O("path depth")$ borrow checking via a path
  trie, static CoW elision, a seven-pass MIR optimizer, and a 64-bit generation-tagged
  bytecode virtual machine with per-worker arenas and zero-copy promotion to atomic reference
  counting.
]

// ─────────────────────────────────────────────────────────────────────────────
// 1. INTRODUCTION
// ─────────────────────────────────────────────────────────────────────────────

= Introduction

Memory and resource management in modern programming languages has largely split into two
paradigms. Garbage-collected languages preserve clean, compositional type signatures and make
higher-order programming effortless, but pay for that ergonomics with stop-the-world pauses,
unpredictable memory footprints, and finalizers that are too weak to enforce timely release of
files, sockets, or protocol channels. Ownership languages in the tradition of Rust eliminate
tracing garbage collection and guarantee deterministic destruction, but require explicit lifetime
annotations on references. Those lifetime parameters proliferate across data definitions and
function signatures, create friction with higher-order combinators, and leak internal aliasing
structure across module and generic boundaries.

Linear Iona investigates an intermediate design point: *deterministic, GC-free memory and resource
management with lifetime-free surface types*. The key idea is to classify every type in a simple
three-tier *capability lattice*,
$ "plain" <= "value" <= "strict", $
and pair it with Perceus reference counting, copy-on-write (CoW) buffers, and strictly lexical
borrows.

This combination resolves the usual tension between ergonomics and determinism through three
mutually reinforcing design choices. First, *borrows never escape lexical blocks*. Shared (`view`),
exclusive (`mut`), and disjoint buffer-split (`splitMut`) borrows are confined by a block-exit
discipline that permits only owned values to leave a scope. Because references cannot be stored in
returned structs or heap closures, lifetime parameters disappear from types and function signatures
altogether. Whenever a value genuinely needs to outlive a local borrow, `plain` types copy bitwise
at zero cost, while `value` types duplicate in $O(1)$ via Perceus reference counting—including
first-class slices that remain valid across subsequent buffer mutations via copy-on-write.

Second, *polymorphism and abstraction depend only on capability tiers*. Both capability-bounded
type variables and `opaque` abstract types expose nothing beyond their position in
$"plain" <= "value" <= "strict"$. The type checker never inspects an opaque type's interior and
requires no structural alias-kill tables. Consequently, generic functions type-check once and
instantiate cleanly across `plain` scalars, `value` buffers, and nested composites alike, while
module authors can swap an `opaque` type's underlying representation at the same capability without
invalidating or re-checking callers.

Third, *static uniqueness recovers in-place mutation without sacrificing value semantics*. Every
owned binding carries a static uniqueness bit (`uniq` or `shared`). When a binding is statically
`uniq`, all heap cells reachable from it are guaranteed to have reference count $1$. Mutable
borrows of uniquely owned buffers therefore execute with zero copies and zero reference-count
traffic, allowing the compiler to elide runtime CoW checks statically. Meanwhile, the top tier
(`strict`) enforces genuine linear discipline for resources that cannot be copied or silently
dropped, such as OS handles or session-typed channel endpoints.

Around this ownership foundation, Linear Iona adopts two complementary principles aimed at
predictable, low-surprise systems code: *panic-free totality by default*—combining mathematically
exact `Int` arithmetic (an unboxed `i63` fast path with transparent `BigInt` promotion), total
division via `NonZeroInt`, Maranget pattern exhaustiveness, and stratified termination checking
with an explicit `partial fn` opt-out—and *least-privilege host-only effects*, where pure
computation carries no annotations and external I/O flows through a closed host vocabulary tracked
by Rémy–Leijen open effect rows, locally overridable with `with` blocks and sandboxed at runtime
by manifest-derived grants.

== Positioning Against Closest Semantic Models

While the contrast with tracing garbage collectors and Rust-style lifetime borrow checkers frames
the ergonomics problem for programmers, the sharper question for programming-language designers is
what `Iona.V2` buys over its two closest formal neighbors: *pure linear type systems* and
*vanilla Perceus* reference counting.

*Beyond simple linear types.* A single substructural rule ("use every value exactly once") is
clean metatheoretically, but forces ordinary data and scarce resources through the same
bottleneck. By splitting the capability lattice into `plain`, `value`, and `strict`, Linear Iona
decouples copyability from resource linearity: pure data flows freely without manual `dup`/`drop`
threading, while `strict` preserves genuine linearity for OS handles and session endpoints. Lexical
`view`, `mut`, and `splitMut` borrows allow in-place updates and syntactically disjoint mutation
without returning `(result, value)` tuples at every step. Crucially, `opaque` types and generics
expose *only* their capability tier—never internal aliasing structure or structural alias-kill
sets—preserving representation independence across module boundaries. Finally, coupling linearity
with structured `blk`/`exit` unwinding (`VDone`) guarantees leak freedom and empty heaps on `plain`
exits even under early return, while disjointness yields proof-carrying commutation facts that
license future reordering and automatic parallelism.

*Beyond vanilla Perceus.* Vanilla Perceus (as in Koka) is a *compilation and runtime mechanism*
for functional-but-in-place execution over reference-counted values, not a static ownership
discipline. Turning uniqueness, disjointness, and borrowing into first-class semantic invariants
buys five properties that dynamic RC alone cannot deliver:

+ *Static uniqueness (`AllRcOne`) over dynamic `rc == 1` checks.* Rather than emitting a runtime
  uniqueness branch and fallback clone path on every update, `uniq` proves statically that every
  reachable heap cell has reference count $1$, compiling CoW into branchless in-place mutation.
+ *True linearity for non-memory resources.* Reference counting governs memory lifetime; it cannot
  forbid duplicating a socket or forgetting to close a channel before returning. `strict` enforces
  single-use protocol discipline statically.
+ *Zero-RC lexical borrows.* Read-only traversal and nested field updates via `view`/`mut` avoid
  temporary `retain`/`release` traffic while keeping outer owners statically frozen.
+ *Tiered runtime costs justified by semantics.* `plain` guarantees zero heap and RC traffic even
  under polymorphism; worker-local non-atomic RC and zero-copy atomic promotion across task
  boundaries follow from explicit ownership rather than fragile escape analysis.
+ *A sound refinement target for optimization.* In-place reuse, CoW elision, and disjoint write
  commutation become local, composable theorems that survive abstraction boundaries rather than
  best-effort optimizer heuristics.

In both comparisons, the explicit trade-off is that *borrows cannot escape into heap data*: without
lifetime parameters, references cannot live inside returned structs or long-lived closures, and
values that must outlive a lexical scope fall back to bitwise copy (`plain`) or $O(1)$ reference
counting with CoW (`value`).

== Contributions and Paper Structure

This paper makes four main contributions:

+ *A capability-indexed core calculus (§2).* We present `Iona.V2`, a formal imperative-functional
  kernel unifying the $"plain" <= "value" <= "strict"$ capability lattice, Perceus reference
  counting with CoW buffers, scoped `view`/`mut` borrows, syntactically disjoint `splitMut` splits,
  first-class reusable closures, strict linear resources, and structured `blk`/`exit` unwinding—all
  without lifetime parameters, alias-kill predicates, or opaque interior inspection.
+ *Mechanized soundness and modularity metatheory (§3).* We mechanize `Iona.V2`, an executable
  operational semantics, and a nine-clause semantic invariant in Lean 4 (zero `sorry`s, zero custom
  axioms). We prove operational progress and preservation, leak freedom for strict resources and
  empty-heap guarantees on `plain` exits, zero-copy mutable borrows under static uniqueness,
  capability-only parametricity, opaque representation independence, and ten end-to-end safety and
  modularity properties.
+ *Full language design and linear-time static analyses (§4–§5).* We show how the core calculus
  scales to a complete language with exact `i63`/`BigInt` arithmetic, traits with associated types,
  iso-recursive binary session types, and host-only Rémy–Leijen effect rows, supported by an
  $O("path depth")$ borrow-count path trie and stratified size-change termination checking.
+ *A single-computation compiler pipeline and generation-tagged VM (§6).* We describe a layered
  compiler where every semantic fact is computed once and carried forward as data, featuring static
  `Cow` elision directly realizing our uniqueness theorem, a seven-pass MIR optimizer, and a
  64-bit generation-tagged pointer VM with worker-local arenas and zero-copy promotion to atomic
  reference counting.

We close in §7–§8 by situating our design choices, discussing the scope of the current
mechanization, and outlining directions for future work.

// ─────────────────────────────────────────────────────────────────────────────
// 2. CORE CALCULUS
// ─────────────────────────────────────────────────────────────────────────────

= The Capability-Indexed Core Calculus

To reason precisely about the interaction between reference counting, copy-on-write buffers, scoped
borrows, buffer splitting, linear resources, opaque abstraction, and closures, we distill Linear
Iona's ownership discipline into a core calculus called `Iona.V2`.

== Why Three Capability Tiers?

A natural question is why a language needs three capability tiers rather than the classical binary
split between unrestricted and linear types. In a reference-counted language without a tracing GC,
collapsing all copyable types into a single "unrestricted" tier obscures a fundamental operational
distinction: plain scalar data (integers and aggregates built purely from them) requires *no*
reference counting at all, whereas heap-backed values (buffers, slices, closures) require eager
reference-count increments and decrements and participate in copy-on-write uniqueness tracking.

`Iona.V2` captures this distinction directly with a three-element total order:
$ "Cap" ::= "plain" | "value" | "strict", #h(24pt) "plain" <= "value" <= "strict". $
The ordering induces a commutative, associative join semilattice $c_1 union.sq c_2$. Moving upward
in the lattice restricts structural rules (copying and implicit dropping) to protect stronger
invariants. @tbl:caps summarizes the operational contract of each tier.

#figure(
  table(
    columns: (0.75fr, 1.05fr, 0.95fr, 2.35fr),
    align: (left, left, left, left),
    table.header([*Tier*], [*Retain / Copy*], [*Drop*], [*Runtime Semantics*]),
    [`plain`], [Bitwise (no-op)], [Trivial (no-op)], [Zero reference-counting traffic; no heap reads or writes.],
    [`value`], [$O(1)$ increment], [Eager decrement], [Perceus RC; copy-on-write buffers mutate in place when `rc = 1`.],
    [`strict`], [Forbidden], [Forbidden], [Linear resource; must be explicitly consumed (e.g., `closeRes`).],
    table.hline(stroke: 0.9pt + luma(35)),
  ),
  caption: [The three-tier capability lattice and its operational contract in `Iona.V2`.],
) <tbl:caps>

Separating `plain` from `value` delivers two concrete benefits in the formal metatheory: copying or
reading a `plain` value never degrades the owner's uniqueness bit to `shared` (§2.6), and retain
and release primitives are provably heap-preserving no-ops on `plain` values (§3.1).

== Types and Capability-Only Substitution

@fig:syntax defines the abstract syntax of types, paths, and typing contexts. The central
abstraction design choice is visible directly in the grammar: both abstract types (`opaque id c`)
and capability-bounded type variables (`tvar id c`) expose *only* their capability tier
$c in "Cap"$, never their internal fields, pointer layout, or aliasing structure.

#figure(
  kind: "fig",
  supplement: [Figure],
  block(
    width: 100%,
    inset: (x: 10pt, y: 7pt),
    stroke: (top: 0.6pt + luma(160), bottom: 0.6pt + luma(160)),
    fill: luma(252),
  )[
    #set text(size: 8.6pt)
    #table(
      columns: (auto, auto, 1fr),
      stroke: none,
      inset: (x: 4pt, y: 2.5pt),
      align: (right, center, left),
      [*Capabilities*], [$c ::=$], [`plain` $|$ `value` $|$ `strict`],
      [*Uniqueness*], [$u ::=$], [`uniq` $|$ `shared`],
      [*Types*], [$tau ::=$], [`int` $|$ `prod` $tau_1 tau_2$ $|$ `sum` $tau_1 tau_2$ $|$ `buf` $tau$ $|$ `slice` $tau$ $|$ `res` \ $|$ `opaque` $"id"$ $c$ $|$ `tvar` $"id"$ $c$ $|$ `clo` $tau_1 tau_2$ $b$ #h(10pt) ($b in {"false", "true"}$)],
      [*Path Steps*], [$delta ::=$], [`fst` $|$ `snd` $|$ `splitL` $k$ $|$ `splitR` $k$],
      [*Paths*], [$p ::=$], [$chevron.l x, s chevron.r$ #h(10pt) where $s = [delta_1, ..., delta_n]$],
      [*Entries*], [$e ::=$], [`val` $u$ $tau$ $|$ `view` $r$ $p$ $tau$ $|$ `mut` $r$ $p$ $tau$ $|$ `gone`],
      [*Contexts*], [$Gamma ::=$], [$"Var" -> "Option Entry"$],
    )
  ],
  caption: [Syntax of types, borrow paths, and typing contexts in `Iona.V2`. The Boolean flag $b$ on `clo` specifies whether the closure accepts its argument by exclusive mutable borrow (`true`) or by owned value (`false`).],
) <fig:syntax>

A total structural function $"capOf" : "VTy" -> "Cap"$ computes each type's tier solely from its
outer constructor and capability annotations:
$
  "capOf"("int") &= "plain", &
  "capOf"("prod" tau_1 tau_2) &= "capOf"("sum" tau_1 tau_2) = "capOf"(tau_1) union.sq "capOf"(tau_2), \
  "capOf"("res") &= "strict", &
  "capOf"("buf" tau) &= "if" "capOf"(tau) = "strict" "then" "strict" "else" "value", \
  "capOf"("slice" tau) &= "value", &
  "capOf"("clo" tau_1 tau_2 b) &= "value", \
  "capOf"("opaque" "id" c) &= c, &
  "capOf"("tvar" "id" c) &= c.
$
Notice how containers interact with linearity. An owned buffer `buf` $tau$ propagates `strict`
upward: linear resources can be stored in dynamically sized collections without escaping linear
tracking or falling under implicit Perceus reference counting. By contrast, first-class slices
(`slice` $tau$) and reusable closures (`clo` $tau_1 tau_2 b$) always have capability `value`,
because their introduction rules prohibit `strict` elements and `strict` captures.

Because `capOf` inspects nothing inside type variables beyond their capability tag, any
capability-preserving type substitution preserves `capOf` across every type:

#theorem("Capability Preservation under Substitution")[
  For any substitution $sigma : "Nat" -> "Cap" -> "VTy"$ satisfying
  $forall "id", c.\; "capOf"(sigma("id", c)) = c$, every type $tau$ satisfies
  $"capOf"(tau[sigma]) = "capOf"(tau)$.
]

== Structured Paths and Syntactic Buffer Splitting

Mutating two disjoint parts of a compound value—such as the two components of a pair, or the left
and right halves of a buffer—is essential in systems code. In many languages, simultaneous mutable
borrows of buffer halves either require unsafe code or push integer range arithmetic into the type
checker. `Iona.V2` avoids both by separating *static disjointness* from *dynamic bounds*.

Borrows target structured paths $p = chevron.l x, s chevron.r$ rooted at a local variable $x$ and
followed by a sequence of steps $s$. Each step is either a product projection (`fst`, `snd`) or a
labeled buffer split (`splitL` $k$, `splitR` $k$). Let $"stepsPref"(s_1, s_2)$ denote list prefix.
Path prefixing and comparability (potential aliasing) are defined purely syntactically:
$
  "pref"(p, q) &:= (p."root" = q."root") and "stepsPref"(p."steps", q."steps"), \
  "comp"(p, q) &:= "pref"(p, q) or "pref"(q, p).
$
Two predicates classify path shapes: $"hasSplit"(p)$ holds iff $p."steps"$ contains any `splitL` or
`splitR` step, and $"prodOnly"(s)$ holds iff every step in $s$ is `fst` or `snd`.

Prefixing is reflexive, comparability is reflexive and symmetric, distinct extensions preserve
incomparability, and `fst`/`snd` projections are incomparable. Crucially, splitting a mutable
buffer borrow with a fresh split identifier $k$ produces two syntactically incomparable paths:
$
  "comp"(p dot "splitL"(k), #h(2pt) p dot "splitR"(k)) = "false".
$
The type system therefore proves the two halves disjoint without any arithmetic solver. At runtime,
the split operation records concrete `[lo, hi)` intervals in the dynamic borrow table, and the
soundness invariant (§3.2) guarantees that sibling split ranges never overlap. Meanwhile, the
$"hasSplit"(p)$ guard prevents structural mutations such as `bufPush`, `bufResize`, or whole-field
`writeMut` through a split half while its sibling borrow may still be active.

== Contexts, Uniqueness Tracking, and Commands

A typing context $Gamma : "Var" -> "Option Entry"$ assigns each variable one of four states:
- `val` $u$ $tau$: an owned value of type $tau$ tagged with uniqueness $u in {"uniq", "shared"}$.
  Statically, $u = "uniq"$ guarantees that every heap cell reachable from the binding has reference
  count $1$, ensuring that subsequent CoW mutation happens in place without copying.
- `view` $r$ $p$ $tau$: an active shared borrow of path $p$ rooted at variable $r$.
- `mut` $r$ $p$ $tau$: an active exclusive borrow of path $p$ rooted at variable $r$.
- `gone`: a consumed value or ended borrow. Keeping `gone` distinct from unbound (`none`) ensures
  that one-sided drops across control-flow branches remain explicit in the context rather than
  vanishing silently.

When two owned values are combined—as in pair construction or writing a value through a mutable
borrow—their uniqueness flags combine via $"joinUniq"(u_1, u_2)$, yielding `uniq` iff both inputs
are `uniq` and `shared` otherwise.

The command language `VCmd` consists of 30 constructors spanning seven groups: *control* (`skip`,
`seq`, `blk d c`, `exit`), *scalars and algebraic data* (`lit`, `pair`, `unpair`, `inl`, `inr`,
`case`), *ownership and abstraction* (`move`, `retainCopy`, `drop`, `wrapOpaque`), *buffers and
slices* (`newBuf`, `bufPush`, `bufPop`, `bufResize`, `makeSlice`, `sliceGet`), *strict linear
resources* (`newRes`, `closeRes`), *borrows* (`borrowView`, `borrowMut`, `splitMut`, `endBorrow`,
`readView`, `writeMut`), and *closures* (`mkClo`, `callClo`).

== Conflict Detection, Subsumption, and Non-Escaping Blocks

Four predicates formalize borrow exclusivity, branch joins, and scope containment:

+ *Mutable conflict:*
  $"MC"(Gamma, p) := exists z, r, q, tau.\; Gamma(z) = "some"("mut" r q tau) and "comp"(p, q)$.
+ *Any-borrow conflict:*
  $"BC"(Gamma, p) := exists z, r, q, tau.\; (Gamma(z) = "some"("view" r q tau) or Gamma(z) = "some"("mut" r q tau)) and "comp"(p, q)$.
+ *Context subsumption:* $Gamma' subset.eq.sq Gamma$ holds pointwise for every variable $z$ when:
  (a) $Gamma'(z) = Gamma(z)$;
  (b) $Gamma'(z) = "some"("gone")$ and $Gamma(z) in {"none", "some"("gone")}$; or
  (c) $exists tau.\; Gamma'(z) = "some"("val shared" tau) and Gamma(z) = "some"("val uniq" tau) and "capOf"(tau) != "strict"$.
  Condition (c) lets a non-`strict` owned binding degrade monotonically from `uniq` to `shared` so
  control-flow branches with different sharing histories can join cleanly at `shared`. Lifting this
  to optional post-contexts gives
  $"VReaches"(Gamma', o) := forall Gamma_f.\; o = "some"(Gamma_f) -> Gamma' subset.eq.sq Gamma_f$.
+ *Block exit:*
  $"VDone"(d, Gamma) := (exists u, tau.\; Gamma(d) = "some"("val" u tau)) and forall z != d.\; Gamma(z) in {"none", "some"("gone")}$.

The `VDone` predicate is the mechanism that eliminates lifetime annotations from the language. At
the boundary of a block `blk d c`, only a single owned value in destination `d` may survive; every
other binding—including every active `view` or `mut` borrow and every `strict` linear resource—must
have been ended or consumed before exit.

== Static Semantics

The typing judgment $E_x tack.r Gamma : c ~> o$ (mechanized as `HasVCmd`) relates an exit
postcondition $E_x : "VCtx" -> "Prop"$, an input context $Gamma$, a command $c$, and an optional
output context $o : "Option VCtx"$ (`none` signals that every path exits early via `exit`). We
write $Gamma[x |-> e]$ for context update and $x_0$ for the root path $chevron.l x, [] chevron.r$.
@fig:rules displays the core inference rules, and @tbl:rules summarizes all 33 rules covering the
30 command constructors (accounting for dead-code sequencing, view vs. mutable borrow ending, and
value vs. mutable-borrow closure calls).

#figure(
  kind: "fig",
  supplement: [Figure],
  placement: top,
  block(
    width: 100%,
    inset: (x: 5pt, y: 6pt),
    stroke: (top: 0.6pt + luma(160), bottom: 0.6pt + luma(160)),
    fill: luma(252),
  )[
    #set text(size: 7.5pt)
    #align(center)[
      #irule("RetainCopy",
        [$Gamma(x) = "none"$ #h(5pt) $Gamma(y) = "some"("val" u tau)$ #h(5pt) $x != y$ #h(5pt) $"capOf"(tau) != "strict"$ #h(5pt) $not "MC"(Gamma, y_0)$],
        [$E_x tack.r Gamma : "retainCopy" x y ~> "some"(Gamma_o)$ #h(5pt) where $Gamma_o = "if capOf"(tau) = "plain" "then" Gamma[x |-> "val uniq" tau]$ \ $"else" Gamma[y |-> "val shared" tau, x |-> "val shared" tau]$])
      #v(2.5pt)
      #irule("Drop",
        [$Gamma(x) = "some"("val" u tau)$ #h(5pt) $"capOf"(tau) != "strict"$ #h(5pt) $not "BC"(Gamma, x_0)$],
        [$E_x tack.r Gamma : "drop" x ~> "some"(Gamma[x |-> "gone"])$])
      #h(8pt)
      #irule("WrapOpaque",
        [$Gamma(x) = "none"$ #h(4pt) $x != y$ #h(4pt) $Gamma(y) = "some"("val" u tau)$ #h(4pt) $"capOf"(tau) = c$ #h(4pt) $not "BC"(Gamma, y_0)$],
        [$E_x tack.r Gamma : "wrapOpaque" x y "id" c ~> "some"(Gamma[y |-> "gone", x |-> "val" u ("opaque id" c)])$])
      #v(2.5pt)
      #irule("BorrowView",
        [$Gamma(r) = "none"$ #h(4pt) $r != x$ #h(4pt) $Gamma(x) = "some"("val" u tau_0)$ #h(4pt) $"prodOnly"(s)$ #h(4pt) $"stepTy"(tau_0, s) = "some"(tau)$ #h(4pt) $not "MC"(Gamma, chevron.l x, s chevron.r)$],
        [$E_x tack.r Gamma : "borrowView" r x s ~> "some"(Gamma[r |-> "view" x chevron.l x, s chevron.r tau])$])
      #v(2.5pt)
      #irule("BorrowMut",
        [$Gamma(r) = "none"$ #h(4pt) $r != x$ #h(4pt) $Gamma(x) = "some"("val" u tau_0)$ #h(4pt) $"prodOnly"(s)$ #h(4pt) $"stepTy"(tau_0, s) = "some"(tau)$ #h(4pt) $not "BC"(Gamma, chevron.l x, s chevron.r)$],
        [$E_x tack.r Gamma : "borrowMut" r x s ~> "some"(Gamma[r |-> "mut" x chevron.l x, s chevron.r tau])$])
      #v(2.5pt)
      #irule("SplitMut",
        [$Gamma(r) = "some"("mut" "root" p ("buf" e))$ #h(5pt) $Gamma(l) = Gamma(r') = "none"$ #h(5pt) $l, r', r$ pairwise distinct],
        [$E_x tack.r Gamma : "splitMut" r l r' k ~> "some"(Gamma_o)$ #h(5pt) where \ $Gamma_o = Gamma[r |-> "gone", l |-> "mut root" (p dot "splitL" k) ("buf" e), r' |-> "mut root" (p dot "splitR" k) ("buf" e)]$])
      #v(2.5pt)
      #irule("ReadView",
        [$Gamma(d) = "none"$ #h(4pt) $d != "root"$ #h(4pt) $Gamma(r) = "some"("view root" p tau)$ #h(4pt) $Gamma("root") = "some"("val" u_r tau_0)$ #h(4pt) $"capOf"(tau) != "strict"$],
        [$E_x tack.r Gamma : "readView" d r ~> "some"(Gamma_o)$ #h(5pt) where $Gamma_o = "if capOf"(tau) = "plain" "then" Gamma[d |-> "val uniq" tau]$ \ $"else" Gamma["root" |-> "val shared" tau_0, d |-> "val shared" tau]$])
      #v(2.5pt)
      #irule("WriteMut",
        [$Gamma(r) = "some"("mut root" p tau)$ #h(4pt) $not "hasSplit"(p)$ #h(4pt) $Gamma("root") = "some"("val" u_r tau_0)$ #h(4pt) $"capOf"(tau) != "strict"$ \ $Gamma(y) = "some"("val" u_y tau)$ #h(4pt) $y != "root"$ #h(4pt) $not "BC"(Gamma, y_0)$],
        [$E_x tack.r Gamma : "writeMut" r y ~> "some"(Gamma[y |-> "gone", "root" |-> "val" ("joinUniq" u_r u_y) tau_0])$])
      #v(2.5pt)
      #irule("BufPush",
        [$Gamma(b) = "some"("mut root" p ("buf" e))$ #h(4pt) $not "hasSplit"(p)$ #h(4pt) $Gamma(y) = "some"("val" u_y e)$ #h(4pt) $y != "root"$ #h(4pt) $not "BC"(Gamma, y_0)$],
        [$E_x tack.r Gamma : "bufPush" b y ~> "some"(Gamma[y |-> "gone"])$])
      #h(6pt)
      #irule("BufResize",
        [$Gamma(b) = "some"("mut root" p ("buf" e))$ #h(4pt) $not "hasSplit"(p)$ #h(4pt) $"capOf"(e) != "strict"$],
        [$E_x tack.r Gamma : "bufResize" b ~> "some"(Gamma)$])
      #v(2.5pt)
      #irule("MakeSlice",
        [$Gamma(s) = "none"$ #h(4pt) $s != b$ #h(4pt) $Gamma(b) = "some"("val" u ("buf" e))$ #h(4pt) $"capOf"(e) != "strict"$ #h(4pt) $not "MC"(Gamma, b_0)$],
        [$E_x tack.r Gamma : "makeSlice" s b "lo" "hi" ~> "some"(Gamma[b |-> "val shared" ("buf" e), s |-> "val shared" ("slice" e)])$])
      #v(2.5pt)
      #irule("MkClo",
        [$Gamma(f) = "none"$ #h(4pt) $f != "cap"$ #h(4pt) $Gamma("cap") = "some"("val" u_c tau_c)$ #h(4pt) $"capOf"(tau_c) != "strict"$ #h(4pt) $not "BC"(Gamma, "cap"_0)$],
        [$E_x tack.r Gamma : "mkClo" f "cap" "tag" "arg" "ret" "mutArg" ~> "some"(Gamma["cap" |-> "gone", f |-> "val" u_c ("clo arg ret mutArg")])$])
      #v(2.5pt)
      #irule("CallCloMut",
        [$Gamma(d) = "none"$ #h(4pt) $d in.not {f, "root"}$ #h(4pt) $Gamma(f) = "some"("val" u_f ("clo" a r "true"))$ #h(4pt) $Gamma("arg") = "some"("mut root" p a)$ #h(4pt) $not "MC"(Gamma, f_0)$],
        [$E_x tack.r Gamma : "callClo" d f "arg" ~> "some"(Gamma[d |-> "val shared" r])$])
      #v(2.5pt)
      #irule("Exit",
        [$E_x (Gamma)$],
        [$E_x tack.r Gamma : "exit" ~> "none"$])
      #h(10pt)
      #irule("Blk",
        [$Gamma(d) = "none"$ #h(5pt) $(lambda Gamma_e.\; Gamma' subset.eq.sq Gamma_e) tack.r Gamma : c ~> o$ #h(5pt) $"VReaches"(Gamma', o)$ #h(5pt) $"VDone"(d, Gamma')$],
        [$E_x tack.r Gamma : "blk" d c ~> "some"(Gamma')$])
    ]
  ],
  caption: [Selected static typing rules of `Iona.V2`. `BufPush` accepts `strict` elements (transferring linearity into an owned buffer), whereas operations that copy, discard, or alias (`RetainCopy`, `Drop`, `ReadView`, `WriteMut`, `BufResize`, `MakeSlice`, `MkClo`) require non-`strict` types.],
) <fig:rules>

Walking through @fig:rules shows how the system rules out classic memory and aliasing hazards
without lifetime variables:
- *Zero-overhead `plain` copies vs. CoW `value` sharing.* In `RetainCopy` and `ReadView`, copying
  or reading a `plain` value leaves the owner's uniqueness unchanged and yields a `uniq` result. On
  a `value` type, however, both source and result become `shared`, recording that the underlying
  heap object now has reference count $> 1$.
- *Safe first-class slices without lifetime coupling.* `MakeSlice` produces an owned `slice` by
  marking both the originating buffer and the new slice `shared`. If the caller later mutates or
  resizes the buffer, its reference count exceeds $1$, so Perceus CoW clones the buffer before
  mutating and the existing slice continues to observe its immutable snapshot safely.
- *Linearity inside collections.* `BufPush` intentionally omits the $"capOf"(e) != "strict"$ guard
  because moving a linear resource into an owned buffer transfers ownership cleanly (and `"capOf"("buf" e) = "strict"`). By contrast, `BufResize` requires non-`strict` elements because
  shrinking a buffer would implicitly drop elements, and `WriteMut` requires non-`strict` targets
  because overwriting a field discards its previous value.
- *Unified early-exit cleanup.* `Blk` instantiates the exit postcondition $E_x$ with
  $lambda Gamma_e.\; Gamma' subset.eq.sq Gamma_e$ and demands $"VDone"(d, Gamma')$. Early exits via
  `exit` (which model early `?` returns) are therefore held to the exact same cleanup obligation as
  normal fallthrough: no active borrow or unclosed linear resource can escape along any path.

#figure(
  placement: top,
  table(
    columns: (0.95fr, 1.45fr, 1.4fr, 1.5fr),
    align: (left, left, left, left),
    table.header([*Group*], [*Typing Rules (all 33)*], [*Key Guards*], [*Context & Uniqueness Effect*]),
    [Sequencing], [`skip`, `seq`, `seqDead`], [`seq` threads `some` $Gamma_1$], [`seqDead` propagates `none`],
    [Scalars & ADTs], [`lit`, `pair`, `unpair`, `inl`, `inr`, `move`, `wrapOpaque`], [$not "BC"$ on consumed vars; fresh dst], [`lit` binds `uniq int`; consumed $->$ `gone`; `pair` joins uniqueness],
    [Branching], [`case`], [$not "BC"$ on scrutinee; `VReaches` on both arms], [Binds arm var with scrutinee's $u$; requires $Gamma'(y) in {"none", "gone"}$],
    [Perceus / drop], [`retainCopy`, `drop`], [$"capOf" != "strict"$; $not "MC"$ (`retainCopy`), $not "BC"$ (`drop`)], [`plain` copy stays `uniq`; `value` copy degrades both to `shared`],
    [Buffers & slices], [`newBuf`, `bufPush`, `bufPop`, `bufResize`, `makeSlice`, `sliceGet`], [`mut` with $not "hasSplit"$ for mutations; non-`strict` except `newBuf`/`bufPush`/`bufPop`], [`newBuf` binds `uniq`; `bufPop` and `sliceGet` yield `shared (sum e int)`],
    [Strict resources], [`newRes`, `closeRes`], [`closeRes`: $not "BC"$], [`newRes` binds `uniq res`; `closeRes` sets `gone`],
    [Borrows], [`borrowView`, `borrowMut`, `splitMut`, `endBorrowView`, `endBorrowMut`, `readView`, `writeMut`], [`prodOnly` on borrow creation; $not "hasSplit"$ on `writeMut`], [`endBorrow` sets `gone`; `readView` preserves `uniq` iff `plain`],
    [Closures], [`mkClo`, `callCloVal`, `callCloMut`], [$not "MC"$ on callee; $not "BC"$ on capture and value arg], [`mkClo` preserves capture $u$; calls yield `shared`; `callCloMut` keeps `mut`],
    [Control / exit], [`exit`, `blk`], [`exit`: $E_x (Gamma)$; `blk`: `VReaches` $and$ `VDone`], [`blk` sets $E_x := (Gamma' subset.eq.sq -)$, exits with `some` $Gamma'$],
    table.hline(stroke: 0.9pt + luma(35)),
  ),
  caption: [Complete summary of the 33 typing rules of `Iona.V2` across all 30 command constructors.],
) <tbl:rules>

== Parametricity and Representation Independence

Because `HasVCmd` queries types solely through `capOf` and outer constructors—never inspecting
opaque interiors or consulting alias-kill tables—two foundational modularity theorems follow by
structural induction on typing derivations:

#theorem("Capability-Only Parametricity")[
  Let $sigma$ be a capability-preserving type substitution
  ($forall "id", c.\; "capOf"(sigma("id", c)) = c$). If $E_x tack.r Gamma : c ~> o$ and
  $forall Gamma_e.\; E_x (Gamma_e) -> E'_x (Gamma_e[sigma])$, then
  $E'_x tack.r Gamma[sigma] : c[sigma] ~> o."map"(-[sigma])$.
]

Theorem 2 guarantees that a polymorphic function checked once under capability bounds remains
well-typed under any capability-preserving instantiation—without re-checking and without
per-instantiation aliasing summaries.

#theorem("Absence of Alias-Kill Predicates")[
  For any two opaque representation maps $"rep"_1, "rep"_2 : "Nat" -> "VTy"$ that agree on
  $"capOf"$ for every identifier, any derivation $E_x tack.r Gamma : c ~> o$ holds independently of
  which representation map is chosen.
]

Structurally, the typing judgment does not even take a representation map as an argument. Its
operational counterpart—confirming that an unchanged caller executes safely across distinct wrapped
representations at the same capability—appears in §3.4.

// ─────────────────────────────────────────────────────────────────────────────
// 3. OPERATIONAL SEMANTICS & SOUNDNESS
// ─────────────────────────────────────────────────────────────────────────────

= Operational Semantics and Mechanized Soundness

The core calculus `Iona.V2`, its executable operational semantics, and all theorems in §2–§3 are
mechanized in Lean 4 with zero `sorry`s and zero custom axioms.

== Heap Model, Perceus Primitives, and Dynamic Borrows

Runtime values comprise integers, pairs, sums, buffer pointers (`bufPtr`), first-class slices
(`slice`), resource pointers (`resPtr`), opaque wrappers (`opaqueVal`), and closures (`clo`). A
heap maps addresses to reference-counted cells `{ rc : Nat, obj : HObj }`, where each heap object
is either a dynamically sized buffer (`buf e xs`) or a linear resource (`res`). Exact reference
accounting defines the total live references to an address $a$ as the sum of environment references
and heap-stored references:
$ "liveRefs"(H, "env", "maxV", a) = "envRefs"("env", "maxV", a) + "heapRefs"(H, a). $
Three heap primitives implement Perceus memory management and copy-on-write mutation:
- *Retain (`incVal`)* increments reference counts of heap pointers reachable from a value. On
  `plain` values it is proven to be the exact identity, touching no heap memory.
- *Release (`decVal`)* performs fuel-bounded recursive decrements, freeing cells whose reference
  count reaches zero. On `plain` values it is likewise proven to leave the heap identically
  unchanged.
- *Copy-on-write (`cowBuf`)* checks the target buffer's reference count: when `rc = 1`, it returns
  the existing address and heap untouched; when `rc > 1`, it allocates a fresh buffer copy and
  decrements the original cell.

Active borrows reside in a dynamic borrow environment mapping borrow variables to targets
`{ root : Var, steps : List VStep, range : Option (Nat × Nat) }`, where `range` records the
`[lo, hi)` interval of a split buffer half. Value navigation strips split markers to project
through nested products. Execution is given by a computable evaluator `veval` over a closure table,
heap, value environment, borrow environment, and command. It returns `none` on any stuck state and
`some (H', env', B', exited)` on completion, where `exited` flags early termination via `exit`.

== Semantic Preservation Invariant

Soundness is established by preserving a nine-clause semantic invariant `VInv` relating the dynamic
machine state `(H, env, B)` to the typing context $Gamma$, variable bound `maxV`, closure signature
table `cloSig`, and an acyclic address ranking `rank`:

+ *Exact reference counting:* Every live cell satisfies `rc = liveRefs`; every `res` cell has
  `rc = 1`; and every `buf` storing `strict` elements has `rc = 1`.
+ *Heap typing:* Every heap object conforms to `cloSig`.
+ *Acyclic address rank:* Heap pointers strictly decrease along `rank`. Because Perceus RC lacks a
  cycle collector, this single invariant simultaneously guarantees cycle freedom and provides the
  well-founded fuel bound needed for recursive `decVal` to terminate cleanly in Lean 4.
+ *Context domain bound:* All variables $z >= "maxV"$ are unbound or `gone`.
+ *Owned value soundness:* Every `val` $u$ $tau$ binding has no borrow entry, holds a well-typed
  runtime value, and—crucially—whenever $u = "uniq"$, satisfies `AllRcOne` (every reachable heap
  cell has `rc = 1`). This clause is the bridge between static uniqueness and zero-copy mutation.
+ *Borrow validity:* Active borrows have no value entry, match their dynamic borrow target, project
  to a well-typed sub-value, and—for split `mut` borrows—satisfy valid bounds
  $"lo" <= "hi" <= "xs.length"$.
+ *Consumed bindings:* Every `none` or `gone` variable is absent from both `env` and `B`.
+ *Mutable exclusivity:* No active `mut` borrow is path-comparable (`comp`) with any other active
  `view` or `mut` borrow.
+ *Split disjointness:* Any two active split `mut` borrows sharing the same root and product
  projection have disjoint index intervals ($"hi"_1 <= "lo"_2 or "hi"_2 <= "lo"_1$). This connects
  the purely syntactic `splitL`/`splitR` tokens of §2.3 to dynamic non-overlapping buffer regions.

== Headline Soundness Theorems

Three headline theorems establish execution safety, leak freedom, and zero-copy mutation.

#theorem("Operational Soundness — Progress and Preservation")[
  Assume a well-typed closure table (`CloTableOk`), a well-typed command $E_x tack.r Gamma : c ~> o$
  with bounded variables and closure tags, and an initial state satisfying
  `VInv H env B Γ maxV cloSig rank`. Then evaluation never gets stuck: there exist
  `H'`, `env'`, `B'`, `exited`, and `rank'` such that `veval ct H env B c = some (H', env', B', exited)`.
  Moreover:
  - if `exited = false`, then $exists Gamma'.\; o = "some"(Gamma')$ and `VInv` holds for $Gamma'$
    and `rank'`;
  - if `exited = true`, then $exists Gamma_e.\; E_x (Gamma_e)$ and `VInv` holds for $Gamma_e$ and
    `rank'`.
]

#theorem("Strict-Resource Leak Freedom and Empty-Heap Guarantee")[
  For any well-typed block $E_x tack.r Gamma : "blk" d c ~> "some"(Gamma')$ returning
  $Gamma'(d) = "some"("val" u tau)$ under `VInv` and well-formedness preconditions, evaluation
  completes normally (`exited = false`) with an empty borrow table (`B' = emptyBorrow`). Moreover:
  - whenever $"capOf"(tau) != "strict"$, zero `.res` cells remain anywhere in `H'`; and
  - whenever $"capOf"(tau) = "plain"$, the resulting heap is completely empty
    ($forall a.\; H'."cells"(a) = "none"$).
]

#theorem("Zero-Copy Mutable Borrow under Static Uniqueness")[
  Whenever `VInv` holds and $Gamma(x) = "some"("val uniq" ("buf" e))$, executing `borrowMut r x []`
  succeeds with `some (H, env, B[r ↦ ⟨x, [], none⟩], false)`—leaving the heap `H` identically
  unchanged, with zero buffer copies and zero reference-count updates.
]

== End-to-End Safety and Modularity Properties

General soundness theorems can occasionally hide an overly restrictive type system or subtle edge
cases. To confirm that `Iona.V2` both accepts realistic ownership patterns and rejects concrete
hazards, the mechanization includes ten end-to-end property theorems (@tbl:props). They verify
positive expressiveness—such as CoW slice survival, uniform generic instantiation, transparent
opaque representation swapping, higher-order closures with `view` borrows, and commuting disjoint
writes—alongside negative safety guarantees proving that overlapping borrows and escaping
references are strictly untypeable.

#figure(
  table(
    columns: (1.55fr, 3.3fr),
    align: (left, left),
    table.header([*Mechanized Property*], [*Verified Guarantee*]),
    [CoW slice isolation under resize], [A first-class `slice` survives mutation and resizing of its originating `buf` via CoW; subsequent reads return the original element.],
    [Inner borrow excludes outer mutation], [An active inner `view` or `mut` borrow at $chevron.l x, ["fst"] chevron.r$ renders an overlapping outer `borrowMut m x []` untypeable.],
    [Uniform parametric instantiation], [A single generic derivation instantiates via capability-only substitution to `(buf int, int)`, `(sum (buf int) int, int)`, and `(prod int (buf int), int)`, with zero RC traffic on `plain` components.],
    [Opaque representation swap], [One unchanged caller executes safely across distinct `value`-capability representations (`buf int`, `prod int (buf int)`, `sum (buf int) int`).],
    [Closures with scoped views], [First-class value-capturing closures compose safely with lexically scoped `view` borrows.],
    [No escaping borrows at block exit], [`VDone d Γ` rejects any block-exit context still holding an active `view` or `mut` borrow, preventing escaping references.],
    [Strict resource cleanup], [A block allocating and closing a `strict` resource exits with an empty borrow table, zero live resources, and an empty heap.],
    [Disjoint split-buffer mutation], [Disjoint `splitL`/`splitR` buffer halves satisfy syntactic incomparability and mutate concurrently without conflict.],
    [Referential transparency under `view`], [Any live `view` borrow on $x$ makes a comparable `borrowMut` untypeable, preserving referential transparency while viewed.],
    [Commutativity of disjoint field writes], [Disjoint `writeMut` updates to `fst` and `snd` type-check in either order and produce identical runtime states.],
    table.hline(stroke: 0.9pt + luma(35)),
  ),
  caption: [Ten end-to-end safety and modularity properties mechanized in Lean 4 on top of `Iona.V2`.],
) <tbl:props>

// ─────────────────────────────────────────────────────────────────────────────
// 4. FULL LANGUAGE: TYPES, TOTALITY, & EFFECTS
// ─────────────────────────────────────────────────────────────────────────────

= Language Design: Types, Totality, and Host Effects

Linear Iona embeds the `Iona.V2` ownership kernel within a full functional language aimed at
reliable, panic-free systems and server software.

== Exact Arithmetic, Total Division, and Exhaustiveness

In a language with strict linear resources, unexpected runtime traps—such as integer overflow
panics, division by zero, or non-exhaustive pattern matches—complicate both reasoning and resource
cleanup. Linear Iona eliminates these traps by construction:

- *Overflow-free `Int` arithmetic.* Default `Int` operations (`+`, `-`, `*`) are mathematically
  exact: they never wrap silently, never panic, and never require fallible error propagation (`?`).
  Values in $[-2^62, 2^62 - 1]$ are represented inline as unboxed `i63` integers tagged with
  least-significant bit `1`. Overflow promotes transparently to a reference-counted heap `BigInt`
  (tagged with least-significant bit `0`, storing a sign bit and a vector of 64-bit limbs).
- *Total division and bit-level types.* Division requires a statically non-zero divisor of type
  `NonZeroInt`: non-zero integer literals coerce directly, while runtime divisors are validated
  through `NonZeroInt.new : Int -> Option[NonZeroInt]`. Fixed-width `U64` and `Byte` types cover
  bit-level manipulation and binary protocols.
- *Exhaustive pattern matching.* All pattern matches are checked for exhaustiveness via Maranget's
  algorithm, bounded by explicit work and pattern-depth limits to keep compilation predictable.

== Extending Capabilities to the Full Type System

The surface type system supports algebraic data types, parametric polymorphism, traits with
associated-type projections, sorted and deduplicated tagged error unions (assigned contiguous
discriminants for efficient widening), function values carrying effect rows along with `once` and
`partial` modifiers, borrowed references (`view` and `mut`), and binary session types.

The core capability lattice ($"plain" <= "value" <= "strict"$) extends along two orthogonal axes
that govern concurrency and API boundaries:
- *Cross-task and wire bounds.* Two capability bounds regulate concurrency and serialization:
  `Send` forbids borrowed references (which are confined to a task's stack), while `Wire`
  additionally forbids closures and channel endpoints so values can be serialized across process or
  network boundaries.
- *Boundary qualifiers.* Function parameters and returns may carry optional `unique` or `local`
  boundary qualifiers, allowing APIs to require uniquely owned inputs or forbid values from
  escaping a caller's lexical scope without reintroducing lifetime parameters.

Capabilities for nominal and recursive types are computed once via an iterative Tarjan strongly
connected components (SCC) pass (and extended incrementally during monomorphization). `Int`,
references, and session descriptors are `plain`; type parameters, associated-type projections, and
slices default to `value`; closures are `strict` when marked `once fn` and `value` when reusable;
channels are `strict`; `Buf[T]` propagates `strict` from `T`; recursive algebraic data types take
the join of `value` with their fields; and tagged unions take the join of their members.

Binary session types integrate naturally with `strict` linearity: because a channel endpoint has
capability `strict`, it cannot be duplicated or silently dropped mid-protocol. Protocols are
represented as iso-recursive session types with de Bruijn indices over `Send`, `Recv`, `Choose`,
`Offer`, `End`, `Rec`, and `Var`, paired with a memoized involutive duality operation ensuring that
complementary endpoints always agree on communication direction.

== Bottom-Up Type and Trait Inference

Type and trait inference proceeds in a fixed multi-stage pipeline organized around bottom-up
strongly connected components of the call graph. After collecting top-level and trait signatures,
the checker traverses SCCs bottom-up, combining postorder synthesis with bidirectional expected
types. Member accesses, overloaded calls, and associated-type projections whose receiver types are
not yet known are parked on wake queues and resumed as type variables unify (with projection
nesting capped at 64). Once types stabilize, the pipeline resolves scoped `with` effect providers,
checks effect rows bottom-up—including trait effect contracts—verifies supertrait implementations,
computes capabilities via Tarjan SCC, and runs Maranget exhaustiveness checking.

Trait resolution records evidence once per call site, either as a polymorphic parameter witness or
as a concrete implementation witness, eliminating redundant dictionary search in later phases.
Direct type-to-trait method tables provide $O(1)$ method lookup.

== Host-Only Effect Rows, Overrides, and Sandboxing

Rather than introducing arbitrary user-defined algebraic effect handlers, Linear Iona tracks a
*closed vocabulary of host operations* through Rémy–Leijen open effect rows. This choice keeps pure
computation completely unannotated while capturing the exact boundary that matters for security,
determinism, and testing: interaction with the outside world.

An effect atom takes the form `(resource, op?, index?)` and supports domain-aware index covering
over path globs (`PathGlob`), network addresses (`NetAddr`), and URL prefixes (`UrlPrefix`),
allowing signatures to express fine-grained capabilities rather than coarse all-or-nothing I/O
permissions. Rows pair atoms with either a closed tail or a polymorphic row tail. Declarations may
omit effects (pure), state an explicit row, or request local inference (`!!`). Subsumption and
membership checks execute in amortized $O(1)$ via a covering-set index partitioned across
unindexed, wildcard, and exact atoms, while row unification uses union-find with path halving and a
rollback trail so failed unifications revert cleanly.

At runtime, eleven canonical host operations form the system boundary: console I/O (read line,
write, write line), filesystem operations (read, write, directory listing, metadata), environment
inspection (variable lookup and arguments), and randomness (`u64` and byte buffers). Any host
capability can be overridden lexically with a `with` block—for example,
`with clock = FakeClock { ... } { ... }`—which pushes a provider frame on entry and unwinds it
automatically on frame return, raising a missing-provider fault if no handler is active. For
production deployment, a sandboxed host backend checks every host operation against a capability
`GrantSet` derived from an application manifest, complemented by directory-handle confinement
(`open_dir` / `DirHandle`) for runtime path containment.

// ─────────────────────────────────────────────────────────────────────────────
// 5. STATIC ANALYSES: OWNERSHIP & TERMINATION
// ─────────────────────────────────────────────────────────────────────────────

= Static Analyses: Borrow Checking and Termination

Both ownership checking and termination checking are designed to scale linearly (or near-linearly)
in program size while remaining faithful to the semantics of `Iona.V2`.

== $O("path depth")$ Borrow Checking with a Path Trie

Implementing the conflict predicates $"MC"(Gamma, p)$ and $"BC"(Gamma, p)$ from §2.5 by scanning
every active borrow in the typing context would scale quadratically in blocks with many live
borrows. Linear Iona avoids this quadratic scan by maintaining a per-root *borrow-count path trie*.

Trie edges mirror `Iona.V2` path steps (`Field(ctor, field)`, `SplitL(id)`, `SplitR(id)`). Each
node stores four integer counters:
- `view_count` and `mut_count`: active shared and exclusive borrows anchored *at* this node;
- `subtree_views` and `subtree_muts`: total active shared and exclusive borrows strictly *below*
  this node.

Because two paths are comparable iff one is a prefix of the other, a borrow conflict can arise in
only two places: on a *strict ancestor* of the target path, or *at or below* the target node
itself. Both predicates therefore reduce to a single root-to-target walk of length equal to the
path depth $d$:
- *Mutable conflict:* check strict ancestors for `mut_count > 0`, and check the target node for
  `mut_count > 0` or `subtree_muts > 0`.
- *Any-borrow conflict:* check strict ancestors for `view_count + mut_count > 0`, and check the
  target node for `view_count + mut_count + subtree_views + subtree_muts > 0`.

Creating or ending a borrow updates counters along the same $d$ ancestors. To handle pattern-match
branching without cloning the context or trie per arm, both structures share a reversible undo log
(`mark`/`rollback`) that restores state between arms in time proportional to the mutations
performed inside each arm.

Once ownership checking completes, a single pass assigns each variable occurrence its finalized use
mode (`Move`, `Copy`, `View`, or `Mut`) and attaches the analysis residue—temporary flags, static
uniqueness (`local_uniq`), explicit drop points, scope-exit drops, and root mappings—directly to
the intermediate representation so no subsequent compiler phase re-derives ownership facts.

== Stratified Termination Checking

Enforcing termination across an entire language demands a balance between expressiveness and
ergonomics: requiring structural recursion for simple counted loops is tedious, whereas disabling
termination checks globally surrenders totality. Linear Iona resolves this with a three-stratum
termination discipline:

+ *Total counted iteration.* Range loops `for p in start..end { body }` lower directly to counted
  loops guaranteed to terminate in bounded steps using $O(1)$ stack space.
+ *Structural recursion via the size-change principle.* Recursive call-graph SCCs are checked using
  the Lee–Jones–Ben-Amram size-change termination algorithm. Call edges are abstracted as relation
  matrices whose entries track `unrelated`, non-increasing ($<=$), or strictly decreasing ($<$)
  parameter relationships; every idempotent self-loop in the bounded transitive closure must
  exhibit at least one strictly decreasing diagonal entry. For trait method calls, statically
  resolved implementation witnesses follow the concrete callee, while abstract parameter witnesses
  are checked under Paterson-style structural conditions.
+ *Opt-in general recursion.* Functions annotated with `partial fn` opt out of termination
  checking, accommodating servers, event loops, and inherently divergent algorithms. To preserve
  totality compositionally, total functions cannot call `partial` functions within or across
  call-graph SCCs.

// ─────────────────────────────────────────────────────────────────────────────
// 6. COMPILER ARCHITECTURE, IRS, & RUNTIME
// ─────────────────────────────────────────────────────────────────────────────

= Compiler Pipeline, Optimizations, and Virtual Machine

The Linear Iona compiler is organized around a single engineering invariant: *every semantic fact
is computed once and carried forward as data*. Every semantic entity—definitions, types, symbols,
AST nodes, locals, function signatures, session types, effect atoms, and effect rows—is interned to
a compact typed 32-bit identifier. Compiler phases form a strict directed acyclic graph with
single-owner diagnostic responsibility, preventing duplicated rules or ad-hoc recomputation across
layers.

== Progressive Lowering and Static CoW Elision

@fig:pipeline summarizes the compilation pipeline from source code to bytecode execution.

#figure(
  kind: "fig",
  supplement: [Figure],
  block(
    width: 100%,
    inset: (x: 8pt, y: 9pt),
    stroke: (top: 0.6pt + luma(160), bottom: 0.6pt + luma(160)),
    fill: luma(252),
  )[
    #set text(size: 8.0pt)
    #let stage(title, detail) = box(
      width: 100%,
      inset: (x: 6pt, y: 5pt),
      radius: 2pt,
      fill: white,
      stroke: 0.55pt + rgb("#4a648c"),
    )[
      #align(center)[
        #text(weight: "bold", fill: rgb("#1f355c"))[#title] \
        #text(size: 7.2pt, fill: luma(75))[#detail]
      ]
    ]
    #let rarrow = align(center + horizon)[#text(size: 11pt, fill: rgb("#4a648c"))[$->$]]
    #grid(
      columns: (1fr, 14pt, 1fr, 14pt, 1fr),
      gutter: 2pt,
      stage("Frontend & Core IR", "Parse, resolve, desugar;\nflat postorder arrays"),
      rarrow,
      stage("Inference & Static Checks", "SCC types, traits, effects,\ncapabilities, path trie, SCP"),
      rarrow,
      stage("Structured IR (SIR)", "Monomorphization, LCA tail\nsharing, uniqueness flags"),
    )
    #v(6pt)
    #align(center)[#text(size: 10pt, fill: rgb("#4a648c"))[$arrow.b$]]
    #v(4pt)
    #grid(
      columns: (1fr, 14pt, 1fr, 14pt, 1fr),
      gutter: 2pt,
      stage("Machine IR (MIR)", "Explicit RC & host ops;\nstatic Cow elision"),
      rarrow,
      stage("7-Pass MIR Optimizer", "Inlining, slot promotion, folding,\nunboxing, alloc elision, DCE, loops"),
      rarrow,
      stage("Bytecode & VM", "32-bit register ops, 64-bit\ntagged ptrs, worker arenas"),
    )
  ],
  caption: [Linear Iona compilation pipeline. Types, capabilities, use modes, uniqueness flags, drops, and effect rows are computed once in the upper stages and carried forward as flat data through lowering, optimization, and execution.],
) <fig:pipeline>

- *Core IR.* Function bodies live in flat, structure-of-arrays postorder buffers storing node
  kinds, payloads, subtree sizes, source origins, inferred types, generic instantiations, use
  modes, literals, trait evidence, and ownership/drop metadata across 26 expression and pattern
  node kinds.
- *Structured IR (SIR) and Monomorphization.* SIR represents control flow and data declarations in
  flat range-indexed arrays, preserving ownership flags (`owned`, `strict`, all-nullary enum tags)
  and copying Core's `local_uniq` directly into per-function uniqueness metadata. Tail-call lowering
  uses binary-lifting lowest common ancestor ($O(N log N)$ worst case) to share tail blocks across
  calls to the same shareable callee within a recursive group. Tagged error unions widen inline
  when discriminants are contiguous and via shared helper functions otherwise. Worklist
  monomorphization eliminates type parameters, associated-type projections, and trait evidence
  while incrementally extending capability metadata, guarded by a bounded instantiation ceiling.
- *Machine IR (MIR) and Static CoW Elision.* MIR lowers structured operations into explicit
  arithmetic (including overflow-checking variants), memory loads/stores, stack-slot addressing,
  Perceus memory primitives (`Alloc`, `Free`, `Retain`, `Release`, `Cow`), dynamic effect
  providers (`PushProv`, `PopProv`, `HostCall`), and closure creation/calls. Directly realizing
  Theorem 6, MIR construction *omits `Cow` checks* whenever the mutated local is statically marked
  unique—compiling copy-on-write buffer operations into unconditional in-place updates.

== Seven-Pass MIR Optimizer

At standard optimization levels, the MIR optimizer executes seven passes in fixed sequence, with
structural IR verification run after each pass in debug builds:

+ *Inlining:* expands small callees subject to a bounded caller-growth limit.
+ *Stack-Slot Promotion:* lifts non-escaping stack slots into SSA registers.
+ *Algebraic and Constant Simplification:* folds constants and simplifies expressions by reusing
  the bytecode evaluator.
+ *Join Unboxing:* unboxes non-escaping heap allocations merged across control-flow join-block
  parameters.
+ *Allocation Elision:* removes dominating immutable non-escaping allocations with trivial drops.
+ *Dead-Code Elimination:* deletes unreachable blocks and unused pure instructions.
+ *Self-Tail-Call Loop Conversion:* lowers self-recursive tail calls into direct jump loops.

Because functional programming with value semantics naturally constructs short-lived algebraic
values across branches and combinators, join unboxing and allocation elision are especially
impactful: on preliminary iterator and hash-map benchmarks, these two passes eliminate 57.9% and
61.7% of dynamic heap allocations, respectively.

== Bytecode Format, Generation-Tagged Pointers, and Runtime

Code generation targets a compact 32-bit fixed-width register bytecode with up to 256 registers per
frame and three instruction formats—`Abc` (`op:8 A:8 B:8 C:8`), `Abx` (`op:8 A:8 Bx:16`), and `Sj`
(`op:8 sJ:24`), widened via an extension prefix when needed. Instructions cover register moves,
constants, overflowing arithmetic, narrow loads and stores (8- to 64-bit), pointer and slot
addressing, Perceus memory operations, control flow and tail calls, dynamic effect providers, host
calls, and closures.

Runtime pointers pack four fields into a single 64-bit word (@fig:pointer). Stamping each
stack-slot pointer with the active frame's 8-bit serial number (incremented on function entry and
tail calls) detects stale references across frame reuse without fat pointers. Reserved layout
identifiers distinguish heap-allocated `BigInt`s and closures from ordinary data records.

#figure(
  kind: "fig",
  supplement: [Figure],
  block(width: 100%)[
    #table(
      columns: (8fr, 23fr, 9fr, 24fr),
      align: center + horizon,
      inset: (x: 4pt, y: 6pt),
      stroke: 0.5pt + luma(140),
      fill: (col, _) => (rgb("#e8f0fe"), rgb("#e6f4ea"), rgb("#fef7e0"), rgb("#f3e8fd")).at(col),
      [*`arena`* \ #text(size: 7.4pt)[7 bits (63..57)]],
      [*`index`* \ #text(size: 7.4pt)[24 bits (56..33)]],
      [*`generation`* \ #text(size: 7.4pt)[8 bits (32..25)]],
      [*`offset`* \ #text(size: 7.4pt)[25 bits (24..0)]],
    )
    #v(3pt)
    #set text(size: 7.8pt, fill: luma(65))
    #grid(
      columns: (1.28fr, 0.92fr, 0.95fr),
      column-gutter: 8pt,
      [*Arenas:* `0` local meta; `1..126` workers; `127` shared],
      [*Indices:* `0` null; `1` stack slot; $gt.eq 2$ heap slot],
      [*Offset:* up to $32 "MiB" - 1$ bytes per object],
    )
  ],
  caption: [64-bit generation-tagged runtime pointer layout in the Linear Iona VM.],
) <fig:pointer>

The memory allocator is tailored to the ownership model. Each worker owns a direct-indexed local
heap arena holding slot entries (liveness flag, 8-bit generation counter, layout ID, non-atomic
32-bit reference count, and byte payload), a FIFO freelist for slot reuse, and size-classed payload
buckets (`16` to `1024` bytes). Single-task execution therefore uses fast, non-atomic reference
counting with zero cross-thread synchronization. Only when a shared object (`rc > 1`) crosses a
task boundary is it promoted zero-copy into the global shared store (`arena = 127`), transitioning
to atomic 32-bit reference counting backed by a read-write–locked table and per-worker lookup
caches. Concurrency builds directly on this substrate via movable green threads (`Task`), bounded
FIFO channels with atomic `select` claim guards, and an M:N scheduler.

// ─────────────────────────────────────────────────────────────────────────────
// 7. DISCUSSION & FUTURE WORK
// ─────────────────────────────────────────────────────────────────────────────

= Discussion and Future Work

Linear Iona occupies a distinct region of the memory-safety design space. Compared with tracing
garbage collectors, it delivers deterministic reclamation, empty-heap guarantees on `plain` exits,
and first-class linear resource safety without pause latency. Compared with lifetime-annotated
borrow checkers, it trades the ability to store borrowed references inside long-lived heap data for
lifetime-free function signatures, capability-only parametricity, and representation-independent
opaque types—relying on $O(1)$ reference counting, CoW slices, and static CoW elision wherever
values must outlive a lexical scope. Compared with pure linear type systems and vanilla Perceus,
its core contribution is elevating capability tiers, static uniqueness (`AllRcOne`), and disjoint
lexical borrows into first-class semantic invariants—turning what are otherwise manual threading
boilerplate or fragile dynamic heuristics into local, composable theorems that survive abstraction
boundaries.

This design also highlights four natural directions for future work:

*Extending the mechanized core.* `Iona.V2` formalizes a first-order kernel extended with reusable
closures, CoW buffers, slices, strict linear resources, and scoped borrows. Lifting the Lean 4
mechanization to cover mutually recursive function tables, one-shot (`once fn`) closures capturing
`strict` resources, stratified size-change termination, host-only effect rows with dynamic `with`
overrides, and binary session types would bring the entire static discipline under one verified
roof. Establishing a formal refinement link from `Iona.V2` through MIR down to the worker-local /
atomic-promotion memory model is an ambitious longer-term goal.

*Single-pass recursive ownership and deeper optimization.* Both `Iona.V2` and the Rust checker
now verify every function body in a single structural pass using `BorrowTrie` exclusivity, with
the bounded fixed-point contract loop and kill trie removed (only `Contract::returns` remains for
cross-function return provenance, seeded in `O(params)` for recursive SCCs; anonymous operand-stack
reference temporaries across sibling call arguments remain a small follow-up). In the optimizer,
extending higher optimization tiers beyond pass-budget scaling to interprocedural uniqueness
specialization and alias-guided reference-count fusion is a promising next step.

*Expressive host capabilities and numerics.* Enriching the capability-safe host interface with
statically scoped filesystem handles (`file.dir[...]`), broader fixed-width numeric types (`I64`,
`I32`, and IEEE 754 `Float` with `PartialOrd`), and full surface `select` lowering over channels
will broaden coverage across low-level and networked systems workloads.

*Fault isolation and distributed sessions.* Extending the green-thread runtime with supervised
task isolation (`isolate`), structured lending recovery on task failure, and distributed session
endpoints (`Remote[S]`) will allow the same linear protocol types to govern both local worker
communication and networked services.

// ─────────────────────────────────────────────────────────────────────────────
// 8. CONCLUSION
// ─────────────────────────────────────────────────────────────────────────────

= Conclusion

Linear Iona demonstrates that a three-tier capability lattice ($"plain" <= "value" <= "strict"$)
can unify zero-overhead plain data, Perceus reference counting with copy-on-write buffers,
lexically scoped `view`/`mut`/`splitMut` borrows, first-class closures, and strictly linear
resources—without a tracing garbage collector, without lifetime annotations, and without
structural alias-kill tables. Mechanized in Lean 4 with zero `sorry`s and zero custom axioms, the
core calculus `Iona.V2` provides machine-checked proofs of progress and preservation, leak freedom
for linear resources and empty heaps on `plain` exits, zero-copy mutable borrows for statically
unique owners, capability-only parametricity, opaque representation independence, and ten
end-to-end safety and modularity properties. Around this core, the Linear Iona language, compiler,
and virtual machine combine linear-time $O("path depth")$ borrow checking, stratified termination
analysis, exact `i63`/`BigInt` arithmetic, sandboxed Rémy–Leijen host effects, static `Cow`
elision, a seven-pass MIR optimizer, and a 64-bit generation-tagged pointer runtime. Taken
together, these results point toward a practical middle ground where deterministic resource safety
and ergonomic functional abstraction reinforce rather than undermine one another.
