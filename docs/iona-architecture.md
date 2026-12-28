# Iona compiler architecture (draft)

How the Iona compiler is organized: which layer decides each fact, the order the
analyses run in, how data moves between layers, and how each layer represents its
program. It implements [the specification](iona-semantics.md); the compiler is written in
Rust ([implementation language](#implementation-language)). Choices marked
*proposed* are directions to confirm, not settled design. The exact forms of each
representation, the handoffs between layers and the interpreter are in the
[implementation reference](iona-implementation.md), which wins where the two differ.

## Rules

Each rule answers a failure of the IsoRev compiler.

1. **One owner per fact.** Every fact (a type, a use mode, a capability, a drop, a
   path effect) is decided by exactly one layer and carried forward as data. IsoRev
   decided ownership in about six places, so every refactor touched every layer.
2. **Facts belong to the representation that carries them.** A phase's output holds
   the facts that phase decided, indexed by the ids of the nodes they describe, and
   sealed with them. No later phase re-derives a fact or looks one up by span or
   name. IsoRev's checker emitted an untyped tree plus maps keyed by expression ids
   that drifted from the source, and a typed tree was rebuilt from them afterwards.
3. **One identity per source construct.** The parser does not desugar, and
   desugaring never copies a subtree: shared values get a binder. IsoRev's parser
   duplicated binding blocks, so expression identities stopped matching the source.
4. **Lowering follows the structure, not shapes.** Each typed node lowers by one
   rule. There are no recognizers that pick a route by the shape of a body. IsoRev
   had six lowering routes and fixed bugs route by route.
5. **Verifiers check carried evidence in linear time.** An IR operation carries the
   facts it depends on (its product split, its ownership action). A verifier checks
   them and never searches for them. IsoRev searched for route partitions and
   recomputed residuals per call, which made checking superlinear.
6. **User diagnostics come from the front end and the driver.** The front end, from
   lexing to effect containment, reports the user's errors and warnings. The driver
   reports those about files, the manifest, grants and the command line. A failure in
   SIR or later is a compiler bug, reported as one. Tests assert what a program does and
   which diagnostic code and span it gets, never which phase reported it.
7. **Identity, not names.** Names become ids at resolution, and every later lookup
   is by id. Symbols and types are interned. IsoRev found inherent methods by suffix
   scans.
8. **Incremental and parallel by construction.** A module is checked against its
   dependencies' interfaces, never their sources, and functions are analyzed per
   strongly connected component of the call graph. IsoRev re-checked the whole
   standard library for every program.

## Layers

| Layer | Input | Output | Decides | User errors |
| --- | --- | --- | --- | --- |
| Lex | bytes | token array | tokens, spans | lexical |
| Parse | tokens | parse tree | syntax, with no desugaring | syntax |
| Resolve | parse tree, dependency interfaces | resolved tree | names to ids, module graph, imports | names, imports |
| Desugar | resolved tree | core | type-independent sugar (`?`, `if`, `and`/`or`, pipes into functions, `let` patterns); origins | names, fields, duplicates and arity it has to know to desugar |
| Infer | core | typed core | types, generic instantiation, trait evidence, effect rows, match exhaustiveness | types, dispatch, exhaustiveness |
| Own | typed core | owned core | use modes, static uniqueness (`uniq`/`shared`), scoped `view`/exclusive `mut` borrows, Perceus retains/drops, boundary `unique`/`local` checks, size relations | ownership |
| Terminate | call matrices of an SCC | (check) | stratified termination (`for`/`fold`, structural recursion, `partial fn`) and session productivity | termination |
| Effects | owned core, declarations | (check) | inferred host rows contained in declared rows | effects |
| Lower | owned core | SIR | regions, explicit ownership actions (`retain`, `drop`, `end_borrow`, `split_mut`), session operations | none |
| Monomorphize | SIR | SIR instances | instances by type arguments, concrete capability expansion | none |
| Build MIR | SIR instance | MIR | SSA values, blocks, layouts, Perceus RC/CoW ops | none |
| Optimize | MIR | MIR | rewrites, inlining, reference-count and reuse decisions | none |
| Emit | MIR | bytecode or native | instruction selection, registers, packaging | none |

Notes on the boundaries:

- **Dispatch needs types.** A method call, a pipe into a method (`.method`), or an operator cannot be
  desugared before its receiver's type is known, so Desugar leaves those nodes and Infer replaces each
  with a direct call to the implementation it chose. The typed core has no sugar.
- **Infer and Own are separate passes with separate owners.** Ownership depends on
  capabilities, which depend on types that unification may not have fixed until
  inference finishes, so Own runs on the finished typed core. Infer never decides a
  mode; Own never decides a type. Own implements `HasVCmd` from
  [`formalization/Iona/V2/Typing.lean`](../formalization/Iona/V2/Typing.lean), so the Lean model
  and this pass state the same rules.
- **Ownership is checked on structured code, not a control-flow graph.** Rust checks
  borrows on its MIR because arbitrary loops and gotos make flow sensitivity hard on a
  tree. Iona's core has no arbitrary loops (iteration is `for`/`fold` or recursion) and its control
  flow is structured (`match`, `blk`/`exit`), so a syntax-directed judgment with joins at branches
  is exact. Tail calls become loops only in MIR, after ownership is settled.
- **SIR carries, MIR consumes.** SIR states each ownership action (move, retain, borrow,
  `end_borrow`, `split_mut`, write, drop, uniqueness tag) explicitly; a retain or drop at a `value`
  type becomes Perceus RC/CoW (`rc == 1` in-place when statically `uniq`) in MIR, and its verifier
  checks lexical borrow scoping and `VDone` at block exits, as Swift's ownership SSA does. Nothing
  after SIR reasons about source ownership.

## Analysis order

Per program:

1. Build the module graph from imports. Modules are processed in dependency order,
   and independent modules in parallel.
2. A module is checked against its dependencies' interfaces. An interface holds what
   the checker published: signatures, declared effect rows, capabilities of exported
   types, parameter contracts and path effects, and the SIR bodies of generic and
   inlinable functions (as in Go's export data).

Per module:

1. Lex, parse, resolve and desugar the module.
2. Build the call graph from resolved references and split it into strongly
   connected components (SCCs).
3. For each SCC in bottom-up order: Infer, then Own, then Terminate, then publish the
   SCC's summaries (types, contracts, path effects). A function with a written signature
   is inferred on its own, since its callers need only the signature. Independent SCCs run in parallel.
4. Check effect containment against declared rows.
5. Write the interface.
6. Lower each function to SIR (in parallel), verify it, and record the generic
   instances it requests.

Per program, after every module:

1. Monomorphize from the entry points. Each instance is built once, memoized by
   definition id and type arguments.
2. Build MIR per instance, optimize and emit, in parallel.

**Per-function ownership checking.** Under V2, there is no recursive-SCC path-effect alias
contract fixed point: `Own` runs in one linear walk per function using declared/inferred parameter
modes and optional boundary `mut`, `unique`, and `local` qualifiers. Only `Infer` (for unannotated
mutually recursive inference groups) and `Terminate` (for recursive SCCs) run per SCC.

## Representation

Every layer after lexing is flat: nodes live in arrays and refer to each other by
typed 32-bit indices, never by pointers. The flat form wins on every axis this
compiler cares about:

- **Density and locality.** A node is a kind tag plus a few indices, stored in
  parallel arrays, so walks are linear scans over contiguous memory. Zig's AST and
  ZIR and Carbon's toolchain report large speedups from exactly this layout.
- **Facts as columns.** A phase's output is its node array plus one column per fact
  it decided (a type id per node, a use mode per occurrence), all indexed by node id.
  That is rule 2 by construction: the facts and the nodes are one sealed value, the
  ids cannot drift, and adding a fact is adding a column.
- **Identity for free.** A node's index is its identity, unique and stable within its
  function. Incremental caching, diagnostics and the Lean correspondence can all key
  on it.
- **Cheap serialization.** An interface is its arrays written out. Generic bodies
  ship in the same encoding they are checked in.
- **Parallelism.** Immutable arrays are shared across threads without copying or
  synchronization.

The cost is that the code must name children by index instead of nesting values.
Typed index types (a node id cannot be used where a type id is expected) and
accessor functions per node kind keep that safe and readable.

### Tokens and parse tree

Tokens are parallel arrays of kinds and source offsets. The parse tree is stored in
postorder, as in Carbon: each node records its kind, its token and the size of its
subtree, so a node's children are the ranges immediately before it. Bottom-up passes
are a single forward scan; top-down information (the expected type in bidirectional
checking) is carried on an explicit stack.

### Core, typed core and owned core

Desugar builds the core into a fresh array, appending nodes as it goes; it never
edits the parse tree. The core is in postorder with children in evaluation order, so
a forward scan visits nodes in the order the program runs them. Each core node records
its origin (a parse node). Infer adds columns for the type and the dispatch
decision of each node. Own adds columns for each occurrence's use mode (`move`,
`retain`, `borrow_view`, `borrow_mut`) and static uniqueness (`uniq`, `shared`), plus
side arrays of attached drops and lexical `end_borrow`s; the per-root borrow-count
trie is Own's working state and is not kept. Each phase writes its columns in one
linear walk; earlier columns are read only, never rewritten.

### Interning

Symbols, types and paths are interned into tables shared by the whole compilation,
so equality is an integer comparison and per-type facts (capability, layout, copy and
drop) are memoized in arrays indexed by type id. Inference uses metavariables in a
union-find structure local to the SCC; generalized, zonked types are interned when
the SCC is published. The tables are concurrent (sharded hash tables behind
append-only arenas, as rustc's type context does), so parallel SCCs and modules
intern without coordination beyond the shard lock.

### SIR: regions over flat operations

A function is a tree of regions (blocks, match arms), in the spirit of MLIR. The
region tree is itself flat: each region is a range of operations plus a parent index.
The nesting makes scope ends, lexical borrow lifetimes, and `VDone` early exits
local. Operations carry explicit types, host effect rows, uniqueness tags, and
ownership actions.

### MIR: SSA with entity arrays

Values, instructions and blocks are dense indices into arrays, in Cranelift's style,
and blocks take parameters instead of phi nodes, which makes building from
structured SIR direct. Use-def queries are array reads. Passes edit the arrays in
place or rebuild them, never walking pointer graphs.

## Passing data

- **Each phase is a function** from its input to its output, or to diagnostics, with
  no hidden state. Outputs are sealed: only the producing phase can construct one, so
  holding it means that phase's invariants hold.
- **No phase reads another phase's internals.** A later layer reads the columns of
  the representation it receives, or the interfaces of other modules.
- **The driver owns effects and caching.** It reads files, schedules modules and
  functions on a work-stealing pool, and caches each phase result by a hash of its
  input and its dependencies' interfaces. Caching is per module for the front end and
  per instance for the back end, with early cutoff on interface hashes, as Go's
  per-package model has; there is no query system
  ([parallel](iona-implementation.md#parallel-compilation) and
  [incremental](iona-implementation.md#incremental-compilation) compilation).
- **Diagnostics carry a typed origin:** a user diagnostic (a code, labelled spans, notes,
  helps and fixes) or a bug (the phase, the check and the detail). The CLI never classifies
  a diagnostic by its text ([diagnostics](iona-implementation.md#diagnostics)).

## Computing the ownership judgment efficiently

The facts [`formalization/Iona/V2/Typing.lean`](../formalization/Iona/V2/Typing.lean) proves are
computed in one linear walk of the typed core per function. `Γ` is an array indexed by `LocalId`
with an undo log for branch joins (`BelowV`). Active borrows live in a **per-root borrow-count path
trie** keyed by field steps and `splitL id`/`splitR id`, storing `view_count`, `mut_count`,
`subtree_views`, and `subtree_muts`. Both conflict checks (`HasMutConflict`, `HasAnyBorrowConflict`)
and borrow add/remove cost `O(path depth)`, so the whole pass is strictly `O(N)` with no origin
sets, no kill timestamps, no type buckets, and no origin cap. The exact algorithm is in the
[implementation reference](iona-implementation.md#ownership-checking).

### Keeping the implementation and the proofs the same rules

- Own's code has one case per `HasVCmd` rule of
  [`formalization/Iona/V2/Typing.lean`](../formalization/Iona/V2/Typing.lean), named after the Lean
  constructor.
- Proposed: a decision procedure written in Lean and proven equivalent to `HasVCmd`, compiled as an
  oracle. Generated programs are checked differentially against the compiler, as IsoRev's engine
  oracle checked its VM.

## Optimization

**No e-graphs in the first design.** E-graphs pay off when many rewrites compete and
phase ordering hides the best result. Iona's MIR has few alternatives: most of its
valuable decisions (where to drop, when a reference count can be skipped, when a
consumed value's memory can be reused) follow from ownership facts already decided,
not from searching among equivalent forms. Cranelift's own e-graph is already a
restricted form (acyclic, rewriting eagerly as nodes are inserted), and reportedly
found too few alternatives to gain much over a conventional pipeline. E-graphs would
add compile time and an elaboration step that must respect effect order. Revisit only
if rewrite passes start needing fixed-point iteration to reach their results; that
iteration count is the signal to measure.

The pipeline instead is a short, fixed sequence: constant folding and simplification
by declarative rewrite rules compiled to a matcher (as in Go's rule files and
Cranelift's ISLE), global value numbering, dead-code elimination, inlining driven by
size, and loop-invariant code motion for tail-call loops. The ownership-specific
passes are:

- **Reference-count elision** for `value` types: inferred zero-RC `view`/`local` borrowing skips
  `retain` and `release` pairs whenever a use only reads, as in Perceus (Koka, Lean).
- **Reuse and branchless CoW.** A consumed `value` whose memory fits a new allocation is updated in
  place. When `Own` proved `Uniq.uniq` (or a `unique` boundary guarantees it), both reuse and `Buf`
  CoW mutation skip the `rc == 1` branch unconditionally (`mut_cow_zero_copy_when_uniq`); `shared`
  values fall back to a runtime `rc == 1` check.
- **Escape analysis** (as in Go) places allocations that do not outlive their frame
  on the stack.
- **Parallel scheduling** of subterms that commute (disjoint `view`, exclusive `mut`, `split_mut`,
  and declared host `commute` rules), licensed by `V2/Resolution.lean`, with a granularity
  threshold.

Passes are a closed enumeration in a catalog. A valid pass that measures poorly is
disabled there with its measurement recorded, not deleted.

## Generics

Proposed: full monomorphization with an instance cache keyed by definition and type
arguments, since copy, drop and layout differ per type and ownership passes want them
concrete. If code size or compile time grows, adopt Go's approach: stencil by shape
(layout and capability) and pass a dictionary for the rest.

## Back ends

The interpreter back end emits register bytecode for a standalone VM written in Rust
([interpreter](iona-implementation.md#interpreter)).

Native code is not early work. When it comes, we lower MIR to assembly ourselves. The
optimization passes are ours anyway, so an external code generator would mostly save back-end
targets, at the price of a large dependency. A debug native build is less needed, since the
interpreter covers it.

## Implementation language

The compiler is written in Rust. Lean is kept for the specification and the oracle
decision procedure. The Cargo workspace is at the repository root and takes its crates
from `crates/`, so that layers can be split into their own crates as they are built.

The compiler needs:

- sum types with exhaustive matching, since every layer is a case analysis over node
  kinds and a missed case is the commonest compiler bug;
- control over memory layout, for flat arrays of small nodes and typed indices;
- safe shared-memory parallelism, for parallel modules, SCCs and instances;
- fast builds of the compiler itself, because the edit-build-test loop bounds
  progress, as IsoRev's showed;
- a credible path to a native back end;
- a connection to the Lean specification.

| Option | Strengths | Weaknesses |
| --- | --- | --- |
| Rust | Exhaustive enums; flat arenas with typed indices are idiomatic (Cranelift, rust-analyzer); safe parallelism (work-stealing pools); Cranelift and LLVM available as libraries; its ownership model mirrors Iona's, which helps reasoning | Slow builds of the compiler itself; verbose next to an ML |
| OCaml 5 | The classic compiler language: fast builds, concise, exhaustive matching, multicore | Little layout control (flat data means integer arrays by hand); no native code generator library comparable to Cranelift |
| Lean 4 | The checker could be the proven decision procedure itself, with no gap between spec and code; functional arrays update in place when unshared | Tooling and build times for a large program are unproven; small ecosystem; performance tuning is harder to control |
| Zig | Data-oriented layout is the house style | Pre-1.0 and changing; no memory safety; weaker static guarantees |
| Haskell | Existing code and skills | Flat data needs hand-managed byte arrays; GHC builds were already a bottleneck; layout and parallelism are harder to control |

Rust meets every criterion except build speed, which splitting into crates by layer
manages. If proof correspondence ever matters more than the native back end, the Own
pass alone could be written in Lean and called from the Rust driver, which keeps the
most novel rules provably identical to their specification.

## Open questions

- Whether SIR needs its own optimizations (for example, scheduling parallel regions)
  or whether all optimization waits for MIR.
- The dependency policy for the new compiler: whether a code generator is allowed. The
  thread pool and the stable hash are in house
  ([implementation reference](iona-implementation.md#the-executor)).
