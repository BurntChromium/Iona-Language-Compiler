# What the proofs require of the IRs

Input to the IR design (roadmap item 7). It lists the facts that the proven rules consume,
which the typed core, SIR and MIR must carry, and what the proofs do not cover. It does not
choose a representation. The rules are in the [specification](iona-semantics.md), the layers
in the [architecture](iona-architecture.md), and the Lean definitions under
`formalization/Iona`.

## Facts to carry

Each is decided once, by one layer, and carried as data.

| Fact | Content | Why |
|---|---|---|
| Path | a root and a list of steps (field or variant) | every kill, read, write and independence test compares paths |
| Reference | mode, type, and a **set** of origin paths | a join unions origins; the reference dies if any origin would kill it |
| Join result | for each name: the arms' entry, dead, or a reference holding every arm's origins | owned entries must agree (`Core/Join.lean`) |
| Kill on write | written path **and the written type** | under possible aliasing, the type decides which other references die |
| Kill on consume | consumed path | kills every comparable reference |
| Signature | declared writes (path, type), declared reads (path), `disjoint` flags | a body is checked against them, callers apply them without reading the body |
| Returned reference | origins as parameter paths | the caller rebases them onto the argument origins |
| Closure contract | the captured origins it may write, with types | a higher-order body is checked once against it (`Core/ClosureContract.lean`) |
| Accesses | reads and writes per term; a move, consume or binding is a write | two terms may run in parallel when neither writes what the other accesses |
| Buffer part | the chain of (split, side) that produced it | separate only when two chains take different sides of one split |

## Rules an IR must not lose

- **Evaluation order is free only between independent terms.** Disjoint write sets are not
  enough; reads count (`order_write_then_read` in `Examples/Call.lean`).
- **A write never changes the shape of a record.** Writing a sum does change what is inside
  it, so references into its payload die.
- **The alias kill.** A write of type τ through one parameter kills, under every other
  parameter root not declared disjoint, each reference whose type sits inside a sum payload
  of τ (`Core/Alias.lean`).
- **Resizing a buffer writes the buffer**, so it kills every part and element reference.
- **Whether a reference dies depends only on its own origins and type.** The closure
  contract lemma needs this, and it permits an index from origins to live references.

## Choices for the design

- Origin sets grow at joins. Naive unions and per-write scans over all references are
  quadratic, which the acceptance criteria rule out. The implementation reference's
  [ownership checking](iona-implementation.md#ownership-checking) answers this with kill
  times on a trie of origins and a cap of eight origins per reference.
- The `disjoint` check compares every origin of one argument with every origin of the other.
- Signatures in the model name exact paths: declaring a write of `p` does not permit a write
  of `p.fst`. A compiler may want prefix coverage, which needs its own argument.
- The static independence test (`Core/StaticIndep.lean`) rejects two calls that share any
  name, even a reference both only read. Part of this comes from inline bodies having no
  frames. A real test should separate read names from written names, with a proof.

## Not covered by the proofs

- Calls are non-recursive, take two references and one owned value, and carry their body.
  No theorem states a function declaration checked separately from its call sites.
- Closures are not stored and capture at most two references.
- The core's types are integers, pairs and sums. It has no records with named fields,
  recursion, generics, stored references, counted objects, strict values or scope end.
- Buffers are a separate model (`Iona/Buffer`): splitting is not a command of the core, and
  no theorem connects buffer parts to core paths.
- Host labels, async, sessions and tasks, and speculation are unmodelled.
