# Iona language specification (draft)

Iona's semantics, stated precisely enough to mechanize. The Lean development under
`formalization/Iona/` is the authority for what is proven; this document is the
specification it targets, and [the compiler architecture](iona-architecture.md)
describes how the compiler implements it.

## Overview

To users, Iona looks like a standard functional programming language with effects.
Underneath, it is built on linear logic, linear types and session types, which give
memory safety, deadlock freedom and concurrency without a garbage collector or
locks. Asynchronous session types extend the same guarantees from tasks on one
node to processes across a network.

Effects enforce least privilege. A function's effect row states every host
capability it can use, so a dependency cannot reach the file system, the network or
the clock unless its signature says so and the program's grants allow it.

Iona descends from two earlier designs. It keeps the functional style of the first Iona,
and the ownership, effects, sessions and much of the surface syntax of IsoRev. It does not keep IsoRev's
reversibility, whose cost did not pay off; speculation records the changes it makes and
undoes them on failure instead.

## Totality

Iona is total in the sense that a well-typed program never panics: every operation is defined
for every input it can receive, as in Par.

- **Partial operations return values.** Indexing, parsing, conversions that can fail and
  checked arithmetic return `Option` or `Result`.
- **Arithmetic.** `Int` is a 64-bit two's-complement integer, and the default operators wrap.
  Division and remainder are total: `x / 0 = 0`, `x % 0 = x`, and the minimum integer divided
  by `-1` wraps to itself, which keeps `x = (x / y) * y + x % y`. A shift takes its count
  modulo 64. The library offers every integer form Rust does (wrapping, checked, overflowing,
  saturating), and a package's manifest chooses what the operators mean: wrapping (the
  default), saturating, or checked, in which `+` returns an `Option`. Floats follow IEEE 754; converting a
  float to `Int` saturates, and NaN converts to 0.
- **Matches are exhaustive.**
- **Stops.** What a program cannot meaningfully handle (running out of memory or stack, a host
  failure that the operation's own error type does not model, an interrupt) ends the
  invocation with a *stop*: a code from a closed set, reported to whoever started the
  invocation. Programs cannot catch a stop and it is not a value. Stops must stay rare: an
  operation whose failure a program could reasonably handle returns a `Result`, and an
  allocating operation may have a library form that returns one.
- A compiler or VM bug is a *fault*, never language behavior.

- **Termination.** Every recursive function terminates and every infinite process is
  productive, as in Par. Data types are inductive, so values are finite. A recursive call
  must make some argument strictly smaller, by the size-change principle: structurally (a
  part taken from a constructor's payload), on `Int` by the order `a ≺ b ⇔ 0 ≤ a < b`, or
  through a function whose signature declares its result smaller. A process following a
  recursive session type may run forever only if each time around its loop it takes a
  session step.

The compiler's termination check is in the
[implementation reference](iona-implementation.md#termination).

## Values and capabilities

Every owner is consumed exactly once. References are not owners: they may be copied
and dropped freely, but they are usable only while valid. Copying and dropping an
owner are explicit operations that a type has or lacks, and the compiler inserts
them where the use modes call for them.

Each type has a capability, the meet over its fields:

| Capability | Copy | Drop | Examples |
| --- | --- | --- | --- |
| plain | bits | yes | `Int`, `Bool`, references |
| counted | retain | yes | `String`, `Bytes`: immutable and reference counted |
| owned | none | yes | records and buffers of droppable parts |
| strict | none | no | session endpoints, resources, anything that holds one |

A recursive data type is owned whatever its fields, because copying one would be a hidden
deep copy. A deep copy is an explicit call to the copy function generated from the
declaration.

A strict value must be consumed by an operation that closes it, such as completing
its protocol. Writable locations are buffer slots and fields of owned records.
Counted objects are immutable.

## Use modes

Every occurrence of a variable has one use mode, inferred by the checker:

- **Move** transfers ownership.
- **Copy** gives the occurrence its own owner through the type's copy.
- **View** creates a read-only reference.
- **Edit** creates a writable reference. Edits are not exclusive: several edit and
  view references may point to the same place.

The mode follows from where the occurrence appears and from its type, never from later code.
Only the kind of a reference parameter is written
([surface syntax](iona-implementation.md#surface-syntax)); the checker decides the rest:

- **Where a reference is expected** (an argument to a reference parameter, a method's `self`
  taken by reference, the target of a write, a path beneath one of these), the use is a view,
  or an edit when the reference may be written.
- **Where a value is expected** (an argument to a value parameter, a constructor field, a
  result, the value of a `let`), a copyable type is copied and any other type is moved.
- **A match on a place** takes it by move if an arm moves an owned binder, otherwise by edit if
  an arm writes through a binder, and otherwise by view. A match on any other expression moves
  it.
- **A binder of a match by reference** is a reference. But one whose type is copyable, and
  that the arm uses only as a value (never written, and never where a reference is expected),
  is instead a copy of the field, taken when the arm is entered. So it outlives a move or a
  write of the scrutinee.
- **A `let` never borrows a place.** A local holds a reference only when bound to a call that
  returns one, or as a binder of a match by reference.
- **There is no last-use rule.** Moving a plain value instead of copying it changes nothing
  observable, and for a counted type the optimizer turns a copy at a last use into a move.
- **A temporary for a reference.** An expression that is not a place, used where a reference
  is expected, is bound to a fresh local whose scope is the enclosing block item, and the
  reference is taken to that local. The scope's end drops the local and kills every reference
  into it, so such a reference cannot outlive the item.
  Evaluation stays left to right: when an operand needs a temporary, the operands before it
  that are not literals are bound first, in order.
  A branch of `if` or an arm of `match` is its own block item: a temporary made there ends with
  it, so a reference into one cannot be the branch's value.

A later use of a moved value is therefore an error at that use, which points at the move and
says why it moved.

A parameter's contract summarizes the modes of its uses in the body.

## Types and paths

```
τ ::= Int | Bool | D[τ̄] | Buf[τ] | Ref[m, π, τ] | (τ̄) →ε τ | Chan[S]     m ∈ {view, edit}
π ::= x | π.f | π.C.i | π[*] | π⟨L⟩ | π⟨R⟩
```

**Error unions.** `E₁ | E₂` is a type whose values are the values of its member data types:
a sum of all their constructors. It is commutative and idempotent (`A | A` is `A`), and its
capability is the meet of its members'. A value of a member is widened to the union where the
union is expected: by `?` and by a constructor in a union position. A match on a union names
member constructors. Widening never loses a value, so it needs nothing beyond the typing of sums.

A path names a location by its route from an owner: a variable, then field and
variant steps. `[*]` stands for every element of a buffer, and `⟨L⟩`, `⟨R⟩` for the two
parts of a split of one; recursive types
summarize at recursion points the same way. `≤` is the prefix order, and two paths
are comparable when one is a prefix of the other.

## Events and invalidation

- `Write(π)` replaces the value at π with one of π's type. It kills every reference
  whose path strictly extends π. References at π or a prefix of π stay valid: the
  shape they see is unchanged.
- `Consume(π)` moves or drops the value at π. It kills every reference whose path is
  comparable with π: extensions lose their target, and prefixes would see a
  partially moved value.
- Resizing a buffer is a `Write` of the buffer.

Both rules are necessary as well as sufficient: without them a reference dangles
(changing a sum's variant under a deeper reference) or sees a hole (moving a field
out under a reference to its record).

## Typing judgment

`Δ; Γ ⊢ e : τ ! ε ⊣ Γ′`, flow typed: Γ maps each variable to `owned τ`,
`ref[m, π] τ`, or `†` (gone), and the output context records what the expression
consumed and invalidated.

- **Move** `x`: requires `owned τ`; yields `x : †`, then `Consume(x)`.
- **Copy** `x`: requires a copyable type; Γ is unchanged.
- **Borrow** `&m π`: π is valid and has type τ. For `edit`, π is rooted in an owned
  local or an edit reference. π steps only through product fields: a path's static
  type does not say which variant a sum holds, so a reference into a sum payload
  comes only from a by-reference match, whose arm knows the variant.
- **Assign** through `ref[edit, π]`: `Write(π)`; the old value must be droppable.
- **Call** `f : (x̄) →ε τ`: ε carries `Reads(φ̄)`, `Writes(φ̄)` and `Consumes(φ̄)` over paths
  relative to the parameters. The call substitutes the argument paths and applies
  those events in Γ.
- **Callee aliasing**: each reference parameter has an abstract root ρᵢ, and two
  roots may alias unless the signature declares them `disjoint`, which callers must
  satisfy. A write through ρᵢ of a value of type τ kills the references that strictly
  extend the written path, and every reference under another, not disjoint, root
  whose type sits inside a sum payload of τ ~~, the parameter reference itself included.
  Nothing else can dangle, because a write never changes the shape of a record.~~
  or inside the contents of a buffer in τ, the parameter reference itself included. The
  contents of a `Buf[E]` or `Frozen[E]` are `Slice[E]`, `E` and every type inside `E`: a
  resize moves or removes elements, and overwriting a buffer frees it. Nothing else can
  dangle, because a write never changes the shape of a record.
- **Join**: Γ₁ ⊓ Γ₂ pointwise, with `†` dominating, except that references of one mode
  and type join to a reference holding both sets of origins. A droppable owner consumed on
  one branch is dropped on the other; a strict one is an error.
- **Scope end**: every owner is `†` or droppable, and the compiler drops the
  droppable ones. Leaving a scope consumes its roots, which kills every reference
  into them, so a function cannot return a reference to its own local. A returned
  `Ref[m, π, τ]` has π rooted at a parameter.
- **Task boundary**: send and spawn move their values, which kills every reference
  into them; a type that contains `Ref` is not sendable.

References are second class: they can be returned (rooted at a parameter) and
captured by closures that do not escape, but they cannot be stored in data. One form of data
may hold them: a sum or tuple returned by a call, which the caller must match at once. The
match binds the references, scoped to its arms, as a by-reference match does; the value is
never bound to a variable, stored, passed or captured. This is how a total access returns a
reference that may not exist (`Option[ref[view] T]`).

A closure's function type records its call kind (reusable, or one-shot, which may own what it
captures) and its **capture kind**: *none* (it captures no references), *view* (its captured
references are only read) or *edit* (some may be written). Both are inferred where the closure is
created. A weaker kind is accepted where a stronger one is expected: none, then view, then edit.
A function that receives a closure sees only its type. The captured references are hidden
parameter roots that may alias the function's own reference parameters, ~~so calling a *view*
closure kills nothing,~~ so calling a *view* closure adds no writes of its own, but the call still
has the writes of its arguments, which kill what they alias, the closure's captures included. A
closure's body is likewise checked with its captures possibly aliasing its parameters. A write
through one of the function's parameters kills a *view* or *edit* closure it holds when the write
could change the shape of a captured place, as for any reference, and the closure dies when any
capture does. A *none* closure is never killed.

## Soundness

Soundness is stated against a store typing that fixes each variable's type, with
the static type of a path read from it. A value does not determine its type
(`inl a` inhabits `sum s t` for every `t`), so a write of π's type is any value of
π's static type, and changing a sum's variant is such a write.

The operational model maps variables to value trees, since owned data forms a tree.
A reference is its path: a dangling reference is a path that does not resolve, or
resolves to a value of another type. Evaluation is sequential, left to right.
Soundness means that a well-typed program never reads through a dangling reference
and keeps the store well typed.

## Effects

An effect row lists host labels (`fs.read`, `net.send["host"]`), path effects
(`Reads(φ)`, `Writes(φ)`, `Consumes(φ)`) and row variables for effect polymorphism. The checker
infers rows. Public functions and published interfaces declare theirs, and the
inferred row must be contained in the declared one. Rows state what code needs; only
the project manifest grants anything, separately for building, testing, running and
auditing, and no source or command line can add a grant; at an interactive REPL, a
person may add run grants for the session. Grants are authority, distinct
from a type's capability. Unsafe and internal operations are labels too, so a
library's escape hatches appear in its row.

## Concurrency and sessions

Evaluation is sequential. Concurrency is explicit: `spawn` creates a task and a
fresh channel pair, and the two ends communicate by a session type:

```
S ::= !τ.S | ?τ.S | ⊕{ℓ : S} | &{ℓ : S} | end | rec X.S | X
```

Recursive sessions are iterative (coinductive): a process may follow one forever, provided
each round takes a session step ([Totality](#totality)). Endpoints are strict. Spawning creates a fresh channel pair, so process topologies
are trees, and tree topologies are deadlock free (as in CP and GV). The compiler may
also run two subterms in parallel when their effect rows commute: their path effects
never write or consume a path comparable with one the other reads, writes or consumes,
and their host labels commute. That is an optimization,
not a semantic change, and the commutation theorem licenses it.

Sends are asynchronous: a message is buffered, and a sender waits only when the buffer is
full. Tasks on one node share fate, so a local peer never fails while its partner runs, and
local session operations are total. A function that communicates is an ordinary function;
there is no `async` colouring. Choice labels are the constructors of an enum.

Across nodes, Iona uses exceptional asynchronous session types: endpoints stay
linear in typing, and a crashed peer is a cancellation that propagates through the
sessions that depend on it. A remote endpoint has its own type, `Remote[S]`, whose
operations return the cancellation as a `Result`, and `cancel` abandons an endpoint
mid-protocol. Starting a process on another node is a host effect. Values that cross a node
must be serializable, which excludes references, closures and local endpoints.

## Speculation

`speculate e` runs `e` and, if it fails, restores the paths in `e`'s `Writes` and
`Consumes` to their state on entry. `e` returns a `Result`, and failure is an `Err`, whose
payload must be plain data. The result is matched at once: the `Ok` arm is typed in the
context after `e`, the `Err` arm in the context on entry, and the arms join as a match's do. `e` admits no host effects and no session operations,
since a message, once seen by its peer, cannot be taken back. The implementation keeps a
trail of the memory `e` changes and replays it on failure.

## Compiler pipeline

Source is lexed, parsed, resolved and desugared into the core language. The checker
infers types and effects on that core, producing a typed tree, and then runs the
ownership judgment above on it, which fixes use modes, references, drops and path
effects. The typed core lowers to the Structured IR (SIR), a tree of regions in
which every type, effect, ownership action and drop is explicit and checked by a
verifier rather than inferred again. SIR lowers to the Machine IR (MIR), a flat,
platform-independent SSA form where optimization happens, and MIR is packaged as
interpreter bytecode or native code. The [architecture](iona-architecture.md)
details each layer.

## Open decisions

- **Inferred separateness.** In the style of group borrowing: check a body assuming
  its reference parameters are separate, record the pairs where that mattered in the
  function's inferred contract, and check only those at call sites. Users would rarely
  write `disjoint`. Open: the fixed point for recursive functions, a representation
  that is not quadratic in the number of parameters, and diagnostics for a requirement
  the user never wrote. Until then, `disjoint` is written where a body needs it, and a closure's
  capture kind ([Typing judgment](#typing-judgment)) is all a receiving function knows of it.
- **Stored references.** Second class for the first version; path-parametric types
  would admit scope guards and structs that share a subsystem.
- **Shared servers.** Sessions beyond tree topologies need priorities for deadlock
  freedom; deferred.

## Roadmap

Proofs come first where the idea is new, because a failure there changes the design.
Formalizing known results can wait. The compiler is built from the core outward: the back
end first, from a textual form of the typed core, then the front end down to that core, then
the features that need both. One item is worked on at a time, in this order.

### Proven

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

### Next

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
- [ ] **7a. Proof: buffers in the core.** Buffer paths (`π[*]`, the parts `π⟨L⟩` and
  `π⟨R⟩`), a split that kills the earlier parts of the same place, writes through parts that
  reach the parent's elements, and returned sums of references matched at once. This connects
  the split theorem to core paths. Done (`Iona/Buffer/Live`): under the kill rules, live parts
  form a tree, so two live parts are nested or separate; a write through a part is seen only
  through parts nested with it, which the kill rule reaches; and writes through parts that are
  not nested commute. Also done (`Iona/Buffer/CoreSound`): the rules as commands of a small
  language of integer buffers, with split, element access, resize and a pending sum of a
  reference that must be matched at once, sound against a store. ~~Remaining: joining this to the
  core's paths and aliasing parameters, sums returned from calls, and elements that are not
  integers.~~ Also done: owned elements (`Buffer/Owned`), and aliasing parameters, writes inside
  a value, sequences and references returned from calls (`Buffer/Alias`). Remaining: joining
  these to the core's paths, to each other and to the split-part rules of `Live`; declared
  effects covering a callee's writes; the match-at-once rule; moves and drops with references.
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
- [ ] **10f. Build: closures and speculation,** in the core, `Own` and the back end. They come
  after item 10 so that they are built once. A closure is either reusable, capturing only
  references and copyable values, or one-shot, which may own what it captures. Its function
  type records the call kind, with room for further kinds, and a reusable closure is accepted
  where a one-shot one is expected. One-shot owning captures are modelled in
`Iona/Closure/OneShot`: creation moves the captures and invocation is a call. Item 3 lets the
program choose a closure's reference arguments, so it does not cover a function that receives a
closure whose captures it cannot see. There the captured origins must be hidden parameter roots
of the receiving function, which may alias its other parameters, so that the alias kill applies.
That is the many-parameter form of item P1a and is not proven; capability-aware copy and drop of
closures is not modelled either. What such a function may assume is the closure's
[capture kind](#typing-judgment). The many-parameter form is proven first, for hidden roots that
may alias, and a *view* closure's call is shown to kill nothing (item 4: reads do not kill). Proven
(`Iona/Closure/HiddenRoots`, `ViewCall`): the alias kill holds over any number of roots, hidden
ones included, and a call whose declaration writes nothing kills nothing. A call that writes an
argument aliasing a view capture does kill it (`viewCall_typed`), which corrected the typing
judgment. Not proven: calls with more than two reference arguments.
- [x] **10g. Build: pattern compilation.** ~~Nested patterns, catch-all arms and constructor or
  literal patterns in `let` compile to single-level matches, without duplicating arm bodies.
  Today the reader and `Own` accept them and lowering reports them as not supported.~~
  Nested patterns, catch-all arms and constructor or literal patterns in `let` compile without
  duplicating an arm's body. A match that is not a single switch on tags or integers is tried
  arm by arm in source order: each arm's test selects on tags and integers only, and the arm's
  binders are bound after it is selected, in the match's mode. A `let` with a constructor pattern
  needs a type with one constructor; any other refutable `let` pattern is a user diagnostic. A
  match whose arms do not cover every value is the diagnostic `non-exhaustive-match`, decided once
  when the body is read; ~~a pattern nested past 256 levels, or a check over its budget, is
  `match-too-complex`, and a catch-all arm fixes both.~~ A pattern nested past 256 levels is
  `match-too-complex` whether or not its match has a catch-all arm; a catch-all arm fixes only a
  check over its budget.
- [x] **10h. Build: finish the first-order back end.** What items 10 and 10g left open.
  - ~~*`Unit` is found by its name*~~ Done. `Unit` and `Bool`, which was also found by name, are
    marked `lang` in the prelude, and the reader resolves them once into a table on `Program`.
    Other library types go through the same table when they arrive.
  - ~~*Operator semantics are written in more than one place*~~ Done: `iona-bc` defines what each
    operator computes and the VM calls it. The emitter does not fold constants, contrary to what
    this item first said, so there was no third copy.
  - ~~*The parallel move is quadratic*~~ Done.
  - ~~*Deep trees exhaust the VM stack.*~~ Done. The glue walks each recursive group with a loop
    and keeps an explicit worklist of pending subtrees in heap cells, so its frames are constant
    for every shape ([generated glue](iona-implementation.md#heap-layout-and-generated-glue)). A
    drop of a branching structure allocates worklist cells, so it can stop with heap-exhausted.
  - ~~*A stale slot pointer can go unnoticed.*~~ Done. A slot pointer carries its frame's
    serial, as a heap pointer carries its generation, and the serial changes on each frame
    entry and tail call ([Heap](iona-implementation.md#heap)).
  - ~~*Results are rendered from the SIR module's types.*~~ Done. The driver prints from the
    unit's type descriptors, as the [REPL](iona-implementation.md#grants-and-printing) does, so
    running a unit needs no SIR.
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
  [error unions](#types-and-paths) and their widening. `Own` then infers each use's mode from its
  position and binds temporaries for references ([Use modes](#use-modes)), where the test form
  wrote modes. From here, surface programs run end to end. With real programs to measure, check
  how often `Own` rejects a safe program through its two summaries: the origin cap (past eight
  roots, a write to any local kills every live reference) and recursion points (a write through a
  reference summarized there ends that reference too). Either one is made more precise if it
  rejects programs people write ([The origin cap](iona-implementation.md#the-origin-cap),
  [Recursive types in the trie](iona-implementation.md#recursive-types-in-the-trie)).
  - *`Int` operators* (`+ - * / %` and the comparisons) are built in here, so that programs can
    be written before traits exist. Item 15's operator trait families replace them.
  - *Benchmarks.* End-to-end compiler benchmarks over surface programs (source to result, and
    each stage), with the linear-scaling check. Runtime benchmarks of the VM (time, and memory:
    peak live bytes and allocations) over a few programs, each with a Python program of the same
    behavior written as idiomatic Python, not as a transliteration. Both sets grow as features
    land.
  - *First slice done:* `iona run` takes surface programs.
  - *Generics done:* type parameters on functions and data types, without bounds, monomorphized
    on SIR. A program may have at most 20000 generic instances. Left: type-parameter bounds
    (they need syntax and item 15), explicit type arguments on values, references as type
    arguments, and generic aliases.
  - *Tail-call drops are still super-linear* in three corner cases: a recursive group whose
    members tail-call many different functions of the group while holding many values;
    callees with reference parameters, which drop at each call site; and the placement of the
    shared blocks, which walks the block tree once per callee.
  - *Lending chains:* `Own` follows a chain of reference-returning calls once per link without
    memoizing, so a chain costs its length squared. The parser's nesting limit bounds it.
  - *Methods and pipes done:* `x.f` calls a method that takes only `self`. `edit self` on a
    temporary is allowed and the write is dropped with it.
  - *`Never`* ([rules](iona-implementation.md#rules-beyond-the-grammar)): the unconstrained
    type parameter. Built ([review notes](iona-review.md)).
  - *`?` on `Result` and error unions:* built. Temporaries pending at an exit are still
    released per exit (cost grows with the nesting depth, not the function).
  - *One type checker:* done. Left from it: the check of an `intrinsic` declaration against the
    table runs for textual programs only; it should cover the standard library too.
  - *Later, in the optimizer:* where a copy of a large value is only read, pass a reference
    or share a boxed value instead. It changes no program's meaning, and is worth doing once
    the runtime benchmarks show copies that cost something.
- [x] **14a. Build: a test runner** for the grammar's `test` declarations and `tests` blocks
  (`iona test`). It comes early: it helps debug programs written in the language, and the
  standard library will need it.
- **Audit 4 findings are fixed.** Seen while fixing them: the index-id macro and two small
  printing helpers are written twice, and resolve and core each check the shape of a lang item,
  by different rules.

- **Open from audit 5:**
  - widening emits one function per pair of unions, so many distinct pairs cost more than
    linear;
  - ~~the test runner finds tests and verdicts by name;~~
  - SIR lowering works out again what inference widened;
  - ~~the random test harness compiles each program twice.~~

- **Open from audit 6:**
  - a long supertrait chain and a type with many implementations both cost quadratic time;
  - MIR decides twice which intrinsic view arguments are read at the call;
  - the test outcome's constructor tags are copied into the runner, and printability is decided
    in two places;
  - `Self` is found by its text, and is parameter 0 by convention;
  - the benchmark copies the driver's pipeline order.

- **Open from audit 7:**
  - ~~a trait method's effect row is not the union of its implementations' rows~~ (a trait
    method's declared row is now its contract);
  - "this type holds a reference" is decided in both Own and SIR, and Own recomputes it at each use;
  - "a local's declared type without its reference" is worked out in several places;
  - a call through a trait takes every implementation's contract, not the receiver's own. Planned,
    with no new annotations: a known receiver type uses its implementation's inferred contract; a
    call through a bound takes the worst case the signature allows (a `view` parameter is not
    written, an `edit` one may be rewritten, a returned reference may point into any parameter
    that can hold it). If that proves too strict, a generic function's summary can record "what
    `T`'s method does" for its callers to fill in.

- **Open from the reference-rule review:**
  - missing because the feature is missing: strict owners, split parts, closures' captures, task
    boundaries;
  - MIR works out a buffer's element type again;
  - checking a call scans every earlier write for each argument, and clones the callee's contract.

- **Open from audit 8:**
  - ~~a trait method with I implementations called at C sites costs O(I × C) in Own;~~
  - the effect check is quadratic in labels per call;
  - projection normalization is written three times (core, inference, monomorphization), and a
    buffer's element type twice (~~Own, MIR~~ Own before monomorphization, SIR after);
  - two test files call the checker directly, which pins the reporting phase;
  - ~~an owned `Slice[T]` is accepted in a parameter, an associated type and a field.~~ A return
    type is still not checked.

- [ ] **15. Build: traits and monomorphization.** The [solver](iona-implementation.md#traits),
  bounds and `where` clauses, associated types,
  [higher-kinded types and GATs](iona-implementation.md#higher-kinded-types-and-gats), trait
  methods with a dot, the operator trait families and
  [arithmetic modes](iona-implementation.md#arithmetic-modes), `derives` through the generic shape
  of a data type ([Deriving](iona-implementation.md#what-the-compiler-provides)), and generic code
  instantiated by monomorphization.
  - *First slice done:* traits with methods, implementations for data types, coherence and the
    orphan rule, `where` bounds, evidence chosen once by inference and substituted by
    monomorphization.
  - *Second slice done:* generic implementations, supertraits, default method bodies; calls with
    bounds are tail calls. Left: associated types, trait type parameters, operator traits,
    `derives`.
  - *Third slice done:* operator traits (`Eq`, `Ord`, `Add` and the rest), in `wrap` mode only.
  - *Fourth slice done:* associated types of kind `Type`. Left: trait type parameters, bounds on
    projections, projections in data fields, ~~running generic code that uses one,~~ matching on
    a value of projection type in generic code, `derives`.
- [ ] **15a. Build: buffers,** and on them `Vec`, strings and string literals
  ([Data representation](iona-implementation.md#data-representation)). The proof (7a) is
  finished first.
  - *Index syntax:* `v[i]` desugars to `v.get i`, so it gives an `Option`. A `[` after a local
    is an index; after a field, the receiver's type decides between an index and type arguments.
  - *First slice done:* owned `Buf[T]` in `std.internals.buffers`: create, push, pop, length,
    capacity, grow, delete and drop. Left: ~~element reads (needs references in returned sums),~~
    slices, `Frozen`, `Vec`, strings, index syntax.
  - *Second slice done:* element reads (`buf_at`, `buf_at_edit`) through references in returned
    sums, matched at once, including forwarding accessors. References as type arguments exist
    only there. Left: the rest of the list above but element reads.
  - *Third slice done:* `Vec[T]` in `std.vec` as library code, and `v[i]` for `v.get i`. Left:
    slices, `Frozen`, strings.
  - *Fourth slice done:* `Slice[T]` without split: borrow, length, element reads, swap, copy.
    Left: split (needs tuples), `Frozen`, strings.
  - *Fifth slice done:* `Frozen[T]`: `freeze` and `frozen_slice`. Left: `freeze` accepts an
    element type that is not plain (the checker should reject it), split, strings.
  - *`Byte` done:* the primitive, one byte per buffer element, and `bytes_compare`. A literal
    is a `Byte` only where the expected type is already known. Left: conversions to and from
    `Int`, `String`, `Bytes`, string literals.
  - *Strings done:* `String` and `Bytes` in `std.string`, literals, length, byte at an index,
    compare, concatenation, printing. `opaque` now hides fields. Left: the constant pool (a
    literal is built at run time), substrings, literal patterns, `String` in the prelude.
    `Eq`, `Ord` and `Add` are done.
  - *Open compiler bug:* in `std/string.iona`, writing `Add::add` as the tail call
    `self.concat other` fails MIR verification (`slot-escape`: a tail call passes a pointer into
    the function's own slots) in every program that imports `std.string`. It is written with a
    `let` for now. A small user program with the same shape did not reproduce it.
- [ ] **16. Build: effects and resources.** Effect rows, `!!` inferred per strongly connected
  component, and containment of each inferred row in the declared one. `resource` declarations,
  index domains through `Index` with their literals parsed at compile time, `commute`, and grants
  read from the [manifest](iona-implementation.md#manifest-and-grants) and checked at load.
  - *First slice done:* effect rows, `!!` inferred per component, containment. Left: resource
    declarations (so labels can't be written in source yet), an implementation's row checked
    against its trait method's, rows of function values and generic calls, the rest of 16.
  - *Second slice done:* `resource` declarations, operations called as `resource.op args`, and a
    trait method's row as its contract. Running a resource call reports not-supported-yet. Left:
    index domains, `commute`, grants and the manifest, rows of function values.
- [ ] **17. Build: termination.** The [size-change check](iona-implementation.md#termination) per
  strongly connected component, with size contracts, and productivity of processes. Until it
  runs, totality is assumed rather than checked.
  - *First slice done, switched off:* the size-change check for structural descent
    (`terminate::ENFORCED`). It flags 29 of 220 programs, mostly `Int` countdowns, which need the
    `int_pred` measure; also a merge that shrinks either argument, and growth up to a capacity.
- [ ] **17a. Build: the optimizer** ([proposed design](iona-optimizer.md), awaiting approval). A framework and registry for passes over
  [MIR](iona-implementation.md#mir): each pass declares what it needs and preserves, passes are
  switched on by level and by name, and each is verified after it runs and benchmarked. Then the
  basic passes: constant folding and propagation, dead code elimination, common subexpression
  elimination, inlining, and loop-invariant code motion. Loops are tail recursion, so self tail
  calls become loop headers first. A call may be removed or moved only when its effects (16) and
  termination (17) show that this is unobservable. No pass may break the constant-time or
  erasure guarantees of secret values (27).
  - *Found by the design pass, and fixed:* scalar locals had stack slots and drop flags, and
    dumped MIR did not parse back.
  - *Design pass first: optimization hints,* something like `@hint[…]`, telling the optimizer
    what not to do (`NoOptimize`, `BlackBox`) or what to favor (`OptimizeForSpeed`,
    `OptimizeForSize`, `BranchUncommon`). The list and the syntax are to be designed.
- [ ] **18. Build: sessions and tasks,** from the literature. Session declarations, `Chan` and
  the session intrinsics ([Sessions and tasks](iona-implementation.md#sessions-and-tasks)).
  Channels carry values by move or copy, never references. Lending is a protocol that sends a
  value and receives it back, and it must say what a crashed borrower loses. A stopped task
  tree's memory is reclaimed by marking from the surviving roots through the layouts' pointer
  maps ([Stops](iona-implementation.md#stops)). The unit already carries the maps.
- [ ] **19. Build: packages, interfaces and incremental compilation.** Modules checked against
  their dependencies' interfaces ([architecture rule 8](iona-architecture.md#rules)),
  [parallel](iona-implementation.md#parallel-compilation) and
  [incremental](iona-implementation.md#incremental-compilation) compilation, and several
  packages with their own manifests.
- [ ] **20. Build: automatic parallelism.** Scheduling of commuting subterms, including parts
  of a split buffer, on the [per-task heaps](iona-implementation.md#heap).
- [ ] **21. Build: permissions, grants and auditing.** A dependency reaches files, the network
  or the environment only if it is granted, and what was granted can be audited. This is the
  base of the supply-chain story.
- [ ] **22. Build: developer tools.** A formatter, a language server, documentation
  generation, stack traces and source maps, a debugger and a profiler.
- [ ] **23. Build: a foreign function interface.** The compiler cannot verify what a
  foreign call does, so it is typed with the top effect, all effects, as an upper bound.
  Granting it (21) grants everything, and an audit says so. Open: whether a declaration may
  claim a narrower effect, which the audit would then list as trusted, not checked.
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

### After 27, order not decided

- Native code, with our own lowering from MIR to assembly
  ([back ends](iona-architecture.md#back-ends)).
- Advanced optimization: peephole passes, the passes of LLVM and GCC that benchmarks justify,
  profile-guided and link-time optimization.
- Better memory and code generation: precise reference counting (Perceus or similar), automatic
  arenas, optimized register allocation, better heap layouts.
- The [REPL](iona-implementation.md#repl).
- Running a program across a network
  ([remote peers](iona-implementation.md#remote-peers)).
- Matrices and tensors in the library, with automatic GPU parallelism.
- Compile time and compiler memory, parallel compilation included.
- A fast regular-expression library.
- Standard file formats: plain text, CSV and TSV, a SQLite driver, a standard log format.

### Later formalization

Standard results, or extensions of what is proven, to formalize once the compiler
exists.

- [ ] **Effects, categorically.** An older Iona repository (the last before IsoRev) has a
  categorical semantics of ROI effects. Bring it in, with the foreign call as the top effect.
- [ ] **Early exit in the main development.** `Iona/Exit/EarlyExit.lean` proves, over a
  reduced calculus of owned values, that a labelled block and `exit` leave early and drop each
  value once. References, calls and speculation are not covered.
- [ ] **Recursion.** A function table with each body checked once, recursive calls and
  any number of parameters.
- [ ] **P3 Linear soundness.** Every strict owner is consumed exactly once, and no
  reference outlives its root.
- [ ] **P5 Speculation.** Restoring the written and consumed paths returns the entry
  store on those paths and leaves the rest unchanged.
- [ ] **P6 Sessions.** Fidelity and deadlock freedom for tree topologies (CP/GV
  results), with buffered sends; that operations on distinct endpoints of one task commute;
  then exceptional asynchronous sessions.
- [ ] Generics, stored references, counted objects.
- [ ] **Termination.** Soundness of the size-change check with size contracts, and
  productivity of processes on iterative sessions.
