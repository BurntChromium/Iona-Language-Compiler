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
  whose type sits inside a sum payload of τ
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
parameter roots that may alias the function's own reference parameters, so calling a *view* closure adds no writes of its own, but the call still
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

The roadmap of proofs and build stages lives in [iona-roadmap.md](iona-roadmap.md).
