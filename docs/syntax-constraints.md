# What the semantics require of the surface syntax

For the syntax design (roadmap item 14). It lists constraints, not choices: no token, keyword
or layout is proposed here. The [specification](iona-semantics.md) says Iona keeps the
functional syntax of the first Iona; where that syntax conflicts with a constraint below, the
constraint needs a decision.

**The aim: ownership is as close to invisible as it can be.** A program that never breaks a
rule should read like an ordinary functional program.

## What a user should never have to write

| Fact | Who decides it | Consequence for syntax |
| --- | --- | --- |
| Move, copy, view or edit at a use | Own | Uses are bare names. No sigils. |
| How a `match` takes its scrutinee | Own, from what the arms do with the binders | One `match` form. |
| Drops | Own | No `drop` statement. |
| Lifetimes | nobody: references carry paths, found by Own | No lifetime names anywhere. |
| Which locals a returned reference comes from | Own | No annotation on a private function. |

The textual test form writes all of the first two, so **the surface language needs a rule the
test form does not: how a use mode is inferred.** It must be predictable enough that a user
can tell why a later use is an error, and decidable without looking at later code more than
once.

### How a use mode is inferred

**Decided.** A use's mode follows from where it appears and from its type. Own decides it, and
it never depends on later code.

- **Where a reference is expected,** the use is a view. If the reference may be written, the
  use is an edit. A reference is expected for an argument to a reference parameter, a receiver
  taken by reference, the target of an assignment, and a path beneath one of these.
- **Where a value is expected,** a plain type is copied and an owned type is moved. A value is
  expected for an argument to a value parameter, a constructor field, a result, and the
  initializer of a `let`.
- **A `match` on a place** takes it by move if an arm moves an owned binder. Otherwise it takes
  it by edit if an arm writes through a binder, and otherwise by view. A match on any other
  expression moves it. The binders' uses follow the two rules above, so this needs one scan of
  the arms.
- **A `let` never borrows a place.** A local holds a reference only when it is bound to a call
  that returns one, or to a binder of a by-reference match.
- **There is no last-use rule.** Moving a plain value instead of copying it changes nothing a
  program can observe. For a counted type, the optimizer turns a copy at a last use into a move
  from ownership facts Own already decided.

So a later use of a moved value is `use-after-move` at that use. The message points at the move
and says why it moved (for example, "`f` takes it by value"). To keep a value, pass it where a
reference is expected or copy it explicitly.

## What a user may have to write

| Fact | When | Open question |
| --- | --- | --- |
| That a parameter is a reference, and whether it may be written | Public signatures, at least. An interface is checked without the body. | Whether private functions infer it. |
| `disjoint` between two reference parameters | When the body needs it | Inferred separateness (open in the specification) would remove most of these. Not inferred in the first version; closures use [capture kinds](iona-semantics.md#decisions) instead. |
| Effect rows, including host labels and their arguments (`net.send["host"]`) | Public functions | The notation, and row variables for effect polymorphism. |
| That a closure may be called once | Function types that accept one | Creation infers it from the captures. |
| Size contracts ("the result is smaller") | When termination needs it across a call | Whether these can always be inferred within a module. |

## Forms the syntax must have

- **Data declarations**: sums and records, recursive. No reference can be a field.
- **`match`** with nested patterns, literals, catch-all arms, and exhaustiveness.
  `let` takes a pattern only when it cannot fail.
- **Matching a call directly.** A returned sum of references (`Option` of a reference, from a
  total access) must be matched at once. It cannot be bound, stored, passed or captured. The
  natural way to write `match v.get(i)` must therefore be the only way, and `let x = v.get(i)`
  must give an error that says what to write instead.
- **`speculate`**, whose result is also matched at once.
- **Closures**, capturing without a capture list.
- **Sessions**: types `!T.S`, `?T.S`, internal and external choice, recursion and end;
  `spawn`; choice labels that are enum constructors.
- **Traits and generics**: bounds, associated types, higher-kinded parameters, `where`
  clauses ([implementation reference](iona-implementation.md#traits)).

## Order and structure

- **Evaluation is left to right**, and ownership errors depend on it. Named or reordered
  arguments, pipelines and operators must not evaluate in an order different from the one the
  reader sees.
- **Desugaring never copies a subtree** (architecture rule 3). Sugar that mentions an
  expression twice must bind it once.
- **One forward pass parses it.** A construct whose children are read differently from a plain
  expression opens with a token the parser sees first
  ([parse tree](iona-implementation.md#parse-tree)).
- **Data before functions** (`xs |> map f`, or method syntax) lets one-pass inference know a
  lambda parameter's type without an annotation.

## Errors need something to point at

Diagnostics point at source ("moved here", "borrowed here", "written here"), and most of the
events are implicit: a borrow, a copy, a drop at the end of an arm or scope. Every construct
that can cause one needs a span a user will recognize: at least the name used, the call, the
arm, and the closing point of a scope. Wording for implicit events is part of the syntax
design, since a user who never wrote "drop" must understand a message about one.

## Questions to settle first

1. ~~How use modes are inferred.~~ Decided: [position and type](#how-a-use-mode-is-inferred).
2. ~~Whether separateness is inferred.~~ Decided: not in the first version. `disjoint` is
   written where a body needs it, and closures carry a
   [capture kind](iona-semantics.md#decisions). Inferring it later only accepts more programs.
3. ~~Whether recursive values can be copied implicitly.~~ Decided: no. They are owned, and a
   deep copy is an explicit call ([decisions](iona-semantics.md#decisions)).
4. Whether record fields are mutable in the surface language, which buffers will bear on.
