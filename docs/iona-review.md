# For the owner to review

Choices made where the docs were silent. Say if any is wrong.

## Temporaries and references

- A `let` of a view parameter's place copies it, and the new local has the owned type, so
  returning it as a view is `reference-escapes`.
- A match binder is a reference only when the match is on a place. Matching any other expression
  moves it.
- `reference-escapes` names the local whose value a temporary holds, and otherwise says
  "a temporary value".

## `Never`

- "Could still be determined later" means: a call or a field read is still waiting for a type.
  Then nothing is defaulted.
- Only type arguments of constructors, generic calls and constructor patterns are defaulted. An
  unconstrained plain binding still asks for an annotation.
- `Never` is plain (it can be copied and dropped), like any type with no fields.
- **Question:** `match x { }` on a `Never` does not parse, because the grammar wants one arm.
  `match x { _ -> … }` works. Should an empty match be allowed? I recommend yes.
- **To do with traits (15):** a parameter with bounds must not default.

## Smaller

- Dumped MIR writes a name that is not a bare identifier in double quotes.
- Desugar words record-field mistakes the same way for literals and patterns: "field `x` is named
  twice", "the field `x` is not named".

## Early exit and `?`

- The core leaves early by a labelled block and `exit`, proven only for owned values (no
  references, calls or speculation).
- **Question, needed before `speculate` is built:** does a `?` that fails inside `speculate`
  abandon the speculation (restore, then take the error arm) or return from the function and
  keep the writes? I recommend the first.
- `?` works on `Result` only. **Question:** should it work on `Option` too? I recommend yes,
  returning `None`, only in a function that returns an `Option`.
- At the block that exits leave through, the SIR verifier now joins only the result. Drops after
  it are guarded, so this cannot free twice, but the verifier checks less there than before.

## Error unions

- A union may be written only as `Result`'s error type, a parameter type or a result type. In a
  field, a type argument or an alias it is refused.
- `?` widens into any union that has all the members. An ordinary argument does not: a member
  widens only when a constructor is written there.
- A union written inside a union with parentheses is refused, not flattened, and generic members
  are not supported yet.

## Test runner

- `iona test` runs the tests of the named file only, not of the modules it imports.
- A failed, stopped or leaking test gives exit code 1, as does a compile error. A stop does not
  prevent the other tests from running.
- Comparisons take `Int` only for now, so there is no value that cannot be shown.
- The standard library has no tests yet: it has no list or `len` to write them on.
- **For later:** if constructor tags in unions were unique across the program, widening would
  cost nothing and need no code. It trades against separate compilation (item 19).

## Traits

- A type with an inherent method and a trait method of the same name is an error
  (`ambiguous-method`); neither silently wins.
- Before monomorphization the SIR verifier does not check the argument types of a call through a
  bound; it checks them afterwards.
- A generic implementation must be for a data type applied to distinct parameters.

## Operators

- Method names are `Eq.eq`, `Ord.lt`, `Ord.le`, `Add.add`, `Sub.sub`, `Mul.mul`, `Div.div`,
  `Rem.rem`, `Neg.neg`. `!=`, `>` and `>=` are negations of `eq`, `le` and `lt`, so a user type
  whose order is not total gets surprising `>`. `Ord` does not require `Eq`.
- Comparisons take `view Self`; arithmetic takes `Self` by value.
- `Bool` has no `==` yet.
- Since `Int` now has a method `add`, `x |> add 7` means `Int`'s `add` even if a function `add`
  is in scope (methods come first).


## Buffers and aliasing (soundness gap in the spec, fixed)

The alias kill covered only types inside sum payloads. With `f (a : edit Buf[Int]) (b : edit
Buf[Int])` called on one buffer twice, a slice taken through `a` survived a grow through `b` and
read freed memory. I extended the rule to the contents of `Buf` and `Frozen` (struck-through text
in both docs). It is conservative: in such a function, resizing one buffer also kills element
references under every parameter that may alias it, so such code needs `disjoint`.

A second hole in the same area, also fixed: `buf_slice` borrowed at the buffer's own path, and a
resize kills only what is strictly below it, so a slice survived `buf_grow`. Slices now borrow at
a step below the buffer (`π⟨⟩`).

**Question: is the buffer proof enough to start buffers (15a)?** Still unproven: the join to the
core's paths and to the split-part rules, that declared effects cover a callee's writes, and the
match-at-once rule. I have not started 15a.

## Effects (first slice)

- No annotation means an empty row; `!!` on a function without a body is an error.
- An index is compared by equality only; an absent index covers every index, `resource.*` every op.
- The diagnostic points at the first call that brings in the undeclared label.

## Element reads

Probing found three faults, fixed before merging: a compiler crash on joining a reference with an
owned value, and two use-after-frees from whole-element writes under a reference into the element. The matrix in
`crates/iona/tests/element_kills.rs` crosses each kind of invalidation with each way of holding a
reference. Since the proofs do not model the match-at-once step, this is where I would look next.

## Vec and index syntax

- A bracket that starts with an uppercase name or `{`, or has a comma, is read as type arguments;
  otherwise it is an index. So `v[Foo]` with a constructor is not an index. This departs from the
  roadmap's "after a field, the receiver's type decides", because the parser chooses from tokens.
- `push` kills element references even when the vector does not grow.
- A fifth soundness bug, older than Vec: generic accessors typed references with their declared
  `T`, so kills missed them. 70 of 360 matrix cells failed before the fix.

## Audit 7 (references)

Two more holes, both fixed: a call through a trait had no contract, so it appeared to read, write
and return nothing. It now takes the union of all implementations' contracts, which is sound but
means one implementation that pops a buffer makes every call through the trait count as a write.
The docs don't say what a trait method declares about references; you may want signatures to
state it, as they do effects, and implementations checked against that.

## Effects (second slice)

- A resource operation is called as `resource.op args`; the docs give no call syntax.
- A call of an indexed operation performs the unindexed label, so `file.read["x"]` doesn't cover it.
- An implementation may declare a wider row than its trait if what it performs fits both.
- A trait method with no annotation promises an empty row; `!!` on one is not supported.

## Decision needed: turning on the termination check

It is built and off. Turned on today it rejects all seven benchmarks, `Vec.push` and about twenty
test programs, nearly all `Int` countdowns. The docs' `int_pred` measure would cover most;
`merge` (either argument shrinks) and `Vec.push` (grows towards a capacity) would still fail, and
the docs give no way to mark a function as not proven to terminate. Questions: add `int_pred`
(it is visible in how people write countdowns), and what should the escape hatch be? The
diagnostic code `unproven-termination` is my placeholder.

## Reference-rule review

Each reference rule in the docs was matched to its place in the checker. Five defects were fixed:
buffers nested inside buffer elements escaped the alias kill; a trait call ignored an
implementation's `disjoint`; a match arm's reference was killed by other arms (too strict); an
early exit could return a reference to a local; and records holding references were not seen.
Rules with nothing to check yet: strict owners, split parts, closures, `send`/`spawn`. The docs
also describe `Slice` and `Frozen`, which don't exist yet.

## Slices

- The edit forms are `buf_slice_edit` and `slice_at_edit`: the docs' `ref[m]` can't be written.
- A function can't return a slice, even of its own parameter: the slice header lives in the
  caller's frame. This will matter for library accessors.
- `Slice` is "owned" in the capability table where the docs say "none", so `let c = s` is refused.
- A slice parameter survived an overwrite through an aliasing parameter (use-after-free), found
  by probing and fixed. The elements were already covered; the slice type itself was not.

## Associated types

- `S.Item` finds its trait from `S`'s bounds; projection chains are cut off at depth 64.
- `type Item = view X` is refused.

## Frozen buffers

`freeze` and `frozen_slice` in `std.internals.buffers`. The checker treats `Frozen[T]` as
copyable and a copy shares the elements. One departure: `freeze` does not yet require a plain
element type.

**Decided:** `freeze` and `Frozen` stay importable from `std.internals.buffers`, as tools for
low-level library code. `String` and `Bytes` do not expose them.

## Byte

`Byte` is built, declared in `std.internals.buffers` (not the prelude). Open:

- **No conversion between `Int` and `Byte`, and no `Byte` equality or arithmetic.** The spec
  gives no signatures. Recommendation: `byte_to_int`, and an `int_to_byte` that returns
  `Option[Byte]`.
- **Literals.** `let d : Byte = 200` works, but `buf_push b 200` on a `Buf[Byte]` is a type
  mismatch, because the expected type is not yet known there. Fixing this means deferring the
  type of a literal in inference.
- `bytes_compare` returns -1, 0 or 1; the spec says only `Int`.

## Strings

`String` and `Bytes` are library types in `std.string`. Departures and open points:

- **Literals are built at run time** by buffer pushes, not as pinned constants in the constant
  pool as the spec has it.
- **`String` is not in the prelude**, so naming the type needs `import std.string with String`.
  Literals need no import. Importing it from the prelude loads the buffer intrinsics into every
  program, which the verifier that runs before monomorphisation cannot yet check.
- **No `==`, `<` or `+` on strings** yet: the trait implementations are not written.
- A frozen buffer in `main`'s result prints as `<frozen>`.
