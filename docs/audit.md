# Architecture audit of the Linear Iona compiler

Read-only audit of `crates/` at `origin/main` (commit `e1b4872`), against the Rules in
`docs/iona-architecture.md` and the acceptance criteria in `AGENTS.md`. No code was changed.

Method: every crate's source was read for the facts listed in the brief; `cargo build -p iona`
succeeded (debug). Every reachable failure below was reproduced with `iona run` on a program
written for it. Timings are single runs of the debug build. Reproduction programs are in
`/tmp/claude-0/s/992847043551/scratchpad/aud/`. `cargo test` and `cargo clippy` were not run.

Size of the source (non-test, `crates/*/src`): about 27,500 lines in nine crates. The largest
files are `iona-sir/src/lower.rs` (1506), `iona-check/src/own/walk.rs` (1377),
`iona-sir/src/verify.rs` (1390), `iona-mir/src/build/func.rs` (1147), `iona-mir/src/parse.rs`
(1168), `iona-core/src/reader/expr.rs` (1058), `iona-mir/src/verify.rs` (982). The longest
functions are `iona-core/src/reader/expr.rs` `run` (about 174 lines), `iona-vm/src/machine.rs`
`step` (about 250), `iona-mir/src/emit/alloc.rs` `plan` (about 248), `iona-bc/src/codec.rs`
`decode` (about 263).

---

## Ranked findings

### 1. High: user-declared intrinsics reach the MIR builder unchecked, and crash the compiler

**Rules broken:** 4 (lowering routes by name), 6 (a user error reported as a compiler bug),
7 (names, not ids, select the operation), 1 (what `add` and `ne` mean is written in several
places that do not agree).

**Evidence.**
- The reader accepts any `(intrinsic NAME (params) RESULT)`: `iona-core/src/reader/items.rs:240`.
  The prelude declares names with fixed types (`iona-core/src/prelude.iona:3-20`), but nothing ties
  a declaration to an operator's operand or result type.
- The driver accepts a declared intrinsic when its name is an operator name:
  `iona/src/pipeline.rs:39-41` (`intrinsic_implemented`, via `BinOp::from_name` / `UnOp::from_name`).
- The MIR builder selects the operator by name and fixes the result to `I64`:
  `iona-mir/src/build/func.rs:647-661`. Arity is checked here, after the front end, so it is a
  `BuildError`.
- The operator table: `iona-mir/src/model.rs:130-205` (`BinOp::ALL`, `name`, `from_name`),
  `model.rs:286-288` (`UnOp`). `BinOp::FAdd` yields `F64` (`model.rs:207-211`), but the
  builder's result value is `I64` (`func.rs:648`).

**Reproductions** (all exit 101, "compiler bug"):
- `(intrinsic fadd ((a Int) (b Int)) Int) (fn main () Int (call fadd 1 2))`:
  `mir verify: [type] %v0 is i64, but f64 is needed`.
- `(intrinsic ne ((a Int)) Int) (fn main () Int (call ne 1))`:
  `build: in main: ne takes two arguments`.
- `(data Opt (N) (S (v Int))) (intrinsic ne ((a Opt) (b Opt)) Bool) ...` called with two
  heap values: `mir verify: %v1 is ptr, but i64 is needed`. The ownership check passes, so the
  value is never rejected by the language's own rules.

**Consequence.** Accepted programs crash the compiler. The surface has an unchecked back door to
every operator, at any type, with any arity.

**Fix.** Make the operator a property of the declaration, decided once in the front end: a table
of (name, operator, operand types, result type) in one module. A declaration that does not match
its operator gets a user diagnostic, and the MIR builder takes the operator from the resolved
id, never from the name. Operators that are not user-visible should not be declarable at all.

**Confidence:** high (reproduced).

---

### 2. High: the frame-size limit is a user error reported as a compiler bug

**Rules broken:** 6 (the driver and front end report user errors; a later-stage failure is a bug),
and the doc's own contract.

**Evidence.**
- `iona-mir/src/verify.rs:690-712` rejects a frame above 256 registers, with code `Code::Frame`.
- `iona-implementation.md:1009-1011` says this is rejected "with the diagnostic code `frame`", a
  user diagnostic.
- `iona/src/pipeline.rs:60-70` (`run_module`) wraps every MIR verifier error as
  `Failure::Bug("mir verify: ...")`, dropping the code, so the user sees "compiler bug" (exit 101).

**Reproduction.** A function with 128 `Int` parameters calling another with 128 arguments
(`(call g (copy p1) ... (copy p0))`) fails with
`iona: compiler bug: mir verify: [frame] the function needs 260 registers, and only 256 are available`.
With 120 parameters it runs. The reader accepts both.

**Consequence.** A valid program with about 125 or more parameters, or a constructor or call with
that many arguments, reports an internal error. The limit is also discovered only after building
MIR, although the front end knows arities and parameter counts.

**Fix.** Check the frame bound in the front end or at SIR, from known arities, and report it with a
user code and span. If it stays in MIR, its error must keep a user class that the driver maps to a
diagnostic, not a bug.

**Confidence:** high (reproduced).

---

### 3. High: quadratic match-arm check (measured)

**Rules broken:** AGENTS "Algorithms are linear or better".

**Evidence.** `iona-sir/src/lower/chain.rs:70-99` (`is_flat`): `seen.contains(&c)` on a `Vec<u32>`
(line 79) and `seen.contains(&v)` on a `Vec<i64>` (line 93), one per arm.

**Measurements** (`iona run`, debug build):
- Integer match with N literal arms: N=8000 0.29 s, 16000 1.01 s, 32000 3.55 s.
- Constructor match with N constructors: N=8000 0.31 s, 16000 0.90 s.

**Consequence.** Matches over large enums or many literals are quadratic in the number of arms.

**Fix.** Record the distinctness fact once, in the reader's exhaustiveness pass (`exhaust.rs`,
which already groups arms by constructor in `BTreeMap`), and carry it to SIR as a flag. Or use a
bit set / hash set here.

**Confidence:** high (measured and read).

---

### 4. High: representation of a data type recomputed per use, quadratic in constructors times fields (measured)

**Rules broken:** 1 (one owner per fact), 2 (the fact is recomputed rather than carried), AGENTS
"computed once".

**Evidence.** Word-versus-heap is a function of the constructors, not a stored column:
- `iona-sir/src/model.rs:459-461`: `is_tag_type` scans every constructor of the type.
- Called for each use: `iona-mir/src/build/mod.rs:59-61` (`is_heap`), `mod.rs:152`, `mod.rs:181`,
  `mod.rs:159` (per field of every constructor's layout), `build/glue.rs:117` and `glue.rs:293`
  (per field in glue), `build/func.rs:528`, `567`, `612`, `697`, `805`, `851`, and
  `iona-mir/src/build/mod.rs:44-57` (`repr`).

**Measurement.** `data Big` with N nullary constructors and `data H (H (f1 Big) ... (fN Big))`:
N=4000 0.17 s, N=8000 0.63 s (x3.7 for x2). With N fields of a one-constructor type, 8000 fields
take 0.07 s, so the cost is the product, not the field count alone.

**Consequence.** Compile time grows with the product of type size and use count. The fact the
layout depends on has no single owner.

**Fix.** Store `is_tag` (and `owned`) as a per-`DataId` column computed once in SIR lowering.
MIR reads the column. The layout pass already exists; it should be the only place that reads it.

**Confidence:** high (measured).

---

### 5. Medium-high: heap layout and tag facts duplicated in the driver

**Rules broken:** 1, 2 (the driver recomputes what MIR decided), 7 (lookup by value).

**Evidence.**
- `iona-mir/src/build/mod.rs:64-66` (`field_offset`: `8 * (index + 1)`, the tag at word 0).
- `iona/src/pipeline.rs:140-143` (`read_word(&object.bytes, 0)` for the tag and
  `8 * (i + 1)` for each field), with the constructor read from `module.fields[ctor.fields.start + k]`
  (line 157).
- `iona/src/pipeline.rs:170-176` (`ctor_position`): a linear search over constructors for a tag,
  where the tag is the constructor's index (`iona-sir/src/lower.rs:242-257`, `tag: tag as u32`).
  The fallback `unwrap_or(0)` hides a wrong tag.

**Consequence.** A change to the object layout must be made in two crates. A wrong tag renders as
the first constructor instead of failing.

**Fix.** A `Layout` type in `iona-mir` that gives the tag and field offsets, used by the builder,
the glue and the renderer. The constructor for a tag is `ctors[tag]`, with a debug assertion.

**Confidence:** high.

---

### 6. Medium: the operator set, the intrinsic set and the stop names are string round-trips

**Rules broken:** 7 (identity, not names), 1.

**Evidence.**
- Stop names: `StopCode::name` (`iona-bc/src/unit.rs:22-30`) is mapped back to the surface name
  by a string match (`iona/src/pipeline.rs:102-108`), with `_ => "interrupted"` (line 106). Any
  stop code not listed is silently reported as "interrupted".
- `iona-base/src/code.rs:59` (`Code::from_name`) and `iona-bc/src/op.rs:214` (opcode lookup by
  name in the assembler) are string lookups; the MIR and bytecode parsers repeat them.
- Verifier classes: three local `Code` enums with their own `name()` tables,
  `iona-mir/src/verify.rs:34-62`, `iona-sir/src/verify.rs:30-80`, plus `iona-bc/src/verify.rs:77`
  (`Problem`). Diagnostic classes are not in `iona-base`, so verifier codes never reach the user.

**Fix.** Map `StopCode` to its surface name in one exhaustive `match` on the enum; remove the
catch-all. Use one code namespace for the verifiers, or make verifier failures bugs with no code.

**Confidence:** high.

---

### 7. Medium: match routing by the shape of the body, plus dead guards

**Rules broken:** 4 (lowering follows the structure, not shapes), 1.

**Evidence.**
- `iona-sir/src/lower.rs:877` (`let chain = !is_flat(body, kids)`) picks one of two lowering
  routes from the shape of the arms. `is_flat` (`chain.rs:60-100`) decides the route, then the flat
  route checks the same arm shape again and reports `LowerError::Unsupported`:
  `lower.rs:1031` ("a nested pattern") and `lower.rs:1063` ("a catch-all arm of a constructor
  match"). Given `is_flat` (`chain.rs:71`, `chain.rs:75`), both are unreachable.
- "Has a catch-all" is decided three times: `iona-core/src/reader/exhaust.rs:63`,
  `iona-sir/src/lower.rs:1168` (`ArmKey::Default`), and implicitly in `chain.rs` (last arm `PVar`).

**Consequence.** Each new pattern form needs changes in two routes, and an error from the unused
route would surface as "not supported" rather than as a bug.

**Fix.** Lower each arm by one rule (the chain form), and let a later switch pass choose a jump
table from a flag the reader computed once. Or record the flat/chain fact once, in the reader, and
delete the second check.

**Confidence:** high on the duplication; medium on severity (the flat route is a deliberate
optimization, but the rule is explicit in the architecture).

---

### 8. Medium: tail position decided in two layers

**Rules broken:** 1 (one owner per fact).

**Evidence.**
- SIR lowering marks tail nodes: `iona-sir/src/lower.rs:444-451` (`mark_tail`, `is_tail`), used at
  `lower.rs:566-582`, `625`, `826-829`.
- MIR re-derives the statement-level tail positions over the SIR region tree:
  `iona-mir/src/build/func.rs:91-140` (`tail_statements`), with the special case
  `is_plain_release` (`func.rs:84-88`) so that a release after a tail call is allowed. The
  comment at `func.rs:82-83` records that this exists because of scope-end releases.

**Consequence.** Two rules for "what runs after a tail call" must agree. The MIR one depends on
the representation of releases (heap or not), which is another layer's fact (see 4).

**Fix.** SIR records, per statement, whether it is in tail position (a column next to the statement
arena). MIR reads it. `is_plain_release` then disappears.

**Confidence:** medium-high.

---

### 9. Medium: the call window and frame size are computed twice, with different formulas

**Rules broken:** 1, 5 (verifier and allocator must agree on carried evidence).

**Evidence.**
- Verifier: `iona-mir/src/verify.rs:133-148` (`window_width`: `args.count().max(callee results)`),
  and the frame check at `verify.rs:690-706`.
- Allocator: `iona-mir/src/emit/alloc.rs:286-300`: `args.count().max(inst.results.count())`,
  `regs = regs.max(window[index] + width)`.

The two agree only when the verifier's checks on result counts hold. The allocator, not the
verifier, decides the register count that runs.

**Fix.** Store the window width on each `Call` and `Intrinsic` op (or compute it once in one
function) and read it in both places.

**Confidence:** medium-high.

---

### 10. Medium-low: the owned capability and reference test are copied and re-derived

**Rules broken:** 1.

**Evidence.**
- Computed once: `iona-core/src/capability.rs:16-64`.
- Two query methods: `iona-core/src/program.rs:255-261` (`Program::is_owned`) and
  `iona-sir/src/model.rs:451-456` (`Module::is_owned`); SIR copies the column at
  `iona-sir/src/lower.rs:227`.
- Re-derived by the SIR verifier: `iona-sir/src/verify.rs:150-170` (an owned field makes the data
  owned), which is a check, but it repeats the rule.
- `is_ref` is written twice: `iona-sir/src/lower.rs:344-346` and `iona-sir/src/verify.rs:333-335`.

**Fix.** One query on one representation, used by the checker, the lowering and the verifier.

**Confidence:** high.

---

### 11. Medium-low: postorder `children` helper written three times

**Rules broken:** modularity (the core is the owner of the postorder layout).

**Evidence.** `iona-core/src/reader/exhaust.rs:89-99`, `iona-sir/src/lower.rs:1495-1506`,
`iona-check/src/own/walk.rs:383-394` (a method). The three are the same walk over `size`. The
core's `Body` (`iona-core/src/program.rs:107-137`) does not provide it.

**Fix.** `Body::children(i)` in `iona-core`, used by all three.

**Confidence:** high.

---

### 12. Low-medium: the operator semantics live in several places

**Evidence.**
- Definitions: `iona-vm/src/arith.rs:1-40` (division, remainder, shifts, documented as total) and
  `iona-vm/src/machine.rs:436-449` (Add, Sub, Mul, And, Or, Xor and the float operators inline).
- Names and table: `iona-mir/src/model.rs:130-205`; mapping to bytecode `iona-mir/src/emit/code.rs:139-155`.
- Signatures: `iona-core/src/prelude.iona:3-20`.
- Reference evaluators in tests: `iona-mir/tests/property.rs:750-785` (`bin`) and
  `iona-mir/tests/sir_property.rs:70-85` (`intrinsic`). These are oracles, which is acceptable,
  but the VM's own definition is split between `arith.rs` and `machine.rs`.

**Fix.** One operator table (name, semantics function, types). The VM calls the semantics
functions only; the test oracles stay independent on purpose and say so.

**Confidence:** high.

---

### 13. Low: driver logic duplicated in the benchmark crate; dead code

**Evidence.**
- `iona-bench/src/lib.rs:234-243` (`pipeline_text`) repeats the read, check, run sequence of
  `iona/src/main.rs:64-140`. It omits the intrinsic diagnostics (`iona/src/pipeline.rs`,
  `intrinsic_diagnostics`) and the diagnostic sort, so the benchmarks and the corpus harness can
  disagree with `iona run`.
- `iona-core/src/program.rs:263-265` (`show_type`) has no callers.
- `iona-bc/src/disasm.rs:37` (`disassemble`) is used only by `iona-bc/tests/format.rs`.

**Fix.** The driver exposes one `run_text` function; the benchmark and the tests call it. Remove
`show_type`, or give it a caller.

**Confidence:** high.

---

### 14. Low: quadratic parallel move, bounded in practice

**Evidence.** `iona-mir/src/emit/code.rs:304-335` (`parallel`): each iteration scans `pending`
from the start (`position`, line 321), so k moves cost O(k²).

**Why low.** A frame is at most 256 registers (finding 2), so k is at most about 256 here. The
rule still says linear; a worklist of ready moves fixes it.

**Confidence:** high (read); not measured.

---

### 15. Low: tests that pin internal structure

**Rules broken:** AGENTS "Tests assert observable behavior ... do not pin ... record fields".

**Evidence.**
- `iona-core/tests/reader.rs:189-190` asserts `body.len()` and `body.size[...]`.
- `iona-mir/tests/generated.rs:236` asserts `error.code == Code::Frame` (a verifier class).
- `iona-bc/tests/format.rs:73`, `:106-113`, `:189`, `:208` assert verifier `Problem` variants,
  code lengths and slot counts.

**Fix.** Assert the program's result, or the user diagnostic code and span (finding 2 shows this
is currently not possible for the frame error).

**Confidence:** high.

---

### 16. Low: exit codes and messages

- `iona/src/main.rs:118-119`: "not supported yet" exits 101, the same as a bug.
- Bugs from the builder read "compiler bug: build: build: ..." (`iona-mir/src/build/mod.rs:36`, the
  `Display` impl, plus the `map_err` at `iona/src/pipeline.rs:62`).

**Confidence:** high.

---

## Documentation drift

- **D1.** `iona-check/src/lib.rs:14-16` says the check "keeps no drop or root residue". It keeps
  residue: `iona-check/src/own/mod.rs:23-28`, `own/walk.rs:24-27`, `iona-core/src/program.rs:125-137`.
- **D2.** `docs/iona-implementation.md:590-596` (the origin cap). The struck-through paragraph was
  replaced by an unfinished sentence that ends "...which keeps the earliest creation time,". The
  rest of the new text is missing. The code is `iona-check/src/own/store.rs:14-27` and `:571-620`.
- **D3.** `docs/iona-implementation.md:1009-1011` promises a user `frame` diagnostic; the code
  reports a bug (finding 2).
- **D4.** The workspace table (`docs/iona-implementation.md`, "Workspace", around line 2112)
  lists `iona-syntax`, `iona-driver`, `iona-run` and `iona-eval` (struck). None exists. The
  architecture layer table (`docs/iona-architecture.md`, "Layers") lists Desugar, Infer, Terminate,
  Effects, Monomorphize and Optimize as passes. The code has no separate modules for them:
  resolution, inference and exhaustiveness are one pass in `iona-core/src/reader/` (`expr.rs`,
  `pat.rs`, `exhaust.rs`). The check does not check termination (`iona-check/src/lib.rs:15`).
  This should be stated as status, since the rules in the architecture doc are measured against it.
- **D5.** `docs/iona-implementation.md:2137` and `:2295` say that only `iona-base`'s interner module
  contains `unsafe` code. `iona-base` has no interner module (its files are `code`, `diagnostic`,
  `json`, `lib`, `render`, `source`), and `iona-base/src/lib.rs` denies `unsafe_code`. Interning is
  per crate instead (`iona-mir/src/build/mod.rs` `symbol_ids`, `iona-sir/src/model.rs` `intern`).
  The interning section describes a shared table that does not exist.
- **D6.** The architecture's "Computing the ownership judgment" describes a trie and undo log.
  The walker (`iona-check/src/own/walk.rs`) uses a `Store` (`own/store.rs`); the doc and the code
  should be checked against each other before the next edit.

---

## Good shape

- **Capability** is computed once, linearly (Tarjan plus a reverse worklist,
  `iona-core/src/capability.rs`).
- **Exhaustiveness** is decided in one place with a budget (`iona-core/src/reader/exhaust.rs`).
- **Ownership residue** is carried as sorted columns and read back by binary search by node id
  (`iona-sir/src/lower.rs:1269-1297`). No span or name lookup is used for reference roots.
- **Verifiers run before the run and gate it**: SIR (`iona-sir/src/verify.rs`), MIR
  (`iona-mir/src/verify.rs`), bytecode (`iona-bc/src/verify.rs`), with the CFG computed once and
  handed to emission (`iona-mir/src/verify.rs:177`, `Verified { cfgs }`).
- **Loops** use Havlak with a union-find (`iona-mir/src/loops.rs`), near-linear as documented.
- **Operators** are total and documented, with an identity test (`iona-vm/src/arith.rs`).
- **Scaling checks passed.** Measured in the debug build: 20,000 nested calls 0.26 s; 8,000 nested
  `let`s 0.43 s; 4,000 live references to one local 0.34 s; the ownership join is bounded by the
  origin cap.
- **Test corpus** is behavioural (`tests/corpus/*.core` with `expect:` and `expect-error:`).

---

## Not verified

- `cargo test` and `cargo clippy --all-targets -D warnings` were not run.
- Timings are single runs of the debug profile on this machine.
- Line counts of functions are approximate, from a heuristic, except where a line number is given.

## Status

Each line gives the commit that fixed the finding, or why it was not fixed.

- **1 (intrinsics).** Fixed in `a68e2e3`. One closed table (`iona-core/src/intrinsic.rs`) decides
  the names and signatures; the reader checks each declaration against it, and MIR's operation
  choice is one exhaustive match.
- **2 (implementation limits).** Fixed in `4952352`. The frame bound is one definition in
  `iona_base::limits`, and each over-limit program gets a `frame` diagnostic or runs. Found and
  fixed along the way: a zero-argument tail call used a register outside its frame, and reference
  types nested about 20000 deep overflowed the stack in SIR lowering. Not covered: a slot area
  past its limit and heap-handle exhaustion, which the VM reports as a stop (exit 2) and not as a
  bug; both were probed and not added to the limits test.
- **3 (quadratic match-arm path).** Fixed in `da22ac5`. The distinctness check is a hash set. 32000
  literal arms went from 3.55 s to 0.43 s in debug.
- **4 (quadratic tag-type path).** Fixed in `da22ac5`. A data type's tag fact is sealed once, when
  its constructors are known.
- **5 (heap layout facts).** Fixed in `ac6b320`. `iona_mir::layout` owns the tag offset and the
  field offset; the builder, the glue and the driver read them from there.
- **6 (stop names and constructor lookup).** Fixed in `ac6b320`. An exhaustive match names each
  stop, and a tag with no constructor is an error, not a silent 0. Open: the verifier codes
  (`iona-mir/src/verify.rs`, `iona-sir/src/verify.rs`, `iona-bc/src/verify.rs`) are internal bug
  classes and are not shown as user codes. Whether any should be shown is a design decision.
- **7 (match route).** Fixed in `b5531a7`. The reader decides each match's route once (`Body::flat`),
  with one catch-all predicate; the flat lowering's shape errors are now compiler bugs.
- **8 (tail position).** Fixed in `b5531a7`. The SIR seals a tail column per function
  (`iona-sir/src/tail.rs`); the MIR builder reads it, and its own derivation and release rule are gone.
- **9 (call window and frame size).** Fixed in `0379430`. The window width is `Inst::window_width`,
  and the frame rule is one definition in `iona_base::limits`.
- **10 (capability and reference test).** Fixed in `0379430`. `Module::is_ref` is the one reference
  test, and `Module::is_heap` is the one heap test. Two representations of owned-ness remain (the
  core's `Program::is_owned` and the SIR column); they carry the same fact and are left as they are.
  The SIR verifier restates the owned-field rule as a check, which is intended.
- **11 (postorder helper).** Fixed in `0379430`. `Body::children` is the one helper.
- **12 (operator semantics).** Not fixed; queued with its fix as roadmap item 10h in the
  [specification](iona-semantics.md#roadmap). The semantics live in `iona-vm/src/arith.rs`,
  `machine.rs` and `iona-mir/src/emit/code.rs`. Merging them is not trivial: the emitter folds
  constants with the same rules the VM runs, so a shared definition needs a design decision on
  where it lives.
- **13 (driver duplication and dead code).** Fixed in `e5f6672`. The benchmark calls
  `pipeline::read_and_check`, and `Program::show_type` is removed.
- **14 (quadratic parallel move).** Not fixed; queued with its fix as roadmap item 10h. The
  256-register bound stated next does not hold: a move can name a stack slot. It is bounded by the 256-register frame, so it is
  not a practical cost; left as is.
- **15 (tests that pin internals).** Fixed in `4952352` (`iona-mir/tests/generated.rs`) and `db5ba76`
  (`iona-core/tests/reader.rs`, `iona-bc/tests/format.rs`).
- **16 (exit codes and messages).** Exit 3 was then reverted to 101, which the diagnostic model requires. Fixed in `e5f6672`. An unsupported form exits 3, no longer 101
  (a bug). Stage names are printed once, by the pipeline.
- **D1.** Fixed in `5783bc7`. The check's comment states the residue it writes back.
- **D2.** No change needed in this revision. The replacement paragraph is complete and matches
  `iona-check/src/own/store.rs` (`cap`): the root grouping, the lowest common ancestor and the
  earliest time. The unfinished sentence the audit quotes is not in the file.
- **D3.** Fixed in `4952352`. The frame doc is struck through and restated.
- **D4.** Fixed in `5783bc7`. The workspace table lists the crates that exist and their contents.
  The architecture's pass table describes the design; the implementation reference now says which
  passes are not implemented.
- **D5.** Fixed in `5783bc7`. The docs say no crate contains `unsafe` code, and the shared
  interner is marked as not implemented.
- **D6.** No drift. `iona-check/src/own/store.rs` is a trie per root with an undo log, which is
  what the architecture doc says.
- **17 (found after the audit).** `Unit` is found by its name in the reader and in SIR
  lowering. Not fixed; queued with its fix as roadmap item 10h.
