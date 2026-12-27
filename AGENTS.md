# Linear Iona

Linear Iona is a functional language with effects, built on linear logic, linear types and
session types. This repository holds its specification, its compiler architecture and the Lean
proofs of its core semantics. The compiler is written in Rust
([architecture](docs/iona-architecture.md#implementation-language)).

## Acceptance criteria

Every change is held to these.

- **Every compiler fact is computed once.** One layer decides each fact (a type, a use mode, a
  capability, a drop, an effect) and carries it forward as data. No later layer re-derives it,
  searches for it, or keeps its own copy of the rule.
- **Algorithms are linear or better.** Every phase aims for linear time in program size
  (n log n where a sort or a map lookup is unavoidable). An algorithm that scales
  quadratically is a defect that needs a revision, not a tuning target.
- **Tests show correctness without pinning internals.** Tests assert observable behavior: a
  program's result, or the diagnostic code and span it gets. They do not pin instruction
  counts, IR shapes, record fields or which phase reported an error.

## Compiler

- Build and test with `cargo build` and `cargo test` from the repository root.
- `cargo fmt --check` and `cargo clippy --all-targets -- -D warnings` pass.
- The benchmarks sit behind a feature, so test builds skip Criterion. After changing them or the
  API they use, also run `cargo clippy -p iona-bench --all-targets --features bench -- -D warnings`.
- Don't fight the borrow checker on the first draft. Use lifetimes where appropriate, but if you
  get stuck, clone and flag it with `// TODO: profile`.
- Minimize dependencies where feasible.
- Debug builds stay fast enough to keep development velocity high.

## Audits

After every two or three roadmap items, audit the compiler against these criteria and the
[architecture rules](docs/iona-architecture.md#rules): logic or facts duplicated across layers,
names used where ids belong, super-linear algorithms, tests that pin internals, and slow tests.
A file over 3,000 lines is a soft finding: look into whether it should be split. Keeping it whole
is fine when that is the better design; say why.
Record the findings, and fix them or add them to the roadmap.

Some checks of "computed once" are automated: each diagnostic code has a listed owning layer, with
a reason where it has several, and crates depend only on the layers they are allowed to (both in
`crates/iona/tests/architecture.rs`); `scripts/similar_decls.py` lists the most similar
declarations by name and text.
They find only obvious duplication. Their passing does not mean the audit item passed: read for
subtle duplication, such as a fact recomputed in different-looking code.

## Version control

- Commit periodically, even if tests aren't passing yet, to avoid losing work.
- The supervisor merges work into `main` and pushes periodically. Forward progress is pushed even
  if not all tests are green.
