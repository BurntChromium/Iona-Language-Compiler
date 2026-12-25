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
- The dependency policy is open; ask before adding a crate from outside the workspace.

## Proofs

- Build with `lake build` from `formalization/` (Lean version in `lean-toolchain`, no Mathlib).
- Committed proofs contain no `sorry`, `axiom`, `admit` or `native_decide`.
- A theorem that turns out false is reported with its counterexample, never weakened silently.
- Proof obligations are tracked as checkboxes in the [specification](docs/iona-semantics.md).
- One concern per file. Examples live under `formalization/Iona/Examples`, apart from the soundness proofs, and a file is split when it passes about 500 lines.
