# Linear Iona

A functional language with effects, built on linear logic, linear types and session types.

- [Language specification](docs/iona-semantics.md): semantics, open decisions and the roadmap of proofs and build stages.
- [Compiler architecture](docs/iona-architecture.md): draft layers, analysis order, representations and implementation language.
- `crates/`: the compiler, in Rust (`cargo build` from the repository root).
- `formalization/`: the Lean 4 proofs (`lake build` from that directory). P0a (store lemmas), P0b (first-order core soundness), P0c (by-reference match) and P1a (calls and callee aliasing) are proven.
