# Linear Iona

A functional language with effects, built on linear logic, linear types and session types.

- [Language specification](docs/iona-semantics.md): semantics and open decisions.
- [Roadmap](docs/iona-roadmap.md): proofs, build stages and open work.
- [Compiler architecture](docs/iona-architecture.md): draft layers, analysis order, representations and implementation language.
- [Implementation reference](docs/iona-implementation.md): the surface grammar, the exact IR and bytecode forms, layer handoffs, the interpreter and the REPL.
- `crates/`: the compiler, in Rust (`cargo build` from the repository root).
- `formalization/`: the Lean 4 proofs (`lake build` from that directory). The proofs the design depends on are done; the specification's roadmap lists them and what they leave out.
