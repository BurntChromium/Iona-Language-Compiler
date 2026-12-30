# The Iona Programming Language

Iona is an experimental, general-purpose, functional programming language. The language's target programs are web services, command line tools, and applications. Iona facilitates supply chain security and exceptional runtime performance. The language and compiler offer:
- Permissions auditing (use of the filesystem, network, console, etc.)
- Automatic, safe concurrency
- No (tracing) garbage collector
- No runtime panics
- No deadlocks
- Strong typing
- Memory safety
- Fast compile times

```
import std.console with console, println

fn main () -> Unit ! {console.write_line} = println "Hello, World!"
```

- [Language specification](docs/iona-semantics.md): semantics and open decisions.
- [Roadmap](docs/iona-roadmap.md): proofs, build stages and open work.
- [Compiler architecture](docs/iona-architecture.md): draft layers, analysis order, representations and implementation language.
- [Implementation reference](docs/iona-implementation.md): the surface grammar, the exact IR and bytecode forms, layer handoffs, the interpreter and the REPL.
- `crates/`: the compiler, in Rust (`cargo build` from the repository root).
- `formalization/`: the Lean 4 proofs (`lake build` from that directory). The proofs the design depends on are done; the specification's roadmap lists them and what they leave out.
