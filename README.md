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

Hello, World in Iona:

```iona
import std.console with console, println

fn main () -> Unit ! {console.write_line} = println "Hello, World!"
```

Run the [example Hello, World program](/examples/hello-world/hello.iona).

```sh
 cargo run --release --bin iona run examples/hello-world/hello.i
ona
```

---

### Effects Demo

What happens if you don't annotate the effect?

```iona
fn main () -> Unit ! {} = println "Hello, World!"
```

```sh
$ cargo run --release --bin iona run examples/hello-world/hello.iona

error[undeclared-effect]: `main` performs `console.write_line`, which its row does not declare
 --> examples/hello-world/hello.iona:3:27
  |
3 | fn main () -> Unit ! {} = println "Hello, World!"
  |    ---- the row of `main` is declared here
  |                           ^^^^^^^ this call performs `console.write_line`
  |
  = help: allow the label in the row, or remove the call
```

What happens if you remove the grant authorizing console?

```iona
// Manifest for the hello-world example.
grants run {
//  "console.write_line",
}
```

```sh
$ cargo run --release --bin iona run examples/hello-world/hello.iona
iona: entry point requires ungranted effects: console.write_line
```

---

## What's Special About Iona?

Two core systems distinguish Iona from existing languages.
1. A granular effects system (permissions system) that allows you to precisely apply least privileges to your software. Unlike existing effects systems, we split host-machine effects into three components: a resource (files, the network, etc.), an operation (read, write, etc.), and an index (the documents folder, an IP address, etc.). Our effects are algebraic, which means the compiler can infer them based on dependencies, in most cases. Iona applies its effects system at build, test, compile, and run time (which helps protect against malicious install scripts and the like). Iona's compiler has a powerful built-in audit system to trace, record, and manage all effect usage throughout your dependencies.
2. Iona has no garbage collector and no required lifetime annotations. Resources that can’t be cleaned up statically are tracked via precise reference counting (garbage free). We do this by layering three systems for automatically inferring resource cleanup at compile time. Iona starts with a foundation of linear types and logic (like Par language) but relaxes that with a Rust-style ownership system which is fully inferred by the compiler (no annotations needed) to offer more natural ergonomics. Together, these largely eliminate the need for runtime garbage collection. The escaping cases are covered by Perceus-style “garbage free” reference counting. Our linear typing lets us take Perceus even further and elide most of the remaining runtime checks that some Perceus implementations leave in.

---

_Note_: anything in /docs folder is largely AI written. Things in the root path are mostly human written.

[**Draft Paper**](iona-language.pdf) (human authored, in progress).

- [Language specification](docs/iona-semantics.md): semantics and open decisions.
- [Roadmap](docs/iona-roadmap.md): proofs, build stages and open work.
- [Compiler architecture](docs/iona-architecture.md): draft layers, analysis order, representations and implementation language.
- [Implementation reference](docs/iona-implementation.md): the surface grammar, the exact IR and bytecode forms, layer handoffs, the interpreter and the REPL.
- [Rough Draft Paper on Formalization](docs/iona-paper.pdf): a (sort of) PLDI style paper summarizing the language innovations. (Written by Neon, not me.)
- `crates/`: the compiler, in Rust (`cargo build` from the repository root).
- `formalization/`: the Lean 4 proofs (`lake build` from that directory). The proofs the design depends on are done; the specification's roadmap lists them and what they leave out.
