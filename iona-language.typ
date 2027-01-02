#set page(paper: "us-letter", margin: 1in)
#set par(justify: true)
#set heading(numbering: "1.")

#align(center)[
  #title([The Iona Programming Language])
  
  #text(11pt)[Burnt Chromium]

  2027-01-01
]

#pad(x: 2em)[
  *Abstract*: The Iona programming language is an experimental, functional, general-purpose language for writing web services, applications, and command-line programs. Iona is garbage free and has no garbage collector. The language and compiler use an algebraic effects system to manage and audit access to host resources across the dependency tree (the file system, network, clock, etc.). These host protections also apply during building and testing software, improving supply chain security for programs written in Iona. The language's semantics layer three systems for managing resources: a foundation of linear types and logic, a limited relaxation of that logic with an affine ownership system, and a precise reference counting system as a fallback. The combination of these systems means that Iona can precisely track all resources it uses, but requires _no annotations_ for lifetime or resource cleanup. Iona also offers automatic concurrency via green threads with $O(1)$ moves between threads for most values, and this concurrency system extends to automatic distribution of work across peers in a network via exceptional asynchronous sessions.
]

// --- Switch to Two Columns ---
#show: rest => columns(2, gutter: 1.5em, rest)

= Introduction

The Iona programming language was designed to answer two questions: (1) how far can we push the _ergonomics_ of a static memory management system like Rust's ownership rules or linear typing, and (2) how can we secure the software supply chain -- including attacks on infrastructure (build systems, CI/CD, etc.)?

To frame the first question, we need to understand the shortcomings of existing memory systems. Manual memory management (C, assembly, etc.) is effectively unusable in practice due to the safety risks @CMemSafety.#footnote([Programs _lowered_ into C by a formally verified system can be safe.]) The other extreme, tracing garbage collection, can automatic memory safety with no programmer effort (barring bugs or incomplete semantics, like Golang), but introduces unpredictable pauses during program execution and poor cache locality @OxCaml. Within the last 15 years, systems for _statically_ managing memory safely (e.g. at compile time) have become more popular, with Rust's ownership and lifetime system being the most well known. Rust applies a 'Mutable XOR Aliased' rule to memory accesses: you can have multiple "read" references at once, or you can have one "write" reference, but not both at the same time @RustSemantics. When a reference escapes a lexical scope, programmers must annotate it with lifetime annotation or a smart pointer (and the latter might leak memory) @RustBookRCLeaks.#footnote([This is a simplification: Rust can sometimes apply lifetime elision rules to statically prove certain reference patterns are safe.]) These annotations prove tedious to users, who describe it as "fighting the borrow checker." An alternative static memory system that requires no annotations is to use linear types: data and resources must be used exactly once. However, this is tedious in its own way because variables cannot be re-used. For example, the following pseudocode would not be permissible in a strictly linear language.
```python
x: Int = 1
y: Int = x
print(x) # Illegal re-use of variable x
```
In some cases (such as trivial copyable data), we don't need to use linear types. Therefore, our approach is to combine various systems to maximize ergonomics. Our formulation of is described in @section-memory.

The second question (supply chain safety) requires more than memory safety. About half of all malware in the software supply chain now originates from install scripts, and takeovers of legitimate dependencies resulted in nearly 85% of high-leverage compromised build pipelines @databricks2026maliciousnpm. Languages like Python and Javascript have limited options for mitigating these dangers within the ecosystem because there is no clear way to track _effects_. Effects offer a way to declare and track which host resources a function invokes, such as the file system or network. However, tracking effects at runtime alone isn't enough. Effects need to be tracked during building and testing to mitigate malicious dependencies. This suggests that the language should be used for its own build system (like Zig). Furthermore, effects must be granular to be useful: every build system requires file system access, but they don't need access to _all_ files. Iona's effect system offers such granularity and is described in @section-effects.

= Memory Model <section-memory>

A property is *deep* if it applies to all components of an object @OxCaml.

= Effect System <section-effects>

#bibliography("references/references.bib")