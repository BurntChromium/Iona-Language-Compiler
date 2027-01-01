#set page(paper: "us-letter", margin: 1in)
#set par(justify: true)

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

The Iona programming language was designed to answer two questions: (1) how far can we push the _ergonomics_ of a static memory management system like Rust's ownership rules or linear typing, and (2) how can we secure the software supply chain against attacks on infrastructure (build systems, CI/CD, etc.)?

To answer the first question, we need to understand the shortcomings of existing memory systems. Manual memory management (C, assembly, etc.) is effectively unusable in practice due to the safety risks. The number of large programs written directly in C without memory soundness issues can be counted on one hand.#footnote("Obviously, programs lowered into C by a formally verified system can be safe.") The other extreme, tracing garbage collection, can automatic memory safety with no programmer effort (barring bugs or incomplete semantics, like Golang), but introduces unpredictable pauses during program execution. Within the last 15 years, systems for _statically_ managing memory safely (e.g. at compile time) have become more popular, with Rust's ownership and lifetime system being the most well known. Rust applies a "Mutable XOR Aliased" rule to memory accesses: you can have multiple "read" references at once, or you can have one "write" reference, but not both at the same time.  

= Semantics

A property is *deep* if it applies to all components of an object @OxCaml.

#bibliography("references/references.bib")