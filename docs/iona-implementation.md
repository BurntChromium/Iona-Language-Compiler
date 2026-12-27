# Iona implementation reference

The authoritative statement of how the compiler and the interpreter are built: the exact
forms of each representation, what each layer hands the next, and the algorithms each phase
uses. The [architecture](iona-architecture.md) gives the layers and the reasons for them, the
[specification](iona-semantics.md) gives the semantics, and
[what the proofs require](iona-ir-requirements.md) lists the facts the IRs must carry. Where
this document and the architecture disagree, this one wins and the architecture is corrected.

Each decision is marked **Decided** (build from it), **Proposed** (the direction to build
toward, open to revision before the code exists) or **Open** (not yet settled). This document
is revised in place as decisions change; it is not a log.

## Status by question

| # | Question | Section | Status |
| --- | --- | --- | --- |
| 1 | Grammars for SIR and MIR | [SIR](#sir), [MIR](#mir) | Proposed |
| 2 | Grammar for the bytecode | [Bytecode](#bytecode) | Proposed |
| 3 | Shape of the AST | [Parse tree](#parse-tree), [Core](#core) | Proposed |
| — | Surface syntax | [Surface syntax](#surface-syntax) | Decided |
| 4 | Structure of the interpreter, REPL | [Interpreter](#interpreter), [REPL](#repl) | Proposed |
| 5 | Type checking algorithm | [Type checking](#type-checking), [Types and kinds](#types-and-kinds) | Proposed |
| 6 | Effects and use modes in or after type checking | [Front-end passes](#front-end-passes) | Proposed |
| 7 | Traits and the trait solver | [Traits](#traits) | Proposed |
| 8 | HKTs and GATs | [Higher-kinded types and GATs](#higher-kinded-types-and-gats) | Proposed |
| 9 | Layer-to-layer handoff | [Handoffs](#handoffs) | Proposed |
| 10 | What facts each layer keeps | [Handoffs](#handoffs) | Proposed |
| 11 | Safe parallelism per phase | [Safety rules](#safety-rules) | Proposed |
| 12 | Whole-compiler parallel structure, queries | [Parallel compilation](#parallel-compilation) | Proposed |
| 13 | Cache and interface for incremental builds | [Incremental compilation](#incremental-compilation) | Proposed |
| 14 | Ownership checking algorithm | [Ownership checking](#ownership-checking) | Proposed |
| 15 | A fast test suite | [Testing](#testing) | Proposed |
| 16 | Session types, async sessions | [Sessions and tasks](#sessions-and-tasks) | Proposed |
| 17 | Effects beyond host capabilities | [Effects beyond host capabilities](#effects-beyond-host-capabilities) | Proposed |
| 18 | The standard library in Iona source | [Intrinsics](#intrinsics-and-the-standard-library) | Proposed |
| — | Termination (totality) | [Termination](#termination) | Proposed |
| — | Compile-time evaluation, build scripts | [Compile-time evaluation](#compile-time-evaluation) | Proposed |
| — | Manifest and grants per phase | [Manifest and grants](#manifest-and-grants) | Proposed |
| — | Buffers: occupancy, element references, intrinsics | [Buffers](#buffers) | Proposed |
| — | Speculation | [Speculation](#speculation) | Proposed |
| — | Diagnostics | [Diagnostics](#diagnostics) | Proposed |
| — | Crates of the workspace | [Workspace](#workspace) | Proposed |

## Principles

### Solve, check, forget

Every phase has three steps:

1. **Solve:** compute the unknowns (metavariables, use modes, origins, layouts).
2. **Check:** confirm that the solution is legal and report user errors.
3. **Forget:** write out the *residue* (the facts that later layers read, in the form
   they read them) and drop the solver state.

The residue is complete for its consumers: no later layer re-derives what the phase solved.
Anything not in the residue is gone, so a phase must either settle a question fully or put
the exact fact a later layer needs into the residue. [Handoffs](#handoffs) lists the residue
of every phase. A phase that finds it needs something its predecessor forgot is a design
defect in the predecessor's residue, fixed there, never patched by recomputation downstream.

### Admitting an operation

The IRs and the bytecode avoid the "x86 mistake" by one rule. **An operation earns a place
in an IR only if some consumer needs to see it as a unit**, which means one of:

- a verifier checks a property of it that it could not check of its parts;
- an optimization reasons about it as a whole (for example, `retain` and `release` for
  reference-count elision);
- the runtime implements it with a privileged service (allocation, a host call, a task
  switch);
- it has no expansion in the layer below.

Everything else is a call: arithmetic on library types, buffer operations, session
operations and host operations are calls to [intrinsics](#intrinsics-and-the-standard-library), which have ordinary
signatures with types, effects and path effects. The verifier and the optimizer treat them as
calls to functions whose bodies they cannot see, so adding an intrinsic changes a table, not
an IR. IsoRev's machine IR grew seventeen slot operations, six checked-slot checks, scope
operations and six suspension terminators; under this rule they are intrinsics or nothing.

### No panics

**Decided.** The language is total ([specification](iona-semantics.md#totality)): every
operation the compiler emits is defined on every input, so no IR and no bytecode has a
"fail here" operation for a domain condition. The only abnormal ends are *stops*, which arise
inside runtime services, and *faults*, which are bugs ([Stops](#stops)).

### Flat, typed indices

**Decided** (architecture). Every representation after lexing is a set of arrays addressed by
typed 32-bit indices. A phase's facts are columns indexed by the ids of the nodes they
describe. Sparse facts (a few drops at a few nodes) are stored as a CSR pair: an offsets
array with one entry per node and a flat items array.

## Shared vocabulary

**Proposed.** The ids every layer uses. Each is a `u32` newtype.

| Id | Scope | Names |
| --- | --- | --- |
| `FileId`, `TokenId` | compilation, file | a source file, a token in it |
| `ModuleId` | compilation | a module |
| `DefId` | compilation | a top-level definition: function, type, constructor, trait, impl, intrinsic, resource |
| `NodeId` | one body | a node of a parse tree, core body or SIR body |
| `LocalId` | one body | a local binding |
| `TypeId` | compilation, interned | a type, row, session type or kind |
| `EvidenceId` | compilation, interned | an evidence term: which implementation satisfies a trait goal |
| `RowId` | compilation, interned | an effect row |
| `PathId` | compilation, interned | a path relative to a local or parameter root |
| `LayoutId` | program, interned | a machine layout |
| `SymbolId` | compilation, interned | a name |
| `StableId` | persistent, 128-bit | a definition across compilations ([Stable identities](#stable-identities)) |

Bodies are separate arrays, one per function, so `NodeId` and `LocalId` are local to a body.
That makes per-function work independent, and an edit to one function leaves every other
function's ids unchanged, which the incremental cache relies on.

## Surface syntax

**Decided.** The language users write. It keeps IsoRev's look (`fn`, `match` with `|` arms,
application by juxtaposition, `|>`, `[T]` generics, `! {…}` and `!!` effects, braces with
newlines, functions inside their types, `tests { }`) and drops what IsoRev grew one case at a
time. Ownership is invisible at a use: there are no sigils, no `drop`, and no lifetimes. Only
the kind of a reference parameter (`view` or `edit`) is ever written. How a use's mode follows
from its position is in the [specification](iona-semantics.md#use-modes).

### A program

```
// A singly linked list.
type List[A] {
  | Nil
  | Cons A List[A]

  // The number of elements. Reads the list and leaves it in place.
  pub fn len (self : view Self) -> Int =
    match self {
      | Nil -> 0
      | Cons _ rest -> 1 + rest.len
    }

  pub fn map[B] (self : view Self) (f : fn (view A) -> B) -> List[B] =
    match self {
      | Nil -> Nil
      | Cons x rest -> Cons (f x) (rest.map f)
    }
}

type Account {
  owner : String
  balance : Money

  pub fn deposit (self : edit Self) (amount : Money) -> () =
    self.balance := self.balance + amount
}

// An amount of money in cents: a distinct type over Int.
type Money = Int derives Eq, Ord, Add, Sub

fn load (p : Path) -> Result[Config, IoError | ParseError] !! = {
  let bytes = file.read p?
  Config.parse bytes?
}

fn top_totals (orders : view Vec[Order]) -> List[Money] =
  orders.iter
    |> filter (fn o -> o.paid)
    |> map (fn o -> o.total)
    |> take 3
    |> collect

tests {
  test "an empty list has no elements" { Nil.len == 0 }
}
```

### Lexical structure

- **Names.** `LOWER` is `[a-z_][A-Za-z0-9_]*` and names values, functions, fields, modules and
  resources. `UPPER` is `[A-Z][A-Za-z0-9_]*` and names types, constructors, traits and type
  parameters. `_` alone is the wildcard.
- **Literals.** `INT` is decimal digits, or `0x` and hexadecimal digits, with `_` allowed
  between digits. `FLOAT` is digits, `.`, digits, and an optional exponent. `STRING` is one line
  between double quotes, with the escapes `\\`, `\"`, `\n`, `\r`, `\t` and `\u{…}` (1 to 6 hex
  digits naming a Unicode scalar value). A negative number is the prefix `-` applied to a
  literal. There are no character, list or boolean literals: `True` and `False` are
  constructors of the library type `Bool`.
- **Reserved words.** `fn type alias session trait impl resource import pub opaque as let match
  if else speculate view edit once where for derives and or not with`.
- **Contextual words**, keywords only where shown in the grammar: `tests`, `test` and `lang` (items),
  `send recv choose offer end then dual` (sessions), `from` and `disjoint` (signatures),
  `commute` (resources).
- **Comments.** `//` to the end of the line. **Doc comments are positional:** the comment lines
  directly above a declaration, with no blank line between, document it, whether it is an item, a
  field, a constructor or a function in a type. The comment lines that open a file, followed by a
  blank line, document the module. The lexer attaches each doc block to the next token; there is
  no `///` or `//!`.
- **Separators.** `SEP` is a newline or `;`, and a run of them is one `SEP`. A newline is not a
  `SEP` when ~~it is inside `(…)` or `[…]`~~ the innermost bracket open around it is `(` or `[` (so a block
  inside parentheses separates its items as usual), when the line ends with a token that cannot end an
  item (a binary operator, `=`, `->`, `:`, `,`, `|>`, `(`, `[` or `{`), or when the next line
  starts with a token that cannot start one (`|>`, a binary operator other than `-`, `else`,
  `where`, `->`, `=`, `.`, `!`, `!!`, `)`, `]` or `}`). So a pipeline continues on lines that begin with `|>`, and `} else {`
  may break before `else`.

### Grammar

EBNF: `[…]` optional, `{…}` repeated, `|` alternatives, quoted tokens literal. `SEP?` is an
optional separator. ~~A body written `{ x SEP }` needs a `SEP` after each member.~~ The `SEP` after
the last member before a `}` is optional, in every body written `{ x SEP }` below (`trait`,
`impl`, `resource`, `tests` and a distinct type's functions), since a newline before `}` is not a
`SEP`.

```ebnf
(* Modules. The file's path names the module. *)
module      = SEP? { import SEP } { item SEP } EOF ;  (* the lexer ends every file with a SEP *)
import      = [ "pub" ] "import" mpath [ "as" LOWER ] [ "with" renamed { "," renamed } ] ;
renamed     = name [ "as" name ] ;                      (* both LOWER or both UPPER *)
mpath       = LOWER { "." LOWER } ;
name        = LOWER | UPPER ;

item        = [ "lang" STRING ] [ "pub" [ "opaque" ] ] decl | impl | tests ;   (* "lang": std only *)
decl        = fn | typedecl | alias | session | trait | resource ;

(* Functions. A missing body declares an intrinsic, which only the standard library may do;
   in a trait it declares a required method. *)
fn          = "fn" LOWER [ generics ] params [ "->" result ] [ effects ] [ where ]
              [ "=" expr ] ;
params      = "(" ")" | param { param } ;
param       = "(" LOWER ":" type ")" ;
result      = type [ "from" LOWER { "," LOWER } ] ;     (* "from": the roots of a returned reference *)
effects     = "!!" | "!" row ;
row         = "{" [ entry { "," entry } ] "}" | UPPER ;  (* UPPER: an alias of a row *)
entry       = UPPER                                     (* a row variable or row alias *)
            | LOWER "." ( LOWER [ "[" STRING "]" ] | "*" ) ;   (* resource.op["index"], resource.* *)
where       = "where" constraint { "," constraint } ;
constraint  = type ":" bound { "+" bound }
            | type "==" type
            | "disjoint" LOWER LOWER ;
bound       = tname [ targs ] ;
generics    = "[" gparam { "," gparam } "]" ;
gparam      = UPPER [ ":" kind ] ;
kind        = UPPER [ "->" kind ] | "(" kind ")" ;     (* Type, Row, Session *)

(* Types. *)
type        = tterm { "|" tterm } ;                     (* an error union *)
tterm       = ( "view" | "edit" ) tatom | fntype | tatom ;
fntype      = [ "once" ] [ "edit" ] "fn" ( "(" ")" | "(" type ")" { "(" type ")" } )
              "->" type [ effects ] ;
tatom       = tname [ targs ]
            | "dual" tatom
            | "(" ")" | "(" type ")" | "(" type "," type { "," type } ")" ;
tname       = { LOWER "." } UPPER { "." UPPER } ;       (* module path, then type or projection *)
targs       = "[" targ { "," targ } "]" ;
targ        = type | row ;

(* Type declarations: a record or a sum, or a distinct type over another. *)
typedecl    = "type" UPPER [ generics ] [ derives ] "{" SEP? [ members ] SEP? "}"
            | "type" UPPER [ generics ] "=" type [ derives ] [ "{" SEP? { member SEP } "}" ] ;
derives     = "derives" bound { "," bound } ;
members     = ( fields | ctors | member ) { SEP member } ;
fields      = field { fsep field } ;
field       = LOWER ":" type ;
ctors       = ctor { SEP? ctor } ;
ctor        = "|" UPPER ( { tatom } | "{" SEP? fields [ fsep ] "}" ) ;
member      = [ "pub" ] fn ;
fsep        = "," SEP? | SEP ;
alias       = "alias" UPPER [ generics ] "=" ( type | row ) ;

(* Sessions. A session recurses by naming itself. *)
session     = "session" UPPER [ generics ] "=" stype ;
stype       = ( "send" | "recv" ) tatom "then" stype
            | ( "choose" | "offer" ) tname "{" SEP? sarm { SEP? sarm } SEP? "}"
            | "end" | "dual" stype | tname [ targs ] | "(" stype ")" ;
sarm        = "|" UPPER "->" stype ;

(* Traits and implementations. *)
trait       = "trait" UPPER [ generics ] [ where ] "{" SEP? { tmember SEP } "}" ;
tmember     = fn | "type" UPPER [ generics ] [ ":" kind ] ;
impl        = "impl" [ generics ] tname [ targs ] "for" type [ where ]
              "{" SEP? { imember SEP } "}" ;
imember     = fn | "type" UPPER [ generics ] "=" type ;

(* Resources: host operations. A parameter in [...] is the operation's index. *)
resource    = "resource" LOWER "{" SEP? { rmember SEP } "}" ;
rmember     = "fn" LOWER [ "[" LOWER ":" type "]" ] [ params ] "->" type
            | "commute" LOWER { "," LOWER } ;

(* Tests: helpers inside are not part of the module's namespace. *)
tests       = "tests" "{" SEP? { ( decl | impl | test ) SEP } "}" ;
test        = "test" STRING block ;

(* Expressions, loosest first. *)
expr        = pipe [ ":=" pipe ] ;                      (* a write: the left side is a place *)
pipe        = disj { "|>" stage } ;
stage       = name { "." name } [ targs ] { arg } { "?" } ;   (* a bare name: a method of the value,
                                                     else a function; a path: a function *)
disj        = conj { "or" conj } ;
conj        = neg { "and" neg } ;
neg         = "not" neg | cmp ;
cmp         = sum [ ( "==" | "!=" | "<" | "<=" | ">" | ">=" ) sum ] ;
sum         = prod { ( "+" | "-" ) prod } ;
prod        = unary { ( "*" | "/" | "%" ) unary } ;
unary       = "-" unary | try ;
try         = app { "?" } ;
app         = postfix { arg } | form ;
arg         = postfix ;
postfix     = atom { "." name [ targs ] } ;             (* a field, method, module or type member *)
atom        = name [ targs ] | literal | block | record
            | "(" ")" | "(" expr ")" | "(" expr "," expr { "," expr } ")" ;
form        = match | if | lambda | speculate ;
literal     = INT | FLOAT | STRING ;
record      = name { "." name } "{" SEP? [ finit { fsep finit } [ fsep ] ] "}" ;
finit       = LOWER "=" expr ;

block       = "{" SEP? bitem { SEP bitem } SEP? "}" ;
bitem       = "let" pattern [ ":" type ] "=" expr | expr ;
match       = "match" scrut "{" SEP? arm { SEP? arm } SEP? "}" ;
arm         = "|" pattern "->" expr ;
if          = "if" scrut block [ "else" ( block | if ) ] ;
scrut       = expr ;                                    (* with no "{" starting an atom; see below *)
lambda      = "fn" lparam { lparam } "->" expr ;
lparam      = LOWER | "_" | "(" ")" | "(" pattern [ ":" type ] ")" ;
speculate   = "speculate" block ;

(* Patterns. *)
pattern     = cname { patom } | cname "{" SEP? [ pfield { fsep pfield } [ fsep ] ] "}" | patom ;
patom       = "_" | LOWER | cname | literal | "-" ( INT | FLOAT )
            | "(" ")" | "(" pattern ")" | "(" pattern "," pattern { "," pattern } ")" ;
cname       = { LOWER "." } UPPER { "." UPPER } ;       (* a constructor, qualified if needed *)
pfield      = LOWER "=" pattern ;
```

**Braces.** After `match e` and `if c`, the `{` opens the arms or the branch, and inside the
scrutinee or condition a `{` never starts a block or a record unless it is in parentheses
(`speculate {` is allowed, since its keyword comes first). Elsewhere, a `{` after ~~a name~~ a path whose last name is `UPPER` starts
a record when the next tokens are `LOWER =` or `}`, and a block otherwise. After a `LOWER` name a `{`
always starts a block. So the parser decides
every `{` from at most two tokens.

**Introducers.** Every construct whose children are read differently from a plain expression
starts with a token the parser sees first: `fn`, `let`, `match`, `|`, `if`, `speculate`, `type`,
`session`, `trait`, `impl`, `resource`, `tests`. That is what the parse tree's one forward pass
needs ([One forward pass](#one-forward-pass)).

### Rules beyond the grammar

Each is checked by the layer named, with a diagnostic at the construct.

- **Signatures** (Resolve, Infer). Every parameter's type is written. A `pub` function writes its
  result type and its effects (`! {…}` or `!!`); a private one may leave out its result type,
  which is inferred. No effects annotation means no effects. `from` appears only after a result
  that is a reference.
- **Types.** A type body holds fields (a record) or `|` constructors (a sum), never both, then its
  functions. A record's constructor is named after its type. In a distinct type
  (`type Money = Int`), the type's name is its constructor and `value` is its one field; its body
  holds only functions. An alias is only another name: it has no body, no `derives` and no
  constructor. `opaque` applies to type declarations, and hides constructors, fields and `value`
  outside the module.
- **Methods.** A function in a type body whose first parameter is named `self` is a method:
  `x.f a` calls it with `x` as `self`. Another function in a body is called through the type,
  `T.f a`. Trait methods in scope are also called with a dot. A method's name may not also be a
  field's name.
- **Effects after a function type** belong to the innermost function type. In
  `fn make () -> fn () -> Int ! {io}` the row is the returned function's; a row for `make` is
  written `-> (fn () -> Int) ! {io}`.
- **Pipes.** `x |> f a b` evaluates `x`, then `a` and `b`, and calls `f` with `x` first. For a
  bare name, Infer looks `f` up first among the methods of `x`'s type, trait methods in scope
  included, and only then among the functions in scope. A qualified name (`list.sum`) is always
  a function. A `?` after a stage applies to the stage's call.
- **Application.** Every function takes all its arguments: there is no partial application. A
  A function or constructor with no parameters is
  called with `()` (`f ()`), which passes no argument. A negative argument needs parentheses (`f (-x)`), since `f -x` is a subtraction. `.` binds
  tighter than application, so `f x.y` is `f (x.y)`.
- **Blocks.** A block's items are `let`s and expressions; every item but the last has type `()`,
  and the last is the block's value.
  A block that ends in a `let` has the value `()`. `let` takes only a pattern that cannot fail.
- **`if`** without `else` has a branch of type `()`.
- **Writes.** The left side of `:=` is a field path or a local reference with `edit` access, and
  the write's value is `()`. It is non-associative, and written as an item or a body.
- **A call that returns a sum of references, and `speculate`,** must be the scrutinee of a
  `match`. Binding one with `let`, or passing or returning it, is an error that says to match the
  call directly.
- **Error unions.** The members of `A | B` are data types. A pattern names a member's constructor
  directly, and qualifies it (`IoError.Other`) only when two members share the name.
- **Resources.** An operation's `[index]` type implements the library trait `Index`, which reads a
  row's or grant's `STRING` and orders indices ([Host operations](#what-the-compiler-provides)).
  The string in a row is parsed at compile time. `commute a, b` says that the listed operations
  commute with each other.
- **Lang items.** `lang "role"` marks a standard library declaration that the compiler refers
  to ([Lang items](#what-the-compiler-provides)). Only the standard library may write it, each
  role is marked once, and a missing role is a diagnostic at the library.
- **`Never`** is the type with no values, declared as `lang "never" pub type Never {}`: the mark
  gives it no constructors (unmarked, that body is a record with no fields). A type parameter
  that nothing constrains, after everything else is solved, is `Never`, if it has no bounds: no
  value of it is ever made or used, so `Nil.len` needs no annotation. A parameter with bounds
  still does.
- **Tests.** The block of a `test` has type `Bool`. A name declared inside `tests` is visible only
  inside it.
- **Evaluation order is left to right as written,** for arguments, operands, record fields,
  tuple elements and pipe stages. Ownership errors depend on it, and Desugar never reorders.
- **Desugaring never copies a subtree** ([architecture rule 3](iona-architecture.md#rules)). `if`
  becomes a match on `Bool`, `and` and `or` become `if`s, `?` becomes a match that returns the
  error, and a pipe into a function becomes a call; each mentions its operand once. A pipe into a
  method, like any method call, is left for Infer, which needs the receiver's type.

- **Nesting.** **Proposed.** The parser refuses to nest more than 256 expressions, blocks,
  patterns, types, kinds or session types inside one another, counting prefix operators
  (`-`, `not`) as well. Deeper input gives one `nesting-too-deep` diagnostic at the token where
  the limit is reached, and the enclosing list then skips past the rest of the entry. The limit
  is `iona_base::limits::MAX_SYNTAX_NESTING`. Operator, pipe, application and list chains are
  loops and do not count.

### Modules and names

- **Modules.** A source root holds a package's modules: module `a.b` is `a/b.iona` under it. The
  root is the directory of the entry file the driver is given (a package's `src/`). Paths that
  start with `std` name the standard library, which ships with the compiler and is written in
  Iona.
- **Imports.** `import a.b` binds the qualifier `b`, so every public name of the module is written
  `b.name`; `as q` renames the qualifier. `with x, T` also binds those names bare, and
  `with x as y` binds `x` bare as `y`. Import cycles are an error, and the diagnostic names the
  cycle.
- **Re-export.** `pub import a.b with x` also makes `x` (or its new name) a public name of the
  importing module. It needs a `with` list. A constructor is re-exported only when listed.
- **Prelude.** Every module sees the public names of `std.prelude`, which only re-exports from
  other `std` modules: `Int`, `Bool`, `True`, `False`, `Option`, `Some`, `None`, `Result`, `Ok`
  and `Err`, then `String` and the operator traits when they exist. A module's own declarations
  and imports take precedence over the prelude's names.
- **Namespaces.** Types (with traits, sessions, resources and aliases) and values (functions and
  constructors) are separate, so a record's constructor shares its type's name. Module
  qualifiers share the value namespace. Declaring or importing the same name twice in one
  namespace is an error~~.~~, except that constructors of different sum types may share a name.
- **Shared constructor names.** `Type.Ctor` always names one constructor. A bare shared name,
  in a pattern or an expression, is the constructor of the type expected there; where no type is
  expected, it is an error that says to write `Type.Ctor`. Importing the name `with` imports all
  of that module's constructors of that name. A constructor still may not share its name with a
  function, or with a record's or distinct type's constructor.
- **Shadowing.** A `let`, parameter or pattern binder may reuse any visible name, a local, a
  top-level or imported name, or a qualifier; the newest binding wins. One pattern may not bind a
  name twice.
- **Visibility.** `pub` exports a declaration. The constructors and fields of a `pub` type are
  visible wherever the type is, unless it is `opaque`. A function inside a type needs its own
  `pub`. Inside a module everything is visible. `tests` sees the module's names, and nothing
  outside `tests` sees names declared there.

### Spans for implicit events

Ownership diagnostics point at events the user did not write: a borrow, a copy, a drop at the end
of an arm or scope. Each points at the nearest token the user wrote: the name used, the call, the
`|` of the arm, or the closing `}` of the scope. The message names the event in words ("dropped
here, at the end of the block"), since the program has no `drop` to point at.

## Parse tree

**Proposed.** The parse tree is the AST. The parser does not desugar (architecture rule 3).

### Layout

Postorder, as in Carbon. Columns, one entry per node:

| Column | Type | Meaning |
| --- | --- | --- |
| `kind` | `u8` | the node kind |
| `token` | `TokenId` | the token the node is anchored at (its span) |
| `size` | `u32` | the number of nodes in its subtree, itself included |

A node's children are the subtrees immediately before it, and `size` lets a pass skip a
subtree in O(1). A node is 12 bytes. Error recovery inserts an `Error` node with the
subtree it could parse, so later passes see a well-formed tree.

### One forward pass

Postorder puts every leaf before its parent, so a bottom-up pass is one forward scan. The
design question is the information that flows the other way, from a parent or a later
sibling down to a child. Each case has a fixed answer:

| Information | Answer |
| --- | --- |
| A binder's scope (`let`, lambda parameters, match arms) | An **introducer** leaf opens the construct before its children: `LetIntro`, `FnIntro`, `ArmIntro`. A forward pass pushes a scope when it sees the introducer and pops it at the construct's node. |
| How a child is read (pattern or expression, `then` or `else` branch) | The same introducers. **Rule:** every construct whose children are interpreted differently from a plain expression opens with an introducer. |
| The expected type, for bidirectional checking | Carried on a stack. The child that supplies it comes first in source order (a callee before its arguments, `let x : T` before the value), so it is on the stack when the child arrives. |
| Forward references to top-level items | A module is a list of items. One scan over item headers (names and signatures, not bodies) runs before any body is checked. Bodies are then independent. |
| A method's receiver type, for dispatch | The receiver precedes the method node. If its type is still unknown at that point, the obligation is deferred to the end of its inference group, once; still unknown then is a user error asking for an annotation (as in Rust). |

The [surface syntax](#surface-syntax) is built for this pass. Its constructs open with an
introducer token, and methods and pipes put the data first: in `xs |> map (fn x -> x.len)`, `x`
has a known type when `x.len` is reached.

### Resolution

Resolve is the first forward pass: it adds one column, `res: u32`, meaning a `LocalId`,
`DefId` or nothing per node, and reports unknown names. The scope stack is its solver state
and is forgotten.

## Core

**Proposed.** Desugar writes the core, a fresh postorder array per function body, from the
resolved parse tree in one forward pass. Columns:

| Column | Written by | Type | Meaning |
| --- | --- | --- | --- |
| `kind` | Desugar | `u8` | the node kind, below |
| `payload` | Desugar | `u32` | per kind: `LocalId`, `DefId`, field index, literal index, child count, or an offset into `extra` |
| `size` | Desugar | `u32` | the number of nodes in the node's subtree, the node included; its children end just before it |
| `origin` | Desugar | `NodeId` of the parse tree | for diagnostics; the desugaring that made the node is implied by its kind |
| `ty` | Infer | `TypeId` | the node's type, zonked |
| `inst` | Infer | type-argument list in `extra` | for `Global` and `Method`: the instantiation |
| `evidence` | Infer | `EvidenceId` list in `extra` | for calls of bounded generics and trait methods: the evidence for each bound ([Traits](#traits)) |
| `mode` | Own | `u8` | for a path occurrence: move, copy, view or edit |
| `drops` | Own | CSR | per node, the places dropped there ([Handoffs](#handoffs)) |
| `roots` | Own | CSR, per reference local | the root locals of its origins |

Children are not stored. A node's subtree is the `size` nodes that end at its index, so its
children are found from the end of that range and need no pointers.

### The evaluation-order invariant

**Children appear in evaluation order, and postorder puts each node after its children.** So
a forward scan of the core visits the nodes in exactly the order the program evaluates
them. That makes the core a stack-machine program, and every front-end analysis a forward
abstract interpretation over it with a stack:

- **Infer** keeps a stack of types (and expected types).
- **Own** keeps Γ and a stack of places and values. Flow typing follows evaluation order, so
  Own needs exactly this traversal. A branch records the undo-log position at each
  `ArmIntro` and joins at the `Match` node ([Branches and joins](#branches-and-joins)).
- **Lower** keeps a stack of SIR operands.

None of them builds a tree, recurses, or visits a node twice.

### Node kinds

The core is the language after type-independent sugar is gone. It has no loops, no early
exit and no `if` (a match on `Bool`). Kinds, with their children in order:

| Kind | Payload | Children | Notes |
| --- | --- | --- | --- |
| `Lit` | literal index | none | integers, floats, string constants |
| `Local` | `LocalId` | none | a path root occurrence |
| `Field` | field index | the record expression | a chain `Local Field*` is one path occurrence, with one mode at its top node |
| `Global` | `DefId` | none | a function or constructor used as a value |
| `Call` | child count | callee, arguments | |
| `Method` | `SymbolId`, count | receiver, arguments | Infer fills `inst` and `evidence`; downstream treats it as a `Call` |
| `Construct` | `DefId` of the constructor | fields | records and variants |
| `LetIntro` | none | none | opens a scope |
| `Let` | none | `LetIntro`, value, pattern, body | The value is checked and evaluated before the pattern binds it. |
| `Assign` | none | target path, value | `Write` of the target |
| `Seq` | none | first, second | the first's value is unit |
| `ArmIntro` | none | none | opens an arm |
| `Arm` | none | `ArmIntro`, pattern, body | |
| `Match` | arm count | scrutinee, arms | by move or by reference: Own decides from the scrutinee's mode |
| `FnIntro` | none | none | |
| `Lambda` | parameter count | `FnIntro`, parameter patterns, body | |
| `Speculate` | none | body, `Ok` arm, `Err` arm | the result is matched at once ([Speculation](#ownership-after-a-speculation)) |
| `PVar`, `PWild`, `PLit`, `PCtor` | `LocalId` / none / literal / `DefId` and count | sub-patterns for `PCtor` | patterns |

There is no borrow node: every occurrence's use mode is inferred, and Own records it in the
`mode` column. There is no operator node: Desugar writes `a + b` as a `Method` call of the
operator trait family that the package's [arithmetic mode](#arithmetic-modes) selects.
Session, buffer and host operations are calls to intrinsics.

~~**Exhaustiveness is decided on the core, once, when a body is read.** The reader checks each `Match` for coverage, and each `Let` pattern for refutability, with the usefulness test of Maranget's algorithm over `PVar`, `PLit` and `PCtor` (`crates/iona-core/src/reader/exhaust.rs`).~~
**Exhaustiveness is decided on the core, once, after types are known.** Infer checks each `Match`
for coverage, and each `Let` pattern for refutability, with the usefulness test of Maranget's
algorithm over `PVar`, `PLit` and `PCtor` (`iona_core::exhaust`).
A match with a catch-all arm needs no check. A split buckets the rows by constructor in one pass,
so it costs the rows, not the constructors times the rows. Wildcard rows are copied into each
bucket, so the cost is the buckets times the wildcard rows, and the step budget bounds it. A
~~pattern nested deeper than 256 levels is not read, and a check that runs out of budget reports
`match-too-complex`.~~ A pattern nested deeper than `iona_base::limits::MAX_PATTERN_DEPTH` (256
levels) is `match-too-complex` whether or not its match has a catch-all arm. The reader reports it
once (the depth limit is the reader's and desugaring's), replaces that subtree by a wildcard, and skips the exhaustiveness check of its body, so no
later pass recurses past the limit. A check that runs out of budget also reports
`match-too-complex`. Lowering and `Own` take the patterns as given.

### Textual form

**Decided** for the typed core's tests. It is an S-expression form, deliberately not the
[surface syntax](#surface-syntax): it writes every type and use mode the front end infers. `;` starts a line comment.

```
file     = item*
item     = (data Name (Ctor field*)*)            field = (name type)
         | (intrinsic name (param*) type)         param = (name type)
         | (fn name (param*) type expr)
type     = Int | Name | (ref view type) | (ref edit type)
expr     = integer
         | (move path) | (copy path) | (view path) | (edit path)
         | (call name expr*)
         | (new Ctor expr*)
         | (let pat expr expr)                    pattern, value, body
         | (assign path expr)                     result is Unit
         | (seq expr expr)                        first must be Unit
         | (match expr (pat expr)*)
path     = name | path.field                      written as one atom, e.g. p.left.x
pat      = _ | integer | (bind name type) | (Ctor pat*)
```

- **Owned root.** `move` and `copy` give the place's type; `view` and `edit` give a reference to it.
- **Reference root, bare.** `move x` gives the reference itself. `view x` and `edit x` give a
  reference to the same target. `copy x` gives a copy of the target.
- **Reference root, with fields.** `copy`, `view` and `edit` go through the reference. `move`
  through a reference is rejected.
- **Assignment** through a reference writes the target.
- **Match on a reference** is a match by reference: each binder below it has type
  `ref m` of its field's type. On an owned value, binders are owned.

~~The reader derives each node's type from binder annotations and signatures, by synthesis alone. That is a temporary stand-in for `Infer`, and is deleted when `Infer` exists. The reader does not check ownership, exhaustiveness, or whether a view is written through.~~
The reader only parses, resolves names and checks what needs no types. Infer types textual and
surface programs alike; in a textual program, which writes every use mode and reference type, it
unifies them exactly. Neither checks ownership or whether a view is written through. Until the parser
exists, a node's `origin` is its source span.

### Capabilities

A type's capability is decided once, on the core, and every later layer reads it. **Recursive
data types are owned** (for the user to confirm: allowing an implicit deep copy later would
only accept more programs). A non-recursive data type is the meet over its fields, so it is
plain when every field is plain. A type that contains an owned type is owned. Own's copy rule
reads the flag; lowering carries it to the SIR `owned` flag. The core computes it with
`iona_core::capability`, from the strongly connected components of the type graph.

## Front-end passes

**Proposed** (question 6). The front end decides every fact in one of three passes per unit
of work, each a forward walk of the core. Each fact has exactly one deciding pass:

| Fact | Decided by | Why there |
| --- | --- | --- |
| Types and instantiations | Infer | |
| Trait evidence (which implementation each call uses) | Infer | Evidence needs types, and types need evidence (projections normalize through implementations), so they are solved together. |
| Host-effect rows | Infer | Rows follow calls and closures, and a callback's row unifies with its function type; a separate effect pass would redo the same unification. |
| Exhaustiveness of matches | Infer, in its check step | It needs the finished type of each scrutinee. |
| Use modes, path effects, reference validity, drops, contracts | Own | Modes depend on capabilities of finished types; deciding them during inference would mean revising them whenever a metavariable turned out copyable. |
| Size relations of recursive calls | Own | Own already tracks the path each local came from ([Termination](#termination)). |
| Termination and productivity | Terminate | A check over the size relations of one SCC. |
| Effect containment | a check after Own | Rows meet declarations only at declaration boundaries. |

So host effects are folded into type inference, while use modes and path effects are a
separate pass. Infer never looks at modes: a parameter declared `view T` accepts an argument
of type `T`, and Own decides that the occurrence borrows.

### Units of work

- **Infer** runs per *inference group*: an SCC of the call graph restricted to functions
  without a written signature. A function with a signature is a group by itself, because
  its callers use the signature and never its body. Public functions must have signatures,
  so most groups are single functions and run in parallel.
- **Own** runs per SCC of the full call graph, bottom up, as in the architecture: a recursive
  SCC iterates its contract summaries to a fixed point.
- **Terminate** runs per recursive SCC, after Own.

## Types and kinds

**Proposed.** One interned representation serves types, effect rows, session types and
kinds, so every later feature (higher-kinded types, associated type constructors) is a use of
it rather than a retrofit.

```
κ ::= Type | Row | Session | κ → κ                         kinds
τ ::= Int | Byte | Float | Buf | Frozen | Chan              primitive constructors
    | D                                                     a declared constructor (DefId)
    | α                                                     a type parameter (index, kind)
    | ?m                                                    a metavariable (inference only)
    | τ τ̄                                                   application, a spine: head and arguments
    | (τ̄) →ρ τ                                              a function, with its effect row
    | ref[m] τ                                              in signatures only: a parameter or result mode
    | Proj(Tr, τ̄, A, τ̄′)                                    an associated type A of trait Tr at τ̄, applied to τ̄′
ρ ::= { ℓ̄ } | { ℓ̄ | ?r } | { ℓ̄ | α }                       rows: a set of ROI atoms, open or closed
S ::= !τ.S | ?τ.S | ⊕{ℓ: S} | &{ℓ: S} | end | rec X.S | X   sessions, of kind Session
```

- Every constructor and parameter has a kind. `Buf : Type → Type`, `Chan : Session → Type`.
- **Application is a spine**, and a constructor may be partially applied: `Result Int` has
  kind `Type → Type`. There are no type-level lambdas, and type aliases are expanded at
  resolution and must be fully applied. These two restrictions make unification of
  higher-kinded types first order, decidable and principal, as in Haskell 98: unifying
  `?f a` with `Result Int String` matches arguments from the right, so `?f := Result Int`,
  `a := String`.
- Metavariables exist only inside one inference group's table; the interned table holds only
  zonked types.
- Capabilities are not part of a type. They are computed once per interned type and memoized
  (architecture, *Interning*); a type parameter's capability comes from its declared bound.
  A parameter with no bound stands for a value that may be moved and dropped, and not copied,
  so it cannot be instantiated with a strict type.

## Type checking

**Proposed** (question 5). Bidirectional Hindley–Milner over the forward pass.

- **Checking and inferring.** Where the expected type is on the stack
  ([One forward pass](#one-forward-pass)), a node is checked against it; otherwise its type is
  inferred and unified. Expected types make literals, lambdas and constructors precise
  without annotations: an integer literal is `Int`, unless `Byte` or `Float` is expected.
- **Unification** is structural on interned types, over union-find metavariables, with Rémy
  levels for the occurs check and generalization. Its cost is near linear.
- **Generalization** happens only at the top level, at the end of an inference group. Local
  `let` bindings are not generalized: generalizing them complicates inference with effects
  and modes and buys little ("Let should not be generalised", Vytiniotis, Peyton Jones and
  Schrijvers). Polymorphic recursion is rejected, so monomorphization terminates. A call within a
  recursive group may give each type parameter only one of the caller's own parameters or a type
  that mentions none. A type that nests itself inside its own arguments (`T[T[A]]`) is rejected
  too.
- **No subtyping.** Rows are sets with optional tails, unified by Rémy and Leijen's row
  rewriting (`{ℓ̄₁ | ?r₁} ~ {ℓ̄₂ | ?r₂}` gives `?r₁ := {ℓ̄₂ ∖ ℓ̄₁ | ?r}`, `?r₂ := {ℓ̄₁ ∖ ℓ̄₂ | ?r}`).
  A function's row is the union of the rows of what it calls; an effect-polymorphic
  higher-order function takes a row parameter. An index in an atom
  (`fs.read["/tmp/**"]`) is compared only by containment, at declaration boundaries.
- **Methods** are found by the receiver's head constructor and the method name, an O(1)
  table lookup built when declarations are read. If the head is still unknown, the call is
  deferred once, to the end of the group ([One forward pass](#one-forward-pass)).
- **Trait goals** arise as calls are met and go to the [trait solver](#traits).
- **Errors.** A type error yields an error type that unifies with everything, so one mistake
  produces one diagnostic.

**Residue:** the `ty` column (zonked), the `evidence` column, each function's generalized
signature with its bounds, its row, and for each atom of the row one provenance step (the
host operation at its span, or the callee it came from), which [audit](#audit) walks. The metavariable table, the pending goals and the
group's solver cache are dropped.

## Traits

**Proposed** (question 7).

### Declarations

- A trait declares methods (each with its effect row), associated types of any kind (so an
  associated type constructor needs nothing extra), and supertraits. A trait may take row
  parameters, so an implementation fixes its methods' effects (as in IsoRev's
  `Source[Item ! E]`).
- Implementations are explicit and **coherent**: at most one implementation applies to any
  goal. The orphan rule (an implementation lives in the module of its trait or of its type's
  head) means coherence is checked per module against dependency interfaces.
- There are no overlapping implementations, no specialization and no negative bounds.
- **Paterson conditions.** Each constraint in an implementation's `where` clause has fewer
  constructors and variables than the implementation's head, and no variable occurs more
  often. So the evidence tree for any goal is finite, and the solver terminates by
  construction, as a total language's compiler should.
- **Capabilities are not traits.** Copy, drop and send come from capabilities, computed per
  type, and bounded per type parameter. Rust's auto traits are coinductive and force its
  solver to handle cycles; Iona's solver never meets one.

### The solver

A goal is a trait applied to types. It is canonicalized (metavariables renamed in order) and
solved by:

1. If the goal's self type is a metavariable, defer it; deferred goals are retried when the
   group's other goals are done, and any still unsolved are an ambiguity error.
2. If the self type is a type parameter, take the evidence from the function's bounds,
   elaborated through supertraits once on entry.
3. Otherwise, look up the one implementation keyed by trait and head constructor, unify its
   head, and solve its `where` clauses as subgoals.

The result is an **evidence term**: `Impl(id, τ̄, ē)` for an implementation applied to types
and the evidence of its own constraints, or a reference to an evidence parameter of the
enclosing function. Evidence is interned (`EvidenceId`) and recorded in the `evidence`
column.

Goals with no metavariables or parameters are cached in a compilation-wide table. An entry
never changes once written, because the implementations visible to a module are fixed when its
dependencies' interfaces are loaded, so the table can be shared across threads without
invalidation. Goals that mention parameters are cached per group.

**Projections** are normalized lazily: `Proj(Tr, τ̄, A, …)` is replaced by the
implementation's definition once the self type's head is known. While it is unknown, the
projection stands for a fresh metavariable with a deferred goal relating the two. When the
self type is a parameter, the projection is rigid, and its bounds come from the trait's
declaration or the function's `where` clauses.

### How evidence flows to code

Generic SIR passes evidence explicitly ([SIR grammar](#grammar)). A function's bounds are
evidence parameters, and each call supplies evidence terms. A trait-method call on a type
parameter is `call Ord.cmp[T] with {e0}`. Monomorphization substitutes concrete evidence for
the parameters, and a trait-method call whose evidence is `Impl(id, …)` becomes a direct call
of that implementation's method, which is a table lookup. **Monomorphization never selects an
implementation**: the selection was Infer's, made once and carried as data.

### What Rust's redesigns teach

- **The next-generation trait solver.** Rust replaced a solver of ad hoc caches and eager
  normalization with one entry point over canonical goals, lazy normalization of projections,
  explicit cycle semantics and a global cache. Iona adopts the canonical goals, the lazy
  projections and the global cache, and avoids cycle semantics entirely by excluding the two
  sources of cycles (auto traits, and constraints that do not decrease). Specialization,
  which Rust has not made sound in a decade, is excluded.
- **Polonius** (the borrow checker, not the trait solver). It models each reference's
  *origin* as the set of loans it may come from, which is the origin-set design the proofs
  already use. Its first implementation, in Datalog, was too slow for production, and the
  current effort computes the same facts with a specialized, location-sensitive dataflow. The
  lesson is to state the rules declaratively (the Lean judgment) and implement them as a
  direct algorithm (Own's single walk). The cases Polonius exists to accept, such as
  returning a reference from one arm of a match and mutating in another, Iona's
  flow-sensitive judgment accepts already, because a by-reference match scopes the
  reference to its arm.

## Higher-kinded types and GATs

**Proposed** (question 8). Both follow from [kinds](#types-and-kinds) in the representation:

- **Kind inference** runs per group of data and trait declarations, by unification over
  kinds (the same union-find as types), with unconstrained kinds defaulting to `Type`. A
  parameter may also be annotated with its kind. IsoRev instead counted the arity at which
  each binder was used and stored that per declaration (`Check/Type/Kinds.hs`). That could
  not express a parameter passed bare to another constructor, or a kind of `Row` or
  `Session`, and every new feature needed its own special case.
- **Higher-kinded types** are type parameters of kind `κ → Type`, unified first order
  through spines.
- **GATs** are associated types whose kind is an arrow: `type Elem : Type → Type`. A
  projection takes the extra arguments. Bounds on projections (`where S.Item : Eq`) are
  ordinary goals whose self type is a projection, and equality constraints
  (`where S.Item == A`) are unification goals. Data declarations take `where` clauses, so a
  field may mention a projection of a parameter. IsoRev's iterator adapters were blocked by
  exactly these three gaps (open issue 60 there).
- **Monomorphization** normalizes every projection away: an instance has none.
- Out of scope: type-level computation beyond projections, rank-N types (closure contracts
  cover what higher-order code needs), and polymorphic recursion.

## Ownership checking

**Proposed** (question 14). Own computes the specification's judgment in one forward walk of
the typed core per function, inside the task for the function's SCC. Its code has one case
per rule of the judgment, named after the Lean constructor.

### State

All of it is local to the walk and forgotten when the walk ends.

| Structure | Contents |
| --- | --- |
| Γ | an array by `LocalId`: owned (with its type), a reference (mode, type, origins), or gone |
| Origin trie | per root (a local, or an abstract parameter root), nodes keyed by path steps (field, variant payload, `[*]`), in an arena |
| Registrations | each reference's origins, as pairs of a trie node and a creation time; up to eight, stored inline |
| Type buckets | only in a body with several reference parameters: per abstract root and type, a kill time |
| Clock | a counter, advanced at every borrow and every event |
| Undo log | every change to Γ and to kill times, with the log position at each `ArmIntro` |
| Scope stack | per open scope, the locals it introduced |
| Accesses | the parameter-rooted reads, writes (with types) and consumes so far: the contract being built |

### Kills are timestamps

Killing references never visits them. Each trie node carries three kill times, and an event
sets times instead of finding the references it kills. Each kill time is a pair: the time and
the node of the event that set it, so a diagnostic can name the cause
([Diagnostics](#provenance-the-passes-keep)). The latest kill time in a subtree
([The origin cap](#the-origin-cap)) is stored the same way.

- `Write(π)` at time *t*, from node *n*, sets `below(π) := (t, n)`: strict extensions of π
  die.
- `Consume(π)` at time *t*, from node *n*, sets `subtree(π) := (t, n)`, and
  `here(α) := (t, n)` for each strict prefix α of π: extensions of π, π itself and the
  references at its prefixes die.
- A registration at node *n*, created at time *c*, is dead when the time of `subtree(n)` or
  of `here(n)` exceeds *c*, or when some strict ancestor *a* of *n* has a time in `below(a)`
  or `subtree(a)` that exceeds *c*.
- A reference is live when all its registrations are. Own checks this at each use of a
  reference, which costs the path depth times the number of origins.
- **The alias kill**, in a body checked against abstract parameter roots: a write of type τ
  through root ρ sets, for every other root ρ′ not declared disjoint from ρ and every type σ
  inside a sum payload of τ ~~, the bucket of (ρ′, σ) to (t, n). The types inside the sum
  payloads of τ are memoized per type.~~ or inside the contents of a `Buf` or `Frozen` in τ
  ([callee aliasing](iona-semantics.md)), the bucket of (ρ′, σ) to (t, n). That set of types
  is memoized per type. A reference under ρ′ whose type is σ dies when that
  bucket's time passes its creation.

So a write costs O(1), plus the alias kill's O(parameters × payload types) in such a body; a
consume costs the depth of its path; a use costs depth × origins. Nothing costs in proportion
to the number of live references. Rolling an event back restores the pairs it overwrote.

### Branches and joins


- ~~At a match, Own records the time *t*ₘ on entry; all arms share it. Each `ArmIntro` records~~
  ~~the undo-log position.~~
- ~~Each arm's end rolls the log back to that position, and keeps what it rolled back as the~~
  ~~arm's diff.~~
- ~~At the `Match` node, Own joins:~~
  - ~~each local some diff changed, by the join rule: owned entries must agree; a droppable~~
    ~~value consumed in some arm gets a drop recorded in each arm that did not consume it; a~~
    ~~strict one is an error; references of one mode and type join to the union of their~~
    ~~origins, and any other disagreement is gone;~~
  - ~~each kill time some diff raised, re-applied as `(max(current, tₘ), n)`, where `n` is the~~
    ~~cause that arm recorded. If several arms raised the same kill time, `n` is the cause~~
    ~~from the first such arm in source order, so the result is deterministic. Re-applying~~
    ~~only the time would lose which event killed the reference. A reference created before the match is then dead if any arm killed it.~~
    ~~A reference created inside an arm has a time greater than *t*ₘ, survives only through~~
    ~~the joined value, and is judged only by the kills of its own arm, which it already~~
    ~~outlived.~~
- ~~The cost of a join is the size of the diffs. A kill re-applied at a join enters the~~
  ~~enclosing arm's diff, so the walk's total cost is linear times the nesting depth of~~
  ~~matches.~~

- At a match, Own records the time *t*ₘ on entry and the undo-log position. Each `ArmIntro`
  records the position, and each arm's end takes the arm's diff, the changes made since that
  position, and rolls the log back. Each arm's kills are kept as events with the times they
  happened.
- At the `Match` node, Own joins:
  - each local some diff changed, by the join rule: owned entries must agree. A local that one
    arm moved or dropped and another left owned is released once, after the join: Own records
    it as residue, ~~and the interpreter empties it when the match ends~~ and lowering releases it when the match ends. A strict local is an
    error. References of one mode and type join to the union of their origins, and any other
    disagreement is gone;
  - each kill some diff raised, replayed at its original time, not at *t*ₘ, with the cause it
    recorded. A kill replayed twice on the same place keeps the later time and its cause, so
    the cause is always the latest kill. A reference created before the match is dead if any
    arm killed it after its creation. A reference created inside an arm is judged by the kills
    of its own arm that follow it, the same way;
  - each released local gets one `Dropped` kill at the end of the match, after the replayed
    kills. It kills every reference into the local, including those the arms return.
- Binding a reference to a local, or to a pattern variable, creates no borrow, so the binder
  keeps the creation time of the reference it takes from the value. A binding that comes after
  a join therefore still sees the kills the join replays.
- The cost of a join is the size of the diffs. The join groups the diffs by local, so a local
  costs the arms that touched it, and each released local costs one kill. A kill replayed at a
  join enters the enclosing arm's diff, so the walk's total cost is linear times the nesting
  depth of matches.

The join is sound because a reference is dead exactly when a kill after its creation touched
its place on some path, and replaying each arm's kills at their own times keeps that relation;
keeping the earliest creation time only ever adds kills.

### Recursive types in the trie

A step whose type already occurs on the path to its parent (a list's tail, a tree's child) is
still a node, and that node is a **summary origin**: it stands for the place and every place
below it. Nothing is extended past a summary, so the depth under one root is bounded by the
number of types, and the summary's siblings stay precise. A list's tail therefore kills its own
writes and their descendants, but not its head.

### The origin cap

~~A reference keeps at most eight origins. A join that would exceed eight replaces the origins
under one root by a **summary origin** at their longest common prefix, which dies on any
kill at, above or below it. Each node also keeps the latest kill time anywhere in its
subtree, updated along the ancestors at each kill, so checking a summary costs the path
depth. A summary kills more references, never fewer, so it is sound. A rejection it causes
carries a note saying the origins were summarized. The cap bounds the registrations per
reference, and every cost above depends on that bound.~~

A reference keeps at most eight origins. A join that would exceed eight merges the origins of each root into one summary origin at their lowest common ancestor, which keeps the earliest creation time, and the summaries are grouped by root in one sort. If the roots still exceed eight, everything merges into one origin that every kill reaches. Each node also keeps the latest kill time anywhere in its subtree, updated along the ancestors at each kill, so checking a summary costs the path depth. A summary kills more references, never fewer, so it is sound, and the checker may reject more than it must: a write to a local outside a join of more than eight roots kills the reference (the corpus states this). A rejection a summary causes carries a note saying the origins were summarized. The cap bounds the registrations per reference, and every cost above depends on that bound.

### Calls, contracts and scopes

- **Calls.** A call applies the callee's contract: for each declared read, write (with its
  type) or consume of φ under parameter *i*, and each origin *o* of argument *i*, the event
  at *o* followed by φ. `disjoint` compares the two arguments' origins pairwise, at most 64
  comparisons. A returned reference's origins, stated as parameter paths, are rebased onto
  the arguments' origins. Invoking a closure applies its closure contract the same way. A call
whose callee's contract has no origins yet (the first iteration over a recursive component)
gives a reference with no origins, which refers to nothing; the component's contracts grow
from there. It is not an error.
- **The function's own contract** accumulates its parameter-rooted accesses, deduplicated by
  interned path. A recursive SCC iterates contracts to a fixed point (architecture,
  *Recursive SCCs*).
- **Scope end.** Ending a scope scans only the locals it introduced: a droppable owner gets a
  drop, a strict one is an error, and leaving consumes the scope's roots, so everything
  registered under them dies. A local a scope ends is unbound from then on, so an enclosing
  match's join does not see it: the end is recorded as a change, so each arm agrees.
- **Size origins.** A local bound by a pattern inherits the scrutinee's size origin, marked
  strict ([Termination](#termination)). A call within the SCC records its call matrix.
- **Capabilities, copy and drop** are memoized per interned type.

### Residue

~~The `mode` column; the `drops` CSR; the drops at the ends of arms, as a list sorted by
arm, which the interpreter executes by emptying each local (scope ends empty the locals a scope
binds, which the interpreter does already); the releases, as a list sorted by match, which
the interpreter executes by emptying each local when the match ends (scope ends empty the
locals a scope binds, which the interpreter does already); for each reference local, its **roots** (the root locals
of its origins, at most eight), which the SIR verifier checks; the function's contract; and
its call matrices. Γ, the trie, the buckets, the undo log and all origins are forgotten.~~

The `mode` column; the drops at the ends of matches, as a list sorted by match (`drops`), the drops at the ends of scopes, as a list sorted by scope, each naming the local it ends (`scope_drops`), with the function's parameters at its own end; the assignments whose target holds a value, which lowering turns into a replacement and a drop of the old value (`assigns_full`); for each reference-valued node and binder, its **roots**: the root locals of its origins, at most eight, or unknown when the origins are summarized to any place (`node_roots`); which parameters the result may refer to (`returns`); the function's contract; and its call matrices. Γ, the trie, the buckets, the undo log and all origins are forgotten. Lowering reads this residue in one forward pass per function and computes none of these facts itself.

Kills are not passed on. A kill list per write is proportional to the references killed in
every arm, which is quadratic in the worst case. And every later layer preserves evaluation
order, so a use that preceded a write still precedes it after lowering, and the optimizer
reorders memory operations only across distinct alias classes. Reference validity is
therefore decided once, by Own. Its correctness comes from the Lean correspondence and from
differential tests against a decision procedure written in Lean (architecture, *Keeping the
implementation and the proofs the same rules*).

## Termination

**Proposed.** Totality includes termination ([specification](iona-semantics.md#totality)):
every recursive function terminates, and every infinite process is productive.

### What counts as smaller

- **Structural.** A local bound from a constructor payload of a value is smaller than that
  value. Own already knows each local's source path, so it records each local's *size
  origin*: the parameter it was carved from, and whether a constructor step was taken.
- **Size contracts.** A signature may state that a result is `smaller(p)` than parameter
  `p` (strictly) or `stepped(p)` (an endpoint that has taken at least one session action).
  Intrinsics declare them, and the checker trusts those; a library function's claim is
  verified from the size origin of what it returns.
- **Counting.** `Int` has the well-founded order `a ≺ b ⇔ 0 ≤ a < b`. The intrinsic
  `int_pred : Int → Option Int` returns `n − 1` when `n > 0` and declares `smaller(n)`, so a
  counting loop is recursion on a countdown, and the library writes ranges once over it. No
  arithmetic reasoning happens in the checker.
- **Sessions.** Recursive session types `rec X.S` are iterative: a process may follow one
  forever if it is productive. The session intrinsics declare `stepped` on the endpoint they
  return.

### The check

Own records, for each call between functions of the same SCC, a **call matrix**: for each
callee parameter and caller parameter, whether the argument is strictly smaller (`<`), at
most equal (`≤`), stepped, or unrelated (`?`). Terminate then applies the **size-change
principle** (Lee, Jones and Ben-Amram): every infinite sequence of calls must carry an
infinite descent in some parameter. A step on an iterative session counts as a strict
entry, so a cycle that communicates every time around is productive rather than
non-terminating.

- **Fast path.** A single self-recursive function is checked by finding a lexicographic
  order on its parameters, greedily: pick a parameter that never grows in any remaining call
  and strictly shrinks in some, drop those calls, repeat. This is O(p² · c) for p
  parameters and c recursive calls, and covers almost all recursion.
- **General path.** Mutually recursive SCCs, and self recursion the fast path rejects, use
  the size-change closure of the call matrices. Its worst case is exponential in the size of
  the SCC, not in the program, so it runs under a budget of matrices per SCC. Exceeding the
  budget is the diagnostic `termination-too-complex`, which names the SCC.
- A function of the SCC used as a value inside the SCC (passed to a higher-order function)
  is a call with an all-`?` matrix, so it fails the check. Recursion through a higher-order
  function (`size t = 1 + sum (map size t.children)`) is rejected until sized parameters
  exist ([queue](#queue)).
- A call through an evidence parameter cannot close a cycle: by the Paterson conditions, it
  reaches an implementation for a strictly smaller type.

Terminate reads the call matrices and forgets them: termination is a check, and no later layer
needs its evidence.

## SIR

**Proposed.** The Structured IR is the first representation in which every ownership action
is explicit, and the last that is generic. Its responsibilities:

- state each move, copy, borrow, write and drop, and each reference's roots, so no later
  layer reasons about source ownership;
- keep the structure (regions) that makes scope end, reference lifetime and speculation
  local;
- carry types, effect rows and path-effect contracts, for monomorphization, the parallel
  scheduler and interfaces;
- be checkable by a linear-time verifier.

### Model

SIR follows Rust's MIR in using **places**, not SSA values, for owned data, because Iona
writes through edit references into owned locals, and a place is what a reference points to.
It differs from Rust's MIR in keeping **structured regions** instead of a control-flow graph,
because Iona's ownership is structured (no loops, joins at matches) and region ends are where
drops and reference deaths are checked.

- A **local** (`_n`) is a typed storage location, declared at the head of a region and
  live until the region ends. Locals hold owned values, references and plain values alike.
- A **place** is a local or a dereferenced reference local, followed by field steps.
- An **operand** reads a place by `move` or `copy`, or is a constant.
- Every place is either *initialized* or *empty*. Assignment fills an empty place; `move`
  and `drop` empty it; `replace` swaps a full place's value.
- A reference type is `ref[m] τ`, with no path. Paths and origins were Own's solver state;
  what SIR keeps of them is each reference local's roots, the locals it borrows from.
- A match arm binds the payload fields as new locals: owned ones by a move match, references
  by a view or edit match. A path into a sum payload exists only inside such an arm, so places
  need no variant steps.

### Grammar

The textual form is used for dumps and tests and maps one to one onto the arrays.

```ebnf
module    = { item } ;
item      = fn | data | intrinsic ;

fn        = "fn" GLOBAL [ tparams ] "(" [ param { "," param } ] ")" "->" type
            "!" row [ contract ] region ;
param     = LOCAL ":" type ;                      (* a reference parameter has type ref[m] τ *)
tparams   = "[" tparam { "," tparam } "]" ;
tparam    = TVAR [ ":" kind ]
          | EVAR ":" GLOBAL [ targs ] ;           (* an evidence parameter: one bound *)
kind      = "Type" | "Row" | "Session" | kind "->" kind | "(" kind ")" ;
contract  = "where" clause { "," clause } ;
clause    = ( "reads" | "writes" | "consumes" ) path [ ":" type ]
          | "disjoint" "(" LOCAL "," LOCAL ")"
          | "returns" "from" path { "|" path }
          | ( "smaller" | "stepped" ) LOCAL         (* size contract of the result *)
          | "captures" path ":" type ;            (* a closure contract *)

region    = "{" { decl } { stmt } "}" ;
decl      = "let" LOCAL ":" type [ "of" LOCAL { "," LOCAL } ] ";" ;
                                                  (* empty until assigned; "of": a reference's roots *)

stmt      = place "=" rvalue ";"                  (* fill an empty place *)
          | "replace" place "," operand "->" LOCAL ";"   (* Write(place); the old value goes to an empty local *)
          | "drop" place ";"                      (* Consume(place) *)
          | "release" LOCAL ";"                   (* a maybe-full local: drop it if it holds a value, then leave it empty *)
          | ~~"block" region~~
          | "block" [ LABEL ] region          (* a labelled block is the target of exits to it *)
          | "exit" LABEL ";"                  (* ends this path by leaving the enclosing labelled block LABEL: the regions it leaves hold no owned value, and its paths join where it ends *)
          | "match" place "by" mode "{" { arm } "}"
          | "speculate" LOCAL region "{" arm arm "}" ; (* the region fills LOCAL : Result[T, E], E plain;
                                                     the Ok and Err arms then match it by move *)

arm       = ~~CTOR "(" [ LOCAL { "," LOCAL } ] ")" "=>" region ;~~
arm       = ( CTOR "(" [ LOCAL { "," LOCAL } ] ")" | CONST | "_" ) "=>" region ;
                                                  (* a constructor arm of a data match; a literal or the default "_" arm of a match on Int, the default last *)
                                                  (* ~~on a data match, a default "_" arm last, which takes the constructors no other arm names and binds nothing~~ *)
mode      = "move" | "view" | "edit" ;

rvalue    = operand
          | "borrow" ( "view" | "edit" ) place
          | "construct" CTOR [ targs ] "(" [ operand { "," operand } ] ")"
          | "call" callee "(" [ operand { "," operand } ] ")"
          | "closure" GLOBAL [ targs ] "[" [ operand { "," operand } ] "]" ;
callee    = GLOBAL [ targs ] [ evid ] | operand ; (* a definition, an intrinsic, or a closure value *)
evid      = "with" "{" evidence { "," evidence } "}" ;
evidence  = EVAR | IMPL [ targs ] [ evid ] ;      (* a bound of this function, or an implementation applied *)

operand   = "move" place | "copy" place | CONST ;
place     = [ "*" ] LOCAL { "." FIELD } ;         (* "*" dereferences a reference local *)

type      = TVAR | GLOBAL [ targs ] | "ref" "[" ( "view" | "edit" ) "]" type
          | "(" [ type { "," type } ] ")" "->" type "!" row ;
targs     = "[" type { "," type } "]" ;
row       = "{" [ label { "," label } ] [ "|" RVAR ] "}" ;
path      = LOCAL { "." FIELD | "[*]" | "<L>" | "<R>" } ;   (* "<L>", "<R>": the parts of a split *)
```

`_0` is the result place, as in Rust; a function fills it on every path. A match or block
that produces a value fills a destination place declared before it, in every arm. There is
no `yield` or `return`.

### Why each construct is there

| Construct | Earns its place because |
| --- | --- |
| `=` with `move` / `copy` operands | moves and copies are the ownership actions the verifier counts; at a type parameter, `copy` and `drop` are abstract and monomorphization makes them concrete |
| `borrow` | creates a reference; the verifier checks its root outlives it |
| `replace` | is `Write(π)`; returning the old value makes its drop explicit |
| `drop` | is `Consume(π)` with nothing received; scope-end drops are written out |
| `of` on a reference local | carries the roots Own found, so the verifier can check that a reference does not outlive what it borrows from |
| `match` | is the only branch, and the only way into a sum payload |
| `block` | scopes locals, so storage and reference lifetimes end at a known point |
| `exit` | ends a path inside a labelled block, so a chain of arms can fail a test and fall to the next arm without copying a body; the paths join where the block ends |
| `speculate` | needs a region: the trail opens and closes around it, and its checks (no host effects, no session operations, a plain error type) are local to it |
| `construct`, `closure` | build values whose layout monomorphization decides |
| `call` | is every operation with a signature: definitions, closures and intrinsics |

~~There is no `retain` or `release` (a `copy` or `drop` at a counted type, expanded in MIR), no~~ There is no `retain` (a `copy` or `drop` at a counted type, expanded in MIR); `release` is the statement above, for a maybe-full local, and no
session operation (endpoint types change state through intrinsics, and choice is a `match`
on what `offer` returns), no buffer operation and no arithmetic operator, and no kill
([Ownership checking](#residue)). ~~Thirteen~~ Fourteen constructs in all.

### Verifier

One forward pass per function, linear in its size. It checks:

- every operand and result has the type the construct requires;
- every place is initialized where it is read, moved, dropped or replaced, and empty where
  it is assigned; the state is tracked per local, and per field for partially moved
  records, so the cost is bounded by type depth;
- at the end of a region, every local it declared is empty; a strict value is never dropped;
- ~~both arms of a match leave each outer place in the same state;~~
- at a match, each outer place is full, empty or maybe-full after it. Where the arms agree, that
  state stands; where they differ, the place is maybe-full. A maybe-full place may only be
  released, and `release` is checked at run time (a flag, or a null pointer for a heap value).
  Joining full with empty gives maybe-full, and maybe-full absorbs both.
- every root of a reference local is declared in an enclosing region, and no reference local
  is used after one of its roots is moved or dropped (released, too). A write does not kill a
  reference: Own has judged it. Consuming a reference local kills nothing, since a reference owns
  nothing; a copy of a reference carries its roots, and so does a call that returns one;
- a function that returns a reference has roots that are reference parameters: the `of` clause
  of its signature, or by default every reference parameter. A returned reference rooted in a
  local is rejected;
- ~~a match on `Int` has literal arms, distinct, and a default arm last; it binds nothing and is
  by move;~~
- a match on `Int` has literal arms, distinct, and a default arm last; a match on a data type has
  constructor arms and may end in a default arm that takes the constructors no other arm names.
  Neither kind of default arm binds anything, and a literal arm on a data type is rejected;
- an `exit` names an enclosing labelled block, and the regions it leaves hold no owned value. A
  block's paths join at its end: each local a path changed is joined once, with the state each
  path leaves it in;
- inside `speculate`, no call has a host or `session` label in its row, and the result's error
  type is plain; its `Ok` arm starts from the state after the region, its `Err` arm from the
  state on entry.

The verifier does **not** re-prove reference validity at the level of paths: that would mean
recomputing Own's origin tries, which rule 1 forbids ([Ownership checking](#residue)). It
catches what lowering can break: losing a drop, letting a reference escape its roots,
leaving a place in different states on two arms.

The implemented subset (`crates/iona-sir`) is first-order and monomorphic: `Int`, data types,
`ref[m] T` of those, calls, prelude intrinsics and an empty effect row. It has no `speculate`,
`closure`, evidence or counted types. Its textual form is ASCII:
`data NAME [owned] [group G] = C(f: T) | D`, `intrinsic NAME(p: T) -> T`, `fn NAME(p: T) -> T !{} { ... }`,
`let x: T [of r];`, `replace P, OP -> L;`, `release L;`, `drop P;`,
`match P by move|view|edit { C(b) => { ... } }`, with `P = RV;` for a fill. A declaration
comes before its first use. The verifier reports each check by a code: `type`, `copy-owned`,
`mode`, `place-state`, `maybe-full`, `scope`, `root`, `dead-reference`, `match` and `return`.

- **Dead paths.** `unreachable;` ends its path. Its arm is dead, a dead arm is left out of
  the joins after its match, and a function whose every path ends in `unreachable` has no
  result to check.
- **Unknown roots.** `of *` marks a reference whose origins are summarized to any place. The
  verifier treats it conservatively: it borrows from every owned local and reference
  parameter, and a call with an unknown result lets every reference argument flow into it.
- **Capabilities.** A data type's `owned` flag is set by lowering from the core, where it is
  decided. The verifier only checks that the flag agrees with the type's capability. The
  recursive group (`group G`, the representative of the type's strongly connected component) is
  decided by the core the same way. The verifier checks that each group names a type that is its
  own group, and nothing more: a finer partition only makes the glue recurse more.
- **Joins are linear.** An arm records only the locals whose state it changed. A local a nested
  match released is back at its starting state, so it is not re-recorded at each enclosing
  join; a deep nest of matches verifies in time linear in its size. ~~A labelled block keeps the
  same bound: it records the locals it changed, each with its state when first changed, so an
  exit reads only those. A block end drops records that are back in their recorded state, and a
  join leaves out locals whose region has closed, so a chain of arms verifies in time linear in
  its arms.~~ A labelled block keeps no record of its own while it is open: an exit or a block end
  reads the undo-log entries since the block began, so its cost is the changes on its paths, and
  it does not depend on how many blocks are open. A join leaves out locals whose region has
  closed, so a chain of arms verifies in time linear in its arms, and a deep nest of chain-form
  matches in time linear in its size times its depth (`deep-chain-matches` in the scaling checks).

## MIR

**Proposed.** The Machine IR is monomorphic SSA in which source types are gone. Its
responsibilities: fix data layout, expand copies and drops, turn tail calls into loops where
possible, and give the optimizer and both back ends (bytecode and, later, ~~Cranelift~~
our own native lowering) one input.

### Model

- Values are SSA, with three types: `i64`, `f64` and `ptr`. Narrow integers exist only in
  memory: a narrow load extends to `i64` and a narrow store truncates. Booleans and tags are
  `i64`.
- **Every operator is total.** Integer operators wrap; `div` and `rem` follow the
  specification's total definitions; shifts take their count modulo 64; `f2i` saturates.
  The overflow operators (`ovf add`, `ovf sub`, `ovf mul`) return the wrapped result and a
  flag, from which the library builds the checked, overflowing and saturating forms.
- **Layout** is decided once per type when MIR is built and recorded in the layout table. A
  small non-recursive value (up to a fixed width, initially four words) is *flattened* into
  several SSA values and passed as several arguments. Anything else lives in memory: a
~~  stack slot if it does not escape, or a heap object.~~
  stack slot if it does not escape (the verifier checks the escape rule; see [Checks the verifier makes](#checks-the-verifier-makes)), or a heap object.
- Blocks take parameters instead of phi nodes. A function is a list of blocks; the first is
  the entry and its parameters are the function's.
- **Alias classes.** Each memory access carries the root it goes through: a distinct owned
  root, or a parameter root. Linearity makes two distinct owned roots disjoint, and the
  signature's `disjoint` clauses make two parameter roots disjoint. This is the ownership
  residue the optimizer needs to reorder memory operations; it never reconstructs it.
- **Effect classes.** Each call carries its callee's class: pure, reads (alias classes),
  writes (alias classes), or host. Taken from the callee's row, it licenses reordering and
  parallel scheduling.

### Grammar

```ebnf
fn       = "fn" GLOBAL "(" [ vdecl { "," vdecl } ] ")" "->" "(" [ mty { "," mty } ] ")"
           "{" { slot } block { block } "}" ;
slot     = SLOT ":" SIZE "," ALIGN ";" ;
~~block    = BLOCK "(" [ vdecl { "," vdecl } ] ")" ":" { inst } term ;~~
block    = BLOCK "(" [ vdecl { "," vdecl } ] ")" ":" { inst } term ;   (* the entry block takes no parameters: the function's header declares them *)
vdecl    = VALUE ":" mty ;
mty      = "i64" | "f64" | "ptr" ;

~~inst     = [ VALUE { "," VALUE } "=" ] op ";" ;~~
inst     = [ VALUE [ ":" mty ] { "," VALUE [ ":" mty ] } "=" ] op ";" ;   (* a result may be annotated with its type; one is required where the op does not give it (an indirect call, a call through an unknown callee, an intrinsic it does not type); a load with no annotation is i64 *)
op       = "const" mty LITERAL
         | "func" GLOBAL                          (* a function's code, as i64 *)
         | binop VALUE "," VALUE
         | "ovf" ( "add" | "sub" | "mul" ) VALUE "," VALUE   (* two results: value, overflow flag *)
         | unop VALUE
         | "ptr.add" VALUE "," VALUE              (* ptr + i64 bytes *)
         | "slot" SLOT                            (* the address of a stack slot *)
         | "load" width mem
         | "store" width mem "," VALUE
         | "alloc" LAYOUT
         | "free" VALUE
         | "retain" VALUE
         | "release" VALUE "," GLOBAL             (* GLOBAL: the drop function for when the count reaches zero *)
~~         | "call" callee "(" [ VALUE { "," VALUE } ] ")" [ "!" eclass ]~~
         | "call" callee "(" [ VALUE { "," VALUE } ] ")" [ ":" sig ] [ "!" eclass ]   (* the sig is required when the callee is a VALUE *)
         | "intrinsic" INTRINSIC "(" [ VALUE { "," VALUE } ] ")" ;
~~callee   = GLOBAL | VALUE ;~~
callee   = GLOBAL | VALUE ;   (* a VALUE callee is a function's code, from "func", and is called through the signature written after the arguments *)
sig      = "(" [ mty { "," mty } ] ")" "->" "(" [ mty { "," mty } ] ")" ;
mem      = VALUE "+" OFFSET [ "@" ALIAS ] ;
width    = "u8" | "i8" | "u16" | "i16" | "u32" | "i32" | "64" ;

binop    = "add" | "sub" | "mul" | "div" | "rem"
         | "and" | "or" | "xor" | "shl" | "shr" | "sar"
         | "eq" | "ne" | "lt" | "le" | "ltu" | "leu"
         | "fadd" | "fsub" | "fmul" | "fdiv" | "feq" | "flt" | "fle" ;
unop     = "neg" | "not" | "fneg" | "i2f" | "f2i" | "fbits" | "bitsf" ;   (* fbits, bitsf: reinterpret f64 as i64 and back *)
eclass   = "pure" | "reads" "(" ALIAS { "," ALIAS } ")"
         | "writes" "(" ALIAS { "," ALIAS } ")" | "host" ;

module   = "module" NAME { layout | type | intrinsic | entry | fn } ;
layout   = "layout" LAYOUT SIZE ALIGN [ "ptrs" OFFSET { OFFSET } ] ;
type     = "type" TYPE "{" { CTOR ( LAYOUT | "none" ) [ "(" FIELD ":" dty { "," FIELD ":" dty } ")" ] } "}" ;   (* a data type, its constructors in tag order; "none" for a tag type's constructors *)
dty      = "int" | "ref" | TYPE ;   (* a printed type: an integer, an opaque reference, or a data type of the module *)
intrinsic = "intrinsic" INTRINSIC "(" [ mty { "," mty } ] ")" "->" "(" [ mty { "," mty } ] ")" ;
entry    = "entry" NAME GLOBAL [ "->" dty ] ;   (* a function the host may invoke, and the type its result is printed at *)

term     = "jump" target
         | "branch" VALUE "," target "," target
         | "switch" VALUE "[" { INTEGER ":" target } "]" "default" target
         | "return" [ VALUE { "," VALUE } ]
~~         | "tail" callee "(" [ VALUE { "," VALUE } ] ")"~~
         | "tail" callee "(" [ VALUE { "," VALUE } ] ")" [ ":" sig ]   (* the sig is required when the callee is a VALUE *)
         | "unreachable" ;
target   = BLOCK "(" [ VALUE { "," VALUE } ] ")" ;
```

A name that is not a bare identifier, such as a generic instance's `List[Int].Nil`, is written
in double quotes, after its sigil if it has one, so dumped MIR reads back.

### Why each instruction is there

- **Scalars, `ptr.add`, `load`, `store`, `slot`, control flow:** the irreducible machine.
  Operator families share one instruction with an operator field, so adding an operator is an
  enum case, not an instruction form.
- **`ovf`:** checking overflow is one native instruction, and a back end must see the
  operation whole to use it.
- **`alloc`, `free`:** the runtime's allocator. `alloc` takes a layout so the VM can size
  and check the object.
- **`retain`, `release`:** reference-count elision and reuse (architecture, *Optimization*)
  reason about them as pairs; expanded into loads and branches they would be invisible.
- **`call`, `tail`, `intrinsic`:** user code, guaranteed tail calls (iteration is recursion,
  so a tail call must not grow the stack), and runtime services.
- **`unreachable`:** code the compiler proved dead, such as an arm on an empty type. Reaching
  it is a fault. There is no `stop` instruction: stops arise only inside runtime services
  (allocation, a call that exceeds the stack, an intrinsic), never from emitted code.

Not instructions: suspension (a task switch happens inside an intrinsic, since the VM's frames
are data; see [Interpreter](#interpreter)), speculation (trail intrinsics and logged
instances; see [Speculation](#speculation)),
closures (an `alloc` and stores; a call through one is `call VALUE`), checked buffer access
(intrinsics returning a result), and tags (a load). Twenty-one instruction forms in all,
three of which carry an operator from a family of about thirty.

### Checks the verifier makes

These rules are part of the MIR definition. The verifier enforces them, and the emitter relies
on them.

- **Reducible control flow.** Every loop has one entry, its header, which dominates the loop's
  blocks. A function whose control flow is irreducible is rejected, with the diagnostic code
  `irreducible`, at the terminator of the block whose edge makes the flow irreducible.
- **Slot escape.** A slot-derived pointer is an address from `slot`, or a pointer computed from
  one through `ptr.add`, a block parameter, or a pointer result of a call given one. Such a
  pointer may be stored only to a slot-derived address. It may not be returned, passed by a
  tail call, or carried on a back edge. A loaded value is slot-derived only when its address is
  slot-derived and the function stores a slot-derived pointer somewhere; a load from any other
  address is never slot-derived. Passing a slot-derived pointer to an ordinary call is allowed.
  The rule is local to the function, so a callee may store a pointer parameter it received into
  the heap, and the static rule does not see that. The VM catches it at run time, while the
  slot's frame still exists.
- **Signatures.** An indirect call or tail call is written with its signature after the
  arguments, as in `call %f(%a) : (i64) -> (i64)`. The verifier checks the arguments against
  the signature's parameter types, takes the result types from it, so an indirect call needs no
  result annotation, and requires an indirect tail call to return the function's results. An
  intrinsic's arguments are checked against its declared types.
- **Frame size.** ~~A function's registers, its parameters, four scratch registers, and the widest
  call window or return or tail argument list, must fit in 256. A larger frame is rejected, with
  the diagnostic code `frame`.~~ A function's parameters, its four scratch registers and the widest
  argument list of its calls, intrinsics, tail calls and returns must fit in 256 registers, and a
  result always needs one. The reader checks this for every accepted program: a function with more
  than 251 parameters is rejected at its name, and a call whose arguments do not fit beside the
  caller's parameters and scratch registers is rejected at the call, both with the diagnostic code
  `frame`. The verifier's check is the same rule and is a guard only.

### Building MIR from SIR

One pass over each SIR instance:

- ~~locals become SSA values, or stack slots when borrowed;~~
- a local filled once, and never borrowed or released, is an SSA value. A match destination,
  filled once by every arm and nowhere else, is a join block parameter, and its value is each
  arm's fill. Any other local lives in a stack slot, with a flag word beside it if it is
  released. The planning pass is linear: it counts fills, borrows and releases once, and no
  arm's fills are copied for another arm;
- `copy` and `drop` expand by the type's capability: plain is nothing, counted is
  `retain` / `release`, owned is a call to the type's generated copy or drop function;
- `match` becomes a `switch` on the tag; regions become blocks, and the destination place
  becomes a block parameter;
~~- a self tail call becomes a jump to a loop header; other tail calls become `tail`;~~
- a call is in tail position when it assigns `_0` from a function and nothing that matters runs
  after it on its path. An exit continues at the end of its block, so a call before an exit to a
  block that ends the function is in tail position; an unreachable statement does not count.
  Such a call becomes
  `tail`, unless an argument is a reference rooted in a local of this frame, which would point
  into this frame's slots. ~~A drop or a release after the call takes it out of tail position, so
  it is an ordinary call.~~ An owned value that is still live at a call in tail position, and that no argument
  borrows from, is dropped before the call, so the call stays a tail call: loops are tail calls,
  and must run in constant space. The implementation emits `tail` for every tail call; a self call that
  becomes a jump to a loop header is a later optimization;
- `speculate` becomes a trail enter, the region, and a branch on the result's tag: to a commit
  and the `Ok` arm, or to an abort and the `Err` arm; in a logged instance, each store is preceded by a log call, each `free` becomes
  a deferred free, and each call through a value goes to its logged twin
  ([Speculation](#speculation)).

The verifier checks SSA dominance, types and block-argument counts in time near-linear in
the function size.

- **Tail calls.** ~~A call in tail position is a tail call.~~ A call in tail position to a
  function in the caller's own recursive group (a strongly connected component of the call
  graph) is a tail call; only such a call can grow the stack without bound. Other calls keep the
  normal drop order. Where several tail calls to one function need the same drops, they share
  one block that drops and calls. Lowering decides which calls are tail calls; the verifier
  checks them. Calls through values (closures) need their own rule when they are built. Lowering writes the function's result
  straight to `_0` when a node's value is the result (not for a reference result), so a call
  there is a direct `_0 = call` the builder can make a tail call. A release of a local that
  holds no heap value is a flag store that ends with the frame, so it does not stop the tail
  call. Statements after a tail call on the same path are dead and are skipped. A tail call
  whose argument borrows from the frame is not made.

### Heap layout and generated glue

A data type whose constructors all have no fields is an integer tag, a word. Any other data
type is a heap object: word 0 is the constructor's tag, and field *i* is at byte offset
8(*i*+1). A value of such a type is a pointer, and moving it moves the pointer. Flattening
small values into words is a later optimization. Each constructor's layout lists the offsets
of its heap-typed fields, so a collector or a check can find them.

Each heap type gets three generated functions. A *recursive group* is a strongly connected
component of the field graph: two data types are in one group when each reaches the other through
fields. The core decides the groups once, with the capabilities, and SIR carries them as
`data T group G`, written only when the group is not the type itself. A field is *walked* when it
is a heap field of a type in the same group as the type being walked. A field of another group is
called, as before. The groups form a DAG, so the frames of the glue are bounded by the nesting of
groups and not by the depth of a value.

- `T.drop(p)` calls the drop functions of its fields that are not walked, and frees the object. ~~It
  drops the fields that are not the spine, calling their drop functions, and frees the object. The
  spine is the last field of the type's own type (the tail of a list). It is iterated in a loop,
  not called, so a long list is dropped in constant frame space.~~ The walked fields are iterated:
  the last walked field is the next object of a loop, and each other walked field is pushed on a
  worklist. The worklist is a linked stack of heap cells, each with a kind (which type of the group
  the object is), the object and the rest of the stack. A cell is allocated when it is pushed and
  freed when it is popped, and the loop ends when the stack is empty. So a list allocates no cell,
  and a drop of a branching structure allocates one cell per pending subtree. It can therefore stop
  with heap-exhausted, where a list cannot. A null pointer is an empty field, and drops nothing.
- `T.copy(p)` makes a one-word hole in its own frame and calls `T.copy_into(p, hole)`, which
  builds each new object, stores its pointer into the hole, and walks the fields the same way.
  ~~It builds each new cell, stores its pointer into the hole, and loops along the spine. A long
  list is copied in constant frame space.~~ A walked field's copy has a hole inside the new object,
  and its worklist cell carries the source, the hole and the rest of the stack.
- A group of one type has its loop in `T.drop` and `T.copy_into`. A group of several types has
  one loop per operation, shared by its members: a top block selects the member's head by its
  position, and each member's `T.drop` and `T.copy_into` pass their position to it. The loop has
  one entry, so its control flow is reducible.
- Moving a field out of a record stores null in its place, so the drop of a partly moved
  record skips that field.

Loop back-edges carry only heap pointers, never addresses into a frame, so no slot pointer
escapes a glue function. A hole in a worklist cell is an address inside a heap object, not in a
frame. The verifier's slot rule applies to these functions unchanged.

### Data representation

The VM has no string, array or vector type. It has words, and heap objects reached through
`ptr`. Strings and arrays are library types built from the primitive buffer types
([Intrinsics](#intrinsics-and-the-standard-library)):

| Type | Defined in | Machine representation |
| --- | --- | --- |
| `Buf[T]` | primitive | `(ptr, i64)`: the fill mark beside a pointer to a heap object holding the capacity, then the elements inline at `T`'s memory layout (`Byte` one per byte, a flattened record as its words) |
| `ref[m] Slice[T]` | primitive | `(ptr, i64, i64)`: buffer, start, length |
| `Frozen[T]` | primitive | one `ptr` to a counted object of the same shape |
| `Vec[T]` | library: a `Buf[T]` with a growth policy | `(ptr, i64)` |
| `Bytes` | library: `{ data : Frozen[Byte], start : Int, len : Int }` | `(ptr, i64, i64)`; a slice is O(1) |
| `String` | library: `Bytes` that is valid UTF-8 | `(ptr, i64, i64)` |
| `List[T]` | library: a recursive enum | `ptr` to one heap cell per `Cons` |
| `Option[T]` | library: an enum | a tag word plus `T`'s words, when that fits the flattening width |

Should these be pointers? The heap part must be one: its size is not known statically and it
outlives frames. But the *value* a program passes is not a pointer to a header holding the
length. Flattening the length and offset beside the pointer saves an indirection on every
access and lets the optimizer keep them in registers. And because `String` is library code, a
different representation (for example, short strings stored inline in an enum) is a library
change that touches neither the compiler nor the VM.

Bounds are checked twice in the interpreter: by the library, which returns `Option` and is
the check the semantics sees, and by the VM's pointer check, which is the safety net. Native
code keeps only the first.

## Bytecode

**Proposed.** The bytecode is MIR after register allocation, packaged for a standalone VM.
Instruction selection is close to one to one.

### Machine model

- A **register machine**, as in Lua and Dalvik: fewer instructions dispatched than a stack
  machine for the same program, and MIR's SSA values map onto registers by linear-scan
  allocation.
- Each frame has up to 256 registers, each a 64-bit word holding an `i64`, an `f64` or a
  pointer. A function that needs more spills to its stack slots.
- Registers are untyped in the VM; instructions are typed (`ADD` versus `FADD`). The VM stays
  memory safe without a typed verifier because pointers are checked handles (see
  [Heap](#heap)).
- **Register windows** for calls: arguments are placed in consecutive registers, and the
  callee's frame starts at the first argument, so passing arguments copies nothing.

### Encoding

Fixed 32-bit instruction words, little endian. Three formats:

```
ABC   | op:8 | A:8 | B:8 | C:8  |
ABx   | op:8 | A:8 | Bx:16      |     (sBx: signed)
sJ    | op:8 | sJ:24           |
```

`EXT` widens the `x` operand of the next instruction, which is `C` for `Abc`, `Bx` for `Abx` and
`sJ` for `Sj`. Its 16 payload bits are the high bits: the operand is `payload << width | low`,
where `width` is 8, 16 or 24, and a signed operand is sign-extended from the wider field. So an
operand may take 24, 32 or 40 bits. One `EXT` at most precedes an instruction, only one whose
operand can be widened. Register operands never widen, and unused fields must be zero.

### Instruction set

| Group | Instructions | Format | Meaning |
| --- | --- | --- | --- |
| Data | `MOV A B` | ABC | `R[A] = R[B]` |
| | `LOADK A Bx` | ABx | constant pool entry |
| | `LOADI A sBx` | ABx | small integer |
| | `FUNC A Bx` | ABx | a function's code index |
| Integer | `ADD SUB MUL DIV REM AND OR XOR SHL SHR SAR` | ABC | `R[A] = R[B] op R[C]`, total as in MIR: wrapping, `DIV` and `REM` defined at zero |
| | `ADDO SUBO MULO` | ABC | `R[A]` = wrapped result, `R[A+1]` = overflow flag |
| | `ADDI A B sC` | ABC | add a small immediate |
| | `NEG NOT` | ABC | |
| Float | `FADD FSUB FMUL FDIV FNEG I2F F2I` | ABC | `F2I` saturates; bits are reinterpreted by `MOV`, since registers are untyped |
| Compare | `EQ NE LT LE LTU LEU FEQ FLT FLE` | ABC | result 0 or 1 |
| Memory | `LD8U LD8S LD16U LD16S LD32U LD32S LD64` | ABC | `R[A] = mem[R[B] + C × width]` |
| | `ST8 ST16 ST32 ST64` | ABC | `mem[R[A] + C × width] = R[B]` |
| | `PADD A B C` | ABC | pointer plus byte offset in a register |
| | `SLOT A Bx` | ABx | address of a stack slot |
| Heap | `ALLOC A Bx` | ABx | allocate layout `Bx` |
| | `FREE A` | ABC | |
| | `RETAIN A` | ABC | |
| | `RELEASE A Bx` | ABx | release; at zero, call drop function `Bx` |
| Control | `JMP sJ`, `JT A sBx`, `JF A sBx` | sJ, ABx | jumps relative to the next instruction |
| | `SWITCH A Bx` | ABx | jump table `Bx` |
| | `CALL A Bx` | ABx | call function `Bx` with arguments from `R[A]`, results to `R[A]` |
| | `CALLR A B` | ABC | call the code in `R[B]` |
| | `TAIL A Bx`, `TAILR A B` | | the same, reusing the frame |
| | `RET A B` | ABC | return `B` values from `R[A]` |
| | `UNREACHABLE` | ABx | a fault: the compiler proved this dead |
| Runtime | `INTR A Bx` | ABx | call intrinsic import `Bx`, same convention as `CALL` |
| | `EXT Bx` | ABx | extends the next instruction's last operand (offsets past 255, constants past 65535) |

About sixty-five opcodes, against Lua 5.4's eighty-three and the JVM's two hundred. There are
sixty-six, `EXT` included. `FREE`, `RETAIN` and `RELEASE` name an object by its start: an
interior pointer is a fault. `FREE` needs a count of one, so a shared object is released, not
freed. A superinstruction (a fused compare and branch, a load with a register offset) is added only
with a measurement recorded in the instruction catalog, the same rule as optimizer passes.

### Unit format

A compiled module is a **unit**: one file, loadable by itself, linked against other units at
load time. Sections, each optional except the header:

| Section | Contents |
| --- | --- |
| Header | magic, format version, the unit's module name and interface hash |
| Strings | names, for linking and diagnostics |
| Layouts | size, alignment and pointer map of each layout |
| Constants | the constant pool, including pinned string and table objects |
| Functions | per function: name, parameter and result counts, register count, stack-slot sizes, code range |
| Code | the instruction words |
| Jump tables | for `SWITCH` |
| Imports | functions from other units, by module, name and signature hash |
| Intrinsic imports | intrinsics by name and signature hash |
| Effects | the ROI atoms the unit's host intrinsics may request, and the entry row of each entry point |
| Entry points | `main`, tests, REPL cells, each with the type its result is printed at |
| Type descriptors | per data type: its name and constructors in tag order. A constructor has its layout (none for a tag type) and its fields with their types, for printing values in the REPL and in stop reports |
| Debug | per function, a table from code offsets to source spans |

Linking by name and signature hash means a unit runs against any build of its dependencies
with matching interfaces, which is how the REPL and the prebuilt standard library work.

### Assembly syntax

The textual form of a unit. Tests are written in it, and the disassembler prints it. It is line
based: one declaration or instruction per line, `#` starts a comment, names are identifiers, and
the punctuation `, [ ] ( ) :` and `->` are tokens of their own. Declarations may come in any
order, since names are resolved after the whole file is read. Registers are `rN` below 256, and
a parameter's name is an alias for its register.

| Line | Meaning |
| --- | --- |
| `module NAME` | the module name |
| `interface HASH` | the interface hash, in hexadecimal |
| `layout NAME SIZE ALIGN [ptrs OFFSET ...]` | a layout and the offsets of its pointer words |
| `const NAME VALUE` | a constant: an integer (a `0x` literal is a bit pattern), or a float, which is stored as its bits |
| `atom NAME` | an effect atom |
| `intrinsic NAME HASH` | an intrinsic import |
| `type NAME` | a data type; its constructors follow in `ctor` lines |
| `ctor TYPE CONSTRUCTOR LAYOUT [FIELD : TYPE ...]` | a constructor, in tag order, with its layout (`-` for a tag type) and its fields; a type is `int`, `ref` or a declared type |
| `entry NAME FUNCTION [-> TYPE] [ATOM ...]` | an entry point, and the type its result is printed at |
| `fn NAME(PARAM, ...) -> RESULTS regs COUNT` ... `end` | a function: its parameters, result count and register count |
| `local NAME SIZE ALIGN` | a stack slot of the function |
| `LABEL:` | a jump target, in the function |
| `span FILE START END` | the source span of the next instruction |

Instructions take the operands of their table row, in this order:

- `op rA, rB, rC` for the integer, float and comparison families, `padd`, `addo`, `subo` and `mulo`
  (`addo` writes `rA` and `rA + 1`);
- `mov`, `neg`, `not`, `fneg`, `i2f` and `f2i` take two registers;
- `addi rA, rB, IMM`, `loadi rA, IMM`, `loadk rA, CONST` and `func rA, FUNCTION`;
- `ldN rA, rB[INDEX]` and `stN rA[INDEX], rB`, where `INDEX` counts elements of `N/8` bytes, so
  `ld64 r1, r2[3]` reads at byte 24; the `[INDEX]` may be left out for zero;
- `slot rA, LOCAL`, `alloc rA, LAYOUT`, `free rA`, `retain rA` and `release rA, FUNCTION`;
- `jmp LABEL`, `jt rA, LABEL`, `jf rA, LABEL` and `switch rA [LABEL, ...] default LABEL`, where
  the selector's value picks an entry of the list, and any other value takes the default;
- `call rA, FUNCTION`, `tail rA, FUNCTION`, `callr rA, rB`, `tailr rA, rB` and `ret rA, COUNT`;
- `intr rA, INTRINSIC` and `unreachable`.

The assembler writes `EXT` words where an operand does not fit, and places jumps. `ext` cannot
be written by hand. A unit's binary form is a magic word, a version, and tagged sections; its
encodings are in the codec's source, and the codec keeps no names apart from the string table.

## Interpreter

**Proposed.** The interpreter is a standalone program: given units and a grant manifest, it
runs them with no compiler present, as the JVM does.

### Crates

| Crate | Contents | Depends on |
| --- | --- | --- |
| `iona-bc` | the unit format: encoder, decoder, structural verifier | nothing |
| `iona-vm` | loader, linker, heap, scheduler, interpreter loop, host providers | `iona-bc` |
| `iona-run` | the `iona-run` binary: run units under a manifest | `iona-vm` |
| compiler crates ([Workspace](#workspace)) | emit units through `iona-bc`; the REPL and compile-time evaluation drive `iona-vm` as a library | `iona-bc`, `iona-vm` |

The VM never depends on the compiler. It is written in Rust (**Decided**): it shares `iona-bc` with the emitter, so the format has one
definition, and safe Rust with checked handles keeps it memory safe without a typed bytecode
verifier.

### State is a value

IsoRev's interpreter was hard to thread state through. Here all VM state is one value with
no globals:

```rust
struct Vm {
    units: Vec<LoadedUnit>,      // code, constants and resolved imports, by unit
    heap: Heap,
    tasks: Vec<Task>,            // each task: its frames, register stack and speculation trail, as data
    scheduler: RunQueue,
    host: HostTable,             // providers and the grants they enforce
    repl: ReplSlots,             // REPL bindings; empty outside a REPL
}
```

The interpreter loop is `Vm::run(&mut self, task)`. Calls push a frame (function, return
address, register base) onto the task's frame stack; **the loop never recurses on the Rust
stack**. So deep Iona recursion cannot overflow the host stack, a task can be suspended at any
instruction and resumed later, and a task's whole state is plain data that can be inspected
by a debugger or moved to a worker thread.

### Loading

1. Decode each unit and check it structurally in one pass: register operands within the
   frame's count, jump targets inside the function and on instruction boundaries, function,
   constant, layout and jump-table indices in range, call arities matching.
2. Resolve imports against the units already loaded, by name and signature hash, and fail
   with the missing or mismatched symbol.
3. Rewrite unit-local function indices to global ones, so a call is one indexed load.
4. Check the entry row's ROI atoms against the run grants of the supplied manifest before
   running anything ([Manifest and grants](#manifest-and-grants)).

### Heap

- ~~A pointer is a 64-bit word: a 32-bit object handle and a 32-bit byte offset. Every load and
  store checks that the handle is live and the access lies inside the object. That is the
  VM's memory safety, and it costs one compare on each access.~~
- A pointer is a 64-bit word: a 28-bit table index, an 8-bit generation and a 28-bit byte
  offset. Every load and store checks that the index's generation matches its live object and
  that the access lies inside the object. That is the VM's memory safety, and it costs one
  compare on each access.
- ~~Objects are kept in a slab with a free list. Counted objects carry a count; constants are
  immortal.~~
- Objects are kept in a slab, and a slab slot is reused once its object is freed. A table maps
  each index to its object's slot, or to *freed*, and holds the index's generation. Freeing an
  object bumps its index's generation, so a pointer made for it faults as stale. Freed indices
  are reused first in, first out, so the table grows to the peak number of live objects, not to
  the number of allocations. A stale pointer is detected until its index has been reused 256
  times, when the generation wraps. Objects over 2^28 - 1 bytes, and more than 2^28 - 2 live
  objects, are stops. Counted objects carry a count.
- A `release` that reaches zero calls its drop function with the object's pointer, in a frame
  above the caller. The drop function releases the object's parts and returns. It must not
  `free` the object: the VM frees the storage when the drop function returns, and a drop that
  left a new reference to the object is a fault.
- ~~Stack slots live in a per-task stack object; a reference to a local is a pointer into it,
  checked against the current top.~~
- Stack slots live in a per-task stack object; a reference to a local is a pointer into it,
  whose generation is its frame's serial. The serial changes each time a frame is entered and
  each time a tail call reuses the frame's slot area, so an access through a pointer into a
  returned frame, or into an area since reused, faults as stale. A stale slot pointer is
  detected until 256 further frames have been entered, when the serial wraps.
- **Proposed.** Each task allocates in a heap of its own, so parallel branches never contend on
  one allocator, and a pointer names its heap. A fork lends disjoint parts to its branches as
  Rust mutable borrows inside a scoped thread, the way a split buffer lends its two sides, and a
  value a branch allocates and returns moves to the parent's heap at the join. There are no
  per-object locks, and `unsafe` comes only if a benchmark of this safe form shows a problem.
- There is no garbage collector: the compiler emits every `free` and `release`. In debug
  runs, the VM reports objects still live at exit. **No leaks at exit** is an observable
  property every test can assert, and it catches a missing drop anywhere in the pipeline.

### Tasks and host calls

- Tasks are green threads on one OS thread to begin with, scheduled cooperatively. A receive
  on an empty channel, or a send to a full one, parks the task inside the intrinsic, with the
  program counter on the retrying instruction ([Local tasks](#local-tasks)). Running tasks on worker threads is a later change to the
  scheduler, not to the bytecode.
- A host intrinsic goes to a provider registered in the host table. The provider checks the
  request's index against the granted bound (ROI containment, as in IsoRev) before acting.
- The loop checks an interrupt flag at calls and backward jumps, so Ctrl-C stops a runaway
  REPL cell.
- **Until hosts exist,** the loop spends a step budget at the same points: each call, tail call
  and backward jump. When the budget is spent, the run stops with `interrupted`. The budget is
  a run parameter, as the other limits are.
- A stop or fault ends the invocation with its code and the stack of source spans from the
  debug section ([Stops](#stops)).

## Stops

**Proposed.** The run-time failure model that follows from totality, after IsoRev's
resource-failure boundary.

| Class | Examples | Handling |
| --- | --- | --- |
| Domain failure: depends on the program's data | an index out of range, a parse error, a checked overflow | a `Result` or `Option` in the program; never a stop |
| Stop: depends on the machine or its configuration | heap exhausted, stack depth exhausted, a buffer larger than the configured profile allows, a host provider failing in a way its operation's error type does not model, an interrupt | the invocation ends with a code from a closed enumeration in `iona-bc`; the program cannot catch it |
| Fault: a compiler or VM bug | a malformed unit, a broken VM invariant, reaching `unreachable` | reported as a bug, separately from stops |

- Limits are run parameters (heap size, stack depth, buffer capacity), not properties of the
  language, and the stop report names the limit and its configured value.
- An allocating operation a program could reasonably react to has a library form that
  returns `Result` (IsoRev's `try_` forms); the ordinary form stops at the limit.
- **After a stop.** The stopped task tree ends. Peers of its sessions observe cancellation,
  as exceptional asynchronous sessions require. The VM reclaims the tree's memory by marking
  from the surviving roots (other tasks, the REPL's slots) through the layouts' pointer maps,
  and freeing the rest. That is the only tracing the VM ever does, and only after a stop. Host
  effects already performed are not undone.

- **The driver's reports.** `iona run` exits 0 with the value, 2 with a stop, naming it by its
  surface name (the VM's `stack-exhausted` is `stack-depth-exceeded`), and 101 for a fault or a
  compiler bug, which is reported as such.
- **The leak check** runs only on a run that returns: every object must be freed by then. A
  stopped or faulted run is not checked, and its live objects are not reclaimed yet; the
  marking described above is not implemented.

## REPL

**Proposed.** The REPL is in the compiler driver (`iona repl`); it keeps one compiler session
and one `Vm` for its whole life, so no cell rebuilds the standard library or loses state.

### Cells are modules

Cell *n* is compiled as module `cell_n`, which imports every earlier cell's interface and the
standard library's. Nothing is rebuilt:

- The standard library's interfaces and units are prebuilt. The REPL reads the interfaces
  into its compiler session and loads the units into its VM **once**, at startup.
- A cell is checked against interfaces only, compiled, emitted as a unit, loaded and linked
  against what is already loaded. The work per cell is proportional to the cell.
- Redefining `f` makes a new definition in the new module; later cells resolve `f` to it, and
  earlier compiled code keeps calling the old one, as in ghci.
- `:load` and `:reload` recompile changed source modules through the ordinary incremental
  cache and load the new units.

### Bindings are a threaded context

A REPL binding holds an owned value, so it obeys linearity across cells. The REPL keeps a
context Γ_repl, mapping each binding to its type, its slot in the VM, and its state (live or
moved). Cell *n* is checked as the continuation of the cells before it:

- Cell *n* compiles to an ordinary function whose parameters are the bindings it mentions,
  by owned value or by reference as Own decides, and whose results are the bindings it
  defines and the value it shows.
- The driver calls it with arguments from the VM's REPL slots and stores the results back. A
  binding the cell moved becomes moved in Γ_repl, and a later use is the usual ownership
  error.
- References cannot be bindings: they are second class and end with the cell.
- At exit, the REPL drops the live bindings, and reports strict ones (an unclosed channel)
  rather than drop them silently.

No REPL instruction exists in the bytecode: a cell is a function, and the slots are an object
the driver owns.

### Grants and printing

Cells run under the run grants of the project's manifest plus any granted in the session with
`:grant` ([Grants at the REPL](#grants-at-the-repl)), and a cell whose row exceeds them is
rejected before it runs, with the missing atoms listed.
Results are printed by the VM from the unit's type descriptors, so a type needs no display
implementation to be shown.

## Intrinsics and the standard library

**Proposed** (question 18). The compiler knows the language, not the library. Whatever can
be written in Iona is written in Iona, and the compiler and VM provide only what cannot be.
Following IsoRev's rule, the compiler never recognizes a library module or type by its name
or path.

### What the compiler provides

Four things, each a closed list. Adding to any of them needs an entry here with its reason.

**1. Primitive types.** Seven, each the origin of a capability or of a representation:

| Type | Capability | Why it cannot be library code |
| --- | --- | --- |
| `Int` | plain | the machine's word, and its arithmetic |
| `Byte` | plain | a packed buffer needs a type the compiler knows fits in 8 bits |
| `Float` | plain | IEEE arithmetic |
| `Buf[T]` | owned | contiguous memory of a size chosen at run time ([Buffers](#buffers)) |
| `Slice[T]` | none: only behind a reference | a range of a buffer, the unit that splits |
| `Frozen[T]` | counted | the only source of reference counting: an immutable buffer of plain elements |
| `Chan[S]` | strict | a session endpoint, served by the scheduler |

Every other type, `Bool` included, is declared in source. ~~Its capability is the meet over its
fields, so a library type is counted or strict only because it holds a `Frozen` or a `Chan`.~~
Its capability is decided once, on the core, by the rule in [Capabilities](#capabilities): a
library type is counted or strict only because it holds a `Frozen` or a `Chan`.

**2. Intrinsic functions.** A `DefId` declared in Iona source with a signature and no body.
The signature carries types, effects and path effects, so every layer treats a call to one as
a call to a function whose body it cannot see. Each is total:

| Family | Intrinsics | Lowered to |
| --- | --- | --- |
| `Int` (20) | `add sub mul div rem neg and or xor not shl shr sar eq lt le ltu add_ov sub_ov mul_ov` | one MIR operator each |
| `Float` (10) | `fadd fsub fmul fdiv fneg feq flt fle float_bits float_of_bits` | one MIR operator each |
| Conversions (4) | `int_of_byte byte_of_int` (truncating) `float_of_int int_of_float` (saturating) | one MIR operator each, or none |
| Buffers (18) | listed in [Buffers](#the-intrinsics), with `replace` | VM calls, or loads and stores |
| Tasks and sessions (6, plus `cancel` and the remote forms) | `spawn send receive select offer close` | VM calls |
| Speculation (6) | trail enter, log a store, defer a free, twin of a function value, commit, abort ([Speculation](#speculation)) | VM calls, emitted by the compiler only |
| Host (1 mechanism) | below | VM calls to providers |

Most of the count is arithmetic that maps to one MIR operator each, which is the machine, not
library magic. The irreducible runtime surface is the buffers, the session operations and the
host mechanism: about thirty entry points.

**Host operations are a mechanism, not a list.** A `resource` declaration in source declares
its operations and their signatures ([grammar](#grammar)). An operation's index is its `[…]`
parameter, and the index's type is its domain (ROI, as in IsoRev): any type with an
implementation of the library trait `Index`, which parses the string a row or a grant writes,
orders indices (`covers`: a grant of `"./target"` covers a write to `"./target/out.bin"`), and
may say when two are disjoint. The string in a row is parsed at compile time
([Compile-time evaluation](#compile-time-evaluation)), and a grant's when the manifest is read.
So each resource reads its own index syntax, with no grammar for it. The compiler
treats every operation of every resource the same way: a call becomes a host call naming the
operation by its resource and operation identity, the unit's effects section lists it, and the
VM binds it to a provider by that identity at load time. No resource is known to the
compiler by name.

**3. Lang items.** Library definitions the compiler must refer to, marked as such in their
declarations (the marker, not the module path, is what the compiler finds):

| Item | Needed for |
| --- | --- |
| `Unit`, `Bool` with `False` and `True` | the empty value; branching and comparison results |
| `Option`, `Result` | `?` and the results of partial intrinsics |
| `String` and its constructor from constant bytes | string literals: a literal is a constant `Frozen[Byte]` passed to that constructor |
| The operator trait families | operators, in each [arithmetic mode](#arithmetic-modes) |
| `Index` | the index literals of effect rows and grants, and the order between indices |
| The generic shape types (a sum of constructors, a product of fields, a field) | `derives` |

**4. Code generated from declarations.** Layouts, copy and drop functions, construction and
matching, closure environments, and each data type's generic shape. These follow from each
type's declaration by one generic rule, never from which type it is.

**Deriving.** A derivable trait defines its implementation once, in Iona, for the generic shape
types. `type Player derives Eq { … }` then implements `Eq` for `Player` through its shape, and
monomorphization turns that into code specific to `Player`. The compiler knows no derivable
trait, and a user's trait is derivable the same way. On a distinct type (`type Money = Int`),
`derives` reuses the implementation of the type it is over.

### Arithmetic modes

The library offers every integer form Rust does: `wrapping_*`, `checked_*` (returning
`Option`), `overflowing_*` (the value and a flag), and `saturating_*`, all written in Iona over
the wrapping intrinsics and the `_ov` overflow intrinsics. What the operators mean is chosen
per package in its manifest:

| Mode | `a + b` on `Int` | Operator traits |
| --- | --- | --- |
| `wrap` (the default) | `Int` | `Add`, `Sub`, `Mul`, … |
| `saturate` | `Int` | `SaturatingAdd`, … |
| `checked` | `Option[Int]` | `CheckedAdd`, … |

- The mode selects the **trait family** the operators desugar to, for every type, so a generic
  function in a package in `checked` mode uses `T : CheckedAdd` exactly as concrete code does.
  The families are lang items. Desugar, which turns each operator into a method call of the
  selected family, is the one place the choice is made.
- `checked` changes the operators' result type, so it is a dialect of the package's source.
  Each package compiles under its own mode, so dependencies are unaffected, and library code
  written with the named methods compiles in any mode.
- The mode is one of the options in each module's front-end cache key
  ([Front-end entries](#front-end-entries-per-module)).

### What the library writes in Iona

`Option`, `Result`, `Bool`, `List`, `Vec`, `Bytes`, `String` (UTF-8 validation included),
maps and sets, iteration, formatting and parsing (`Int` to text included), the checked
checked, overflowing and saturating arithmetic (from the `_ov` intrinsics), the `try_` allocation forms, console and file
APIs over resource declarations, and the resource declarations themselves.

### Does this meet the goal

Yes: no data structure, string operation or host API is compiler magic, and the compiler's
knowledge of the library is the short lang-item list. The buffer intrinsics are the largest
part of the runtime surface, and each is either an allocation, an O(1) operation at the fill
mark, or a bulk operation (copy, compare) that must run at memory speed.

## Buffers

**Where they live.** `Buf[T]` and its operations are declared in the standard library under
`internals` (`std.internals.buffers`), outside the prelude. Any program may import them, for
writing new containers; application code is expected to use `Vec`, `String` and `Bytes`.

**Proposed.** The primitive memory of the language, from which the library builds `Vec`,
`Bytes`, `String`, hash tables and the rest. The design follows from totality (no access can
fail at run time except by returning a value), linearity (every owned element is consumed
exactly once), and the split theorem (`Iona/Buffer`).

### Three types

| Type | Capability | What it is | Representation |
| --- | --- | --- | --- |
| `Buf[T]` | owned, or strict when `T` is | an owned buffer with a fixed capacity and a **fill mark**: slots below the mark are full, slots above it empty | `(ptr, len)`: the object holds the capacity and the elements |
| `Slice[T]` | none: it appears only behind a reference | a range of full slots of a buffer | `ref[m] Slice[T]` is `(ptr, start, len)` |
| `Frozen[T]` | counted | an immutable buffer of plain elements | `ptr` to a counted object |

**Occupancy is a fill mark, not a bitmap.** A buffer's full slots are always a prefix, so its
whole occupancy state is one integer, and every operation checks it in O(1). Elements are
added and removed only at the mark, which is exactly what `Vec` needs, so `Vec` is a `Buf`
plus a growth policy. A structure with holes (a hash table) uses `Buf[Option[T]]`, so its
occupancy is ordinary library data. IsoRev tracked occupancy per slot at run time, which cost
a check on every operation and several checked machine operations.

Elements are stored at their memory layout: `Byte` takes one byte, and an enum with only
nullary constructors and at most 256 of them takes one byte in memory (its register form is
still a word).

### Element references

A reference into a buffer comes from a total access that returns `Option[ref[m] T]`. That is a
sum holding a reference, which the specification allows only in one place: as the result of a
call, matched immediately by the caller ([specification](iona-semantics.md#typing-judgment)).
The arm binds the reference, scoped to the arm, exactly as a by-reference match does. The
same rule lets a library function such as `Vec.get` return `Option[ref[view] T]`, and lets
`split` return a pair of slices.

### Paths into buffers

Own sees buffers through paths with three steps beyond fields and variants:

- `π[*]` is any element of the buffer or slice at π;
- `π⟨L⟩` and `π⟨R⟩` are the two parts of a split of π.

**A slice is a step below its buffer.** `buf_slice` and `frozen_slice` borrow at `π⟨⟩`, the
buffer's contents, not at π, and elements and split parts extend that path (`π⟨⟩[*]`,
`π⟨⟩⟨L⟩`). A `Write(π)` kills what strictly extends π, so without this step a slice would
survive the resize or overwrite that frees what it points at. Read `π[*]` and `π⟨L⟩` above and
below as steps from the contents.

The operations act on them as follows:

| Operation | Event |
| --- | --- |
| push | `Write(π.len)`: no existing reference is affected, since the new slot was empty |
| pop, grow, delete | `Write(π)`: every slice, part and element reference dies (resizing moves the elements) |
| assign through an element reference, swap | `Write(π[*])`: references into element interiors die; element references stay valid, since an element's shape is its type |
| split of π | kills the parts of any earlier split of π, then yields `π⟨L⟩` and `π⟨R⟩` |

- **Parts of one split are disjoint**, by the split theorem, so `π⟨L⟩` and `π⟨R⟩` are
  incomparable paths and a write through one leaves the other's references alive.
- **Parts of two splits may overlap**, so a split first kills the parts of any earlier split of
  the same place. At most one split per place is alive at a time, and two live parts of the
  same place are always disjoint.
- **An element write through a part also writes the parent's elements.** A write at `π⟨L⟩[*]`
  also raises the `below` time of `π[*]`, and of each enclosing part's elements, along the
  part chain. A liveness check passing up through a part step also consults the parent's
  `π[*]`, so a write through the whole buffer reaches references made through its parts. Both
  cost the depth of the part chain ([Kills are timestamps](#kills-are-timestamps)).

This is the connection between the buffer model and core paths that the proofs do not yet
make ([specification roadmap](iona-semantics.md#roadmap), item 7a).

### The intrinsics

All total. Allocation that can exceed a configured limit has an ordinary form that stops and a
`try_` form that returns a result, since library code has no way to stop by itself.

~~The set the compiler implements today is closed: the 19 primitives in one table (`crates/iona-core/src/intrinsic.rs`), with their names and signatures. The prelude declares 16 of them, and a program may declare the other two (`ne`, `leu`).~~
The set the compiler implements today is closed: the primitives in one table
(`crates/iona-core/src/intrinsic.rs`), with their names and signatures, which the prelude
declares. The reader checks each `intrinsic`
declaration against the table, so an unknown name, a wrong arity or a wrong parameter or result
type is a user diagnostic at the declaration. Every later layer selects an operation by its
primitive, not by name. The table below describes the planned library, which is not in that set
yet.

| Intrinsic | Signature (informal) | Event |
| --- | --- | --- |
| `buf_new`, `buf_try_new` | capacity → `Buf[T]` (or `Option`) | |
| `buf_capacity`, `buf_len` | `ref[view] Buf[T]` → `Int` | read |
| `buf_push` | `ref[edit] Buf[T]`, `T` → `Result[(), T]`; a full buffer gives the value back | `Write(π.len)` |
| `buf_pop` | `ref[edit] Buf[T]` → `Option[T]` | `Write(π)` |
| `buf_grow`, `buf_try_grow` | `ref[edit] Buf[T]`, capacity → `()` (or `Bool`); never below the fill mark | `Write(π)` |
| `buf_delete` | `Buf[T]` → `Result[(), Buf[T]]`; only an empty buffer, for strict `T` | consume |
| `buf_slice` | `ref[m] Buf[T]` → `ref[m] Slice[T]` | borrow at ~~π~~ `π⟨⟩` |
| `slice_len` | `ref[view] Slice[T]` → `Int` | read |
| `slice_at` | `ref[m] Slice[T]`, `Int` → `Option[ref[m] T]` | borrow at `π[*]` |
| `slice_split` | `ref[m] Slice[T]`, `Int` → `Option[(ref[m] Slice[T], ref[m] Slice[T])]` | split |
| `slice_swap` | `ref[edit] Slice[T]`, `Int`, `Int` → `Bool` | `Write(π[*])` |
| `slice_copy` | `ref[view] Slice[T]`, `ref[edit] Slice[T]` → `Bool`; plain `T`, equal lengths | `Write(π[*])` of the target |
| `bytes_compare` | two `ref[view] Slice[Byte]` → `Int` | read |
| `freeze` | `Buf[T]` → `Frozen[T]`; plain `T` | consume |
| `frozen_slice` | `ref[view] Frozen[T]` → `ref[view] Slice[T]` | borrow at `π⟨⟩` |
| `replace` | `ref[edit] T`, `T` → `T` | `Write`; generic, not buffer-specific: SIR's `replace` |

A `Buf[T]` of droppable elements is dropped by generated code that drops its full slots and
frees it; for strict elements the library pops and consumes them and then calls `buf_delete`.
`replace` takes an owned value out of any place by putting another in, which linear code
needs for fields as much as for elements. Everything else (`Vec`'s growth, sorting, searching,
UTF-8 validation, hashing) is library code over these.

## Speculation

**Proposed.** `speculate e` runs `e`, which returns `Result[T, E]`. On `Ok`, its effects stand.
On `Err`, every path in `e`'s `Writes` and `Consumes` is restored to its state on entry. The
result is matched at once, with one arm for each outcome. `e` has no host effects and no
session operations, so memory is the only state it can change.

### Ownership after a speculation

A path that `e` consumes is gone after `Ok` and back after `Err`, so no single state holds
after the speculation. That is why its result is matched at once, as a returned sum of
references is ([Element references](#element-references)):

- the `Ok` arm starts from the state after `e`;
- the `Err` arm starts from the state on entry, which Own obtains by rolling its undo log back
  to the position recorded when the speculation opened, with no other machinery;
- the arms join by the ordinary rule ([Branches and joins](#branches-and-joins)): a droppable
  value consumed in only one arm is ~~dropped in the other~~ released when the match ends, and a
  strict one that the arms disagree on is an error, so a restored strict value always has an owner.

The `Err` arm can therefore use the restored values, for example to try another way.

### A trail, not snapshots

Snapshotting the paths on entry would need a deep copy of each, which a strict value does not
have, and a consumed value can be destroyed deep inside a callee. Instead, the VM keeps a
**trail** while a speculation is open, as IsoRev's VM did:

- every store to memory that existed on entry records the old contents first;
- every free (and every release that reaches zero) of an object that existed on entry is
  deferred, not performed;
- every allocation inside the speculation is recorded.

On `Ok`, the trail is discarded and the deferred frees run. On `Err`, the trail is replayed
backwards, which restores every old word, and the objects allocated inside are freed. A value
that `e` moved out of a caller's path was never destroyed (its free was deferred), and the
replay puts the old words back in that path, so consumed paths are restored as well as
written ones. The rows bound what `e` can change; the trail restores exactly what it did
change, which by the rows' soundness lies within those paths.

### Cost only where it is used

- **Logged instances.** A function called inside a speculation needs its stores logged, and a
  function called outside it must not pay for that. So monomorphization keys instances by
  `(definition, type arguments, mode)`, where the mode is plain or logged, and a logged instance
  is requested only from inside a speculation or from another logged instance. In logged
  instances only, Build MIR emits a log call before every store and turns every `free` into a
  deferred free. Code that never speculates is unchanged.
- **The VM decides what existed on entry.** The compiler cannot know statically whether a
  store's target existed when the speculation opened, so it logs every store and the VM
  filters: each object records the trail depth at which it was allocated, and a stack slot
  above the stack top recorded at entry is new. Entries for new memory are skipped, and so are
  their frees, which run at once.
- **What the VM logs by itself.** While a task's trail is open, the VM logs the count changes
  of `retain` and `release` on old objects (deferring a release that reaches zero), the stores
  that intrinsics such as `buf_push` make, and every allocation. The interpreter loop checks
  one flag per such instruction; plain stores in plain instances are unaffected.
- **Function values.** A closure built outside a speculation holds the code of a plain
  instance. So when a program contains a speculation, every function whose code is taken as a
  value also gets a logged twin, the unit's function table records it, and a call through a
  value in a logged instance first maps the code to its twin.
- **The trail is six intrinsics:** enter, log a store (address and width), defer a free,
  twin of a function value, commit, abort. MIR and the bytecode gain no instructions.
- Nested speculations push a mark on the trail; an inner commit keeps its entries for the
  outer speculation, and an inner abort replays to its mark.
- The trail belongs to the task. A speculation contains no session operation, so its task
  never parks while the trail is open.
- Cost is proportional to the stores made during the speculation.

### The failure value

On `Err`, the payload must survive the replay without aliasing restored state. So `E` must be
plain: words with no heap parts. A richer error (a message, a structure) would need to be built
from allocations made inside the speculation and kept through the abort, or copied out of
restored state, and either can duplicate an owner that the replay restores. Error codes and
plain enums are allowed; richer errors are open.

## Sessions and tasks

**Proposed** (question 16). Binary session types over linear endpoints, in the tradition of
CP and GV, which Par also follows. The same session types serve tasks on one node and
processes across nodes; what differs is the endpoint type and what happens when a peer fails.

### Types

- A session type `S` is a type of kind `Session` ([Types and kinds](#types-and-kinds)).
  `dual(S)` swaps `!`/`?` and `⊕`/`&`, and is computed once per interned type and memoized.
- `rec X.S` is interned with de Bruijn indices, so two recursive sessions are equal exactly
  when they are the same interned type. Recursion is iso-recursive in the representation:
  an operation's signature unfolds `rec` once when matching the endpoint, so users never
  write fold or unfold, and equality never needs a coinductive check.
- **Choice is labelled by an enum.** `⊕E{c : S_c}` and `&E{c : S_c}` name a declared enum `E`
  whose constructors are the labels, so a label is an ordinary constructor, with an ordinary
  tag in the runtime.
- **Two endpoint types:** `Chan[S]` for a peer on the same node, `Remote[S]` for a peer on
  another node. Both are strict.
- **Sendability is computed per type**, like capabilities. A type is *sendable* when it
  contains no reference, and a *wire* type when it is sendable and also contains no closure
  and no `Chan`. Local sends need sendable values; remote sends need wire values.

### Operations

The operations are intrinsics with session-typed signatures, so SIR and MIR need no session
constructs ([SIR](#why-each-construct-is-there)):

```
spawn   : ((Chan[dual S]) →ε ()) → Chan[S]            the child runs the function with the other end
send    : (Chan[!T.S], T) → Chan[S]                    T sendable, moved
receive : Chan[?T.S] → (T, Chan[S])
select  : (Chan[⊕E{…}], c) → Chan[S_c]                 c a constructor of E, static
offer   : Chan[&E{…}] → Branch(E, …)                    a sum with one constructor per label, carrying Chan[S_c]
close   : Chan[end] → ()
```

A process loops over a recursive session by recursion, and each operation's result is
`stepped` ([Termination](#termination)), so the loop is productive. Spawning creates a fresh
pair, and endpoints are linear, so process topologies stay trees and are deadlock free. The
remote operations have the same shapes over `Remote[S]`, with the differences below.

### Local tasks

- **A channel is one heap object:** a message queue and the state of its two ends. An
  endpoint value is a pointer to it with a bit for which end. At any moment the session type
  lets only one side send, so one queue per channel suffices.
- **Sends are buffered, with backpressure.** A send enqueues and continues; a send to a full
  queue (default capacity 64, a run parameter) parks the sender until the receiver drains it.
  Buffering only relaxes synchronous semantics, which is already deadlock free on trees, so it
  cannot introduce a deadlock. A receive on an empty queue parks the receiver. A message moves
  its value's words and transfers ownership of any heap objects it points to; nothing is
  copied, since tasks share the heap.
- **No function colouring.** Parking happens inside the intrinsic, and the VM's frames are
  data ([State is a value](#state-is-a-value)), so a function that receives is an ordinary
  function. There is no `async` or `await`. A native back end keeps this property by running
  tasks on their own stacks.
- **Shared fate.** A stop in any task stops the invocation. A local peer therefore never
  fails while its partner runs, and the local operations are total, with no error results.
- The VM reports a state in which every task is parked as a fault, since the types rule it
  out.

### Remote peers

Across nodes, partial failure is real, so remote operations are exceptional asynchronous
session types (Fowler, Lindley, Morris and Decova), with the failure returned as a value,
since a total language has no exceptions:

- `send`, `receive`, `select` and `offer` on `Remote[S]` return `Result[_, Cancelled]`. On
  `Cancelled` the endpoint is gone.
- `cancel : Remote[S] → ()` abandons an endpoint at any point of its protocol, and its peer's
  next operation returns `Cancelled`. A task that sees `Cancelled` must still dispose of its
  other strict endpoints, and Own makes it do so; that is how cancellation propagates through
  the sessions that depend on the failed one.
- **Starting a remote process** is `node.spawn`, an ROI host operation whose index selects
  nodes ([Effects beyond host capabilities](#effects-beyond-host-capabilities)). It takes a
  top-level function, named by its `StableId`, and wire arguments, never a closure. The
  remote VM loads the same units by content hash, so code identity across nodes is the unit
  hash plus the function.
- **Serialization** is done by the VM from the layouts' pointer maps: owned data is a tree, and
  a counted object is copied once per message even if referenced twice. The network transport
  is a host provider.
- A `Remote` endpoint cannot itself be sent at first; delegation across nodes is open.

## Effects beyond host capabilities

**Proposed** (question 17). Which other parts of the system need effects:

| Concern | Effect? | Why |
| --- | --- | --- |
| Local concurrency (`spawn`) | No | Endpoints are linear values, so their operations already appear as path effects (each consumes its endpoint and returns the next). Ownership orders them, and deadlock freedom comes from the types. |
| Session operations inside `speculate` | One internal label, `session` | A message on an endpoint created outside the speculation has been seen by its peer and cannot be undone. Every session intrinsic carries `session`, and `speculate` admits neither host labels nor `session`. |
| Distribution | Yes: `node`, an ROI resource | Running code on other machines uses an external resource, so least privilege applies: a library cannot start remote processes unless its row says so and the grants allow it. The index selects nodes or node classes. |
| Partial failure | No: a type | Failure shows in `Remote[S]`'s `Result`s, where the code must handle it, not in a row. |
| Asynchrony | No | There is no function colouring to track ([Local tasks](#local-tasks)). |
| Divergence | No | Every function terminates ([Termination](#termination)). |
| Resource exhaustion | No | Limits are run parameters, and exhaustion is a stop ([Stops](#stops)). |

**Parallel scheduling** uses what is already there:

- Path effects decide independence of pure code (the commutation theorem).
- Session operations on distinct endpoints commute. On a tree, the peers of two different
  endpoints can interact only through the task that holds both, so the order of its
  operations on them cannot change what either peer sees. This needs a proof, alongside P6.
- **Host operations commute only where their resource says so.** A resource declaration
  states which of its operations commute (`commute read`: reads with reads), and any operations
  on disjoint indices commute when the index domain's `Index` implementation defines
  `disjoint`. With no such
  statement, host operations keep their order.

## Manifest and grants

**Proposed.** Source code states what it *needs*: effect rows on functions, and requests in a
package's manifest. Only the project manifest says what code *gets*. The authority the
manifest hands out is called a **grant**, to keep it apart from a type's capability (plain,
counted, owned, strict).

### One place for grants

- **Grants are declared in the project manifest,** never in source, which has no syntax that
  grants anything. Command-line flags can narrow grants but never widen them. The one other
  source is a person at the REPL ([below](#grants-at-the-repl)). A grant in effect is
  therefore found in one file or in the REPL session's own list, and code cannot hide one.
- **The grants are literal data.** The manifest may also hold build logic (the build script),
  but its grants section is read without running anything: it contains ROI atoms written out,
  with no computation. Neither the build logic nor any other code can compute, extend or
  forward a grant.
- **A dependency's manifest requests; the root grants.** A dependency's manifest lists the
  grants it asks for, per phase. They take effect only when the root project's manifest
  grants them to that dependency. The lock file records what was granted to each dependency
  (see [Build scripts and the supply chain](#build-scripts-and-the-supply-chain)).
- **A unit carries requirements, never grants.** A deployed unit runs under a manifest that
  whoever runs it supplies (`iona-run app.ionb --manifest deploy.toml`, with only a run
  section). The developer's grants do not travel with the program.

### Grants at the REPL

`:grant` adds a run grant for the current REPL session, so exploring does not mean editing the
manifest for every experiment. It is built so that it cannot become an escape hatch:

- **Only a person can issue it.** `:grant` is a REPL command, not Iona: no expression, cell,
  loaded file or library can produce one. It is accepted only from an interactive terminal,
  never from piped input or from a script given to the REPL, so pasted or generated text
  cannot slip one in unseen.
- **It is confirmed, explicit and narrow.** The REPL echoes the exact ROI atom, and the
  packages whose code in the pending cell would use it, and asks for confirmation. A
  resource's top index must be spelled out, as everywhere else.
- **It lasts for the session.** `:grants` lists everything granted, with its origin (the
  manifest or the session), and `:revoke` removes a session grant. Session grants are never
  written back to the manifest; `:grants --save` prints the manifest lines for the user to add
  by hand.
- It changes run grants only. Build, test and audit grants come only from the manifest.

### Four phases

Grants are declared separately for each phase:

| Phase | What it covers | Checked |
| --- | --- | --- |
| Build | build scripts and compile-time code, per package | each build script's and each compile-time use's inferred row, before it runs |
| Test | test entry points | each test's row, before the suite runs it |
| Run | `main`, the REPL's cells | the entry row, before the program starts; each cell's row, before it runs |
| Audit | computing the effect bill of materials of the whole dependency graph ([Audit](#audit)) | audit's own file access, against the audit grants; every package's effects, against the grants of every phase |

- The phases do not inherit from each other. Tests needing a scratch directory do not give
  `main` one, and a build script's process grant does not reach the program.
- **Gap reports.** Build, test and run each report a gap between what their code needs and
  what they are granted, at the level of the entry point: the missing atoms, and which
  package's code needs each. `iona build` compares `main`'s row with the run grants, so a
  program that cannot run under its manifest fails at build time rather than at start-up.
  These reports stop at the package; tracing to source is audit's job.
- At run time, the VM checks the entry row against the run grants when loading
  ([Loading](#loading)), and each provider checks every request's index against the granted
  bound ([Tasks and host calls](#tasks-and-host-calls)).

### Initial grants

`iona new` writes each phase's starting grants into the manifest as ordinary literal lines,
so the defaults are visible and editable like any other grant, never implicit. Paths are
relative to the package that holds the grant, so a dependency granted "its sources" can read
only its own.

| Phase | Starting grants |
| --- | --- |
| Build | read `src/`, `deps/`, the manifest and the lock file; write under `target/build/`; write stdout and stderr |
| Test | read `src/`, `deps/` and `tests/`; write under `target/test/`; write stdout and stderr |
| Run | read stdin; write stdout and stderr |
| Audit | read `src/`, `deps/`, the manifest and the lock file; write under `target/audit/`; write stdout |

- No phase starts with network access, process execution, the clock, randomness or the
  environment. Each must be added to the phase that needs it.
- A program starts with only console access: a new program can print, but cannot read or write
  files until its manifest says so. Test and build start wider, since they work on the project
  itself.
- A dependency's build script gets the build row's grants, interpreted in its own package:
  its own sources and its own output directory. Anything more must be requested in its
  manifest and granted by the root ([Build scripts and the supply chain](#build-scripts-and-the-supply-chain)).

### Audit

`iona audit` computes an **effect bill of materials**: for every package in the dependency
graph, transitively, the effects its code can perform in each phase, and the grants it holds.

- **Every atom is traced to source.** For each effect, audit gives the chain of calls from an
  entry point, or from a package's public function, down through the dependencies to the host
  operation that performs it, with spans.
- **The trace comes from carried facts, not re-analysis.** For each function, the front end
  records one step of provenance per atom in its row: either the host operation, at its span,
  or the callee it came from. Audit walks these steps across modules, which is linear in their
  number. They are stored in each module's cache entry beside the interface, and outside the
  check interface's hash, so a change to call structure that leaves rows unchanged still cuts
  off recompilation ([The interface, in two halves](#the-interface-in-two-halves)).
- **Changes are flagged on update.** The lock file records each dependency's effect summary
  per phase. When a dependency is updated, audit reports every difference: a new atom, a
  widened index, an effect now reachable from a public function that had none, a build script
  that does more. Combined with the grant check in the lock file, an update that does more
  than before cannot pass unnoticed.
- **Comparison with grants.** Audit reports every atom not covered by a grant, per phase, and
  every grant no code uses, so unused authority can be removed.
- **Standard output.** The bill is emitted as CycloneDX (and SPDX on request), as IsoRev's
  audit was: packages as components with their hashes, the dependency graph, and the effects
  and grants as namespaced properties of each component. A human-readable report is the
  default.
- **The manifest's audit section grants the audit phase's own effects,** like the other
  phases' sections, starting from the [initial grants](#initial-grants). Audit performs its file access through the
  same providers and grant checks as Iona code, so its output goes where the manifest says.
  The section is deliberately minimal; extensions (such as per-dependency effect allowances,
  or audit checks written in Iona) are for later.

## Handoffs

**Proposed** (questions 9 and 10). What each phase forgets, and what it passes on. Every row
is a sealed value only its phase can construct.

| Phase | Solver state, forgotten | Residue, passed on |
| --- | --- | --- |
| Lex | | token kinds and offsets |
| Parse | | parse tree columns |
| Resolve | scope stack | `res` column; module graph |
| Desugar | | core arrays and `origin` |
| Infer | union-find of metavariables, pending goals, the group's goal cache | `ty`, `inst` and `evidence` columns; each function's generalized signature, bounds and effect row; one provenance step per atom of the row, for [audit](#audit) |
| ~~ Own~~ | ~~Γ and its undo log, the origin trie and its kill times, origin sets~~ | ~~`mode` column; `roots` (per reference local, the locals it borrows from); `drops` (per node, the places dropped there, including scope ends and the arm that did not consume a value); `drops` (per match, the locals it releases, and per scope, the locals it binds); the function's contract (reads, writes, consumes with types, `disjoint` pairs, returned origins, closure contracts, size contracts); call matrices for calls within the SCC, each with its call node ~~ |
| Own | Γ and its undo log, the origin trie and its kill times, origin sets | `mode` column; `drops` (per match); `scope_drops` (per scope); `assigns_full`; `node_roots` (per reference-valued node and binder); `returns`; the function's contract |
| Terminate | call matrices, the size-change closure | nothing: a check |
| Lower | core arrays (kept only for diagnostics while the module is open) | SIR functions; requested instances |
| Interface | | the module's [check and code interfaces](#the-interface-in-two-halves), and the audit provenance beside them |
| Monomorphize | | SIR instances, memoized by definition, type arguments and mode (plain, or logged for [speculation](#speculation)) |
| Build MIR | SIR instance | MIR function; layout table entries |
| Optimize | analyses | MIR function |
| Emit | MIR | bytecode unit |

Two choices make the residues small:

- **Origins are forgotten at Own.** They exist to decide which references die, and only Own
  decides that. What survives is each reference's roots, at most eight locals, and the
  origins of a returned reference, which callers need and which are part of the contract.
- **Contracts are the interface.** A caller is checked against a callee's contract, never its
  body, so a module's interface is its contracts, its type declarations with their
  capabilities and its effect rows, plus the SIR bodies of its generic and inlinable
  functions ([the interface](#the-interface-in-two-halves)). Shipping SIR rather than typed
  core means a client monomorphizes a generic function without re-running Infer or Own on it.

## Diagnostics

**Proposed.** Every diagnostic is one value of one shape, whichever phase produced it. A
compiler defect is kept apart from the user's mistakes: a user is never shown a compiler bug
as their error, and a bug is never hidden as a warning.

### Two kinds

- **A user diagnostic** is caused by the user's input. It is an error or a warning.
- **A bug** is a compiler defect: a verifier rejecting what an earlier phase produced, a
  broken internal invariant, or a panic in a task, which the driver catches and turns into a
  bug. A bug is never a warning and is never shown as a user error. It is rendered as
  `internal compiler error` with its phase, its check, its detail and its nearest source
  span if it has one, and a request to report it at
  <https://github.com/BurntChromium/linear-iona/issues>. Any test that meets one fails.
- **Stops** are neither. They are run-time outcomes ([Stops](#stops)). The exception is a
  compile-time evaluation budget, which is already reported as a user error.
- **Exit status:** 0 for success (warnings allowed), 1 for user errors, 101 for a bug.

### The model

```rust
/// Byte offsets into one file, half open: `start..end`.
pub struct Span { pub file: FileId, pub start: u32, pub end: u32 }

pub struct Label { pub span: Span, pub text: String }

pub struct Diagnostic {
    pub code: Code,
    pub message: String,
    /// Absent only for errors with no source location, such as a missing file.
    pub primary: Option<Label>,
    pub secondary: Vec<Label>,
    pub notes: Vec<String>,
    pub helps: Vec<String>,
    pub fixes: Vec<Fix>,
}

pub struct Fix { pub title: String, pub applicability: Applicability, pub edits: Vec<Edit> }

pub struct Edit { pub span: Span, pub replacement: String }

pub enum Applicability {
    Safe,     // applied, the program compiles past the diagnostic and keeps its meaning
    Unsure,   // applied, the program may not be what the user meant
    Template, // has placeholders for the user to fill in
}

pub struct Bug {
    pub phase: Phase, // a closed enum of the compiler's phases, in `iona-base`
    pub check: &'static str,
    pub detail: String,
    pub span: Option<Span>,
}

/// One closed enum, in `iona-base`. Each method is an exhaustive match, so a new code
/// does not compile until it has a name, a severity and an explanation.
pub enum Code {
    UseAfterKill,
    // ...
}

impl Code {
    pub fn name(self) -> &'static str { ... }
    pub fn severity(self) -> Severity { ... }
    pub fn explanation(self) -> &'static str { ... }
}
```

- A code's name says which rule was broken, never which phase found it. Moving a check
  between phases changes no name.
- `iona explain <name>` prints the explanation.
- Severity is a property of the code and is not stored on the diagnostic. Configuring
  severities (deny warnings, allow a warning) is left for later.
- A code is added together with the phase that first emits it.
- A phase returns its output with its diagnostics, or a `Bug`. A bug in one task does not
  discard the diagnostics of finished tasks: they are printed, then the bug.

### Writing messages

The bar is Rust and Gleam.

- The message is one sentence that says what is wrong, in the user's terms. It uses no
  compiler vocabulary: no phase names, no Γ, metavariables or SCCs. It names the functions.
- Every label says what happens at its span. The primary span is where the problem shows.
  Secondary spans are its causes, such as "moved here" or "declared here".
- Give a help or a fix whenever one is known. Never present a guess as certain. Fixes are
  structured edits, not prose.
- One mistake, one diagnostic. A type error yields the error type; a parse error yields an
  `Error` node. A function with errors is not lowered, and its callers are checked against
  its signature, so checking continues past it without cascades.

### Provenance the passes keep

Solve, check, forget drops the solver state. A message still has to point at its causes, so
each cause is kept in that state while checking. Causes never affect a judgment and are not
in the Lean model. Each costs O(1) per event:

- ~~**Own.** A gone entry in Γ carries the node that consumed it. A reference carries the node~~
  ~~that borrowed it. Each kill time is stored as (time, causing node). A join that re-applies~~
  ~~a kill keeps the cause ([Branches and joins](#branches-and-joins)); when several arms~~
  ~~raised the same kill time, the cause is the one from the first such arm in source order.~~
  ~~A summarized origin is marked, so a rejection it causes carries the note described in~~
  ~~[The origin cap](#the-origin-cap).~~
- **Own.** A gone entry in Γ records what ended it: the span, the time, and whether it was
  moved, dropped or written. A reference carries the span that borrowed it. Each kill time is
  stored with its span and kind. A join replays each kill with the cause it recorded
  ([Branches and joins](#branches-and-joins)), and when a place is killed more than once the
  latest kill is the cause. A summarized origin is marked, so a rejection it causes carries
  the note described in [The origin cap](#the-origin-cap).
- **Infer.** An expected type carries the node that imposed it. A metavariable binding
  records the node that bound it.
- **Terminate.** Each call matrix carries its call node.
- **Effects.** The one provenance step per row atom already listed in
  [Handoffs](#handoffs).

### Order, caching and other modules

- Diagnostics are sorted by file path, not by `FileId`, whose numbering may depend on thread
  timing. Then they are sorted by span, code name and message.
- A diagnostic is self-contained. Its messages are formatted when it is created, so it holds
  no `TypeId` or `DefId`. It can be cached with a module's warnings, with file paths in
  place of `FileId`s.
- A label into another module is stored as the definition's `StableId` plus an offset within
  that definition. It is resolved when rendered, so an edit elsewhere in the dependency does
  not make a cached warning stale. The interface carries the locations it needs in a side
  table, which is left out of the early-cutoff hash, so moving code does not re-check
  dependents.
- A prebuilt library may ship without sources. The renderer then prints the path, line and
  column with the label, and no excerpt.
- This is built with the cache. The first implementation has only same-compilation spans.

### Rendering

- The text renderer is in `iona-base`. It uses only the standard library and serves the CLI,
  the REPL and the tests.
- A diagnostic renders as a header, `error[name]: message`, then `--> path:line:col`, then
  numbered source excerpts. `^^^` marks the primary label and `---` the secondary labels.
  Multi-line spans and several files are shown. Gaps between excerpts are elided. Tabs are
  expanded. Notes come next, then helps and fixes.
- Colour appears only on a terminal, and not under `NO_COLOR`.
- Columns count characters. Wide characters may misalign; this is accepted for now.
- `--message-format json` renders the same data for tools.

An example for `use-after-kill`, with its three labels:

```
error[use-after-kill]: `x` is used after the value it refers to was moved
 --> src/main.iona:7:7
  |
4 |   match xs.first {
  |         -------- `x` refers into `xs` from here
5 |     | Some x -> {
6 |       consume xs
  |               -- `xs` is moved here
7 |       x.show
  |       ^ `x` is used here
  = help: use `x` before `xs` is moved
```

### Testing

- A corpus test states each diagnostic it expects as `expect-error:` or `expect-warning:`,
  with its code, at the line of its primary span. A diagnostic the test does not state fails
  it. Tests never assert message text.
- The renderer alone has exact-output tests, over hand-built diagnostics.

## Workspace

**Proposed.** The Cargo workspace takes its crates from `crates/`, split by layer so that the
compiler itself builds incrementally and each layer can be tested from its textual input
([Testing](#testing)):

| Crate | Contents | Depends on |
| --- | --- | --- |
| ~~`iona-base`~~ | ~~typed ids, arenas, CSR columns, the sharded interners, SipHash, diagnostic codes, the executor~~ | ~~nothing~~ |
| `iona-base` | typed ids, CSR columns, the limits of the back end, diagnostic codes, the source map, rendering and JSON output. It has no interner module: each crate interns its own names. | nothing |
| ~~`iona-syntax`~~ | ~~lexer, parse tree, parser, Resolve~~ | ~~`iona-base`~~ |
| ~~`iona-core`~~ | ~~the reader (lexing, parsing, name resolution and desugaring in one pass over the source), the core arrays, exhaustiveness, the intrinsic table~~ | ~~`iona-base`~~ |
| `iona-syntax`, `iona-resolve`, `iona-desugar` | lexer and parser; modules and name resolution; lowering surface trees to the core | `iona-base`, then each the one before (`iona-desugar` also `iona-core`) |
| `iona-core` | the core arrays and types, the textual core reader (parse and resolve only), and the rules every front end shares: exhaustiveness, calls, intrinsics | `iona-base` |
| `iona-infer` | type inference, for surface and textual programs alike | `iona-base`, `iona-core` |
| ~~`iona-check`~~ | ~~Infer (unification, rows, the trait solver), Own, Terminate, containment~~ | ~~`iona-core`~~ |
| `iona-check` | Own: use modes and the ownership check. The trait solver and termination are not implemented yet. | `iona-base`, `iona-core` |
| ~~`iona-sir`~~ | ~~SIR, its textual form and verifier, Lower, Monomorphize~~ | ~~`iona-check`~~ |
| `iona-sir` | SIR, its textual form and verifier, Lower, tail positions. Monomorphization is not implemented yet. | `iona-base`, `iona-core` |
| ~~`iona-mir`~~ | ~~MIR, its textual form and verifier, Build MIR, the optimizer, Emit~~ | ~~`iona-sir`, `iona-bc`~~ |
| `iona-mir` | MIR, its textual form and verifier, Build MIR, Emit. No optimizer yet. | `iona-base`, `iona-bc`, `iona-sir` (~~`iona-vm`~~ for tests only) |
| ~~ `iona-eval`~~ | ~~the temporary reference interpreter, deleted once the VM runs the tests ([Interpreter](#interpreter))~~ | ~~`iona-core` ~~ |
| `iona-bc`, `iona-vm` | the unit format and its verifier, the VM ([Crates](#crates)) | `iona-base` (`iona-bc`), `iona-bc` (`iona-vm`) |
| ~~`iona-run`~~ | ~~the standalone runner~~ | |
| ~~`iona-driver`~~ | ~~the task graph, the cache store, manifests and grants, audit, build scripts, the REPL~~ | ~~all of the above~~ |
| `iona-bench` | the scaling cases and their generators; the bench drives the driver's own read and check | the compiler crates and `iona` |
| `iona` | the command-line tool and the driver's pipeline (`pipeline`: read and check, then run) | the compiler crates |

- Crates are added as their layers are built; until a layer exists, its crate does not.
- `iona-eval`, the temporary reference interpreter, was deleted once the VM ran the corpus and
  the ownership property test. The `iona` crate's `pipeline` module is the one path from text
  to a run; `iona run`, the corpus harness and the property test all use it.
- The compiler and VM use only the standard library. Test-only dependencies are allowed when
  they save real work, and each needs a stated reason in its `Cargo.toml`.
- ~~Only `iona-base`'s interner module contains `unsafe` code~~ No crate contains `unsafe` code; each one denies it ([Safety rules](#safety-rules)).

## Parallel compilation

**Proposed** (question 12). The compiler is a **task graph** run on a pool of worker threads,
built while the compiler runs. It is not a demand-driven query system.

### Tasks and their dependencies

| Task | Unit | Waits for |
| --- | --- | --- |
| Parse | file | nothing; scheduled as soon as an import names the file |
| Resolve | module | Parse of the module, and the *declared names* of its imports (their Parse) |
| Signatures | module | Resolve, and Signatures of its imports: types, written signatures, trait and implementation headers, elaborated to interned types |
| Infer | inference group | Signatures of everything the group mentions, and Infer of the unannotated groups it calls |
| Own, Terminate | SCC of the full call graph | Infer of the SCC, and Own of every SCC it calls, in any module |
| Lower | function | Own of its SCC |
| Interface | module | Own of its public functions, Lower of its generic and inlinable ones |
| Monomorphize | program | Lower of what is reachable from the entry points; instances are requested as discovered |
| Build MIR, Optimize | SCC of the instance call graph | Monomorphize of its instances, and Optimize of the SCCs it calls (the inliner reads optimized callees) |
| Emit | instance | Optimize |

When to pull in other modules: a file is parsed the moment some parsed file imports it, so
discovery of the module graph runs in parallel with everything else. Nothing waits for a
whole module to finish checking:

- **Resolution needs names, not types.** A module resolves against its imports' declared
  names, available right after they parse.
- **Inference needs signatures, not bodies.** Public functions have written signatures, so a
  module's bodies are inferred in parallel with its dependencies' bodies. This is the same
  pipelining Rust gets from splitting crate metadata from code generation, at a finer grain.
- **Ownership needs contracts.** A call's effect on the caller comes from the callee's
  contract, which Own infers from the callee's body, so Own waits per *callee SCC*, not per
  module. A trait method's contract is declared in the trait and checked against each
  implementation, so a call through evidence waits for nothing.

### The executor

- Each task has a count of unfinished dependencies. A finished task decrements its
  dependents, and a task whose count reaches zero goes onto the finishing worker's deque.
  Idle workers steal from other deques.
- Tasks are added while the graph runs: Parse adds the Parse tasks of its imports, Infer adds
  the Own tasks of the call graph it found, Monomorphize adds instance tasks as it requests
  them.
- Tiny tasks (most SCCs are one small function) are batched by module up to a size threshold,
  so scheduling costs stay small next to the work.
- An output is reference counted, and is dropped when its last dependent finishes. That is how
  [solve, check, forget](#solve-check-forget) frees memory in a parallel build.
- The executor is in-house, on `std::thread::scope` with a deque per worker. A fork–join
  library such as rayon fits a static recursion, not a graph whose edges are discovered while
  it runs, and the in-house executor is a few hundred lines with no dependency.

### Why not a query system

A query system (rustc's queries, salsa) memoizes every fact on demand and records the
dependencies of each. It suits an editor, where requests arrive in no particular order. For
this compiler it costs more than it gives:

- Iona's dependency structure is known before checking starts: imports are explicit, public
  signatures are written, and there are no macros. A precomputed graph schedules it with no
  per-fact bookkeeping.
- A shared, mutable dependency graph is what made rustc's front end hard to parallelize.
  Here the only shared mutable state is write-once ([Safety](#safety-rules)).
- On-demand queries let any layer compute any fact whenever it likes, which works against the
  rule that one layer decides each fact. Here a phase can read only the outputs of the tasks
  it waits for.

An editor can still get fine-grained reuse later, without a query engine, from the
function-level keys in [incremental compilation](#incremental-compilation).

### Compile-time evaluation

**Proposed.** Iona will have compile-time evaluation, among other uses for build
scripts written in Iona. It fits the task graph as follows:

- **Compile-time code is ordinary Iona.** It goes through the whole pipeline to units and
  runs on the VM, which the compiler links as a library. Using a definition from module D at
  compile time adds an edge from the using task to D's emitted unit and those of D's
  dependencies. The graph must stay acyclic: a module cannot evaluate, at compile time, code
  that depends on that module, and the diagnostic names the cycle.
- **It always terminates,** because the language is total. A step and memory budget still
  bounds it, since terminating is not the same as finishing quickly. Exceeding the budget is
  a stop, reported as a compile error at the use.
- **Effects are explicit.** Compile-time code runs under the build grants of its package's
  manifest entry ([Manifest and grants](#manifest-and-grants)). Build scripts are granted what
  they need (reading and writing files, running processes); ordinary compile-time expressions
  get no grants unless the manifest gives them.
- **Caching and determinism.** Every host operation at compile time goes through a recording
  provider, which logs the operation, its index and the hash of its result. The log joins
  the cache entry's validation list, as a back-end entry's inputs do. An operation whose
  result means nothing as a hash (the clock, randomness, the network) makes the entry
  uncacheable and the build non-reproducible, so it needs an explicit grant.
- **Results are constants.** A compile-time value enters the program serialized into the
  unit's constant pool, so it must be plain or owned data with no references, closures or
  endpoints: the same serializable subset as values crossing nodes.
- **Build scripts.** A package's build script is an Iona program run before the package's
  modules are scheduled. Its outputs (generated modules, options) feed module discovery, and
  a generated module is keyed by its content like any other.
- **Values, not types.** Compile-time code produces values. Declarations enter a build
  through generated modules, which a build script writes before its package's modules are
  scheduled, as with Cargo's build scripts or `go generate`. Type-level computation inside a
  module is left to generics, traits and associated types. So compile-time evaluation never
  runs inside Resolve or Signatures, and the task graph's edges never depend on its results.

### Build scripts and the supply chain

A build is the classic way for a dependency to escape its declared authority: Cargo build
scripts and npm install hooks are native code with all of the user's access. Iona keeps
build code inside the effect system:

- **The VM is the sandbox.** Build scripts and compile-time code are Iona, run on the VM. They
  reach the host only through providers, and every provider call is checked against grants,
  so there is no native code path around the checks.
- **Grants are per package and denied by default.** A dependency's build script receives only
  the build grants the root manifest gives it, as ROI bounds: typically reading its own
  sources and writing to its own output directory. A dependency's manifest can request
  grants; it cannot give them to itself ([Manifest and grants](#manifest-and-grants)).
- **Narrow indices.** `fs.write` is bounded to the package's output directory. Running an
  external process is the strongest grant, since the process is outside the effect system,
  so its index names the exact programs allowed, and the audit report lists it prominently.
  The network is not granted to builds by default.
- **Locked.** The lock file records each dependency's granted atoms. A new version that asks
  for more fails the build until the root project approves the difference, as a changed
  checksum would.
- **Audited.** `iona audit` produces the effect bill of materials of every dependency, traced
  to source and compared with the grants, and flags what changed on update ([Audit](#audit)).

### Determinism

The bytes a build writes depend only on its inputs, never on thread timing:

- Interned ids are assigned in whatever order threads arrive, so no output may depend on their
  values. Interfaces and units serialize types structurally, and definitions by
  [stable id](#stable-identities).
- No output iterates a hash map in its internal order.
- Diagnostics are collected per task and sorted by file path, span, code name and message
  before printing.

The test suite checks this by compiling its corpus with one worker and with many, and
comparing the bytes.

## Safety rules

**Proposed** (question 11). The rules every phase follows so that running phases in parallel
is safe by construction:

1. **Phases are functions.** A task reads immutable inputs (the sealed outputs of finished
   tasks, shared by `Arc`) and returns a new output. Its working state (Infer's metavariable
   table, Own's Γ) is local to the task and never shared.
2. **Tasks see only finished outputs.** The executor hands a task the outputs of its
   completed dependencies, so no task can read a partial result.
3. **Shared mutable state is write-once.** The only shared tables are the interners (symbols,
   types, paths, evidence, layouts), the trait-goal cache and the instance table. An entry is
   written once and never changed. Two threads that compute the same entry compute equal
   values, and the first write wins. A reader sees an entry as absent or final, never in
   between.
4. ~~**Interners are sharded and append only.** A shard is chosen by hash and guarded by its
   own lock for insertion; values live in chunked arenas that never move, so reading by id
   takes no lock. This is the one module with `unsafe` code. It is kept small, tested under
   Miri, and every other crate forbids `unsafe`.~~ Not implemented. The compiler has no shared
   interner: each crate interns its own names (`iona-core/src/types.rs`, `iona-sir/src/model.rs`),
   and no crate contains `unsafe` code. The design above is what a parallel build would need.
5. **Nothing waits inside a task.** Requesting an instance interns its key and enqueues a task
   if the key is new, and never blocks for the result, so recursive instances cannot deadlock.
   A recursive SCC's fixed point runs inside its own task.
6. **Diagnostics are output.** A task returns its diagnostics with its result; there is no
   global sink.
7. **The type system enforces the rules.** Sealed outputs are `Send + Sync` with no interior
   mutability, and working state is `!Sync`, so a rule broken in code is a compile error in
   the compiler.

## Incremental compilation

**Proposed** (question 13). Each cache entry is keyed by the hash of exactly what it reads. A
change stops propagating at the first output whose hash comes out the same (*early cutoff*),
as in Go and Bazel. There are two levels: modules in the front end, functions in the back end.

### Stable identities

`DefId`s and interned ids are numbered per compilation, so nothing persistent uses them. A
definition's **`StableId`** is the 128-bit hash of its module path, its name and a
disambiguator. Every interned type memoizes its 128-bit **fingerprint**, the hash of its
structure with definitions named by `StableId`. Loading an interface maps stable ids to the
session's `DefId`s.

The hash is SipHash-1-3 with 128-bit output, as in rustc, implemented in house with test
vectors. Rust's `DefaultHasher` is not usable here: its output is not guaranteed stable
across Rust releases.

### The interface, in two halves

A module's interface is split by who reads it, so that each reader's key depends only on
what it reads:

| Half | Contents | Read by |
| --- | --- | --- |
| Check interface | exported names; type declarations with kinds and capabilities; signatures, bounds and effect rows; contracts (path effects, `disjoint` pairs, returned origins, closure and size contracts); traits and implementation headers | dependents' front ends |
| Code interface | SIR bodies of generic and inlinable functions; layout-relevant facts of exported types | monomorphization and the back end |

A side table of source locations for cross-module labels travels with the interface and is
left out of both hashes used for early cutoff ([diagnostics](#diagnostics)).

Editing a generic function's body changes only the code interface, so dependents are not
re-checked, only re-monomorphized where they use it.

### Front-end entries: per module

- **Key:** the module's source hash, the check-interface hashes of its direct imports, the
  compiler version and the options that affect checking.
- **Value:** both interface halves, the SIR of all the module's functions, its warnings, and
  its import list.
- On a hit, the module is not even parsed: the cached import list gives its edges in the
  module graph.
- **Cutoff:** after a miss, if the new check interface hashes the same as before, every
  dependent's key is unchanged and they hit. Editing a function's body without changing its
  signature or inferred contract re-checks exactly one module. A body edit that does change
  an inferred contract (the function now writes a path it did not) correctly re-checks the
  dependents, because their ownership results depend on it.

### Back-end entries: per instance

- **Key:** the fingerprint of the instance, which is the generic SIR body's hash together
  with the type arguments' fingerprints and its mode (plain or logged), plus the back-end
  options.
- **Value:** the instance's emitted code, with calls to other functions left symbolic and
  fixed up at link time, together with the list of everything the compilation read beyond
  its own body (layouts, callee signatures, the bodies of inlined callees), each with its
  hash.
- **Validation on a hit:** recompute the hashes on that list, and recompile if any differ.
  The list is recorded while compiling, so a key never has to predict what inlining will
  read. This is the red–green check of query systems, done once per function rather than
  once per fact.
- Monomorphization reruns on every build. It is linear in the reachable SIR, and its output
  is mostly cache hits. Units are re-linked from cached function code, which is a copy.

### The store

- A directory of immutable files named by key. Each is written to a temporary file and then
  renamed, so concurrent builds and parallel workers share it safely.
- Each entry carries its own hash and the compiler version; a mismatch or a corrupt file is a
  miss, never an error.
- Old entries are evicted least recently used.
- Distributed libraries, the standard library first, are the same two interface halves plus
  units, prebuilt. The REPL and every build read them without recompiling.

### Finer front-end reuse, later

Function bodies are already separate arrays with local ids, so a later step can key Infer
and Own per function: by the body's hash and the hashes of the signatures and contracts it
mentions. That gives an editor function-level reuse with the same phases and no query engine.
It is to be built when measured editor or REPL latency calls for it.

### Testing it

- **Incremental equals clean.** A test applies a sequence of edits to a project and builds
  after each. Every incremental build's units and diagnostics must equal a clean build's,
  byte for byte. This relies on [determinism](#determinism).
- **Cutoff budgets.** A body-only edit in a leaf of the standard library re-checks one module;
  a no-op build hashes the sources and parses none.

## Testing

**Proposed** (question 15). The default suite (`cargo test`) finishes in under a minute on a
four-core machine, and every test has its own time limit, two seconds by default. IsoRev's
suite took 45 minutes to an hour because each case started a compiler process, rebuilt the
standard library, ran a compiler built without optimization, and went through the whole
pipeline whatever it tested. Each of those has an answer here.

### Shape of a test

- **A test is a file with its expectation inside it:** the program, then its expected result
  (`expect: 42`), its stop, or each diagnostic it expects as `expect-error:` or
  `expect-warning:` with a code at the line of its primary span (`expect-error:
  use-after-kill`). A diagnostic the test does not state
  fails it. Tests do not snapshot IRs ([acceptance
  criteria](../AGENTS.md#acceptance-criteria)).
- **Start at any layer, assert at the end.** Every layer has a textual form (core, SIR, MIR,
  bytecode assembly), so a back-end test starts from SIR or MIR text and needs no front end.
  The input is internal; what the test asserts is still the program's result.
- **Every run also checks for leaks.** The VM's debug mode reports objects live at exit
  ([Heap](#heap)), so every test that runs a program checks the drops of the whole pipeline
  at no extra cost.

### Running fast

- **In process.** One test binary (a Cargo test with `harness = false`) loads the corpus and
  runs every file through the compiler and VM as libraries, in parallel on the compiler's
  own executor. No test starts a process.
- **The standard library is built once per run** and checked from its interfaces after that,
  through the ordinary incremental cache, so a warm run does not rebuild it at all.
- **The test profile is optimized.** The test binaries build at `opt-level = 1` with debug
  assertions on, and dependencies at `opt-level = 3`; the development build stays
  unoptimized for fast rebuilds. IsoRev measured four times faster runs from this split.
- **The suite reports its slowest tests,** and a test over its limit fails, so slowness is
  found in the change that caused it.

### Two tiers

| Tier | Runs | Contents |
| --- | --- | --- |
| `cargo test` | every change | unit tests, the corpus, a small sample of the checks below |
| Full | before merging to `main` | differential tests against the Lean decision procedure (one oracle process for a batch of programs); one worker against many, compared byte for byte ([Determinism](#determinism)); incremental against clean builds over edit sequences ([Testing it](#testing-it)); scaling tests that grow program size and check that each phase's time grows linearly; fuzzing of the bytecode loader |

### Scaling and benchmarks

- **Scaling checks** are in `crates/iona-bench/tests/scaling.rs`. They time each phase (read,
  render, run) of the generated programs in `crates/iona-bench/src/programs.rs` at size N and
  at 8N, and fail when the ratio exceeds 20 (linear is about 8, quadratic about 64). Run them
  with `cargo test -p iona-bench --release`; a debug build prints a note and passes. They run
  before merging to `main`.
- **Benchmarks** are in `crates/iona-bench/benches/phases.rs`, one Criterion group per phase,
  over the same programs. Run them with `cargo bench -p iona-bench`.
- The benchmark crate is not a default member of the workspace, so `cargo build` and
  `cargo test` at the root do not build it or Criterion.

The Lean proofs build in their own job, cached, and run only when `formalization/` changes.

### Corpus, property and scaling tests

- The corpus harness (`crates/iona/tests/corpus.rs`) runs each `tests/corpus/*.core` through the
  pipeline on the VM. `expect:` states a value, `expect-stop:` a stop, `expect-fault` a fault, and
  `expect-error:` a diagnostic code on the line of its primary span. `stack-limit:` sets the VM's
  frame limit for that file.
- The ownership property test (`crates/iona/tests/ownership_property.rs`) checks 2000 generated
  programs by default, or the number in `IONA_DIFF_PROGRAMS`. Every program the checker accepts
  must run without a compiler bug.
- The pattern property test (`crates/iona/tests/pattern_property.rs`) generates one match per
  program over a pair of options: its arms nest constructors, literals, binders and catch-alls.
  An oracle works out, over the values the scrutinee can hold, whether the arms cover them all
  and which arm a value selects. A covering match must be accepted and run to the oracle's value;
  a gap must be reported as `non-exhaustive-match`. The ownership of the patterns' parts is covered
  by corpus programs (`match_*`, `let_*`), not by this generator.
- The scaling checks time each bench phase (read, render, own, lower, run, pipeline) at N and 8N,
  and fail when the ratio exceeds 20. Run them with `cargo test -p iona-bench --release`. The
  nested-pattern cases (`wide-nested-arms`, `wide-nested-exhaustive`) cover the chain lowering and
  the exhaustiveness check at the same scale.

## Performance

How the choices above keep the compiler fast, by phase:

- **Front end.** Every analysis is one forward scan of a postorder array with a stack, in
  evaluation order. No tree is built, no node is visited twice, and the deferred-dispatch
  retry happens at most once per function.
- **Facts.** Columns are written once by their phase and only read after. Interned types make
  equality and per-type facts (capability, layout, copy, drop) array lookups.
- **Verifiers.** The SIR verifier tracks one state per local (per field for partial moves)
  and never searches for evidence; the MIR verifier is dominance plus local checks.
- **Back end.** Instruction selection is nearly one to one. Register windows make calls cheap
  in the VM, and loading rewrites call targets once so a call is an indexed load.
- **Parallelism and reuse.** Bodies are inferred in parallel with their dependencies'
  bodies; a body edit re-checks one module, and the back end recompiles only the instances
  whose recorded inputs changed.
- **REPL.** Work per cell is proportional to the cell: interfaces are read once and the
  standard library is loaded once.
- **Memory.** Each phase drops its solver state when it seals its output, and drops its input
  arrays once nothing downstream reads them. Peak memory is the largest function's working
  set plus the residues.

## Queue

The questions not yet worked through, with the current leaning. Each moves into its own
section when it is settled.

- **Delegation across nodes.** Whether a `Remote` endpoint can be sent, and what a crash
  of the forwarding node means for it.
- **Cancellation ergonomics.** A task that sees `Cancelled` must dispose of its other
  endpoints by hand; a library combinator may cover the common case.
- **Richer speculation errors.** An `Err` payload with heap parts, kept through the abort
  without duplicating restored owners ([Speculation](#the-failure-value)).
- **Recursion through higher-order functions.** Sized parameters (a contract that `map`
  applies its function only to parts of its argument) would admit `map size t.children`
  in a recursive `size`. Until then such recursion is rejected.
