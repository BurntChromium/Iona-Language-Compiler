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
| — | Termination (stratified totality) | [Termination](#termination) | Decided |
| — | Compile-time evaluation, build scripts | [Compile-time evaluation](#compile-time-evaluation) | Proposed |
| — | Manifest and grants per phase | [Manifest and grants](#manifest-and-grants) | Proposed |
| — | Buffers: CoW `Buf`, first-class `Slice`, `split_mut` | [Buffers](#buffers) | Decided (proven in `Iona/V2/`) |
| — | Speculation | [Speculation (dropped)](#speculation-dropped) | Dropped |
| — | Arithmetic and comparisons | [Arithmetic and comparisons](#arithmetic-and-comparisons) | Decided |
| — | Diagnostics | [Diagnostics](#diagnostics) | Proposed |
| — | Crates of the workspace | [Workspace](#workspace) | Proposed |

For the exact mechanized V2 memory-model definitions and theorems (`Cap`, `capOf`, `VTy`, `VPath`,
`HasVCmd`, `cowBuf`, `veval_sound`, `strict_linear_no_leak`, `mut_cow_zero_copy_when_uniq`,
`hasVCmd_subst`, and all 14 audit/compound resolutions), see the
[Lean formalization map](iona-semantics.md#lean-formalization-map).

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
time. Normal read parameters carry no borrow keyword (the compiler infers zero-RC scoped `view`
borrows vs. Perceus retain/move). Writable parameters use **`mut`** (genuinely exclusive and
path-disjoint). Performance-critical library boundaries may opt in to **`unique`** or **`local`**
qualifiers (FQ1/FQ2). There are no lifetime annotations, no `from`/`disjoint` clauses, and no
`speculate`. See [Use modes, borrows, and uniqueness](iona-semantics.md#use-modes-borrows-and-uniqueness).

### A program

```
/// A singly linked list.
type List[A] {
  | Nil
  | Cons A List[A]

  /// The number of elements. Reads the list with zero RC traffic.
  pub fn len (self : Self) -> Int =
    match self {
      | Nil -> 0
      | Cons _ rest -> 1 + rest.len
    }

  pub fn map[B] (self : Self) (f : fn (A) -> B) -> List[B] =
    match self {
      | Nil -> Nil
      | Cons x rest -> Cons (f x) (rest.map f)
    }
}

type Account {
  owner : String
  balance : Money

  pub fn deposit (self : mut Self) (amount : Money) -> () =
    self.balance := self.balance + amount
}

/// Optional boundary qualifiers on performance-critical APIs only.
pub fn reset_in_place (buf : unique Buf[Int]) -> unique Buf[Int] = {
  buf.clear ()
  buf
}

/// An amount of money in cents: a distinct type over Int.
type Money = Int derives Eq, Ord, Add, Sub

fn load (p : Path) -> Result[Config, IoError | ParseError] !! = {
  let bytes = file.read p?
  Config.parse bytes?
}

fn top_totals (orders : Vec[Order]) -> List[Money] =
  orders
    |> .iter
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
- **Reserved words.** `fn partial type alias session trait impl resource import pub opaque as let
  match if else mut unique local once where for in select isolate derives and or not with trusted`.
- **Contextual words**, keywords only where shown in the grammar: `tests`, `test` and `lang` (items),
  `send recv choose offer end then dual` (sessions), `commute` (resources).
- **Comments.** `//` is an ordinary line comment. **`///` documents the following item, field,
  constructor, or member; `//!` documents the enclosing module.**
- **Separators.** `SEP` is a newline or `;`, and a run of them is one `SEP`. A newline is not a
  `SEP` when the innermost bracket open around it is `(` or `[` (so a block
  inside parentheses separates its items as usual), when the line ends with a token that cannot end an
  item (a binary operator, `=`, `->`, `:`, `,`, `|>`, `(`, `[` or `{`), or when the next line
  starts with a token that cannot start one (`|>`, a binary operator other than `-`, `else`,
  `where`, `->`, `=`, `.`, `!`, `!!`, `)`, `]` or `}`). So a pipeline continues on lines that begin with `|>`, and `} else {`
  may break before `else`.

### Grammar

EBNF: `[…]` optional, `{…}` repeated, `|` alternatives, quoted tokens literal. `SEP?` is an
optional separator. The `SEP` after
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

(* Functions. A missing body declares an intrinsic (std only) or FFI stub (optionally with
   "trusted" effect row); in a trait it declares a required method. *)
fn          = [ "trusted" ] [ "partial" ] "fn" LOWER [ generics ] params [ "->" type ]
              [ effects ] [ where ] [ "=" expr ] ;
params      = "(" ")" | param { param } ;
param       = "(" LOWER ":" [ pqual ] type ")" ;
pqual       = "mut" | "unique" | "local" ;
effects     = "!!" | "!" row ;
row         = "{" [ entry { "," entry } ] "}" | UPPER ;  (* UPPER: an alias of a row *)
entry       = UPPER                                     (* a row variable or row alias *)
            | LOWER "." ( LOWER [ "[" STRING "]" ] | "*" ) ;   (* resource.op["index"], resource.* *)
where       = "where" constraint { "," constraint } ;
constraint  = type ":" bound { "+" bound }
            | type "==" type ;
bound       = tname [ targs ] ;
generics    = "[" gparam { "," gparam } "]" ;
gparam      = UPPER [ ":" kind ] ;
kind        = UPPER [ "->" kind ] | "(" kind ")" ;     (* Type, Row, Session *)

(* Types. *)
type        = tterm { "|" tterm } ;                     (* an error union *)
tterm       = [ "unique" ] tatom | fntype ;
fntype      = [ "once" ] [ "partial" ] "fn" ( "(" ")" | "(" fparam ")" { "(" fparam ")" } )
              "->" type [ effects ] ;
fparam      = [ pqual ] type ;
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
member      = [ "pub" ] [ "partial" ] fn ;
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
stage       = ( "." LOWER | name { "." name } ) [ ".[" targ { "," targ } "]" ] { arg } { "?" } ;
                                                        (* ".name": method; bare name: function in scope *)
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
postfix     = atom { "." name | ".[" targ { "," targ } "]" | "[" expr "]" } ;
                                                        (* field/method, type args ".[]", index "[]" *)
atom        = name [ ".[" targ { "," targ } "]" ] | literal | block | record
            | "(" ")" | "(" expr ")" | "(" expr "," expr { "," expr } ")" ;
form        = match | if | lambda | forloop | select | withprov | isolate ;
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
lparam      = LOWER | "_" | "(" ")" | "(" pattern [ ":" [ pqual ] type ] ")" ;
forloop     = "for" pattern "in" scrut block ;
select      = "select" "{" SEP? selarm { SEP? selarm } SEP? "}" ;
selarm      = "|" pattern "=" expr "->" expr ;
withprov    = "with" LOWER "=" scrut block ;
isolate     = "isolate" block ;

(* Patterns. *)
pattern     = cname { patom }
            | cname "{" SEP? [ pfield { fsep pfield } [ fsep ] ] "}"
            | LOWER ":" tname                           (* error-union type/subset pattern *)
            | patom ;
patom       = "_" | LOWER | cname | literal | "-" ( INT | FLOAT )
            | "(" ")" | "(" pattern ")" | "(" pattern "," pattern { "," pattern } ")" ;
cname       = { LOWER "." } UPPER { "." UPPER } ;       (* a constructor, qualified if needed *)
pfield      = LOWER "=" pattern ;
```

**Braces.** After `match e`, `if c`, `for p in e`, and `with r = e`, the `{` opens the arms or
the body, and inside the header expression a `{` never starts a block or a record unless it is in
parentheses. Elsewhere, a `{` after a path whose last name is `UPPER` starts a record when the next
tokens are `LOWER =` or `}`, and a block otherwise. After a `LOWER` name a `{` always starts a
block. So the parser decides every `{` from at most two tokens.

**Introducers.** Every construct whose children are read differently from a plain expression
starts with a token the parser sees first: `fn`, `partial`, `let`, `match`, `|`, `if`, `for`,
`select`, `with`, `isolate`, `type`, `session`, `trait`, `impl`, `resource`, `tests`. That is what
the parse tree's one forward pass needs ([One forward pass](#one-forward-pass)).

### Rules beyond the grammar

Each is checked by the layer named, with a diagnostic at the construct.

- **Signatures** (Resolve, Infer). Every parameter's type is written. A `pub` function writes its
  result type and its effects (`! {…}` or `!!`); a private one may leave out its result type,
  which is inferred. No effects annotation means pure (`! {}`). A `total fn` cannot call a
  `partial fn`; a `total fn` is accepted wherever a `partial fn` is expected (`fn <: partial fn`).
  Optional `unique` and `local` qualifiers apply only at parameter/result boundaries.
- **Types.** A type body holds fields (a record) or `|` constructors (a sum), never both, then its
  functions. A record's constructor is named after its type. In a distinct type
  (`type Money = Int`), the type's name is its constructor and `value` is its one field; its body
  holds only functions. An alias is only another name (including error-union aliases): it has no
  body, no `derives` and no constructor. `opaque` applies to type declarations, and hides
  constructors, fields and `value` outside the module. Callers see only the `opaque` type's `Cap`.
- **Methods.** A function in a type body whose first parameter is named `self` is a method:
  `x.f a` calls it with `x` as `self`. Another function in a body is called through the type,
  `T.f a`. Trait methods in scope are also called with a dot. A method's name may not also be a
  field's name.
- **Effects after a function type** belong to the innermost function type. In
  `fn make () -> fn () -> Int ! {io}` the row is the returned function's; a row for `make` is
  written `-> (fn () -> Int) ! {io}`.
- **Pipes.** `x |> f a b` evaluates `x`, then `a` and `b`, and calls the **function `f` in scope**
  with `x` first. Methods require an explicit leading dot (`x |> .method a b`), so adding a method
  to an upstream type can never silently hijack a local function. A `?` after a stage applies to
  the stage's call.
- **Application, type arguments, and indexing.** Every function takes all its arguments: there is
  no partial application. A function or constructor with no parameters is called with `()`
  (`f ()`). A negative argument needs parentheses (`f (-x)`). Expression-position explicit type
  arguments use `.[]` (`f.[Int]`), while `v[i]` is unambiguously indexing (so `v[Red]` is always
  indexing). Type-position type arguments keep `Type[Int]`.
- **Blocks.** A block's items are `let`s and expressions; every item but the last has type `()`,
  and the last is the block's value. A block that ends in a `let` has the value `()`. `let` takes
  only a pattern that cannot fail.
- **`if`** without `else` has a branch of type `()`.
- **Writes.** The left side of `:=` is a field path or a local with `mut` access, and the write's
  value is `()`. It is non-associative, and written as an item or a body.
- **Error unions.** The members of `A | B` are data types. `alias` may name an error union. Both
  constructors and variables widen symmetrically into a superset union. Patterns match member
  constructors directly (qualified only on name collision) or use a type/subset pattern
  (`| e : IoError -> ... | rest -> Err rest`).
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
  becomes a match on `Bool`, `and` and `or` become `if`s, `?` becomes a `Block`/`Exit` early
  return (or match returning the error), and a pipe into a function becomes a call; each mentions
  its operand once. A method call or `.method` pipe is left for Infer, which needs the receiver's
  type.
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
  namespace is an error, except that constructors of different sum types may share a name.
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
| `mode` | Own | `u8` | for a path occurrence: `move`, `retain`, `borrow_view`, or `borrow_mut` |
| `uniq` | Own | `u8` | for a `value` binding/node: `uniq` (`rc == 1`) or `shared` |
| `drops` | Own | CSR | per node, the places dropped/released there ([Handoffs](#handoffs)) |
| `end_borrows` | Own | CSR | per node, lexical borrow locals ended there (`endBorrowView`/`endBorrowMut`) |

Children are not stored. A node's subtree is the `size` nodes that end at its index, so its
children are found from the end of that range and need no pointers.

### The evaluation-order invariant

**Children appear in evaluation order, and postorder puts each node after its children.** So
a forward scan of the core visits the nodes in exactly the order the program evaluates
them. That makes the core a stack-machine program, and every front-end analysis a forward
abstract interpretation over it with a stack:

- **Infer** keeps a stack of types (and expected types).
- **Own** keeps `Γ`, the per-root borrow-count trie, and a stack of places and values. Flow typing
  follows evaluation order, so Own needs exactly this traversal. A branch records the undo-log
  position at each `ArmIntro` and joins at the `Match` node ([Branches and joins](#branches-and-joins-belowv)).
- **Lower** keeps a stack of SIR operands.

None of them builds a tree, recurses, or visits a node twice.

### Node kinds

The core is the language after type-independent sugar is gone. It has no arbitrary `goto` loops and
no `if` (a match on `Bool`). Kinds, with their children in order:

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
| `Assign` | none | target path, value | exclusive `mut` write of the target (`WriteMut`) |
| `Seq` | none | first, second | the first's value is unit |
| `ArmIntro` | none | none | opens an arm |
| `Arm` | none | `ArmIntro`, pattern, body | |
| `Match` | arm count | scrutinee, arms | `Own` joins arms with `BelowV` |
| `FnIntro` | none | none | |
| `Lambda` | parameter count | `FnIntro`, parameter patterns, body | |
| `For` | none | iterable, pattern, body | built-in total iteration over finite ranges and collections |
| `Block` | label / dest | body | scoped block matching `V2/Typing.lean` `blk` (enforces `VDone`) |
| `Exit` | label | value | early exit matching `V2/Typing.lean` `exit` (used by `?`) |
| `WithProvider` | resource id | provider, body | scoped non-resumable host provider override |
| `Isolate` | none | body | supervision boundary returning `Result[T, Stop]` |
| `Select` | arm count | arms (channel op + body) | multi-channel linear select + timers |
| `PVar`, `PWild`, `PLit`, `PCtor`, `PType` | `LocalId` / none / literal / `DefId` and count / `TypeId` | sub-patterns for `PCtor` | patterns (`PType`: error-union type/subset match) |

There is no `Speculate` node (`speculate` is dropped). There is no borrow node in surface core:
every occurrence's use mode is inferred by `Own` and recorded in `mode`. Operators desugar to
fixed trait method calls (`Add.add`, `Sub.sub`, etc. — no manifest arithmetic modes). Session,
buffer, and host operations are calls to intrinsics.

**Exhaustiveness is decided on the core, once, after types are known.** Infer checks each `Match`
for coverage, and each `Let` pattern for refutability, with the usefulness test of Maranget's
algorithm over `PVar`, `PLit`, `PCtor`, and `PType` (`iona_core::exhaust`).
A match with a catch-all arm needs no check. A split buckets the rows by constructor in one pass,
so it costs the rows, not the constructors times the rows. Wildcard rows are copied into each
bucket, so the cost is the buckets times the wildcard rows, and the step budget bounds it.
A pattern nested deeper than `iona_base::limits::MAX_PATTERN_DEPTH` (256
levels) is `match-too-complex` whether or not its match has a catch-all arm. The reader reports it
once (the depth limit is the reader's and desugaring's), replaces that subtree by a wildcard, and skips the exhaustiveness check of its body, so no
later pass recurses past the limit. A check that runs out of budget also reports
`match-too-complex`. Lowering and `Own` take the patterns as given.

### Textual form

**Decided** for the typed core's tests. It is an S-expression form, deliberately not the
[surface syntax](#surface-syntax): it writes every type and use mode explicitly, matching
[`V2/Syntax.lean`](../formalization/Iona/V2/Syntax.lean). `;` starts a line comment.

```
file     = item*
item     = (data Name (Ctor field*)*)            field = (name type)
         | (intrinsic name (param*) type)         param = (name type)
         | (fn name (param*) type expr)
type     = Int | Name | (view type) | (mut type) | (unique type) | (local type)
expr     = integer
         | (move path) | (retain path) | (view path) | (mut path)
         | (split-mut path id)
         | (call name expr*)
         | (new Ctor expr*)
         | (let pat expr expr)                    pattern, value, body
         | (assign path expr)                     result is Unit
         | (seq expr expr)                        first must be Unit
         | (match expr (pat expr)*)
         | (blk label expr) | (exit label expr)
path     = name | path.field                      written as one atom, e.g. p.left.x
pat      = _ | integer | (bind name type) | (Ctor pat*)
```

- **Owned root.** `move` transfers ownership; `retain` duplicates (`plain` = bits, `value` = O(1)
  RC bump, `strict` = rejected); `view` and `mut` create scoped borrows.
- **Borrow root.** `mut` forbids any overlapping `view` or `mut` borrow (`HasAnyBorrowConflict`);
  `view` forbids any overlapping `mut` borrow (`HasMutConflict`). `split-mut` produces incomparable
  `splitL id` and `splitR id` borrows.
- **Assignment** through a `mut` borrow writes the target (`writeMut`) and drops the old value.
- **Blocks and exits.** `blk` and `exit` enforce `VDone` (zero active borrows, zero leaked `strict`
  values).

### Capabilities

A type's capability is decided once, on the core (`iona_core::capability`), using the V2 3-tier
lattice `plain ≤ value ≤ strict` ([`Cap`, `Cap.join`, and `capOf`](../formalization/Iona/V2/Syntax.lean#L28)):

- **`plain`:** bit-copyable, trivial drop, zero RC (`Int` fast path, `I64`, `U64`, `I32`, `Byte`,
  `Float`, `Bool`, non-recursive records/sums of `plain` fields).
- **`value`:** Perceus RC, O(1) retain, eager drop, CoW on `mut` when `rc > 1` (`Buf[T]` for
  non-strict `T`, first-class `Slice[T]`, `String`, `Bytes`, `Vec[T]`, reusable closures, recursive
  ADTs without `strict` fields, records/sums holding any `value` field).
- **`strict`:** linear, no copy, no implicit drop (`Chan[S]`, `Remote[S]`, `Buf[T]` for strict `T`,
  and any record/sum/`Option`/`Result`/`Vec` holding a `strict` field).

Recursive data types are `value` (or `strict` if they contain a `strict` field). `opaque` types and
generic type variables expose only their `Cap` (`hasVCmd_subst`, `hasVCmd_no_alias_kill`), never
their interior structure. The core computes capabilities from the strongly connected components of
the type graph and memoizes them by `TypeId`.

## Front-end passes

**Proposed** (question 6). The front end decides every fact in one of three passes per unit
of work, each a forward walk of the core. Each fact has exactly one deciding pass:

| Fact | Decided by | Why there |
| --- | --- | --- |
| Types and instantiations | Infer | |
| Trait evidence (which implementation each call uses) | Infer | Evidence needs types, and types need evidence (projections normalize through implementations), so they are solved together. |
| Host-effect rows | Infer | Rows follow calls and closures; Koka-style open function values (`{ℓ₁ \| ?r}`) unify at callback/branch sites in the same pass. |
| Exhaustiveness of matches | Infer, in its check step | It needs the finished type of each scrutinee. |
| Totality vs. `partial fn` | Infer, in its check step | Rejects `partial` calls inside total `fn` and inside compile-time expressions; admits total `fn` wherever `partial fn` is expected. |
| Use modes, uniqueness (`uniq`/`shared`), borrows (`view`/`mut`), Perceus retains/drops, boundary `unique`/`local` checks | Own | Depends on capabilities of finished types; implements `HasVCmd` from [`V2/Typing.lean`](../formalization/Iona/V2/Typing.lean). |
| Size relations of recursive calls | Own | Own tracks the path each local came from ([Termination](#termination)). |
| Termination and productivity | Terminate | A check over the size relations of one recursive SCC (skipped for `partial fn`). |
| Effect containment | a check after Own | Host rows meet declarations only at declaration boundaries. |

So host effects are folded into type inference, while use modes, uniqueness, and borrows are a
separate pass. Infer never decides a use mode: a parameter declared `(x : T)` accepts `T` and Own
decides zero-RC `view` borrow vs. retain/move.

### Units of work

- **Infer** runs per *inference group*: an SCC of the call graph restricted to functions
  without a written signature. A function with a signature is a group by itself, because
  its callers use the signature and never its body. Public functions must have signatures,
  so most groups are single functions and run in parallel.
- **Own** runs **per function** in one strictly linear walk (no recursive-SCC alias-contract
  fixed point).
- **Terminate** runs per recursive SCC, after Own, skipping `partial fn` functions.

## Types and kinds

**Proposed.** One interned representation serves types, effect rows, session types and
kinds, so every later feature (higher-kinded types, associated type constructors) is a use of
it rather than a retrofit.

```
κ ::= Type | Row | Session | κ → κ                         kinds
τ ::= Int | I64 | U64 | I32 | Byte | Float | NonZeroInt    primitive scalars
    | Buf | Slice | Chan | Remote                          primitive containers / endpoints
    | D                                                     a declared constructor (DefId)
    | α                                                     a type parameter (index, kind)
    | ?m                                                    a metavariable (inference only)
    | τ τ̄                                                   application, a spine: head and arguments
    | (τ̄) →ρ τ                                              a function (with once/partial flags and host row)
    | q τ                                                   boundary parameter/result mode: q ∈ {mut, unique, local}
    | Proj(Tr, τ̄, A, τ̄′)                                    an associated type A of trait Tr at τ̄, applied to τ̄′
ρ ::= { ℓ̄ } | { ℓ̄ | ?r } | { ℓ̄ | α }                       host-only rows: a set of ROI atoms, open or closed
S ::= !τ.S | ?τ.S | ⊕{ℓ: S} | &{ℓ: S} | end | rec X.S | X   sessions, of kind Session
```

- Every constructor and parameter has a kind. `Buf : Type → Type`, `Slice : Type → Type`,
  `Chan : Session → Type`, `Remote : Session → Type`. `Row` kind is inferred automatically from
  `! E` position in signatures.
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
  An unbounded parameter defaults to `≤ value` (non-strict); explicit bounds are `Plain`,
  `Strict`, `Send`, and `Wire`. `Option`, `Result`, `Vec`, and `Buf` declare `Strict` so they can
  hold linear endpoints and resources.

## Type checking

**Proposed** (question 5). Bidirectional Hindley–Milner over the forward pass.

- **Checking and inferring.** Where the expected type is on the stack
  ([One forward pass](#one-forward-pass)), a node is checked against it; otherwise its type is
  inferred and unified. Expected types make literals, lambdas and constructors precise
  without annotations: an integer literal is `Int`, unless `I64`, `U64`, `I32`, `Byte`, `Float`,
  or nonzero `NonZeroInt` is expected.
- **Unification** is structural on interned types, over union-find metavariables, with Rémy
  levels for the occurs check and generalization. Its cost is near linear.
- **Generalization** happens only at the top level, at the end of an inference group. Local
  `let` bindings are not generalized: generalizing them complicates inference with effects
  and modes and buys little ("Let should not be generalised", Vytiniotis, Peyton Jones and
  Schrijvers). Polymorphic recursion is rejected, so monomorphization terminates. A call within a
  recursive group may give each type parameter only one of the caller's own parameters or a type
  that mentions none. A type that nests itself inside its own arguments (`T[T[A]]`) is rejected
  too.
- **Koka-style open function values and one-way boundary subtyping.** Unannotated `pub fn`
  declarations remain strictly pure (`! {}`). When a function with a closed host row `! {ℓ₁}` is
  used as a value (callback argument, branch arm), Infer instantiates it with an open tail
  `{ℓ₁ | ?r}` so pure and effectful callbacks mix without general subtyping. Rows are unified by
  Rémy and Leijen's row rewriting (`{ℓ̄₁ | ?r₁} ~ {ℓ̄₂ | ?r₂}` gives `?r₁ := {ℓ̄₂ ∖ ℓ̄₁ | ?r}`,
  `?r₂ := {ℓ̄₁ ∖ ℓ̄₂ | ?r}`). An index in an atom (`fs.read["/tmp/**"]`) is compared only by
  containment at declaration boundaries (or dynamically at a scoped handle boundary). Boundary
  qualifiers support one-way subtyping: `unique T <: T`, `T <: local T`, and total
  `fn <: partial fn`.
- **Methods** are found by the receiver's head constructor and the method name, an O(1)
  table lookup built when declarations are read. If the head is still unknown, the call is
  deferred once, to the end of the group ([One forward pass](#one-forward-pass)).
- **Trait goals** arise as calls are met and go to the [trait solver](#traits).
- **Errors.** A type error yields an error type that unifies with everything, so one mistake
  produces one diagnostic.

**Residue:** the `ty` column (zonked), the `evidence` column, each function's generalized
signature with its bounds, its `partial` flag, its host row, and for each atom of the row one
provenance step (the host operation at its span, or the callee it came from), which [audit](#audit)
walks. The metavariable table, the pending goals and the group's solver cache are dropped.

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
- **OxCaml/Perceus uniqueness + scoped exclusive borrows.** Rather than Polonius-style origin sets
  and alias-kill dataflow, V2 uses static uniqueness (`Uniq.uniq` vs. `Uniq.shared`), Perceus RC
  fallback with CoW buffers, and scoped zero-RC `view` / exclusive path-disjoint `mut` borrows
  ([`V2/Typing.lean`](../formalization/Iona/V2/Typing.lean)). One-way subtyping (`unique T <: T`,
  `T <: local T`) avoids lifetime annotations in normal code while preserving zero-RC reads and
  branchless in-place mutation where uniqueness is known.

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
  (`where S.Item == A`) are unification goals; **projection bounds are decoupled from strict
  Paterson conditions** so iterator adapters are not blocked. Data declarations take `where`
  clauses, so a field may mention a projection of a parameter.
- **Monomorphization** normalizes every projection away: an instance has none.
- Out of scope: type-level computation beyond projections, rank-N types, and polymorphic
  recursion.

## Ownership checking

**Decided** (proven in [`formalization/Iona/V2/`](../formalization/Iona/V2/)). Own computes
`HasVCmd` ([`V2/Typing.lean`](../formalization/Iona/V2/Typing.lean#L92)) in **one strictly
linear `O(N)` forward walk per function**. Its code has one case per `HasVCmd` constructor, named
after the Lean constructor. There are **no** origin sets, **no** kill timestamps, **no** type
buckets, **no** alias-kill predicates, **no** 8-origin cap, and **no** recursive-SCC contract fixed
point.

### State

All solver state is local to the function walk and forgotten when the walk ends:

| Structure | Contents |
| --- | --- |
| `Γ : Vec<VEntry>` | indexed by `LocalId`: `Val { uniq: Uniq, ty: TypeId }`, `View { root: LocalId, path: BorrowPath, ty: TypeId }`, `Mut { root: LocalId, path: BorrowPath, ty: TypeId }`, `Gone { cause: GoneCause }`, or `Uninit` |
| Borrow-count path trie | per root `LocalId`, nodes keyed by step (`Field(u32)`, `SplitL(u32)`, `SplitR(u32)`), each storing `view_count: u32`, `mut_count: u32`, `subtree_views: u32`, `subtree_muts: u32`, and `last_borrow_span: Span` |
| Undo log | every mutation to `Γ` and trie counts, with log positions saved at each `ArmIntro` and `Block` entry |
| Scope stack | per open scope (`Let`, `Arm`, `Block`), the `LocalId`s introduced inside it |
| Size origins | per `LocalId`, the parameter it was carved from and whether a constructor step occurred (for [Termination](#termination)) |

### Conflict checks (`O(path depth)`)

Adding or removing a borrow updates `view_count`/`mut_count` on its path's terminal node and
`subtree_views`/`subtree_muts` along its ancestors in `O(depth)` time. Checking overlap with path
`p = (root, steps)` walks only the prefix from `root` to `p`'s node (`O(depth)`):

- **`has_mut_conflict(root, steps)`** (models `HasMutConflict` in `V2/Typing.lean`): returns `true`
  if any strict ancestor of `p` has `mut_count > 0`, or `p`'s node itself has `mut_count > 0` or
  `subtree_muts > 0`.
- **`has_any_borrow_conflict(root, steps)`** (models `HasAnyBorrowConflict` in `V2/Typing.lean`):
  returns `true` if any strict ancestor of `p` has `view_count + mut_count > 0`, or `p`'s node
  itself has `view_count + mut_count + subtree_views + subtree_muts > 0`.

Because `splitL id` and `splitR id` are distinct child keys in the trie (`split_incomp` in
[`V2/Syntax.lean`](../formalization/Iona/V2/Syntax.lean)), split halves never lie on each other's
ancestor or descendant paths — disjointness is automatic and `O(depth)`.

### Rule-by-rule mapping to `V2/Typing.lean`

| Own operation | `HasVCmd` constructor | Key checks & `Γ` / trie effect |
| --- | --- | --- |
| Literal | `lit` | Binds `Val { uniq: Uniq, ty }` |
| Construct record / tuple | `pair` | Consumes operands (`!has_any_borrow_conflict`); result `uniq = joinUniq(ua, ub)` |
| Destructure record / tuple | `unpair` | Consumes source (`!has_any_borrow_conflict`); binds fields with source's `uniq` |
| Construct sum variant | `inl`, `inr` | Consumes payload (`!has_any_borrow_conflict`); preserves `uniq` |
| Match / branch | `case` | Checks scrutinee; walks each arm saving undo log; joins via `BelowV` |
| Move | `move` | `!has_any_borrow_conflict`; source → `Gone`; preserves `uniq` |
| Retain / copy fallback | `retainCopy` | Forbids `strict`; `!has_mut_conflict`. `plain`: zero-RC `uniq`. `value`: emits `retain`, degrades source and copy to `shared` |
| Drop | `drop` | Forbids `strict`; `!has_any_borrow_conflict`; emits `drop` (no-op for `plain`, `decVal` for `value`); source → `Gone` |
| New buffer | `newBuf` | Binds `Val { uniq: Uniq, ty: Buf[e] }` |
| Buffer push / pop / resize | `bufPush`, `bufPop`, `bufResize` | Requires non-split `Mut` borrow on buffer (`!has_split`); `bufPush` consumes element (`!has_any_borrow_conflict`); `bufResize` forbids `strict` elements; emits CoW op (`uniq` skips `rc == 1` branch) |
| First-class slice | `makeSlice` | Forbids `strict` element; `!has_mut_conflict` on buffer; emits `retain` on backing buffer, degrades buffer to `shared`, binds `Val { uniq: Shared, ty: Slice[e] }` |
| Slice element read | `sliceGet` | Forbids `strict` element; `!has_mut_conflict` on slice; returns `Option[e]` (`value` elements retained) |
| Create / close resource | `newRes`, `closeRes` | `newRes` binds `Val { uniq: Uniq, ty: strict }`; `closeRes` requires `!has_any_borrow_conflict`, consumes resource |
| Wrap opaque | `wrapOpaque` | Consumes representation (`!has_any_borrow_conflict`); exposes only `capOf(τ)` |
| Scoped read borrow | `borrowView` | `prodOnly` steps; `!has_mut_conflict`; adds `View` entry and bumps trie `view_count`/`subtree_views` |
| Exclusive mut borrow | `borrowMut` | `prodOnly` steps; `!has_any_borrow_conflict`; adds `Mut` entry and bumps trie `mut_count`/`subtree_muts` |
| Split buffer borrow | `splitMut` | Replaces `Mut` borrow with `Mut(p · splitL id)` and `Mut(p · splitR id)` (incomparable trie keys) |
| End borrow | `endBorrowView`, `endBorrowMut` | Decrements trie counts, marks borrow `Gone`; records in `end_borrows` (zero runtime work) |
| Read through view | `readView` | Forbids `strict`; `plain` yields `uniq` copy; `value` emits `retain` and degrades root and result to `shared` |
| Write through mut | `writeMut` | Non-split `Mut`, forbids `strict`, `!has_any_borrow_conflict` on rhs; emits `replace`/drop of old value, sets root `uniq = joinUniq(ur, uy)` |
| Build closure | `mkClo` | Reusable closure captures non-strict values (`!has_any_borrow_conflict`); `once fn` may own `strict` captures (`OneShot.lean`) |
| Call (value / mut arg) | `callCloVal`, `callCloMut` | `!has_mut_conflict` on callee; `callCloVal` checks `!has_any_borrow_conflict` on consumed arg; `callCloMut` passes active `Mut` borrow without consuming it; auto-ends temporary borrows after call |
| Early exit / block | `blk`, `exit` | Enforces `VDone`: destination is `Val`, every other local is `Uninit`/`Gone`, zero active borrows, zero leaked `strict` resources |

### Branches and joins (`BelowV`)

- At a `Match`, Own saves the undo-log position before each `ArmIntro`, records the arm's diff of
  changed `Γ` entries at arm end, and rolls the log back (rolling trie counts back with it).
- At the `Match` node, each local touched by any arm is joined pointwise per `BelowV`
  ([`V2/Typing.lean`](../formalization/Iona/V2/Typing.lean#L70)):
  - identical entries keep their entry;
  - `uniq` joined with `shared` on a non-strict `value` degrades to `shared` (zero runtime work);
  - a `value` consumed (`Gone`) on one arm and live (`Val`) on another emits an explicit `drop` at
    the end of the live arm (so zero leaks occur on join);
  - a `strict` value whose state disagrees across arms is a user error;
  - borrows created inside an arm must end before the arm finishes (never escape into the join).
- Total cost of a join is linear in the size of the arms' diffs; there are no replayed kill lists.

### Calls and optional `unique`/`local` boundary checks

- Arguments are checked left to right.
- An unannotated parameter `(x : T)` receives a temporary `View` borrow when `Own` knows the
  callee only reads `x` (auto-ended at the call's return — zero RC traffic), or an owned
  move/retain otherwise.
- A `mut` parameter requires an exclusive `Mut` borrow (`has_any_borrow_conflict == false` for the
  duration of the call; auto-ended when the call returns).
- A **`unique`** parameter requires `uniq == Uniq.uniq` (or a fresh value); passing a `shared`
  value emits a clear diagnostic pointing at where it was aliased/retained. A `unique` result
  guarantees `uniq == Uniq.uniq` to the caller (`unique T <: T` degrades smoothly if aliased).
- A **`local`** parameter creates a scoped `View` borrow that cannot be stored in heap data,
  returned, or captured by an escaping closure (`VDone`). Any value satisfies `local T` with zero
  RC traffic (`T <: local T`).
- **Scope end.** Ending a scope drops live `value` locals (in reverse binding order), reports an
  error for any live `strict` local, and checks that every borrow rooted in the scope has ended.

### Residue

`mode` column (`move | retain | borrow_view | borrow_mut`); `uniq` column (`uniq | shared`, driving
branchless CoW and unconditional reuse in MIR); `drops` (per match arm / node); `scope_drops`
(per scope, parameters at function end); `end_borrows` (lexical borrow ends); `assigns_full`
(writes replacing a live `value`); and `Terminate` call matrices. `Γ`, the borrow-count trie, the
undo log, and size origins are all forgotten. Lowering reads this residue in one forward pass and
never recomputes ownership.

## Termination

**Decided** (stratified termination;
[design revisions](iona-design-revisions.md#totality-termination-concurrency-and-failure)).
Every default `fn` terminates and every infinite process over a recursive session is productive.
General recursion is opt-in via the orthogonal qualifier `partial fn` (**not** a host effect).

### What counts as smaller / terminating

- **Built-in total iteration (`for` / `fold` / ranges).** Iteration over finite ranges and
  collections terminates by construction, eliminating V1's `int_pred` countdown boilerplate.
- **Structural descent.** A local bound from a constructor payload of a value is smaller than that
  value. Own records each local's *size origin* (parameter plus constructor-step flag).
  `Vec.push` is written non-recursively.
- **Size contracts.** A signature may state `smaller(p)` or `stepped(p)` (an endpoint that has
  taken at least one session action). Intrinsics declare them; library claims are checked from
  size origins.
- **`partial fn` (general recursion).** QuickSort, graph search, parsers, and fixed-point solvers
  use `partial fn`. Total `fn` is accepted wherever `partial fn` is expected (`fn <: partial fn`).
  Calling a `partial fn` from a total `fn` or from compile-time evaluation is a type error.
- **Sessions.** Recursive session types `rec X.S` are iterative: a process may loop forever when
  each round takes a session step (`stepped`). Tasks holding a live `Chan[S]` disallow `partial`
  calls (or require explicit `partial` propagation) to preserve Par-style deadlock and livelock
  freedom.

### The check

For total recursive SCCs (skipping `partial fn`), Own records a **call matrix** for each call
between SCC members (`<`, `≤`, `stepped`, `?`), and Terminate applies the **size-change
principle** (Lee, Jones and Ben-Amram):

- **Fast path.** A single self-recursive function is checked greedily for a lexicographic order
  on its parameters in `O(p² · c)`.
- **General path.** Mutually recursive SCCs (and self-recursion rejected by the fast path) compute
  the size-change closure under a per-SCC budget, reporting `termination-too-complex` if exceeded.
- Passing an SCC member as a value inside the SCC yields an all-`?` matrix (use `partial fn`).
- A call through an evidence parameter cannot close a cycle by the Paterson conditions.

Terminate reads the call matrices and forgets them.

## SIR

**Proposed (V2 target).** The Structured IR is the first representation in which every ownership
action is explicit, and the last that is generic. Its responsibilities:

- state each move, retain, borrow, end-borrow, write, drop and uniqueness tag so no later layer
  reasons about source ownership;
- keep the structure (regions) that makes scope end, borrow lifetime and early exit local;
- carry types, 3-tier capabilities (`plain | value | strict`), effect rows and size contracts,
  for monomorphization, the parallel scheduler and interfaces;
- be checkable by a linear-time verifier.

### Model

SIR follows Rust's MIR in using **places**, not SSA values, for owned data, because Iona
writes through exclusive `mut` borrows into owned locals, and a place is what a borrow points to.
It differs from Rust's MIR in keeping **structured regions** instead of a control-flow graph,
because Iona's ownership is structured (`for` and `match` lower cleanly, joins happen at match
and block ends) and region ends are where drops and borrow ends (`end_borrow`) are checked.

- A **local** (`_n`) is a typed storage location, declared at the head of a region and
  live until the region ends. Locals hold values, borrows and plain values alike.
- A **place** is a local or a dereferenced borrow local, followed by field steps.
- An **operand** reads a place by `move` or `copy` (`plain`), or is a constant. Heap `value`
  duplication uses explicit `retain` (Perceus RC increment); there is no implicit deep copy of
  recursive `value` types.
- Every place is either *initialized* or *empty*. Assignment fills an empty place; `move`
  and `drop` empty it; `replace` swaps a full place's value.
- A borrow type is `view τ` or `mut τ`, with no path. Paths and the borrow-count trie were Own's
  solver state and are forgotten at handoff; what SIR keeps is each borrow's single root local
  (`of LOCAL`), explicit `end_borrow LOCAL;` statements, and the `uniq | shared` uniqueness tag
  Own proved on `mut` buffer operations.
- A match arm binds payload fields as new locals: owned values by a `move` match, scoped
  borrows by a `view` or `mut` match. A path into a sum payload exists only inside such an arm,
  so places need no variant steps.

### Grammar

The textual form is used for dumps and tests and maps one to one onto the arrays.

```ebnf
module    = { item } ;
item      = fn | data | intrinsic ;

fn        = "fn" GLOBAL [ tparams ] "(" [ param { "," param } ] ")" "->" type
            "!" row [ contract ] region ;
param     = LOCAL ":" type ;                      (* a borrow parameter has type view τ | mut τ, or unique/local boundary qualifier *)
tparams   = "[" tparam { "," tparam } "]" ;
tparam    = TVAR [ ":" kind ]
          | EVAR ":" GLOBAL [ targs ] ;           (* an evidence parameter: one bound *)
kind      = "Type" | "Row" | "Session" | kind "->" kind | "(" kind ")" ;
contract  = "where" clause { "," clause } ;
clause    = ( "smaller" | "stepped" ) LOCAL ;     (* size contract of the result *)

region    = "{" { decl } { stmt } "}" ;
decl      = "let" LOCAL ":" type [ "of" LOCAL ] ";" ;
                                                  (* empty until assigned; "of": a borrow's single root local *)

stmt      = place "=" rvalue ";"                  (* fill an empty place *)
          | "retain" place ";"                    (* increment RC on a value object (no-op for plain) *)
          | "replace" place "," operand "->" LOCAL ";"   (* write through place; old value goes to an empty local *)
          | "drop" place ";"                      (* consume place (no-op for plain, decVal for value) *)
          | "release" LOCAL ";"                   (* a maybe-full local: drop it if it holds a value, then leave it empty *)
          | "end_borrow" LOCAL ";"                (* lexically end a view or mut borrow (zero runtime work) *)
          | "block" [ LABEL ] region              (* a labelled block is the target of exits to it *)
          | "exit" LABEL ";"                      (* ends this path by leaving LABEL; checked against VDone *)
          | "match" place "by" mode "{" { arm } "}" ;

arm       = ( CTOR "(" [ LOCAL { "," LOCAL } ] ")" | CONST | "_" ) "=>" region ;
                                                  (* a constructor arm of a data match; a literal or default "_" arm of a match on Int, the default last *)
mode      = "move" | "view" | "mut" ;

rvalue    = operand
          | "borrow" ( "view" | "mut" ) place
          | "split_mut" operand "," operand       (* split a mut Buf/Slice borrow into two disjoint mut borrows *)
          | "construct" CTOR [ targs ] "(" [ operand { "," operand } ] ")"
          | "call" [ "[" utag "]" ] callee "(" [ operand { "," operand } ] ")"
          | "closure" GLOBAL [ targs ] "[" [ operand { "," operand } ] "]" ;
utag      = "uniq" | "shared" ;                   (* uniqueness tag Own proved for mut buffer CoW/reuse ops *)
callee    = GLOBAL [ targs ] [ evid ] | operand ; (* a definition, an intrinsic, or a closure value *)
evid      = "with" "{" evidence { "," evidence } "}" ;
evidence  = EVAR | IMPL [ targs ] [ evid ] ;      (* a bound of this function, or an implementation applied *)

operand   = "move" place | "copy" place | CONST ;
place     = [ "*" ] LOCAL { "." FIELD } ;         (* "*" dereferences a borrow local *)

type      = TVAR | GLOBAL [ targs ] | ( "view" | "mut" ) type
          | ( "unique" | "local" ) type           (* optional FQ1 boundary qualifiers *)
          | "(" [ type { "," type } ] ")" "->" type "!" row ;
targs     = "[" type { "," type } "]" ;
row       = "{" [ label { "," label } ] [ "|" RVAR ] "}" ;
```

`_0` is the result place, as in Rust; a function fills it on every path. A match or block
that produces a value fills a destination place declared before it, in every arm. There is
no `yield` or `return`.

### Why each construct is there

| Construct | Earns its place because |
| --- | --- |
| `=` with `move` / `copy` operands | moves and plain copies are the ownership actions the verifier counts; at a type parameter, `copy`, `retain` and `drop` are abstract and monomorphization makes them concrete |
| `retain` | explicit Perceus RC increment on `value` objects; lets MIR and the optimizer pair `retain`/`release` and reuse allocations |
| `borrow` / `end_borrow` | creates and lexically closes a `view` or `mut` borrow; `end_borrow` emits zero runtime code and lets the verifier enforce borrow scoping |
| `split_mut` | splits one `mut` buffer/slice borrow into two disjoint `mut` borrows without `disjoint`/`from` annotations (`V2/Typing.lean` `splitMut`) |
| `replace` | writes a new value through a place and returns the old value so its drop is explicit |
| `drop` | consumes a place with nothing received (no-op for `plain`, `decVal` for `value`); scope-end drops are written out |
| `of` on a borrow local | carries the borrow's root local so the verifier can check it does not outlive its owner |
| `[uniq]` / `[shared]` tag | carries Own's uniqueness fact onto `mut` buffer ops so MIR elides the `rc == 1` branch when `uniq` (`mut_cow_zero_copy_when_uniq`) |
| `match` | is the only branch, and the only way into a sum payload |
| `block` | scopes locals, so storage, drops and borrow lifetimes end at a known point |
| `exit` | ends a path inside a labelled block, checked against `VDone` (zero active borrows, zero unconsumed `strict` locals) |
| `construct`, `closure` | build values whose layout monomorphization decides |
| `call` | is every operation with a signature: definitions, closures and intrinsics |

There are no `speculate` regions, no `disjoint`/`returns from`/`captures` contract clauses, no
origin-set lists, and no session or arithmetic instructions (endpoint types step through
intrinsics, and choice is a `match` on what `offer` returns). `release` is the statement above
for a maybe-full local.

### Verifier

One forward pass per function, linear in its size. It checks:

- every operand and result has the type the construct requires;
- every place is initialized where it is read, moved, retained, dropped or replaced, and empty
  where it is assigned; the state is tracked per local, and per field for partially moved
  records, so the cost is bounded by type depth;
- at the end of a region, every local it declared is empty, every borrow created in the region
  has been closed by `end_borrow`, and no `strict` value is dropped or left live;
- at a match, each outer place is full, empty or maybe-full after it. Where the arms agree, that
  state stands; where they differ, the place is maybe-full. A maybe-full place may only be
  released, and `release` is checked at run time (a flag, or a null pointer for a heap value).
  Joining full with empty gives maybe-full, and maybe-full absorbs both;
- every borrow's root local is declared in an enclosing region, and no borrow is used after
  `end_borrow` or after its root is moved, dropped or released; a `mut` borrow is exclusive
  except where created by `split_mut`;
- a `local` or borrowed result never escapes its root's enclosing scope (no borrow rooted in a
  function-local variable is stored into `_0` or heap data);
- a match on `Int` has literal arms, distinct, and a default arm last; a match on a data type has
  constructor arms and may end in a default arm that takes the constructors no other arm names.
  Neither kind of default arm binds anything, and a literal arm on a data type is rejected;
- an `exit` names an enclosing labelled block and satisfies `VDone`: the destination is
  initialized, every other local declared in exited regions is empty/dropped, there are zero
  active borrows, and zero unconsumed `strict` locals. A block's paths join at its end: each
  local a path changed is joined once, with the state each path leaves it in.

The verifier does **not** re-prove path-level disjointness: that would mean recomputing Own's
borrow-count path trie, which rule 1 forbids ([Ownership checking](#residue)). It catches what
lowering can break: losing a drop, omitting an `end_borrow`, letting a borrow escape its root,
or leaving a place in different states on two arms.

**Current pre-cutover implementation (`crates/iona-sir`).** The existing Rust crate is still the
pre-cutover first-order monomorphic subset (`Int`, data types, `ref[m] T`, calls, prelude
intrinsics, empty effect row, `data NAME [owned] [group G]`, `of r` / `of *`, `edit` instead of
`mut`, no `retain`/`end_borrow`/`split_mut`/closures/evidence/RC). Updating `crates/iona-sir` to
the V2 target above is roadmap item `15b` Slice 2+. The verifier reports each check by code:
`type`, `copy-owned`, `mode`, `place-state`, `maybe-full`, `scope`, `root`, `dead-reference`,
`match` and `return`.

- **Dead paths.** `unreachable;` ends its path. Its arm is dead, a dead arm is left out of
  the joins after its match, and a function whose every path ends in `unreachable` has no
  result to check.
- **Capabilities.** A data type's 3-tier capability (`plain | value | strict`) is decided once
  by lowering from the core. The verifier only checks that the flag agrees with the type's
  capability. The recursive group (`group G`, the representative of the type's strongly connected
  component) is decided by the core the same way. The verifier checks that each group names a
  type that is its own group, and nothing more: a finer partition only makes the glue recurse
  more.
- **Joins are linear.** An arm records only the locals whose state it changed. A local a nested
  match released is back at its starting state, so it is not re-recorded at each enclosing
  join; a deep nest of matches verifies in time linear in its size. A labelled block keeps no
  record of its own while it is open: an exit or a block end reads the undo-log entries since
  the block began, so its cost is the changes on its paths, and it does not depend on how many
  blocks are open. A join leaves out locals whose region has closed, so a chain of arms verifies
  in time linear in its arms, and a deep nest of chain-form matches in time linear in its size
  times its depth (`deep-chain-matches` in the scaling checks).

## MIR

**Proposed.** The Machine IR is monomorphic SSA in which source types are gone. Its
responsibilities: fix data layout, expand copies and drops, turn tail calls into loops where
possible, and give the optimizer and both back ends (bytecode and, later,
our own native lowering) one input.

### Model

- Values are SSA, with three types: `i64`, `f64` and `ptr`. Narrow integers (`Byte`, `I32`,
  etc.) exist only in memory: a narrow load extends to `i64` and a narrow store truncates.
  Booleans and tags are `i64`.
- **Tagged arbitrary-precision `Int` and fixed-width integers.** Surface `Int` uses a tagged
  word: bit 0 = `0` holds a 63-bit signed unboxed integer inline (zero heap allocation on the
  common path); bit 0 = `1` points to a cold refcounted `BigInt` (`value` heap object) when
  arithmetic overflows 63 bits. Fixed-width machine types (`I64`, `U64`, `I32`, `Byte`) lower
  directly to unboxed wrapping `i64` operators (`div` and `rem` follow total definitions; shifts
  take count mod 64; `f2i` saturates; `ovf add`/`ovf sub`/`ovf mul` return wrapped result plus
  overflow flag so the library builds `.wrapping_*`, `.checked_*` and `.saturating_*` cleanly).
- **Layout** is decided once per type when MIR is built and recorded in the layout table. A
  small non-recursive value (up to a fixed width, initially four words) is *flattened* into
  several SSA values and passed as several arguments. Anything else lives in memory: a
  stack slot if it does not escape (the verifier checks the escape rule; see [Checks the verifier makes](#checks-the-verifier-makes)), or a refcounted heap object (`value` tier).
- Blocks take parameters instead of phi nodes. A function is a list of blocks; the first is
  the entry and its parameters are the function's.
- **Alias classes.** Each memory access carries the root it goes through: a distinct owned
  root, a `uniq` root, or a `mut` parameter root. Under V2 semantics, distinct owned/`uniq`
  roots and exclusive `mut` borrows (including `split_mut` halves) are automatically disjoint
  with no `disjoint` contract clauses. This is the ownership residue the optimizer needs to
  reorder memory operations; it never reconstructs it.
- **Effect classes.** Each call carries its callee's class: pure, reads (alias classes),
  writes (alias classes), or host. Taken from the callee's row, it licenses reordering and
  parallel scheduling.

### Grammar

```ebnf
fn       = "fn" GLOBAL "(" [ vdecl { "," vdecl } ] ")" "->" "(" [ mty { "," mty } ] ")"
           "{" { slot } block { block } "}" ;
slot     = SLOT ":" SIZE "," ALIGN ";" ;
block    = BLOCK "(" [ vdecl { "," vdecl } ] ")" ":" { inst } term ;   (* the entry block takes no parameters: the function's header declares them *)
vdecl    = VALUE ":" mty ;
mty      = "i64" | "f64" | "ptr" ;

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
         | "retain" VALUE                         (* increment RC on a value heap object *)
         | "release" VALUE "," GLOBAL             (* GLOBAL: the drop function for when RC reaches zero *)
         | "is_unique" VALUE                      (* returns i64: 1 if RC == 1, 0 otherwise; folded to 1 when Own proved uniq *)
         | "cow_buf" VALUE                        (* unique backing buffer: no-op when uniq or RC == 1, else clone-on-write (V2/Heap.lean cowBuf) *)
         | "call" callee "(" [ VALUE { "," VALUE } ] ")" [ ":" sig ] [ "!" eclass ]   (* the sig is required when the callee is a VALUE *)
         | "intrinsic" INTRINSIC "(" [ VALUE { "," VALUE } ] ")" ;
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
- **`retain`, `release`:** Perceus reference-count elision and reuse (architecture, *Optimization*)
  reason about them as pairs; expanded into loads and branches they would be invisible.
- **`is_unique`, `cow_buf`:** uniqueness-gated reuse and copy-on-write for `value` buffers
  ([`V2/Heap.lean`](../formalization/Iona/V2/Heap.lean#L274) `cowBuf`). When SIR carries
  `[uniq]`, Build MIR omits the `rc == 1` branch and mutates in place directly
  ([`V2/Soundness.lean`](../formalization/Iona/V2/Soundness.lean#L3654)
  `mut_cow_zero_copy_when_uniq`); when `[shared]`, `cow_buf` checks `rc == 1` dynamically and
  clones only if aliased.
- **`call`, `tail`, `intrinsic`:** user code, guaranteed tail calls (iteration is recursion,
  so a tail call must not grow the stack), and runtime services.
- **`unreachable`:** code the compiler proved dead, such as an arm on an empty type. Reaching
  it is a fault. There is no `stop` instruction: stops arise only inside runtime services
  (allocation, a call that exceeds the stack, an intrinsic), never from emitted code.

Not instructions: suspension (a task switch happens inside an intrinsic, since the VM's frames
are data; see [Interpreter](#interpreter)), speculation (dropped; see
[Speculation (dropped)](#speculation-dropped)), closures (an `alloc` and stores; a call through
one is `call VALUE`), checked buffer access (intrinsics returning a result), and tags (a load).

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
- **Frame size.** A function's parameters, its four scratch registers and the widest
  argument list of its calls, intrinsics, tail calls and returns must fit in 256 registers, and a
  result always needs one. The reader checks this for every accepted program: a function with more
  than 251 parameters is rejected at its name, and a call whose arguments do not fit beside the
  caller's parameters and scratch registers is rejected at the call, both with the diagnostic code
  `frame`. The verifier's check is the same rule and is a guard only.

### Building MIR from SIR

One pass over each SIR instance:

- a local filled once, and never borrowed or released, is an SSA value. A match destination,
  filled once by every arm and nowhere else, is a join block parameter, and its value is each
  arm's fill. Any other local lives in a stack slot, with a flag word beside it if it is
  released. The planning pass is linear: it counts fills, borrows and releases once, and no
  arm's fills are copied for another arm;
- `copy`, `retain` and `drop` expand by the 3-tier capability: `plain` is nothing; `value` is
  Perceus `retain` / `release` (calling the type's drop function when `rc` reaches zero, with
  no deep `T.copy` for recursive `value` types); `strict` is never copied or dropped (only
  consumed by `close` or the protocol transition);
- `mut` buffer operations lower according to SIR's uniqueness tag: `[uniq]` emits a branchless
  in-place mutation (zero `rc == 1` check, `mut_cow_zero_copy_when_uniq`), while `[shared]`
  emits `cow_buf` before writing;
- `end_borrow` emits zero machine instructions;
- `match` becomes a `switch` on the tag; regions become blocks, and the destination place
  becomes a block parameter;
- a call is in tail position when it assigns `_0` from a function and nothing that matters runs
  after it on its path. An exit continues at the end of its block, so a call before an exit to a
  block that ends the function is in tail position; an unreachable statement does not count.
  Such a call becomes
  `tail`, unless an argument is a borrow rooted in a local of this frame, which would point
  into this frame's slots. A live `value` local that no argument borrows from is released before
  the call, so the call stays a tail call: loops are tail calls, and must run in constant space.
  The implementation emits `tail` for every tail call; a self call that becomes a jump to a loop
  header is a later optimization.

The verifier checks SSA dominance, types and block-argument counts in time near-linear in
the function size.

- **Tail calls.** A call in tail position to a function in the caller's own recursive group
  (a strongly connected component of the call graph) is a tail call; only such a call can grow
  the stack without bound. Other calls keep the normal drop order. Where several tail calls to
  one function need the same drops, they share one block that drops and calls. Lowering decides
  which calls are tail calls; the verifier checks them. Calls through values (closures) need
  their own rule when they are built. Lowering writes the function's result straight to `_0` when
  a node's value is the result (not for a borrow result), so a call there is a direct `_0 = call`
  the builder can make a tail call. A release of a local that holds no heap value is a flag store
  that ends with the frame, so it does not stop the tail call. Statements after a tail call on
  the same path are dead and are skipped. A tail call whose argument borrows from the frame is
  not made.

### Heap layout and generated glue

A data type whose constructors all have no fields is an integer tag, a word. Any other data
type is a `value` heap object: a reference-count (`rc`) header word (non-atomic while local to
one task, promoted to atomic when crossing a task boundary), the constructor's tag word, and
field *i* at byte offset after the header (`8 * (i + 2)` in the unboxed word layout). A value
of such a type is a pointer, and moving it moves the pointer. Flattening small values into
words is a later optimization. Each constructor's layout lists the offsets of its heap-typed
fields, so a stop-time collector or a check can find them.

Duplicating a `value` object is an O(1) `retain` (incrementing `rc`), not a deep traversal, so
there is **no** generated deep `T.copy` function for recursive `value` types. Only `cow_buf`
clones a buffer's backing array when a `mut` operation hits a shared buffer (`rc > 1`).

Each heap type gets a generated drop function `T.drop(p)` implementing `decVal`/`decAddr`
([`V2/Heap.lean`](../formalization/Iona/V2/Heap.lean#L238)). A *recursive group* is a strongly
connected component of the field graph: two data types are in one group when each reaches the
other through fields. The core decides the groups once, with the capabilities, and SIR carries
them as `data T group G`, written only when the group is not the type itself. A field is *walked*
when it is a heap field of a type in the same group as the type being walked. A field of another
group is called, as before. The groups form a DAG, so the frames of the glue are bounded by the
nesting of groups and not by the depth of a value.

- `T.drop(p)` decrements `rc` on each child field; for fields reaching zero, it calls the drop
  function of non-walked fields, frees the object, and iterates walked fields via a heap worklist
  (the last walked field becomes the loop's next object, and each other walked field is pushed
  onto a linked stack of heap cells freed when popped). A list allocates no worklist cell; a
  branching structure allocates one cell per pending subtree reaching zero. A null pointer is an
  empty field and drops nothing.
- A group of one type has its loop in `T.drop`. A group of several types shares one loop per
  operation: a top block selects the member's head by its position, and each member's `T.drop`
  passes its position to it. The loop has one entry, so its control flow is reducible.
- Moving a field out of a record stores null in its place, so the drop of a partly moved
  record skips that field.

Loop back-edges carry only heap pointers, never addresses into a frame, so no slot pointer
escapes a glue function. A hole in a worklist cell is an address inside a heap object, not in a
frame. The verifier's slot rule applies to these functions unchanged.

### Data representation

The VM has no string, array or vector type. It has words, and heap objects reached through
`ptr`. Strings and arrays are library types built from the primitive buffer types
([Intrinsics](#intrinsics-and-the-standard-library)):

| Type | Defined in | Capability | Machine representation |
| --- | --- | --- | --- |
| `Int` | primitive | `plain` | tagged 64-bit word: bit 0 = `0` inline 63-bit signed int; bit 0 = `1` pointer to cold RC `BigInt` |
| `NonZeroInt` | library / refined primitive | `plain` | same tagged `Int`, statically guaranteed non-zero for total `/` and `%` |
| `I64`, `U64`, `I32`, `Byte` | primitive | `plain` | unboxed fixed-width word (`Byte` packed 1 byte in memory) |
| `Buf[T]` | primitive | `value` (or `strict` if `T` is) | `(ptr, i64)`: fill mark beside pointer to RC heap object holding capacity and inline elements (`cow_buf` on shared `mut`) |
| `Slice[T]` | primitive (first-class) | `value` | `(ptr, i64, i64)`: RC pointer to backing buffer, start, length; O(1) slice with no borrow lifetime |
| `Vec[T]` | library: `Buf[T]` + growth policy | `value` (or `strict` if `T` is) | `(ptr, i64)` |
| `Bytes` | library: `Slice[Byte]` | `value` | `(ptr, i64, i64)`; O(1) slice and CoW sharing via RC backing buffer |
| `String` | library: valid UTF-8 `Bytes` | `value` | `(ptr, i64, i64)` |
| `List[T]` | library: recursive enum | `value` (or `strict` if `T` is) | `ptr` to RC heap cell per `Cons` |
| `Option[T]` | library: enum | cap of `T` | tag word plus `T`'s words when within flattening width |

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
    tasks: Vec<Task>,            // each task: its frames and register stack, as data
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

- A pointer is a 64-bit word: a 28-bit table index, an 8-bit generation and a 28-bit byte
  offset. Every load and store checks that the index's generation matches its live object and
  that the access lies inside the object. That is the VM's memory safety, and it costs one
  compare on each access.
- Objects are kept in a slab, and a slab slot is reused once its object is freed. A table maps
  each index to its object's slot, or to *freed*, and holds the index's generation. Freeing an
  object bumps its index's generation, so a pointer made for it faults as stale. Freed indices
  are reused first in, first out, so the table grows to the peak number of live objects, not to
  the number of allocations. A stale pointer is detected until its index has been reused 256
  times, when the generation wraps. Objects over 2^28 - 1 bytes, and more than 2^28 - 2 live
  objects, are stops. Every `value` heap object carries an `rc` header word (non-atomic while
  local to one task, promoted to atomic when crossing a task boundary).
- A `release` that reaches zero calls its drop function with the object's pointer, in a frame
  above the caller. The drop function releases the object's parts and returns. It must not
  `free` the object: the VM frees the storage when the drop function returns, and a drop that
  left a new reference to the object is a fault.
- Stack slots live in a per-task stack object; a borrow of a local is a pointer into it,
  whose generation is its frame's serial. The serial changes each time a frame is entered and
  each time a tail call reuses the frame's slot area, so an access through a pointer into a
  returned frame, or into an area since reused, faults as stale. A stale slot pointer is
  detected until 256 further frames have been entered, when the serial wraps.
- **Proposed.** Each task allocates in a heap of its own, so parallel branches never contend on
  one allocator, and a pointer names its heap. A fork lends disjoint parts to its branches as
  Rust mutable borrows inside a scoped thread, the way a split buffer lends its two sides, and a
  value a branch allocates and returns moves to the parent's heap at the join (promoting any
  shared `value` object's `rc` header to atomic when sent across tasks). There are no
  per-object locks, and `unsafe` comes only if a benchmark of this safe form shows a problem.
- There is no garbage collector: the compiler emits every `free` and `release`. In debug
  runs, the VM reports objects still live at exit. **No leaks at exit** is an observable
  property every test can assert, and it catches a missing drop anywhere in the pipeline.

### Tasks and host calls

- **Unified M:N work-stealing scheduler.** Tasks are green threads (frames as plain data in the
  VM; growable/pooled stacks in a future native back end) multiplexed onto `N` OS worker threads
  (default: core count; `N = 1` gives deterministic single-threaded execution). Both explicit
  `spawn` tasks and automatically forked parallel subterms share the same worker pool so they
  cannot oversubscribe cores. Scheduling is cooperative — no OS signal preemption: a receive on
  an empty channel, or a send to a full one, parks the task inside the intrinsic with the
  program counter on the retrying instruction ([Local tasks](#local-tasks)). Because pure
  functions terminate and recursive sessions step each round
  ([Totality](iona-semantics.md#totality)), optional yield checks at the existing call and
  backward-jump interrupt points are enough for bounded fairness. Running on `N > 1` workers is
  a scheduler change, not a bytecode change.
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
| Stop: depends on the machine or its configuration | heap exhausted, stack depth exhausted, a buffer larger than the configured profile allows, a host provider failing in a way its operation's error type does not model, an interrupt | ends the enclosing `isolate` boundary as `Result[T, Stop]`, or ends the invocation if unisolated |
| Fault: a compiler or VM bug | a malformed unit, a broken VM invariant, reaching `unreachable` | reported as a bug, separately from stops |

- Limits are run parameters (heap size, stack depth, buffer capacity), not properties of the
  language, and the stop report names the limit and its configured value.
- An allocating operation a program could reasonably react to has a library form that
  returns `Result` (IsoRev's `try_` forms); the ordinary form stops at the limit.
- **Supervision boundary (`isolate`).** `isolate : (once fn () -> T) -> Result[T, Stop]` runs
  a sub-computation in an isolated task tree. Inside an `isolate`, tasks share fate with the
  boundary; if any task in the tree stops, the VM cancels sessions crossing the boundary,
  reclaims only the stopped task tree's memory by marking from surviving roots (other tasks,
  the caller, REPL slots) through the layouts' pointer maps and freeing the rest, and returns
  `Err stop` to the caller. Outside any `isolate`, a stop ends the whole invocation. That
  stop-time reclamation is the only tracing the VM ever does, and only after a stop. Host
  effects already performed are not undone.

- **The driver's reports.** `iona run` exits 0 with the value, 2 with an unisolated stop,
  naming it by its surface name (the VM's `stack-exhausted` is `stack-depth-exceeded`), and 101
  for a fault or a compiler bug, which is reported as such.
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
  by owned value or by borrow as Own decides, and whose results are the bindings it
  defines and the value it shows.
- The driver calls it with arguments from the VM's REPL slots and stores the results back. A
  binding the cell moved becomes moved in Γ_repl, and a later use is the usual ownership
  error.
- `local` borrows (`view`, `mut`, and `local T`) cannot be bindings: they are scoped and end
  with the cell.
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

**1. Primitive types.** Each is the origin of a capability or of a machine representation:

| Type | Capability | Why it cannot be library code |
| --- | --- | --- |
| `Int` | `plain` | tagged arbitrary-precision integer: 63-bit unboxed fast path (tag bit `0 = 0`) + cold refcounted `BigInt` (`0 = 1`) |
| `NonZeroInt` | `plain` | `Int` statically guaranteed non-zero (enables total `/` and `%`; nonzero literals coerce directly) |
| `I64`, `U64`, `I32`, `Byte` | `plain` | fixed-width unboxed machine integers (`Byte` packed 1 byte in memory) |
| `Float` | `plain` | IEEE 754 floating-point arithmetic |
| `Buf[T]` | `value` (or `strict` if `T` is) | contiguous RC-backed buffer of a size chosen at run time ([Buffers](#buffers)) |
| `Slice[T]` | `value` | first-class immutable/CoW range of a buffer (retains its backing buffer; no borrow lifetime) |
| `Chan[S]` | `strict` | a session endpoint, served by the scheduler |

Every other type, `Bool` included, is declared in source.
Its capability is decided once, on the core, by the 3-tier `Cap.join` rule in
[Capabilities](#capabilities): a library type is `value` if it holds a heap object (`Buf`,
`Slice`, recursive constructor), or `strict` if it holds a `Chan`.

**2. Intrinsic functions.** A `DefId` declared in Iona source with a signature and no body.
The signature carries types and effect rows, so every layer treats a call to one as a call to
a function whose body it cannot see. Each is total:

| Family | Intrinsics | Lowered to |
| --- | --- | --- |
| `Int` | arbitrary-precision `add sub mul neg eq lt le` + `NonZeroInt` `div rem` + checked `div_checked rem_checked` | unboxed 63-bit fast path with cold `BigInt` fallback |
| Fixed-width (`I64`, `U64`, `I32`, `Byte`) | `add sub mul div rem neg and or xor not shl shr sar eq lt le ltu leu add_ov sub_ov mul_ov` | one MIR operator each |
| `Float` | `fadd fsub fmul fdiv fneg feq flt fle float_bits float_of_bits` | one MIR operator each |
| Conversions | `int_of_byte byte_of_int` (truncating) `float_of_int int_of_float` (saturating, `NaN -> 0`) | one MIR operator each, or none |
| Buffers | listed in [Buffers](#the-intrinsics), including `split_mut` and `replace` | VM calls, or loads/stores gated by `uniq`/`cow_buf` |
| Tasks and sessions | `spawn send receive choose offer close`, multi-channel `select`, timer channel, `isolate` (plus `cancel` and remote forms) | VM calls |
| Host and providers | below, plus scoped provider override (`with`) | VM calls to providers |

Most of the count is arithmetic that maps to one MIR operator each, which is the machine, not
library magic. The irreducible runtime surface is the buffers, the session/supervision
operations and the host mechanism. There are **no** speculation trail intrinsics.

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
VM binds it to a provider by that identity at load time (swappable inside a block via
`with resource = Provider { ... } { ... }`). No resource is known to the compiler by name.

**3. Lang items.** Library definitions the compiler must refer to, marked as such in their
declarations (the marker, not the module path, is what the compiler finds):

| Item | Needed for |
| --- | --- |
| `Unit`, `Bool` with `False` and `True` | the empty value; branching and comparison results |
| `Option`, `Result` | `?` and the results of partial/checked intrinsics |
| `String` and its constructor from constant bytes | string literals: a literal is a constant `Slice[Byte]` passed to that constructor |
| Standard operator traits | `+`, `-`, `*`, `/`, `%`, bitwise operators, `Eq`, `PartialOrd`, `Ord` |
| `Index` | the index literals of effect rows and grants, and the order between indices |
| The generic shape types (a sum of constructors, a product of fields, a field) | `derives` |

**4. Code generated from declarations.** Layouts, `T.drop` (`decVal`/`decAddr`), construction
and matching, closure environments, and each data type's generic shape. These follow from each
type's declaration by one generic rule, never from which type it is.

**Deriving.** A derivable trait defines its implementation once, in Iona, for the generic shape
types. `type Player derives Eq { … }` then implements `Eq` for `Player` through its shape, and
monomorphization turns that into code specific to `Player`. The compiler knows no derivable
trait, and a user's trait is derivable the same way. On a distinct type (`type Money = Int`),
`derives` reuses the implementation of the type it is over.

### Arithmetic and comparisons

Manifest arithmetic-mode dialects (`wrap`/`saturate`/`checked`) are **removed**. Every package
uses one uniform semantics:

- **Default `Int`:** tagged arbitrary-precision integer (`[-2^62, 2^62 - 1]` unboxed single word
  with tag bit `0 = 0`; cold refcounted `BigInt` heap promotion with tag bit `0 = 1`). `+`, `-`,
  and `*` never silently wrap, never trap, and never force `?` on everyday arithmetic.
- **Total `/` and `%` via `NonZeroInt`:** division and remainder accept `NonZeroInt`
  (`NonZeroInt.new : Int -> Option[NonZeroInt]`). Nonzero integer literals coerce directly to
  `NonZeroInt`, so `n / 2` and `x % 16` return `Int` directly with zero `?` and zero runtime
  check. Runtime divisors use `NonZeroInt.new y?` or `div_checked`/`rem_checked -> Option[Int]`.
- **Fixed-width integers in `std`:** `I64`, `U64`, `I32`, and `Byte` expose explicit
  `.wrapping_*`, `.checked_*` (`Option`), `.overflowing_*` (value and flag), and
  `.saturating_*` methods built in Iona over the wrapping and `_ov` intrinsics.
- **`Float` and `PartialOrd` / `Ord`:** floats follow IEEE 754; float-to-`Int` conversion
  saturates with `NaN` converting to `0`. `PartialOrd` (`partial_cmp -> Option[Ordering]`,
  `lt`/`le`/`gt`/`ge`) is separated from total `Ord`, so `Float` implements `PartialOrd`
  (`NaN` compares `None`) without claiming a broken total `Ord`.

### What the library writes in Iona

`Option`, `Result`, `Bool`, `List`, `Vec`, `Bytes`, `String` (UTF-8 validation included),
maps and sets, iteration, formatting and parsing (`Int` to text included), fixed-width
checked/overflowing/saturating arithmetic (from the `_ov` intrinsics), the `try_` allocation
forms, console and file APIs over resource declarations, and the resource declarations
themselves.

### Does this meet the goal

Yes: no data structure, string operation or host API is compiler magic, and the compiler's
knowledge of the library is the short lang-item list. The buffer intrinsics are the largest
part of the runtime surface, and each is either an allocation, an O(1) operation at the fill
mark, or a bulk operation (copy, compare) that must run at memory speed.

## Buffers

**Where they live.** `Buf[T]` and its operations are declared in the standard library under
`internals` (`std.internals.buffers`), outside the prelude. Any program may import them, for
writing new containers; application code is expected to use `Vec`, `String`, `Bytes` and
`Slice`.

**Decided** (proven in [`formalization/Iona/V2/`](../formalization/Iona/V2/), resolving all
four historical audit failures in [`Audit/Failures.lean`](../formalization/Iona/Audit/Failures.lean)).
The primitive memory of the language, from which the library builds `Vec`, `Bytes`, `String`,
hash tables and the rest.

### Two types

| Type | Capability | What it is | Representation |
| --- | --- | --- | --- |
| `Buf[T]` | `value` (or `strict` when `T` is) | an RC-backed buffer with a fixed capacity and a **fill mark**: slots below the mark are full, slots above it empty; `mut` ops use CoW (`cowBuf`) | `(ptr, i64)`: RC object holding capacity and inline elements |
| `Slice[T]` | `value` | a first-class range of full slots retaining its backing buffer (`rc` bumped on creation; no borrow lifetime, safe after mutation or resize) | `(ptr, i64, i64)`: RC backing pointer, start, length |

There is **no** separate `Frozen[T]` capability tier (an immutable buffer is simply a shared
`value` `Buf[T]` or `Slice[T]`, whose backing buffer stays untouched under CoW), and **no**
pending match-at-once `Option[ref[m] T]` sum type.

**Occupancy is a fill mark, not a bitmap.** A buffer's full slots are always a prefix, so its
whole occupancy state is one integer, and every operation checks it in O(1). Elements are
added and removed only at the mark, which is exactly what `Vec` needs, so `Vec` is a `Buf`
plus a growth policy. A structure with holes (a hash table) uses `Buf[Option[T]]`, so its
occupancy is ordinary library data.

Elements are stored at their memory layout: `Byte` takes one byte, and an enum with only
nullary constructors and at most 256 of them takes one byte in memory (its register form is
still a word).

### Copy-on-write and `split_mut`

- **First-class slices (`makeSlice` / `sliceGet`).** Taking a `Slice[T]` from a `Buf[T]` or
  another `Slice[T]` forbids `strict` elements, checks `!HasMutConflict`, retains the backing
  buffer (`incVal`), and degrades the buffer's uniqueness to `shared`. Subsequent `mut` writes,
  pushes, pops or resizes on the original `Buf[T]` see `rc > 1` and clone via `cowBuf`
  ([`V2/Heap.lean`](../formalization/Iona/V2/Heap.lean#L274)), leaving the existing `Slice[T]`
  unchanged (`nested_buf_slice_cow_safe` in
  [`V2/Resolution.lean`](../formalization/Iona/V2/Resolution.lean#L421)). `sliceGet` returns an
  ordinary `Option[T]` (`value` elements retained), eliminating dangling element references.
- **Uniqueness-gated mutation (`mut_cow_zero_copy_when_uniq`).** When `Own` proves the buffer
  is `uniq` (`rc == 1`), `mut` operations emit branchless in-place mutation with zero `rc == 1`
  check and zero copying ([`V2/Soundness.lean`](../formalization/Iona/V2/Soundness.lean#L3654)).
  When `shared`, `cow_buf` checks `rc == 1` dynamically and clones only if aliased.
- **Disjoint subrange mutation (`split_mut`).** `splitMut` splits a `mut` borrow of a `Buf[T]`
  or `Slice[T]` at index `mid` into two `mut` borrows carrying incomparable trie steps
  `splitL id` and `splitR id` (`split_incomp` in `V2/Syntax.lean`). Disjointness is checked
  locally in `O(depth)` with no `disjoint`/`from` signature clauses and no timestamp
  propagation (`splitMut_disjoint_safe` in
  [`V2/Resolution.lean`](../formalization/Iona/V2/Resolution.lean#L852)). Structural resize
  (`bufPush`, `bufPop`, `bufResize`) is forbidden while split borrows are live (`!has_split`).
- **Strict elements.** `Buf[T]` with `strict` elements cannot be sliced (`makeSlice`), resized
  (`bufResize`), or implicitly dropped; elements are moved out with `buf_pop` / `replace` and
  the empty buffer consumed with `buf_delete`.

### The intrinsics

All total. Allocation that can exceed a configured limit has an ordinary form that stops and a
`try_` form that returns a result, since library code has no way to stop by itself.

The set the compiler implements today is closed: the primitives in one table
(`crates/iona-core/src/intrinsic.rs`), with their names and signatures, which the prelude
declares. The reader checks each `intrinsic` declaration against the table, so an unknown
name, a wrong arity or a wrong parameter or result type is a user diagnostic at the
declaration. Every later layer selects an operation by its primitive, not by name. The table
below describes the V2 target library (`15b` Slice 2+):

| Intrinsic | Signature (informal) | V2 rule / CoW note |
| --- | --- | --- |
| `buf_new`, `buf_try_new` | capacity → `Buf[T]` (or `Option`) | binds `uniq` `Buf[T]` |
| `buf_capacity`, `buf_len` | `view Buf[T]` → `Int` | read (`!has_mut_conflict`) |
| `buf_push` | `mut Buf[T]`, `T` → `Result[(), T]` | non-split `mut`; CoW (`uniq` skips `rc == 1`); full buffer gives `T` back |
| `buf_pop` | `mut Buf[T]` → `Option[T]` | non-split `mut`; CoW (`uniq` skips `rc == 1`) |
| `buf_grow`, `buf_try_grow` | `mut Buf[T]`, capacity → `()` (or `Bool`) | non-split `mut`; forbids `strict` `T`; CoW |
| `buf_delete` | `Buf[T]` → `Result[(), Buf[T]]` | consumes empty buffer (for `strict` `T`) |
| `buf_slice` | `Buf[T]` (temp view) → `Slice[T]` | forbids `strict` `T`; `retain` backing buffer, degrades source to `shared` |
| `slice_len` | `view Slice[T]` → `Int` | read |
| `slice_get` | `view Slice[T]`, `Int` → `Option[T]` | forbids `strict` `T`; returns owned `Option[T]` (`value` retained) |
| `slice_sub` | `Slice[T]`, `Int`, `Int` → `Option[Slice[T]]` | O(1) sub-slice sharing backing buffer (`rc` retained) |
| `split_mut` | `mut Buf[T]` / `mut Slice[T]`, `Int` → `Option[(mut Slice[T], mut Slice[T])]` | yields incomparable `splitL id` / `splitR id` borrows; blocks resize while live |
| `slice_swap` | `mut Slice[T]`, `Int`, `Int` → `Bool` | CoW (`uniq` skips `rc == 1`); safe on `split_mut` halves |
| `slice_copy` | `view Slice[T]`, `mut Slice[T]` → `Bool` | `plain` `T`, equal lengths; CoW target |
| `bytes_compare` | two `view Slice[Byte]` → `Int` | read |
| `replace` | `mut T`, `T` → `T` | writes through exclusive `mut` and returns old value; generic, not buffer-specific |

A `Buf[T]` of `value`/`plain` elements is dropped by generated `T.drop` (`decVal`), which
decrements `rc` and frees elements only when `rc` reaches zero; for `strict` elements the
library pops and consumes them and then calls `buf_delete`. Everything else (`Vec`'s growth,
sorting, searching, UTF-8 validation, hashing) is library code over these.

## Speculation (dropped)

Speculation (`speculate`, trail intrinsics, deferred frees, and plain/logged
dual-monomorphization) was **dropped** in the V2 design cutover
([design revisions](iona-design-revisions.md)). Under V2's Perceus RC and CoW semantics,
speculative rollback is a plain O(1) value snapshot: retain the starting `value` (bump `rc`),
run the candidate computation using CoW `mut` operations, and on `Err` simply drop the working
copy while keeping the untouched original. This avoids trail logging overhead, dual
monomorphization keys, logged closure twins, and the plain-only `Err` restriction.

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
  another node. Both are `strict`.
- **Sendability is computed per type**, like capabilities. A type is *sendable* (`Send`) when
  it contains no escaping borrows (`local`, `view`, `mut`), and a *wire* type (`Wire`) when it
  is sendable and also contains no closure and no `Chan`. Local sends need `Send` values;
  remote sends need `Wire` values.

### Operations

The operations are intrinsics with session-typed signatures, so SIR and MIR need no session
constructs ([SIR](#why-each-construct-is-there)):

```
spawn    : (once fn (Chan[dual S]) -> ()) -> Chan[S]    the child runs with the other end
send     : (Chan[!T.S], T) -> Chan[S]                   T : Send, moved (or O(1) retain)
receive  : Chan[?T.S] -> (T, Chan[S])
choose   : (Chan[⊕E{…}], c) -> Chan[S_c]                c a constructor of E, static
offer    : Chan[&E{…}] -> Branch(E, …)                  a sum with one constructor per label, carrying Chan[S_c]
select   : multi-channel wait over ready receive/offer endpoints and timer channels
timer    : Duration -> Chan[?Unit.end]                  fires once after the duration
close    : Chan[end] -> ()
isolate  : (once fn () -> T) -> Result[T, Stop]         supervision boundary for stops
```

A process loops over a recursive session by recursion, and each operation's result is
`stepped` ([Termination](#termination)), so the loop is productive. Spawning creates a fresh
pair, and endpoints are linear, so process topologies stay trees and are deadlock free.
Multi-channel linear `select` (waiting for whichever ready receive/offer endpoint or timer
fires first) preserves tree-topology deadlock freedom by construction. The remote operations
have the same shapes over `Remote[S]`, with the differences below.

### Local tasks

- **A channel is one heap object:** a message queue and the state of its two ends. An
  endpoint value is a pointer to it with a bit for which end. At any moment the session type
  lets only one side send, so one queue per channel suffices.
- **Sends are buffered, with backpressure.** A send enqueues and continues; a send to a full
  queue (default capacity 64, a run parameter) parks the sender until the receiver drains it.
  Buffering only relaxes synchronous semantics, which is already deadlock free on trees, so it
  cannot introduce a deadlock. A receive on an empty queue parks the receiver. A message moves
  its value's words and transfers ownership of any heap objects it points to with no deep copy
  (promoting shared `value` objects' `rc` header to atomic on send); cross-worker frees go
  through the owning worker's batched remote-free queue ([Heap](#heap)).
- **Shared scheduler.** Explicit `spawn` tasks and automatically forked parallel subterms run
  on the same M:N work-stealing pool ([Tasks and host calls](#tasks-and-host-calls)), so
  manual and automatic concurrency do not oversubscribe cores.
- **No function colouring.** Parking happens inside the intrinsic, and the VM's frames are
  data ([State is a value](#state-is-a-value)), so a function that receives is an ordinary
  function. There is no `async` or `await`. A native back end keeps this property by running
  tasks on their own stacks.
- **Shared fate within `isolate`.** Tasks spawned inside an `isolate` boundary share fate
  with that boundary (and top-level tasks share fate with the invocation). Inside a boundary,
  no local peer stops while its partner keeps running, so local `Chan[S]` operations stay
  total with no per-call error wrapper; a stop inside an `isolate` cancels boundary-crossing
  sessions, reclaims the stopped task tree, and returns `Err stop` to the caller
  ([Stops](#stops)).
- The VM reports a state in which every task is parked as a fault, since the types rule it
  out.

### Remote peers

Across nodes, partial failure is real, so remote operations are exceptional asynchronous
session types (Fowler, Lindley, Morris and Decova), with the failure returned as a value,
since a total language has no exceptions:

- `send`, `receive`, `choose` and `offer` on `Remote[S]` return `Result[_, Cancelled]`. On
  `Cancelled` the endpoint is gone.
- `cancel : Remote[S] -> ()` abandons an endpoint at any point of its protocol, and its peer's
  next operation returns `Cancelled`. A task that sees `Cancelled` must still dispose of its
  other `strict` endpoints, and Own makes it do so; that is how cancellation propagates through
  the sessions that depend on the failed one.
- **Starting a remote process** is `node.spawn`, an ROI host operation whose index selects
  nodes ([Effects beyond host capabilities](#effects-beyond-host-capabilities)). It takes a
  top-level function, named by its `StableId`, and `Wire` arguments, never a closure. The
  remote VM loads the same units by content hash, so code identity across nodes is the unit
  hash plus the function.
- **Serialization** is done by the VM from the layouts' pointer maps: owned data is a tree, and
  a shared `value` object is copied once per message even if referenced twice. The network
  transport is a host provider.
- A `Remote` endpoint cannot itself be sent at first; delegation across nodes is open.

## Effects beyond host capabilities

**Proposed** (question 17). Host effect rows (`! { ... }`) are strictly for host capabilities
(supply-chain security and ROI containment), never polluted with theoretical effects:

| Concern | In host `! { ... }` row? | Mechanism |
| --- | --- | --- |
| Local concurrency (`spawn`, `select`) | No | Endpoints are `strict` linear values ordered by ownership; deadlock freedom comes from tree topologies. |
| Potential divergence (`partial fn`) | No | Orthogonal `partial fn` qualifier (like `once fn`); rejected inside total `fn` and compile-time evaluation ([Termination](#termination)). |
| Scoped capability handles | Yes (narrowed) | Handles such as `let docs = fs.dir["./docs"]` carry scoped ROI authority directly, avoiding repetitive full-path indices on every call. |
| Dynamic runtime paths | Yes (runtime-checked) | Unindexed calls with dynamic user paths are checked at run time against ambient grants and return `Err Denied` on mismatch. |
| Scoped provider overrides (`with`) | Same resource label | `with clock = FakeClock { ... } { ... }` swaps a host provider vtable for a block's dynamic extent for deterministic testing and sandboxing. |
| Narrow FFI rows (`trusted`) | Yes (`trusted` flag) | FFI declarations may declare a narrower `trusted` effect row rather than forcing `*` grants; `iona audit` flags every `trusted` declaration prominently. |
| Distribution | Yes: `node`, an ROI resource | Running code on other machines uses external authority, bounded by node indices. |
| Partial failure | No: a type | Failure shows in `Remote[S]`'s `Result`s, where code must handle it. |
| Asynchrony | No | No function colouring ([Local tasks](#local-tasks)). |
| Resource exhaustion | No | Limits are run parameters; exhaustion is a stop caught only by `isolate` ([Stops](#stops)). |

**Parallel scheduling** uses what is already there:

- Distinct owned/`uniq` roots and exclusive `mut` borrows (including `split_mut` halves)
  commute automatically (`disjoint_mut_commute` in
  [`V2/Resolution.lean`](../formalization/Iona/V2/Resolution.lean#L921)).
- Session operations on distinct endpoints commute. On a tree, the peers of two different
  endpoints can interact only through the task that holds both, so the order of its
  operations on them cannot change what either peer sees. This needs a proof, alongside P6.
- **Host operations commute only where their resource says so.** A resource declaration
  states which of its operations commute (`commute read`: reads with reads), and any operations
  on disjoint indices commute when the index domain's `Index` implementation defines
  `disjoint`. With no such statement, host operations keep their order.

**Cost model for automatic parallelism (proposed).** Because auto-parallelism is an
optimization that preserves sequential meaning, it must not slow down small work:

- **Static work tier (compile time, once in MIR).** Trivial scalar or small fixed-size code is
  never forked. Non-trivial calls, recursive calls on collections/trees, and loops over
  runtime-sized buffers (`Buf`/`Slice`) are marked as parallelizable candidates.
- **Lazy task creation (runtime).** Branches are pushed onto the worker's work-stealing deque
  and run sequentially on the current worker unless an idle worker steals one; uncontended forks
  cost only a local push/pop.
- **Dynamic cutoff.** Divide-and-conquer and split-buffer loops fall back to sequential execution
  below a size or depth threshold.
- **Opt-outs.** Never auto-parallelize inside `Secret[T]`-sensitive code (timing side channels),
  and allow hints/flags to force sequential execution
  ([optimizer hints](iona-optimizer.md#hints-in-detail)).

## Manifest and grants

**Proposed.** Source code states what it *needs*: effect rows on functions, and requests in a
package's manifest. Only the project manifest says what code *gets*. The authority the
manifest hands out is called a **grant**, to keep it apart from a type's capability (`plain`,
`value`, `strict`).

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
| Own | `Γ` and its undo log, the per-root borrow-count path trie, scope stack, size origins | `mode` column; `uniq` column (`uniq \| shared`); `drops` (per match arm / node); `scope_drops` (per scope); `end_borrows` (lexical borrow ends); `assigns_full` |
| Terminate | call matrices, the size-change closure | nothing: a check |
| Lower | core arrays (kept only for diagnostics while the module is open) | SIR functions; requested instances |
| Interface | | the module's [check and code interfaces](#the-interface-in-two-halves), and the audit provenance beside them |
| Monomorphize | | SIR instances, memoized by definition and type arguments (no plain/logged mode) |
| Build MIR | SIR instance | MIR function; layout table entries |
| Optimize | analyses | MIR function |
| Emit | MIR | bytecode unit |

Two choices make the residues small:

- **The borrow-count trie is forgotten at Own.** It exists to enforce exclusive `mut` and
  `split_mut` disjointness in `O(depth)` time, and only Own decides that. What survives is
  each borrow's single root local, lexical `end_borrows`, explicit `drops`/`scope_drops`,
  `assigns_full`, and the `uniq | shared` tag for zero-copy CoW and reuse in MIR.
- **Signatures and boundaries are the interface.** A caller is checked against a callee's
  signature (`mut`, optional `unique`/`local` qualifiers, effect row, size contract, and
  `partial` flag), never its body. So a module's interface holds its type declarations with
  their 3-tier capabilities, its signatures and effect rows, and the SIR bodies of its generic
  and inlinable functions ([the interface](#the-interface-in-two-halves)). Shipping SIR rather
  than typed core means a client monomorphizes a generic function without re-running Infer or
  Own on it.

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

- **Own.** A `Gone` entry in `Γ` records what ended it: the span and whether it was moved,
  dropped, or closed. Each borrow-count path trie node stores `last_borrow_span` so conflict
  diagnostics (overlapping `mut`, move/drop while borrowed) point directly to the live borrow.
  A value degraded from `uniq` to `shared` records the retain/slice span so a failed `unique`
  boundary check points directly to where it was aliased. There is no origin cap or replayed
  kill list.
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

The Cargo workspace takes its crates from `crates/`, split by layer so that the
compiler itself builds incrementally and each layer can be tested from its textual input
([Testing](#testing)):

| Crate | Contents | Depends on |
| --- | --- | --- |
| `iona-base` | typed ids, CSR columns, the limits of the back end, diagnostic codes, the source map, rendering and JSON output. It has no interner module: each crate interns its own names. | nothing |
| `iona-syntax`, `iona-resolve`, `iona-desugar` | lexer and parser; modules and name resolution; lowering surface trees to the core | `iona-base`, then each the one before (`iona-desugar` also `iona-core`) |
| `iona-core` | the core arrays and types, the textual core reader (parse and resolve only), and the rules every front end shares: exhaustiveness, calls, intrinsics | `iona-base` |
| `iona-infer` | type inference, trait solver, effect inference, and exhaustiveness checking, for surface and textual programs alike | `iona-base`, `iona-core` (dev: `iona-desugar`, `iona-resolve`) |
| `iona-check` | Own (use modes and the ownership check) and the termination check (`terminate.rs`, switched off via `ENFORCED`) | `iona-base`, `iona-core` (dev: `iona-infer`) |
| `iona-sir` | SIR, its textual form and verifier, Lower, tail positions, and monomorphization (`mono.rs`) | `iona-base`, `iona-core` |
| `iona-mir` | MIR, its textual form and verifier, Build MIR, Emit. No optimizer yet. | `iona-base`, `iona-bc`, `iona-sir` (dev: `iona-vm`) |
| `iona-bc`, `iona-vm` | the unit format and its verifier, the VM ([Crates](#crates)) | `iona-base` (`iona-bc`), `iona-bc` (`iona-vm`) |
| `iona-bench` | the scaling cases and their generators (drives the compiler crates directly; does not depend on `iona`) | the compiler crates (not `iona`) |
| `iona` | the command-line tool and the driver's pipeline (`pipeline`: read and check, then run) | the compiler crates |

- Crates are added as their layers are built; until a layer exists, its crate does not.
- `iona-eval`, the temporary reference interpreter, was deleted once the VM ran the corpus and
  the ownership property test. The `iona` crate's `pipeline` module is the one path from text
  to a run; `iona run`, the corpus harness and the property test all use it.
- The compiler and VM use only the standard library. Test-only dependencies are allowed when
  they save real work, and each needs a stated reason in its `Cargo.toml`.
- No crate contains `unsafe` code; each one denies it ([Safety rules](#safety-rules)).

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
- **It requires total `fn`.** Compile-time evaluation rejects `partial fn` (and any call to
  one), so compile-time code always terminates ([Termination](#termination)). A step and memory
  budget still bounds it, since terminating is not the same as finishing quickly. Exceeding
  the budget is a stop, reported as a compile error at the use.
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
4. Not implemented. The compiler has no shared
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
| Check interface | exported names; type declarations with kinds and 3-tier capabilities; signatures (`mut`, optional `unique`/`local`, `partial` flag, size contracts), bounds and effect rows; traits and implementation headers | dependents' front ends |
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
  an inferred contract re-checks the dependents, because their ownership results depend on it.

### Back-end entries: per instance

- **Key:** the fingerprint of the instance, which is the generic SIR body's hash together
  with the type arguments' fingerprints, plus the back-end options.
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
- **Recursion through higher-order functions.** Sized parameters (a contract that `map`
  applies its function only to parts of its argument) would admit `map size t.children`
  in a recursive `size`. Until then such recursion is rejected.
