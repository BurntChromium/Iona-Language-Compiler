# Surface syntax: proposal for review

A draft for aesthetic review, not a specification. Once it is agreed, the formal grammar
replaces this file, and the [syntax constraints](syntax-constraints.md) are folded into it.

The starting point is IsoRev's surface: `fn`, `match`, `|` arms, application by juxtaposition,
`|>`, `[T]` generics, `! {…}` and `!!` effects, braces with newlines, functions inside their
types, and `tests { }`. The proposal keeps that look. It removes what IsoRev grew one case at a
time: two parameter syntaxes, four type declaration forms, ownership clauses, guarded-arm
sequences, and two families of logical operators. It adds only what Iona's semantics need:
reference parameters, writes, closure kinds, error unions and session types.

## At a glance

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

  // The list in reverse order. Takes the list apart.
  pub fn reverse (self : Self) -> List[A] = go self Nil
}

fn go[A] (xs : List[A]) (acc : List[A]) -> List[A] =
  match xs {
    | Nil -> acc
    | Cons x rest -> go rest (Cons x acc)
  }
```

There is no ownership syntax at a use. `len` reads its list because `self` is a `view`, and
`reverse` takes its list apart because `self` is a value. Each `match` takes its scrutinee in
the mode its arms need.

## The language in one page

**Declarations: nine forms.**

| Form | Example |
| --- | --- |
| `fn` | `fn area (s : view Shape) -> Int = …` |
| `type` | `type Point { x : Int, y : Int }` or `type Opt[A] { \| None \| Some A }` |
| `alias` | `alias Money = Int derives Eq, Ord, Add, Sub` |
| `session` | `session Counter = offer Op { … }` |
| `trait` | `trait Show { fn show (self : view Self) -> String }` |
| `impl` | `impl Show for Point { … }` |
| `resource` | `resource file { fn write [path : Path] (data : view Bytes) -> … }` |
| `import` | `import std.collections.vec` |
| `tests` | `tests { test "reverses" { … } }` |

`pub` exports a declaration. `opaque` exports a type but not its constructors or fields.

**Expressions.** A name or path (`x`, `Shape.Circle`, `vec.new`), a literal, application
`f x y`, a field or method `p.x` and `acct.deposit 5`, a constructor (`Cons x xs`,
`Point { x = 1, y = 2 }`), a tuple, a block `{ … }`, `match`, `if`, a lambda `fn x -> e`,
`speculate { … }`, and a write `place := e`. The operators are `|>`, `?`, `or`, `and`, `not`,
comparisons and arithmetic.

**Types.** `Int`, `List[A]`, `(A, B)`, `()`, `view T`, `edit T`, `fn (A) (B) -> C`,
`once fn (A) -> B`, `IoError | ParseError`, and `Chan[S]`.

**Keywords.** `fn type alias session trait impl resource import tests test pub opaque as let
match if else speculate view edit once where for derives and or not`. Some words are keywords
only where they apply: `send recv choose offer end then dual` in a session, `from` and
`disjoint` in a signature, and `commute` in a resource.

## What changes from IsoRev, and why

| IsoRev | This proposal | Why |
| --- | --- | --- |
| `module a.b` header | none: the file's path is the module | It could only repeat the path. |
| `fn f : (a : A) -> (b : B) -> R` and `fn f (a : A, b : B) -> R` | `fn f (a : A) (b : B) -> R`, with type `fn (A) (B) -> R` | One form, mirrored by the call `f x y` and the function type. |
| `struct`, `enum`, `opaque enum`, `type` alias | `type { … }` for data, `alias` for a distinct type over an existing one | A record and a sum differ only in their members: fields or `\|` constructors. |
| `extend` | dropped | A type's functions live in its body, and trait methods in `impl`. |
| `uses [x : observes]`, `returns from x / owned / fresh` | `view` or `edit` on the parameter type | Use modes are inferred. Only the parameter's kind is written. |
| `match e with { … }` | `match e { … }` | `with` was only there to end the scrutinee. The `\|` of the first arm already does that. |
| `if c then { … } else { … }` | `if c { … } else { … }` | Braces, as `match` has. `then` was redundant. |
| Guarded-arm sequences | dropped: `if` inside the arm | Guards were a special form with their own rule. |
| `speculate { … }` with `reject` | `speculate { … }`, whose block returns a `Result` | Failure is an `Err`, so `reject` is unnecessary. |
| `and`/`or` and also `&&`/`\|\|`/`^`/`<<`/`>>` as bit operators | `and`, `or`, `not`. Bit operations are methods (`a.bit_and b`) | `&&` meaning bitwise-and surprised readers. |
| Prefix `!` for not | `not` | `!` is left for effects. |
| List literals `[…]`, list patterns, `xs.[i]` | dropped | Element access is a total call matched at once. Without list literals, `name[T]` is always a type argument, and the lexer's attached-bracket rule goes away. |
| `f x?` means `f (x?)` | `f x?` means `(f x)?` | IsoRev needed `(checked_add c (checked_add b a)?)?`. Here that is `checked_add a b?`. |
| `x \|> f a` means `f a x` | `x \|> f a` means `x.f a` when `f` is a method of `x`, and `f x a` otherwise | The pipe fills the first argument, so evaluation stays left to right as written. |
| `?` needs the same error type | `?` widens into an error union | No wrapper enum or conversion impl per error. |
| `true`, `false` | `True`, `False` | `Bool` is a library type. Its constructors are ordinary constructors. |
| `A -> B -> C` | `fn (A) (B) -> C` | Functions are not curried. A partial application would quietly build a closure that owns what it captures. |
| resource domains, builders, products, hierarchies and codecs as grammar | `resource` with `[index]` parameters. An index domain is an ordinary type with an `Index` implementation | Users get any index syntax and order without new grammar ([Resources](#resources-and-their-indices)). |

## Each piece, with examples

### Functions and application

```
fn hypot2 (a : Int) (b : Int) -> Int = a * a + b * b

fn main () -> Int = hypot2 3 4
```

- Parameters are written as `(name : Type)` side by side, and calls pass arguments side by side.
  The function's type drops the names: `fn (Int) (Int) -> Int`. A function takes all its
  arguments: there is no partial application, so `map (add 5)` is written
  `map (fn x -> add 5 x)`. `()` is the single `Unit` parameter.
- A private function may leave out its result type, which is then inferred.
- A function without `= body` is an intrinsic, and only the standard library may declare one.

### Types and their functions

```
// A point on the integer grid.
type Point {
  x : Int
  y : Int

  pub fn origin () -> Point = Point { x = 0, y = 0 }

  // The squared distance from the origin.
  pub fn norm2 (self : view Self) -> Int = self.x * self.x + self.y * self.y

  pub fn shift (self : edit Self) (dx : Int) -> () = self.x := self.x + dx
}

type Shape {
  | Circle { radius : Int }
  | Rect { width : Int, height : Int }
  | Dot

  pub fn area (self : view Self) -> Int =
    match self {
      | Circle { radius = r } -> 3 * r * r
      | Rect { width = w, height = h } -> w * h
      | Dot -> 0
    }
}

fn demo () -> Int = {
  let p = Point.origin ()
  p.shift 4
  p.norm2 + (Rect { width = 2, height = 3 }).area
}
```

- A type's body holds its fields (a record) or its `|` constructors (a sum), then its
  functions. An alias's body holds only functions, and may be left out. A constructor's fields are positional (`Cons A List[A]`) or named
  (`{ radius : Int }`), and construction and patterns mirror the declaration.
- A function whose first parameter is `self` is a method. `p.norm2` calls it with `p` as
  `self`, so typing `p.` lists what is valid for `p`. Any other function in the body is called
  through the type: `Point.origin ()`. `Self` is the type itself.
- Trait methods are also called with a dot, when the trait is in scope: `p.show`.
- `.` binds tighter than application, so `p.shift 4` is `p.shift` applied to `4`, and
  `f x.y` is `f (x.y)`.
- A constructor may be qualified: `Shape.Circle { radius = 1 }`.

### Aliases

```
// An amount of money in cents.
alias Money = Int derives Eq, Ord, Add, Sub {
  pub fn dollars (self : view Self) -> Int = self.value / 100
}

// A string that is known to be an email address.
pub opaque alias Email = String {
  pub fn parse (text : String) -> Result[Email, InvalidEmail] =
    if text.contains "@" { Ok (Email text) } else { Err InvalidEmail }

  pub fn domain (self : view Self) -> String = self.value.after "@"
}
```

- An alias is a distinct type with another type's representation and no cost at run time.
  `Money 250` makes one and `m.value` reads it. An `Int` is not a `Money` and the reverse is
  not true either, so a `Money` method applies to `Money` alone.
- `opaque` hides the constructor and `.value` outside the module. That is "parse, don't
  validate": the only way to get an `Email` is `Email.parse`.
- `derives` gives the alias the traits of its representation (`Add` on `Money` adds the
  integers). On a `type`, it derives structurally ([Deriving](#deriving)).

### Deriving

```
type Player derives Eq, Show {
  name : String
  level : Int
}
```

A derivable trait defines its implementation once, in Iona, against the generic shape of a
data type: a sum of constructors, each a product of fields. The compiler gives each data type
its shape by one rule from the declaration, as it already generates copy and drop. So
`derives Eq` uses the library's `Eq` definition over that shape, and monomorphization turns it
into code specific to `Player`. Nothing in the compiler knows `Eq`. A user's own trait can be
derivable the same way. On an alias, `derives` reuses the represented type's implementation.

### Match and if

```
fn describe (s : view Shape) -> String =
  match s {
    | Circle { radius = r } -> if r > 10 { "big circle" } else { "circle" }
    | Rect { width = w, height = h } ->
      if w == h {
        "square"
      } else {
        let ratio = w / h
        if ratio > 2 { "long rectangle" } else { "rectangle" }
      }
    | Dot -> "dot"
  }
```

- `match e { | pattern -> e … }` is the only branching form. Patterns may be nested and may use
  literals and `_`. A match must be exhaustive.
- `if c { … } else { … }` is sugar for a match on `Bool`, and `and`/`or` short-circuit through
  it. `else` may be left out when the branch is `()`, and `else if` chains.
- After `match e` or `if c`, the `{` opens the arms or the branch. Elsewhere, a `{` starts a
  record when it is followed by `name =`, and a block otherwise.

### Blocks and let

```
fn swap[A, B] (p : (A, B)) -> (B, A) = {
  let (a, b) = p
  (b, a)
}
```

A block is a sequence of `let`s, writes and expressions of type `()`, ending in its value.
Newlines separate items, and `;` does the same on one line. `let` takes a pattern only when it
cannot fail.

### References: `view`, `edit` and writes

```
type Account {
  owner : String
  balance : Money

  pub fn deposit (self : edit Self) (amount : Money) -> () =
    self.balance := self.balance + amount

  pub fn transfer (self : edit Self) (to : edit Account) (amount : Money) -> ()
    where disjoint self to = {
    self.balance := self.balance - amount
    to.deposit amount
  }
}
```

- The specification has four use modes: move, copy, view and edit. Only view and edit are ever
  written, in parameter and result types, because they are the two kinds of reference. Whether a
  by-value parameter moves or copies follows from its type's capability. A call writes nothing
  extra: `acct.deposit m` passes `acct` by reference because `self` is one.
- `place := e` writes a field, or the referent of a reference. Its value is `()`.
- A value that is not a place, passed where a reference is expected, is held in a temporary for
  the call and dropped after it, so `(Rect { width = 2, height = 3 }).area` works. This rule is
  new: the specification does not state it yet.
- `where disjoint a b` is written only when the body needs the two to be separate.
- A function that returns a reference may name where it comes from: `-> view A from xs`.
  Without `from`, it may come from any reference parameter.
- A negative argument needs parentheses, `f (-x)`, because `f -x` is subtraction.

### Element access: a call matched at once

```
pub fn bump_first (xs : edit Vec[Int]) -> () =
  match xs.get_edit 0 {
    | Some x -> x := x + 1
    | None -> ()
  }
```

Binding the result instead (`let r = xs.get_edit 0`) is an error, and its message says to
`match` the call directly.

### Pipes and chaining

```
fn top_totals (orders : view Vec[Order]) -> List[Money] =
  orders.iter
    |> filter (fn o -> o.paid)
    |> map (fn o -> o.total)
    |> take 3
    |> collect

fn report (orders : view Vec[Order]) -> String =
  top_totals orders |> format_lines |> trim
```

- `x |> f a` calls `f` with `x` first. `f` is looked up first among the methods of `x`'s type
  (including trait methods in scope), so `x |> f a` is `x.f a`. Only if there is no such method
  is it a function in scope, `f x a`. Typing `|> ` lists the methods of what arrives, then the
  functions that accept it.
- The lookup happens where methods are already resolved, once the type of `x` is known, so it
  costs nothing new.
- A line that starts with `|>` continues the previous one.
- Why not `orders.iter.filter (…).map (…)`? Because `.` binds tighter than application, a dot
  after an argument would attach to the argument. `|>` ends each stage clearly, and a chain
  reads top to bottom in evaluation order.

### Errors, `?` and error unions

```
fn load (p : Path) -> Result[Config, IoError | ParseError] !! = {
  let bytes = file.read p?
  Config.parse bytes?
}

fn describe_load (p : Path) -> String !! =
  match load p {
    | Ok c -> c.name
    | Err NotFound -> "no such file"          // an IoError constructor
    | Err (Syntax line) -> "bad line " + line.show   // a ParseError constructor
    | Err _ -> "other failure"
  }
```

- `e?` returns early with the `Err` (or `None`) and otherwise gives the value. It binds more
  loosely than application and more tightly than operators: `f x?` is `(f x)?`, and
  `x |> f a?` is `(x.f a)?`.
- **Error unions.** `IoError | ParseError` is a sum of the members' constructors, in no
  particular order, and `A | A` is `A`. `?` widens an error into the function's union, as does
  `Err e` where a union is expected. A match names member constructors directly, and qualifies
  one only when two members share the name (`IoError.Other`). There is no wrapper enum and no
  conversion impl. This is new semantics for the specification.

### Effects

```
fn total (xs : view List[Int]) -> Int = …                       // no effects
fn greet (name : view String) -> () ! {console.write["stdout"]} = …
fn helper (p : Path) -> Bytes !! = …                               // inferred
pub fn each[A, E : Row] (xs : view List[A]) (f : fn (view A) -> () ! {E}) -> () ! {E} = …
```

- No annotation means no effects. `!!` asks the checker to infer the row, on any function.
  `! {…}` declares it. The interface and the audit record the row either way, so `!!` hides
  nothing from the reader of the bill.
- A row holds operations, with or without an index (`file.write["./target"]`, `file.write`),
  all operations of a resource (`file.*`), and row variables (`E`).

### Resources and their indices

```
resource file {
  fn read [path : Path] -> Result[Bytes, IoError]
  fn write [path : Path] (data : view Bytes) -> Result[(), IoError]
  fn delete [path : Path] -> Result[(), IoError]
  commute read
}

resource net {
  fn connect [to : Endpoint] -> Result[Socket, NetError]
}

// Paths are ordered by prefix: "./target" covers "./target/out.bin".
pub opaque alias Path = String

impl Index for Path {
  fn parse (text : view String) -> Option[Path] = …
  fn covers (self : view Self) (other : view Self) -> Bool = other.value.starts_with self.value
  fn disjoint (self : view Self) (other : view Self) -> Bool =
    not (self.covers other) and not (other.covers self)
}

// Endpoints are ordered by host pattern, then port: "*.example.com:443".
pub type Endpoint { host : HostPattern, port : PortRange }

impl Index for Endpoint { … }
```

- A resource declares its operations. A parameter in `[…]` is the operation's index: the value
  an effect row and a grant name. Its type is the index domain. An operation may have no index
  (`fn now () -> Time`).
- An index domain is any type with an `Index` implementation. It says how a literal in a row
  or grant is read (`parse`), the order (`covers`: a grant of `"./target"` covers a write to
  `"./target/out.bin"`), and, optionally, `disjoint`. Each resource therefore gets its own
  index syntax without new grammar. Literals in rows are parsed at compile time, through the
  compile-time evaluation the implementation reference already has.
- `commute read` says that reads commute with reads. Operations on disjoint indices commute
  when the domain defines `disjoint`. Otherwise host operations keep their order.
- A call passes the index as an ordinary argument: `file.write path data`.

### Closures

```
type List[A] {
  | Nil
  | Cons A List[A]

  pub fn map[B] (self : view Self) (f : fn (view A) -> B) -> List[B] =
    match self {
      | Nil -> Nil
      | Cons x rest -> Cons (f x) (rest.map f)
    }
}

fn scale (xs : view List[Int]) (k : Int) -> List[Int] = xs.map (fn x -> x * k)
```

- A lambda is `fn x y -> e`, with `(x : T)` where a type is wanted. It captures what it
  mentions, with no capture list.
- In a type, `fn (A) -> B` is reusable and `once fn (A) -> B` may be called once. The kind is
  inferred where the lambda is created.
- The capture kind (none, view or edit) still needs a spelling in types: open question 1.

### Traits, associated types and generics

```
trait Show {
  fn show (self : view Self) -> String
  fn show_twice (self : view Self) -> String = self.show + self.show
}

impl Show for Point {
  fn show (self : view Point) -> String = "(" + self.x.show + ", " + self.y.show + ")"
}

trait Iterator {
  type Item
  fn next (self : Self) -> Option[(Self.Item, Self)]
}

type Countdown { left : Int }

impl Iterator for Countdown {
  type Item = Int
  fn next (self : Self) -> Option[(Int, Countdown)] =
    if self.left == 0 { None } else { Some (self.left, Countdown { left = self.left - 1 }) }
}

fn sum_all[I] (it : I) -> Int where I : Iterator, I.Item == Int = …

fn max[T] (a : T) (b : T) -> T where T : Ord = if a >= b { a } else { b }
```

- A trait declares methods, which may have a default body, and associated types (`type Item`,
  or `type Elem : Type -> Type` for a GAT). An `impl` gives each a definition.
- Generic parameters go in `[…]` after the name, with a kind where needed:
  `[F : Type -> Type]`, `[E : Row]`. Bounds and equalities go in `where`.

### Sessions and tasks

```
type Op { | Inc | Get | Stop }

session Counter = offer Op {
  | Inc -> Counter
  | Get -> send Int then Counter
  | Stop -> end
}

fn serve (c : Chan[Counter]) (n : Int) -> () =
  match offer c {
    | Inc c -> serve c (n + 1)
    | Get c -> serve (send c n) n
    | Stop c -> close c
  }

fn client () -> Int = {
  let c = spawn (fn c -> serve c 0)       // c : Chan[dual Counter]
  let c = select c Inc
  let c = select c Get
  let (n, c) = receive c
  close (select c Stop)
  n
}
```

- A session is written in words. `send T then S` and `recv T then S` sequence. `choose E { … }`
  and `offer E { … }` branch on the constructors of the enum `E`. `end` closes. A session
  recurses by naming itself, and `dual S` is its other side.
- `spawn`, `send`, `receive`, `select`, `offer` and `close` are library functions, not syntax.

### Speculation

```
fn try_transfer (src : edit Account) (dst : edit Account) (amount : Money) -> Bool
  where disjoint src dst =
  match speculate {
    src.withdraw amount?
    dst.deposit amount
    Ok ()
  } {
    | Ok () -> True
    | Err _ -> False
  }
```

`speculate { … }` must be matched at once, as element access must. Its block returns a `Result`,
and an `Err` undoes the block's writes.

### Modules, tests and doc comments

```
// Accounts and the transfers between them.
//
// Every transfer is atomic: it happens in full or not at all.

import std.collections.vec
import std.collections.list (List)
import std.text.format as fmt

// The balance after a run of deposits.
pub fn settle (a : edit Account) (amounts : view List[Money]) -> Money = …

tests {
  type Fixture { account : Account, amounts : List[Money] }

  fn fixture () -> Fixture = …

  test "settling three deposits" {
    let f = fixture ()
    settle f.account f.amounts == Money 600
  }
}
```

- `import a.b` makes the module's members available as `b.member`. An item list brings those
  names in unqualified, and a type brings its constructors and functions with it. `as` renames
  the module. There are no re-exports yet.
- `tests { … }` holds tests and their helpers, which are not part of the module's namespace. A
  test's block evaluates to a `Bool`.
- **Doc comments are positional.** Comment lines directly above a declaration, with no blank
  line between, document it. This applies equally to a field, a constructor or a function in a
  type. Comment lines at the top of a file, followed by a blank line, document the module.
  There is no `///` or `//!`.
- Literals are integers (`42`), floats (`1.5`) and strings (`"…"`) with IsoRev's escapes. There
  are no character or list literals.

## Precedence, loosest first

| Level | Forms |
| --- | --- |
| 1 | `place := e` (a block item only) |
| 2 | `\|>`, left to right |
| 3 | `or` |
| 4 | `and` |
| 5 | `not` |
| 6 | `== != < <= > >=`, not chained |
| 7 | `+ -` |
| 8 | `* / %` |
| 9 | prefix `-` |
| 10 | postfix `?` |
| 11 | application |
| 12 | `.field`, `.method` |

A package's arithmetic mode decides what an operator does
([implementation reference](iona-implementation.md#arithmetic-modes)). The syntax is the same in
every mode.

## How the constraints are met

| Constraint | How |
| --- | --- |
| No sigils, `drop` or lifetimes | None exist. A use is a bare name. |
| One `match` form | `match`. `if`, `and` and `or` desugar to it. |
| Public signatures say reference and writability | `view` and `edit` in the parameter type. |
| `disjoint` where needed | `where disjoint a b`. |
| Effect rows with host labels | `! {res.op["arg"], E}`, or `!!` to infer. |
| A closure called once | `once fn`. |
| Matching a call directly | `match xs.get 0 { … }`, and a `let` binding of such a call is an error that says so. |
| Left-to-right evaluation | Arguments, operators and both pipe forms evaluate as written. |
| Desugaring never copies | `?`, `if`, `and`/`or` and `\|>` each mention their operand once. |
| One forward pass, introduced constructs | Every construct whose children read differently starts with a token: `fn`, `let`, `match`, `\|`, `if`, `speculate`, `type`, `session`. A `{` is classified by the token after it. |
| Data before functions | Methods and both pipe forms put the data first. |

## Open questions for you

1. **Capture kind in function types.** The default should be *view*, which accepts closures that
   capture nothing or only read, and calling one kills nothing. Writing closures could be
   `edit fn (A) -> B`. For closures that capture no references (what an in-place update needs),
   the candidates are `bare fn` or leaving it out of the first version.
2. **Write operator.** `:=` (proposed), `<-`, or `=`. Plain `=` collides visually with `let x =`.
3. **Private parameter types.** Required everywhere (proposed: predictable, and use modes follow
   from them), or optional in private functions, with reference-ness inferred from the body.
4. **Records.** `Point { x = 1 }` (IsoRev, proposed) or `Point { x: 1 }`.
5. **Partial application.** None (proposed), or an explicit placeholder, so that `add 5 _`
   means `fn x -> add 5 x`.
6. **Transparent aliases.** `alias` above makes a distinct type. If you also want a pure
   abbreviation (`Row` for `Map[String, Value]`), it needs its own form.
