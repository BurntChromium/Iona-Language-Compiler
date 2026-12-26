# Surface syntax: proposal for review

A draft for aesthetic review, not a specification. Once it is agreed, the formal grammar
replaces this file, and the [syntax constraints](syntax-constraints.md) are folded into it.

The starting point is IsoRev's surface: `fn`, `match … with { | … }`, application by
juxtaposition, `|>`, `[T]` generics, `! {…}` effect rows, braces with newlines. That is what
this proposal keeps. What it removes is what IsoRev grew one feature at a time: two parameter
syntaxes, four type declaration forms, ownership clauses, a resource sub-language, guarded-arm
sequences and two families of logical operators. What it adds is only what Iona's semantics
need: reference parameters, writes, closure kinds and session types.

## At a glance

```
// A list, a function over it by reference, and one that consumes it.
type List[A] =
  | Nil
  | Cons A List[A]

pub fn sum (xs : view List[Int]) -> Int =
  match xs with {
    | Nil -> 0
    | Cons x rest -> x + sum rest
  }

pub fn reverse[A] (xs : List[A]) -> List[A] = go xs Nil

fn go[A] (xs : List[A]) (acc : List[A]) -> List[A] =
  match xs with {
    | Nil -> acc
    | Cons x rest -> go rest (Cons x acc)
  }
```

There is no ownership syntax at a use. `sum` reads its list because its parameter is a `view`,
and `go` takes its list apart because its parameter is a value. Each `match` takes its
scrutinee in the mode its arms need.

## The language in one page

**Declarations: seven forms.**

| Form | Example |
| --- | --- |
| `fn` | `fn area (s : view Shape) -> Int = …` |
| `type`, for data | `type Point = { x : Int, y : Int }` or `type Opt[A] = \| None \| Some A` |
| `type`, for a session | `type Counter = offer Op { … }` |
| `trait` | `trait Show { fn show (self : view Self) -> String }` |
| `impl` | `impl Show for Point { … }` |
| `resource` | `resource console { fn write [stream : String] (text : view String) -> () }` |
| `import` | `import std.collections.vec` |
| `test` | `test "reverses" = reverse (Cons 1 Nil) == Cons 1 Nil` |

`pub` exports a declaration. `pub opaque type` exports a type but not its constructors.

**Expressions: twelve forms.** A name, a literal, application `f x y`, a field `p.x`, a
constructor `Cons x xs` or `Point { x = 1, y = 2 }`, a tuple `(a, b)`, a block `{ let … }`,
`match`, `if`, a lambda `fn x -> e`, `speculate`, and a write `place := e`. The operators are
`|>`, `?`, `or`, `and`, `not`, comparisons and arithmetic.

**Types.** `Int`, `List[A]`, `(A, B)`, `()`, `view T`, `edit T`, `fn (A, B) -> C ! {E}`,
`once fn (A) -> B`, `Chan[S]`, and session types inside `type`.

**Keywords: about thirty.** `fn type trait impl resource import test pub opaque as let match
with if then else speculate view edit once where for and or not`, plus the session words
(`send recv choose offer end dual`), which are keywords only inside a type. `from` and
`disjoint` are keywords only in a signature.

## What changes from IsoRev, and why

| IsoRev | This proposal | Why |
| --- | --- | --- |
| `module a.b` header | none: the file's path is the module | It could only repeat the path. |
| `fn f : (a : A) -> (b : B) -> R` and `fn f (a : A, b : B) -> R` | `fn f (a : A) (b : B) -> R` | One form. It mirrors the call `f x y`. |
| `struct`, `enum`, `opaque enum`, `type` alias | `type`, with `opaque` | A record is a type with one constructor. Aliases wait until a need shows up. |
| Associated functions inside `struct`/`enum`, and `extend` | module-level functions | A module is the namespace. There is one place to look for a function. |
| `uses [x : observes]`, `returns from x / owned / fresh` | `view` or `edit` on the parameter type | Use modes are inferred. Only the parameter's kind is written. |
| `deriving Eq` | dropped for now | Copy and drop are generated already. Derivation can return as a library feature. |
| `!!` and the effect row forms | `! {…}` only | One form. |
| `resource` with `domain`, `indexed`, `operations:`, `product`, `hierarchy`, codecs | `resource r { fn op [index : T] … }` | An index domain is an ordinary type with a library trait (disjointness, containment), not grammar. |
| `tests { test … }` | top-level `test` | One less nesting level. |
| Guarded-arm sequences | dropped: `if` inside the arm | Guards were a special form with their own rule. |
| `if c then { … } else { … }` | `if c then e else e` | A branch is any expression. A block is one kind of expression. |
| `speculate { … }` with `reject` | `speculate e`, where `e` returns `Result` | Failure is an `Err`, so `reject` is unnecessary. |
| `and`/`or` and also `&&`/`\|\|`/`^`/`<<`/`>>` as bit operators | `and`, `or`, `not`. Bit operations are functions | `&&` meaning bitwise-and surprised readers. Bit twiddling is rare enough to spell out. |
| Prefix `!` for not | `not` | `!` is left free for effect rows. |
| List literals `[…]`, list patterns, `xs.[i]` | dropped | Element access is a total call matched at once. Without list literals, `name[T]` is always a type argument, and the lexer's attached-bracket rule goes away. |
| `f x?` means `f (x?)` | `f x?` means `(f x)?` | IsoRev needed `(checked_add c (checked_add b a)?)?`. With application tighter than `?`, that becomes `checked_add a b?`. |
| `x \|> f a` means `f a x` | `x \|> f a` means `f x a` | The pipe fills the first argument. Evaluation stays left to right as written, which the constraints require, and the data comes before the lambda in both forms, which one-pass inference wants. |
| Postfix `.name` for fields and zero-argument methods | `.name` is only a field or a module member | One meaning. Chaining is `\|>`. |
| `true`, `false` | `True`, `False` | `Bool` is a library type. Its constructors are ordinary constructors. |
| `A -> B -> C` | `fn (A, B) -> C` | Functions are not curried. A partial application would quietly build a closure that owns what it captures. |

## Each piece, with examples

### Functions and application

```
fn hypot2 (a : Int) (b : Int) -> Int = a * a + b * b

fn main () -> Int = hypot2 3 4
```

- Parameters are written as `(name : Type)` side by side, and calls pass arguments side by side.
  A function takes all its arguments: there is no partial application. `()` is the single
  `Unit` parameter.
- A private function's result type and effect row may be left out and are inferred. A `pub`
  function writes both, because its interface is checked without its body.
- A function without `= body` is an intrinsic, and only the standard library may declare one.

### The pipe

```
fn total_cost (order : view Order) -> Int =
  order.lines
    |> list.map (fn line -> line.price * line.quantity)
    |> list.sum
```

`x |> f a b` is `f x a b`. A line that starts with `|>` continues the previous one. Library
functions take their data first, so `list.map xs f` and `xs |> list.map f` read the same way
round.

### Data

```
type Shape =
  | Circle { radius : Int }
  | Rect { width : Int, height : Int }
  | Dot

type Point = { x : Int, y : Int }

type Pair[A, B] = | Pair A B
```

- A constructor's fields are either positional (`Cons A List[A]`) or named (`{ radius : Int }`).
  Construction and patterns mirror the declaration: `Cons 1 Nil`, `Circle { radius = 2 }`,
  `Point { x = 0, y = 0 }`.
- `type Point = { … }` is a record: one constructor, named after the type.
- In a pattern, named fields left out are ignored: `Rect { width = w }` binds only `w`.
- An uppercase name followed by `{` is always a record. To pass a block to a constructor, put
  the block in parentheses.

### Match, if, let

```
fn describe (s : view Shape) -> String =
  match s with {
    | Circle { radius = r } -> if r > 10 then "big circle" else "circle"
    | Rect { width = w, height = h } -> if w == h then "square" else "rectangle"
    | Dot -> "dot"
  }

fn swap[A, B] (p : (A, B)) -> (B, A) = {
  let (a, b) = p
  (b, a)
}
```

- `match e with { | pattern -> e … }` is the only branching form. `if c then a else b` is sugar
  for a match on `Bool`, and `and`/`or` short-circuit through it.
- Patterns may be nested and may use literals and `_`. A match must be exhaustive.
- `let` takes a pattern only when it cannot fail.
- A block is a sequence of `let`s, writes and expressions of type `()`, ending in its value.
  Newlines separate items, and `;` does the same on one line: `{ let a = f x; g a }`.

### References: `view`, `edit` and writes

```
type Account = { owner : String, balance : Int }

pub fn deposit (a : edit Account) (amount : Int) -> () =
  a.balance := a.balance + amount

pub fn balance (a : view Account) -> Int = a.balance

pub fn transfer (src : edit Account) (dst : edit Account) (amount : Int) -> ()
  where disjoint src dst = {
  deposit src (-amount)
  deposit dst amount
}
```

- A reference appears only in a parameter or result type: `view T` reads, `edit T` reads and
  writes. A call site writes nothing extra: `deposit acct 5` passes `acct` by reference because
  the parameter is one.
- `place := e` writes a field, or the referent of a reference. Its value is `()`.
- A value that is not a place, passed where a reference is expected, is held in a temporary for
  the call and dropped after it. So `list.sum (list.map xs f)` and the pipe form work. This rule
  is new: the specification does not state it yet.
- `where disjoint a b` is written only when the body needs the two to be separate.
- A negative argument needs parentheses, `f (-x)`, because `f -x` is subtraction.
- A function that returns a reference may name where it comes from: `-> view A from xs`. Without
  `from`, it may come from any reference parameter. Private functions never need `from`.

### Element access: a call matched at once

```
pub fn bump_first (xs : edit Vec[Int]) -> () =
  match vec.get_edit xs 0 with {
    | Some x -> x := x + 1
    | None -> ()
  }
```

Binding the result instead (`let r = vec.get_edit xs 0`) is an error, and its message says to
`match` the call directly.

### Errors and `?`

```
type CalcError = | Overflow | DivideByZero

fn average (a : Int) (b : Int) (c : Int) -> Result[Int, CalcError] = {
  let ab = checked_add a b?
  let total = checked_add ab c?
  checked_div total 3
}
```

`e?` returns early with the `Err` (or `None`) and otherwise gives the value. It binds more
loosely than application and more tightly than operators: `f x?` is `(f x)?`, and
`x |> f a?` is `(f x a)?`.

### Closures

```
fn scale (xs : view List[Int]) (k : Int) -> List[Int] =
  xs |> list.map (fn x -> x * k)

pub fn map[A, B] (xs : view List[A]) (f : fn (view A) -> B) -> List[B] =
  match xs with {
    | Nil -> Nil
    | Cons x rest -> Cons (f x) (map rest f)
  }
```

- A lambda is `fn x y -> e`. It captures what it mentions, with no capture list.
- In a type, `fn (A) -> B` is reusable and `once fn (A) -> B` may be called once. The kind is
  inferred where the lambda is created.
- The capture kind (none, view or edit) needs a spelling in types. That is open question 2
  below.

### Traits and generics

```
trait Show {
  fn show (self : view Self) -> String
  fn show_twice (self : view Self) -> String = show self + show self
}

impl Show for Point {
  fn show (self : view Point) -> String = "(" + int.show self.x + ", " + int.show self.y + ")"
}

trait Iterator {
  type Item
  fn next (self : Self) -> Option[(Self.Item, Self)]
}

fn max[T] (a : T) (b : T) -> T where T : Ord = if a >= b then a else b
```

- Importing a trait brings its methods into scope, as importing a type brings its constructors.
  A method is called like any function: `show p`, or `p |> show`.
- Generic parameters go in `[…]` after the name, and a kind may be given: `[F : Type -> Type]`,
  `[E : Row]`. Bounds and equalities go in `where`.

### Effects and resources

```
resource console {
  fn write [stream : String] (text : view String) -> ()
}

pub fn main () -> () ! {console.write["stdout"]} =
  console.write "stdout" "hello, world\n"

pub fn each[A, E : Row] (xs : view List[A]) (f : fn (view A) -> () ! {E}) -> () ! {E} = …
```

- A row lists operations, optionally with an index argument, and row variables: `{net.send["host"], E}`.
- A resource lists its operations. A parameter in `[…]` is the operation's index: the value a
  grant and an effect row refer to. Its type supplies containment and disjointness through a
  library trait.

### Sessions and tasks

```
type Op = | Inc | Get | Stop

type Counter = offer Op {
  | Inc -> Counter
  | Get -> send Int then Counter
  | Stop -> end
}

fn serve (c : Chan[Counter]) (n : Int) -> () =
  match offer c with {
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

- A session type is a `type` whose body starts with `send`, `recv`, `choose`, `offer` or `end`.
  `send T then S` and `recv T then S` sequence. `choose E { … }` and `offer E { … }` branch on
  the constructors of the enum `E`. A session recurses by naming itself, so there is no `rec`.
- `spawn`, `send`, `receive`, `select`, `offer` and `close` are ordinary library functions, not
  syntax.

### Speculation

```
fn try_transfer (src : edit Account) (dst : edit Account) (amount : Int) -> Bool
  where disjoint src dst =
  match speculate { withdraw src amount?; deposit dst amount; Ok () } with {
    | Ok () -> True
    | Err _ -> False
  }
```

`speculate e` must be matched at once, like element access. `e` returns a `Result`, and an `Err`
undoes its writes.

### Modules and tests

```
import std.collections.vec
import std.collections.list (List, map)
import std.text.format as fmt

test "sum of three" = sum (Cons 1 (Cons 2 (Cons 3 Nil))) == 6
```

- `import a.b` makes the module's members available as `b.member`. An item list brings those
  names in unqualified, and a type brings its constructors with it. `as` renames the module.
- There are no re-exports yet.

### Comments and literals

`//` starts a comment. Literals are integers (`42`, `-7`), floats (`1.5`) and strings (`"…"`)
with IsoRev's escapes. There are no character or list literals.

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
| 12 | `.field` |

What an operator does is chosen per package by its arithmetic mode, as the
[implementation reference](iona-implementation.md#arithmetic-modes) says. The syntax is the same
in every mode.

## How the constraints are met

| Constraint | How |
| --- | --- |
| No sigils, `drop` or lifetimes | None exist. A use is a bare name. |
| One `match` form | `match … with`. `if`, `and` and `or` desugar to it. |
| Public signatures say reference and writability | `view` and `edit` in the parameter type. |
| `disjoint` where needed | `where disjoint a b`. |
| Effect rows with host labels | `! {res.op["arg"], E}`. |
| A closure called once | `once fn`. |
| Matching a call directly | `match vec.get xs i with`, and a `let` binding of such a call is an error that says so. |
| Left-to-right evaluation | Arguments, operators and the first-argument pipe all evaluate as written. |
| Desugaring never copies | `?`, `if`, `and`/`or` and `\|>` each mention their operand once. |
| One forward pass, introduced constructs | Every construct whose children read differently starts with a token: `fn`, `let`, `match`, `\|`, `if`, `speculate`, `type`. |
| Data before functions | First-argument pipe and data-first library functions. |

## Open questions for you

1. **Method calls.** The proposal has none: `xs |> vec.push 3`. The alternative is
   `xs.push 3`, found by the receiver's type. It reads well, but it gives `.` a third meaning
   and needs a rule for where methods live (IsoRev's `extend`). Recommended: no methods.
2. **Capture kind in function types.** The default should be *view*, which accepts closures that
   capture nothing or only read, and calling one kills nothing. Writing closures could be
   `edit fn (A) -> B`. For closures that capture no references (what an in-place update needs),
   the candidates are `pure fn` (but "pure" suggests no effects), `bare fn`, or leaving it out of
   the first version.
3. **Session spelling.** Words (`send Int then recv Bool then end`), or the specification's
   symbols (`!Int. ?Bool. end`). Recommended: words.
4. **Write operator.** `:=` (proposed), `<-`, or `=`. Plain `=` collides visually with `let x =`.
5. **Private parameter types.** Required everywhere (proposed: predictable, and use modes follow
   from them), or optional in private functions, with reference-ness inferred from the body.
6. **Records.** `Point { x = 1 }` (IsoRev, proposed) or `Point { x: 1 }`.
