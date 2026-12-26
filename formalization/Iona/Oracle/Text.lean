import Iona.Oracle.Check

/-!
The text form of the model's commands, read by the batch oracle (`Iona/Oracle/Main.lean`). It is
an S-expression form with one constructor per `Cmd` constructor, named as in `Iona/Core/Syntax`.
Variables are natural numbers. A program is one line.

```
cmd    = skip
       | (seq cmd cmd)
       | (lit x n)                       n an integer
       | (move x y) | (copy x y)
       | (pair x a b)
       | (inl x a ty) | (inr x b ty)     ty the sum's other payload type
       | (unpair a b x)
       | (case x y cmd cmd)
       | (borrow r mode path)
       | (read x r)
       | (assign r y)
       | (drop x)
       | (matchRef r y cmd cmd)
       | (reborrow r s step)
       | (refcopy r s)
       | (call a1 a2 r1 r2 xp xa out dst rho1 rho2 decl cmd)
decl   = (decl disj|nodisj entry*)
entry  = (w path ty)                     a declared write
       | (r path)                        a declared read
path   = (path root step*)
step   = fst | snd | inl | inr
mode   = view | edit
ty     = int | (prod ty ty) | (sum ty ty)
```

The row of a program is the closed row, and the program is run from the empty context: this is
the oracle's verdict on a whole program. A callee's body is checked inside its `call`, under the
row the declaration gives, exactly as `run` does.
-/

namespace Iona.Oracle.Text

/-- A parsed S-expression: an atom or a list. -/
inductive SExp where
  | atom (s : String)
  | list (xs : List SExp)
  deriving Repr, Inhabited

/-- Split a line into parentheses and words. -/
def tokenize (s : String) : List String :=
  let spaced := s.replace "(" " ( " |>.replace ")" " ) "
  (spaced.splitOn " ").filter (fun t => t ≠ "")

mutual
  /-- Parse one S-expression from the front of a token list. -/
  partial def parseSExp : List String → Except String (SExp × List String)
    | "(" :: rest => parseItems rest []
    | ")" :: _ => throw "unexpected `)`"
    | a :: rest => pure (.atom a, rest)
    | [] => throw "unexpected end of line"

  /-- The items of a list, up to its closing parenthesis. -/
  partial def parseItems : List String → List SExp → Except String (SExp × List String)
    | ")" :: rest, acc => pure (.list acc.reverse, rest)
    | [], _ => throw "missing `)`"
    | toks, acc => do
      let (e, rest) ← parseSExp toks
      parseItems rest (e :: acc)
end

def parseLine (s : String) : Except String SExp := do
  let (e, rest) ← parseSExp (tokenize s)
  unless rest.isEmpty do throw "trailing tokens after the program"
  pure e

def natOf (s : String) : Except String Nat :=
  match s.toNat? with
  | some n => pure n
  | none => throw s!"expected a variable, got `{s}`"

def varOf (e : SExp) : Except String Var :=
  match e with
  | .atom s => natOf s
  | .list _ => throw "expected a variable"

def modeOf : SExp → Except String Mode
  | .atom "view" => pure .view
  | .atom "edit" => pure .edit
  | _ => throw "expected `view` or `edit`"

def stepOf : SExp → Except String Step
  | .atom "fst" => pure .fst
  | .atom "snd" => pure .snd
  | .atom "inl" => pure .inl
  | .atom "inr" => pure .inr
  | _ => throw "expected a step: fst, snd, inl or inr"

partial def tyOf : SExp → Except String Ty
  | .atom "int" => pure .int
  | .list [.atom "prod", a, b] => do pure (.prod (← tyOf a) (← tyOf b))
  | .list [.atom "sum", a, b] => do pure (.sum (← tyOf a) (← tyOf b))
  | _ => throw "expected a type: int, (prod a b) or (sum a b)"

def pathOf : SExp → Except String Path
  | .list (.atom "path" :: r :: steps) => do
    let root ← varOf r
    let ss ← steps.mapM stepOf
    pure ⟨root, ss⟩
  | _ => throw "expected a path: (path root step*)"

def intOf (s : String) : Except String Int :=
  match s.toInt? with
  | some n => pure n
  | none => throw s!"expected an integer, got `{s}`"

/-- The entries of a declaration: writes with their types, and reads. -/
def entriesOf : List SExp → Except String (List (Path × Ty) × List Path)
  | [] => pure ([], [])
  | .list [.atom "w", p, t] :: rest => do
    let (ws, rs) ← entriesOf rest
    pure ((← pathOf p, ← tyOf t) :: ws, rs)
  | .list [.atom "r", p] :: rest => do
    let (ws, rs) ← entriesOf rest
    pure (ws, (← pathOf p) :: rs)
  | _ => throw "expected a declaration entry: (w path ty) or (r path)"

partial def cmdOf : SExp → Except String Cmd
  | .atom "skip" => pure .skip
  | .list [.atom "seq", a, b] => do pure (.seq (← cmdOf a) (← cmdOf b))
  | .list [.atom "lit", x, n] => do pure (.lit (← varOf x) (← intOf (← atomOf n)))
  | .list [.atom "move", x, y] => do pure (.move (← varOf x) (← varOf y))
  | .list [.atom "copy", x, y] => do pure (.copy (← varOf x) (← varOf y))
  | .list [.atom "pair", x, a, b] => do pure (.pair (← varOf x) (← varOf a) (← varOf b))
  | .list [.atom "inl", x, a, t] => do pure (.inl (← varOf x) (← varOf a) (← tyOf t))
  | .list [.atom "inr", x, b, s] => do pure (.inr (← varOf x) (← varOf b) (← tyOf s))
  | .list [.atom "unpair", a, b, x] => do pure (.unpair (← varOf a) (← varOf b) (← varOf x))
  | .list [.atom "case", x, y, c₁, c₂] => do
    pure (.case (← varOf x) (← varOf y) (← cmdOf c₁) (← cmdOf c₂))
  | .list [.atom "borrow", r, m, p] => do
    pure (.borrow (← varOf r) (← modeOf m) (← pathOf p))
  | .list [.atom "read", x, r] => do pure (.read (← varOf x) (← varOf r))
  | .list [.atom "assign", r, y] => do pure (.assign (← varOf r) (← varOf y))
  | .list [.atom "drop", x] => do pure (.drop (← varOf x))
  | .list [.atom "matchRef", r, y, c₁, c₂] => do
    pure (.matchRef (← varOf r) (← varOf y) (← cmdOf c₁) (← cmdOf c₂))
  | .list [.atom "reborrow", r, s, st] => do
    pure (.reborrow (← varOf r) (← varOf s) (← stepOf st))
  | .list [.atom "refcopy", r, s] => do pure (.refcopy (← varOf r) (← varOf s))
  | .list [.atom "call", a₁, a₂, r₁, r₂, xp, xa, out, dst, ρ₁, ρ₂, .list (.atom "decl" :: d :: es), body] => do
    let disj ← match d with
      | .atom "disj" => pure true
      | .atom "nodisj" => pure false
      | _ => throw "expected `disj` or `nodisj`"
    let (W, Rd) ← entriesOf es
    pure (.call (← varOf a₁) (← varOf a₂) (← varOf r₁) (← varOf r₂) (← varOf xp) (← varOf xa)
      (← varOf out) (← varOf dst) (← varOf ρ₁) (← varOf ρ₂) ⟨W, Rd, disj⟩ (← cmdOf body))
  | _ => throw "expected a command"
where
  atomOf : SExp → Except String String
    | .atom s => pure s
    | .list _ => throw "expected an integer"

/-- Read one program from a line. -/
def parseProgram (line : String) : Except String Cmd := do
  cmdOf (← parseLine line)

/-- The name of a rule, as printed in a verdict. -/
def ruleName : Rule → String
  | .skip => "skip" | .seq => "seq" | .lit => "lit" | .move => "move" | .copy => "copy"
  | .pair => "pair" | .inl => "inl" | .inr => "inr" | .unpair => "unpair" | .case => "case"
  | .borrow => "borrow" | .read => "read" | .assign => "assign" | .drop => "drop"
  | .matchRef => "matchRef" | .reborrow => "reborrow" | .refcopy => "refcopy" | .call => "call"

/-- The name of the premise that failed, as printed in a verdict. -/
def whyName : Why → String
  | .notFresh => "notFresh" | .notOwned => "notOwned" | .notRef => "notRef"
  | .notAt => "notAt" | .notPlain => "notPlain" | .notCopyable => "notCopyable"
  | .notReadable => "notReadable" | .notWritable => "notWritable" | .notEqual => "notEqual"
  | .notDistinct => "notDistinct" | .payloadOwned => "payloadOwned"
  | .joinConflict => "joinConflict" | .callArgFresh => "callArgFresh"
  | .callArgNotRef => "callArgNotRef" | .callDecl => "callDecl"
  | .callDisjoint => "callDisjoint" | .retOut => "retOut" | .retDst => "retDst"
  | .retOwnedElsewhere => "retOwnedElsewhere" | .retRefRoot => "retRefRoot"
  | .retRefOwns => "retRefOwns"

/-- The verdict on one line: `accept`, `reject <rule> <why>`, or `error <message>`. -/
def verdict (line : String) : String :=
  match parseProgram line with
  | .error msg => s!"error {msg}"
  | .ok c =>
    match run closed c [] with
    | .ok _ => "accept"
    | .error r => s!"reject {ruleName r.rule} {whyName r.why}"

end Iona.Oracle.Text
