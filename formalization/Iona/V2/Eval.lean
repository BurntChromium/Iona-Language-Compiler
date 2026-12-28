import Iona.V2.Heap

/-!
Unified V2 memory model — computable operational evaluator (`veval`).

Runtime properties:
- `borrowView` and `endBorrow` touch only `BorrowEnv`: zero heap writes and zero RC traffic.
- `borrowMut` / `bufPush` / `bufPop` / `bufResize` use `cowBuf`, which is a branchless no-op when
  `rc = 1` and copies-on-write only when `rc > 1` (leaving existing first-class `sliceVal`s intact).
- `splitMut` splits a buffer borrow into disjoint `[lo, mid)` and `[mid, hi)` subranges.
- `blk` / `exit` propagate an exit flag cleanly and reset it at the block boundary.

No `sorry`, no custom `axiom`s.
-/

namespace Iona.V2

/-- Keep only product projection steps (`fst`/`snd`) for runtime value navigation. -/
def projSteps : List VStep → List VStep
  | [] => []
  | .fst :: s => .fst :: projSteps s
  | .snd :: s => .snd :: projSteps s
  | _ :: s => projSteps s

/-- Runtime target of an active `view` or `mut` borrow, with optional `[lo, hi)` bounds from
`splitMut`. -/
structure BTarget where
  root : Var
  steps : List VStep
  range : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

abbrev BorrowEnv := Var → Option BTarget

def emptyBorrow : BorrowEnv := fun _ => none

def BorrowEnv.set (B : BorrowEnv) (r : Var) (t : Option BTarget) : BorrowEnv :=
  fun z => if z = r then t else B z

@[simp] theorem BorrowEnv.set_self (B : BorrowEnv) (r : Var) (t : Option BTarget) :
    (B.set r t) r = t := by simp [BorrowEnv.set]

@[simp] theorem BorrowEnv.set_ne (B : BorrowEnv) {r z : Var} (t : Option BTarget) (h : z ≠ r) :
    (B.set r t) z = B z := by simp [BorrowEnv.set, h]

/-- Read a subtree along product projection steps (`fst`/`snd`). -/
def getSteps : Val → List VStep → Option Val
  | v, [] => some v
  | .pair a _, .fst :: s => getSteps a s
  | .pair _ b, .snd :: s => getSteps b s
  | _, _ => none

/-- Update a subtree along product projection steps (`fst`/`snd`). -/
def setSteps : Val → List VStep → Val → Option Val
  | _, [], u => some u
  | .pair a b, .fst :: s, u => (setSteps a s u).map (.pair · b)
  | .pair a b, .snd :: s, u => (setSteps b s u).map (.pair a ·)
  | _, _, _ => none

/-- Table mapping closure tags to their runtime behavior:
`ct tag cap arg H = some (result, H')`. -/
abbrev CloTable := Nat → Val → Val → Heap → Option (Val × Heap)

/-- Computable evaluator returning `(heap, env, borrows, exited)`. -/
def veval (ct : CloTable) (H : Heap) (env : Env) (B : BorrowEnv) :
    VCmd → Option (Heap × Env × BorrowEnv × Bool)
  | .skip => some (H, env, B, false)
  | .seq c₁ c₂ =>
    match veval ct H env B c₁ with
    | some (H₁, env₁, B₁, false) => veval ct H₁ env₁ B₁ c₂
    | some (H₁, env₁, B₁, true) => some (H₁, env₁, B₁, true)
    | none => none
  | .lit x n => some (H, env.set x (some (.int n)), B, false)
  | .pair x a b =>
    match env a, env b with
    | some va, some vb =>
      some (H, ((env.set a none).set b none).set x (some (.pair va vb)), B, false)
    | _, _ => none
  | .unpair a b x =>
    match env x with
    | some (.pair va vb) =>
      some (H, ((env.set x none).set a (some va)).set b (some vb), B, false)
    | _ => none
  | .inl x a _ =>
    match env a with
    | some v => some (H, (env.set a none).set x (some (.inl v)), B, false)
    | none => none
  | .inr x b _ =>
    match env b with
    | some v => some (H, (env.set b none).set x (some (.inr v)), B, false)
    | none => none
  | .case x y c₁ c₂ =>
    match env x with
    | some (.inl v) => veval ct H ((env.set x none).set y (some v)) B c₁
    | some (.inr v) => veval ct H ((env.set x none).set y (some v)) B c₂
    | _ => none
  | .move x y =>
    match env y with
    | some v => some (H, (env.set y none).set x (some v), B, false)
    | none => none
  | .retainCopy x y =>
    match env y with
    | some v => some (incVal H v, env.set x (some v), B, false)
    | none => none
  | .drop x =>
    match env x with
    | some v => some (decVal H.next H v, env.set x none, B, false)
    | none => none
  | .newBuf x e =>
    let (a, H') := allocObj H (.buf e [])
    some (H', env.set x (some (.bufPtr a)), B, false)
  | .bufPush b y =>
    match B b, env y with
    | some ⟨root, steps, _⟩, some vy =>
      match env root with
      | some rv =>
        match getSteps rv steps with
        | some (.bufPtr a) =>
          match cowBuf H a with
          | some (a', H1) =>
            match H1.cells a' with
            | some ⟨rc, .buf e xs⟩ =>
              let H2 := H1.setCell a' (some ⟨rc, .buf e (xs ++ [vy])⟩)
              match setSteps rv steps (.bufPtr a') with
              | some rv' => some (H2, (env.set y none).set root (some rv'), B, false)
              | none => none
            | _ => none
          | none => none
        | _ => none
      | none => none
    | _, _ => none
  | .bufPop dst b =>
    match B b with
    | some ⟨root, steps, _⟩ =>
      match env root with
      | some rv =>
        match getSteps rv steps with
        | some (.bufPtr a) =>
          match cowBuf H a with
          | some (a', H1) =>
            match H1.cells a' with
            | some ⟨rc, .buf e xs⟩ =>
              match xs.getLast? with
              | some last =>
                let H2 := H1.setCell a' (some ⟨rc, .buf e xs.dropLast⟩)
                match setSteps rv steps (.bufPtr a') with
                | some rv' =>
                  some (H2, (env.set root (some rv')).set dst (some (.inl last)), B, false)
                | none => none
              | none =>
                match setSteps rv steps (.bufPtr a') with
                | some rv' =>
                  some (H1, (env.set root (some rv')).set dst (some (.inr (.int 0))), B, false)
                | none => none
            | _ => none
          | none => none
        | _ => none
      | none => none
    | none => none
  | .bufResize b =>
    match B b with
    | some ⟨root, steps, _⟩ =>
      match env root with
      | some rv =>
        match getSteps rv steps with
        | some (.bufPtr a) =>
          match cowBuf H a with
          | some (a', H1) =>
            match H1.cells a' with
            | some ⟨rc, .buf e xs⟩ =>
              let H2 := H1.setCell a' (some ⟨rc, .buf e []⟩)
              let H3 := decList H2.next H2 xs
              match setSteps rv steps (.bufPtr a') with
              | some rv' => some (H3, env.set root (some rv'), B, false)
              | none => none
            | _ => none
          | none => none
        | _ => none
      | none => none
    | none => none
  | .makeSlice s b lo hi =>
    match env b with
    | some (.bufPtr a) =>
      match H.cells a with
      | some ⟨_, .buf _ xs⟩ =>
        let hi' := min hi xs.length
        let lo' := min lo hi'
        some (incAddr H a, env.set s (some (.sliceVal a lo' hi')), B, false)
      | _ => none
    | _ => none
  | .sliceGet dst s i =>
    match env s with
    | some (.sliceVal a lo hi) =>
      match H.cells a with
      | some ⟨_, .buf _ xs⟩ =>
        if lo + i < hi then
          match xs[lo + i]? with
          | some elem => some (incVal H elem, env.set dst (some (.inl elem)), B, false)
          | none => none
        else
          some (H, env.set dst (some (.inr (.int 0))), B, false)
      | _ => none
    | _ => none
  | .newRes x =>
    let (a, H') := allocObj H .res
    some (H', env.set x (some (.resPtr a)), B, false)
  | .closeRes x =>
    match env x with
    | some (.resPtr a) =>
      match H.cells a with
      | some ⟨1, .res⟩ => some (H.setCell a none, env.set x none, B, false)
      | _ => none
    | _ => none
  | .wrapOpaque x y id _ =>
    match env y with
    | some v => some (H, (env.set y none).set x (some (.opaqueVal id v)), B, false)
    | none => none
  | .borrowView r x steps =>
    -- Zero heap writes, zero RC traffic!
    some (H, env, B.set r (some ⟨x, steps, none⟩), false)
  | .borrowMut r x steps =>
    match env x with
    | some rv =>
      match getSteps rv steps with
      | some (.bufPtr a) =>
        match cowBuf H a with
        | some (a', H') =>
          match setSteps rv steps (.bufPtr a') with
          | some rv' =>
            some (H', env.set x (some rv'), B.set r (some ⟨x, steps, none⟩), false)
          | none => none
        | none => none
      | some _ =>
        some (H, env, B.set r (some ⟨x, steps, none⟩), false)
      | none => none
    | none => none
  | .splitMut r l rr id =>
    match B r with
    | some ⟨root, steps, rng⟩ =>
      match env root with
      | some rv =>
        match getSteps rv (projSteps steps) with
        | some (.bufPtr a) =>
          match H.cells a with
          | some ⟨_, .buf _ xs⟩ =>
            let (lo, hi) := rng.getD (0, xs.length)
            let mid := (lo + hi) / 2
            let B1 := ((B.set r none).set l (some ⟨root, steps ++ [.splitL id], some (lo, mid)⟩)).set
              rr (some ⟨root, steps ++ [.splitR id], some (mid, hi)⟩)
            some (H, env, B1, false)
          | _ => none
        | _ => none
      | none => none
    | none => none
  | .endBorrow r =>
    -- Zero heap writes, zero RC traffic!
    some (H, env, B.set r none, false)
  | .readView dst r =>
    match B r with
    | some ⟨root, steps, _⟩ =>
      match env root with
      | some rv =>
        match getSteps rv steps with
        | some v => some (incVal H v, env.set dst (some v), B, false)
        | none => none
      | none => none
    | none => none
  | .writeMut r y =>
    match B r, env y with
    | some ⟨root, steps, _⟩, some vy =>
      match env root with
      | some rv =>
        match getSteps rv steps with
        | some old =>
          match setSteps rv steps vy with
          | some rv' =>
            let H1 := decVal H.next H old
            some (H1, (env.set y none).set root (some rv'), B, false)
          | none => none
        | none => none
      | none => none
    | _, _ => none
  | .mkClo f cap tag _ _ _ =>
    match env cap with
    | some vc => some (H, (env.set cap none).set f (some (.cloVal vc tag)), B, false)
    | none => none
  | .callClo dst f arg =>
    match env f with
    | some (.cloVal vc tag) =>
      match B arg, env arg with
      | some ⟨root, steps, _⟩, _ =>
        match env root with
        | some rv =>
          match getSteps rv (projSteps steps) with
          | some av =>
            match ct tag vc av H with
            | some (res, H') => some (H', env.set dst (some res), B, false)
            | none => none
          | none => none
        | none => none
      | none, some av =>
        match ct tag vc av H with
        | some (res, H') => some (H', (env.set arg none).set dst (some res), B, false)
        | none => none
      | none, none => none
    | _ => none
  | .blk _ c =>
    match veval ct H env B c with
    | some (H', env', B', _) => some (H', env', B', false)
    | none => none
  | .exit => some (H, env, B, true)

end Iona.V2
