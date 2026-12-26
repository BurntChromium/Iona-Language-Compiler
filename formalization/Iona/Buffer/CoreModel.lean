import Iona.Buffer.Live
import Iona.Core.Syntax

/-!
Buffer commands in a small core (roadmap 7a): a self-contained model, built on the split model
of `Iona/Buffer/Live` and on `Iona.Mode` from the core syntax. Nothing existing is changed.

Model. A buffer holds integers. An owned variable is a buffer or an integer. A reference is a
part of a buffer (a slice) or one element of a part. Its static origin is the owner variable
and a part (`Iona.Buffer.Part`: the chain of splits that led to it), and its run-time value is
a concrete index range of the buffer. A split of a part picks a fresh split id from the context
counter; the new parts take the two sides, and the split kills every part of the same place
that comes from an earlier split (`killBelow`). A resize or a drop of an owner kills every
reference rooted at it (`killRoot`). An element access `elemOpt` returns a sum of a reference,
which is a context entry of its own; the only command that can consume it is `matchOpt`, and
the typing rule requires the next command of its sequence to be that match (`AtOnce`).

The invariant `Inv` relates the context to the store and the reference environment. Its key
clause is that two live references whose origins are apart have disjoint index ranges, which
is what makes writes through them commute.

Not modelled: owned sums and tuples, recursive types, capacity and push, call sites, copies of
references (no `refcopy`), and element types other than integers (so element references have
no interior paths). Each of these is left out so that the statements below stay about parts.
-/

namespace Iona.BufCore

open Iona.Buffer

/-- An origin: the owner variable of a buffer and the part of it. -/
abbrev Origin := Var × Part

inductive BTy where
  | int
  | buf
  deriving DecidableEq, Repr

inductive BKind where
  | slice
  | elem
  deriving DecidableEq, Repr

/-- A context entry. A pending sum is the result of an element access, not yet matched. -/
inductive BEntry where
  | owned (t : BTy)
  | ref (m : Mode) (o : Origin) (k : BKind)
  | sum (m : Mode) (o : Origin)
  | gone
  deriving DecidableEq, Repr

abbrev BCtx := Var → Option BEntry

/-- The current split of each place, per owner variable. -/
abbrev SplitTab := Var → Part → Option Nat

/-- The typing state: the context, the split table and the next fresh split id. -/
structure BSt where
  Γ : BCtx
  SP : SplitTab
  nxt : Nat

inductive BCmd where
  | skip
  | seq (c₁ c₂ : BCmd)
  | lit (x : Var) (n : Int)
  | newBuf (x : Var) (n : Nat)
  /-- A slice of an owned buffer, the whole buffer, in mode `m`. -/
  | borrow (r : Var) (m : Mode) (x : Var)
  /-- Split the slice `r` at offset `k` (clamped to its length) into the two sides `l` and `rr`. -/
  | split (r l rr : Var) (k : Nat)
  /-- Element `k` of the slice `r`, as a pending sum: a reference if it is in range. -/
  | elemOpt (y r : Var) (k : Nat)
  /-- Match the pending sum `y`: the reference is bound to `z` in the first arm only. -/
  | matchOpt (y z : Var) (c₁ c₂ : BCmd)
  /-- Read an element through an element reference into an owned integer. -/
  | read (x r : Var)
  /-- Write an integer through an element reference in mode `edit`. -/
  | assign (r : Var) (n : Int)
  | drop (x : Var)
  /-- Resize an owned buffer: a write of the buffer, which kills every reference rooted at it. -/
  | resize (x : Var) (n : Nat)

/-! ## Context operations -/

def setE (Γ : BCtx) (x : Var) (e : Option BEntry) : BCtx :=
  fun z => if z = x then e else Γ z

def entryOrigin : BEntry → Option Origin
  | .ref _ o _ => some o
  | .sum _ o => some o
  | _ => none

def origOf (Γ : BCtx) (y : Var) : Option Origin :=
  match Γ y with
  | some e => entryOrigin e
  | none => none

/-- `q` lies strictly below `p`: it is `p` followed by at least one segment. -/
def below (p q : Part) : Prop := ∃ s r, q = p ++ s :: r

open Classical in
/-- Kill the references and pending sums whose origin satisfies `K`. -/
noncomputable def killBy (K : Origin → Prop) (Γ : BCtx) : BCtx := fun z =>
  match Γ z with
  | some e =>
    match entryOrigin e with
    | some q => if K q then some .gone else some e
    | none => some e
  | none => none

noncomputable def killRoot (x : Var) (Γ : BCtx) : BCtx := killBy (fun q => q.1 = x) Γ

/-- Killing the parts below `o`: those of an earlier split of `o`'s place and their descendants. -/
noncomputable def killBelow (o : Origin) (Γ : BCtx) : BCtx :=
  killBy (fun q => q.1 = o.1 ∧ below o.2 q.2) Γ

def resetSP (x : Var) (SP : SplitTab) : SplitTab :=
  fun y => if y = x then (fun _ => none) else SP y

def splitSP (o : Origin) (id : Nat) (SP : SplitTab) : SplitTab :=
  fun y => if y = o.1 then Iona.Buffer.split (SP y) o.2 id else SP y

/-! ## Typing -/

/-- Before a pending sum is consumed, the next command must be the match on it. -/
def AtOnce (Γ : BCtx) (c : BCmd) : Prop :=
  ∀ y m o, Γ y = some (.sum m o) → ∃ z c₁ c₂, c = .matchOpt y z c₁ c₂

inductive Typ : BSt → BCmd → BSt → Prop where
  | skip (s : BSt) : Typ s .skip s
  | seq {s s₁ s₂ : BSt} {c₁ c₂ : BCmd} :
      Typ s c₁ s₁ → AtOnce s₁.Γ c₂ → Typ s₁ c₂ s₂ → Typ s (.seq c₁ c₂) s₂
  | lit {s : BSt} {x : Var} {n : Int} :
      s.Γ x = none →
      Typ s (.lit x n) ⟨setE s.Γ x (some (.owned .int)), s.SP, s.nxt⟩
  | newBuf {s : BSt} {x : Var} {n : Nat} :
      s.Γ x = none →
      Typ s (.newBuf x n) ⟨setE s.Γ x (some (.owned .buf)), resetSP x s.SP, s.nxt⟩
  | borrow {s : BSt} {r x : Var} {m : Mode} :
      s.Γ r = none → s.Γ x = some (.owned .buf) →
      Typ s (.borrow r m x) ⟨setE s.Γ r (some (.ref m (x, []) .slice)), s.SP, s.nxt⟩
  | split {s : BSt} {r l rr : Var} {m : Mode} {o : Origin} {k : Nat} :
      s.Γ r = some (.ref m o .slice) → s.Γ l = none → s.Γ rr = none → l ≠ rr →
      Typ s (.split r l rr k)
        ⟨setE (setE (killBelow o s.Γ) l (some (.ref m (o.1, o.2 ++ [⟨s.nxt, false⟩]) .slice)))
            rr (some (.ref m (o.1, o.2 ++ [⟨s.nxt, true⟩]) .slice)),
          splitSP o s.nxt s.SP, s.nxt + 1⟩
  | elemOpt {s : BSt} {y r : Var} {m : Mode} {o : Origin} {k : Nat} :
      s.Γ y = none → s.Γ r = some (.ref m o .slice) →
      Typ s (.elemOpt y r k) ⟨setE s.Γ y (some (.sum m o)), s.SP, s.nxt⟩
  | matchOpt {s s₁ s₂ : BSt} {y z : Var} {c₁ c₂ : BCmd} {m : Mode} {o : Origin} :
      s.Γ y = some (.sum m o) → s.Γ z = none →
      Typ ⟨setE (setE s.Γ y (some .gone)) z (some (.ref m o .elem)), s.SP, s.nxt⟩ c₁ s₁ →
      Typ ⟨setE s.Γ y (some .gone), s.SP, s.nxt⟩ c₂ s₂ →
      (∀ w, w ≠ z → s₁.Γ w = s₂.Γ w) → s₂.Γ z = none → s₁.SP = s₂.SP → s₁.nxt = s₂.nxt →
      Typ s (.matchOpt y z c₁ c₂) ⟨setE s₁.Γ z none, s₁.SP, s₁.nxt⟩
  | read {s : BSt} {x r : Var} {m : Mode} {o : Origin} :
      s.Γ x = none → s.Γ r = some (.ref m o .elem) →
      Typ s (.read x r) ⟨setE s.Γ x (some (.owned .int)), s.SP, s.nxt⟩
  | assign {s : BSt} {r : Var} {n : Int} {o : Origin} :
      s.Γ r = some (.ref .edit o .elem) → Typ s (.assign r n) s
  | drop {s : BSt} {x : Var} {t : BTy} :
      s.Γ x = some (.owned t) →
      Typ s (.drop x) ⟨setE (killRoot x s.Γ) x (some .gone), resetSP x s.SP, s.nxt⟩
  | resize {s : BSt} {x : Var} {n : Nat} :
      s.Γ x = some (.owned .buf) →
      Typ s (.resize x n) ⟨killRoot x s.Γ, resetSP x s.SP, s.nxt⟩

/-! ## Run-time semantics -/

inductive BVal where
  | int (n : Int)
  | buf (xs : List Int)
  deriving DecidableEq

def tyOf : BVal → BTy
  | .int _ => .int
  | .buf _ => .buf

abbrev BStore := Var → Option BVal

/-- A run-time reference: a mode, the owner, and the index range `[lo, hi)`. -/
structure RRef where
  m : Mode
  root : Var
  lo : Nat
  hi : Nat

/-- A run-time slot: a reference, or the value of a pending sum. -/
inductive RSlot where
  | ref (r : RRef)
  | opt (r : Option RRef)

abbrev REnv := Var → Option RSlot

def setS (σ : BStore) (x : Var) (v : Option BVal) : BStore :=
  fun z => if z = x then v else σ z

def setR (R : REnv) (x : Var) (v : Option RSlot) : REnv :=
  fun z => if z = x then v else R z

def bev : BCmd → BStore → REnv → Option (BStore × REnv)
  | .skip, σ, R => some (σ, R)
  | .seq c₁ c₂, σ, R =>
    (match bev c₁ σ R with
      | some (σ', R') => bev c₂ σ' R'
      | none => none)
  | .lit x n, σ, R => some (setS σ x (some (.int n)), R)
  | .newBuf x n, σ, R => some (setS σ x (some (.buf (List.replicate n 0))), R)
  | .borrow r m x, σ, R =>
    (match σ x with
      | some (.buf xs) => some (σ, setR R r (some (.ref ⟨m, x, 0, xs.length⟩)))
      | _ => none)
  | .split r l rr k, σ, R =>
    (match R r with
      | some (.ref ⟨m, x, lo, hi⟩) =>
        let mid := lo + min k (hi - lo)
        some (σ, setR (setR R l (some (.ref ⟨m, x, lo, mid⟩))) rr (some (.ref ⟨m, x, mid, hi⟩)))
      | _ => none)
  | .elemOpt y r k, σ, R =>
    (match R r with
      | some (.ref ⟨m, x, lo, hi⟩) =>
        some (σ, setR R y (some (.opt (if lo + k < hi then some ⟨m, x, lo + k, lo + k + 1⟩
          else none))))
      | _ => none)
  | .matchOpt y z c₁ c₂, σ, R =>
    (match R y with
      | some (.opt (some rr)) => bev c₁ σ (setR (setR R y none) z (some (.ref rr)))
      | some (.opt none) => bev c₂ σ (setR R y none)
      | _ => none)
  | .read x r, σ, R =>
    (match R r with
      | some (.ref ⟨_, x', lo, _⟩) =>
        (match σ x' with
          | some (.buf xs) =>
            (match xs[lo]? with
              | some v => some (setS σ x (some (.int v)), R)
              | none => none)
          | _ => none)
      | _ => none)
  | .assign r n, σ, R =>
    (match R r with
      | some (.ref ⟨m, x, lo, _⟩) =>
        if m = .edit then
          (match σ x with
            | some (.buf xs) =>
              if lo < xs.length then some (setS σ x (some (.buf (xs.set lo n))), R) else none
            | _ => none)
        else none
      | _ => none)
  | .drop x, σ, R =>
    (match σ x with
      | some _ => some (setS σ x none, R)
      | none => none)
  | .resize x n, σ, R =>
    (match σ x with
      | some (.buf _) => some (setS σ x (some (.buf (List.replicate n 0))), R)
      | _ => none)

/-! ## The invariant -/

/-- The run-time reference a variable denotes: a slice, or the value of a pending sum. -/
def runRef (R : REnv) (y : Var) : Option RRef :=
  match R y with
  | some (.ref r) => some r
  | some (.opt (some r)) => some r
  | _ => none

/-- A run-time reference agrees with its static origin: same mode and owner, the origin is live
under the split table, its range lies in the buffer, and an element spans one index. -/
def Conform (s : BSt) (σ : BStore) (m : Mode) (o : Origin) (k : BKind) (r : RRef) : Prop :=
  r.m = m ∧ r.root = o.1 ∧ live (s.SP o.1) o.2 = true ∧
  (∃ xs, σ o.1 = some (.buf xs) ∧ r.lo ≤ r.hi ∧ r.hi ≤ xs.length) ∧
  (k = .elem → r.hi = r.lo + 1)

/-- Two ranges are disjoint. -/
def Disj (a b : RRef) : Prop := a.hi ≤ b.lo ∨ b.hi ≤ a.lo

def Inv (s : BSt) (σ : BStore) (R : REnv) : Prop :=
  -- owned variables: a value of the owned type, and nothing else holds a store slot
  (∀ x t, s.Γ x = some (.owned t) → ∃ v, σ x = some v ∧ tyOf v = t) ∧
  (∀ x v, σ x = some v → ∃ t, s.Γ x = some (.owned t)) ∧
  -- every reference is backed by a conforming run-time reference
  (∀ y m o k, s.Γ y = some (.ref m o k) → ∃ r, R y = some (.ref r) ∧ Conform s σ m o k r) ∧
  -- every pending sum has an owner buffer at its origin, and holds a conforming element
  -- reference or nothing
  (∀ y m o, s.Γ y = some (.sum m o) →
      ∃ w, R y = some (.opt w) ∧ (∃ xs, σ o.1 = some (.buf xs)) ∧
        ∀ r, w = some r → Conform s σ m o .elem r) ∧
  -- two live references whose origins are apart index disjoint ranges
  (∀ y z o₁ o₂ a b, origOf s.Γ y = some o₁ → origOf s.Γ z = some o₂ → o₁.1 = o₂.1 →
      apart o₁.2 o₂.2 = true → runRef R y = some a → runRef R z = some b → Disj a b)

end Iona.BufCore
