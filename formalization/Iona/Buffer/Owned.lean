import Iona.Core.Syntax

/-!
Buffers of owned elements (roadmap 7a, item 1). The integer buffers of `Iona/Buffer/CoreModel`
hold no ownership, so they say nothing about moving a droppable value into a slot, out of it, or
dropping a buffer that holds one. This model adds owned objects: a droppable, non-copyable value
with an identity. A buffer holds objects in its slots `0 ..< len` (its fill mark).

Model. A buffer is a fill mark `len` and the identities `f j` of its slots. Creating an object
takes a fresh identity from a counter. An object changes place only by a move:
- `push` moves an object into the slot at the mark;
- `popOpt` moves the last object out, as a pending owned sum that must be matched at once by
  `matchPop`; it also kills every element reference into the buffer, since the length changes;
- `replace` moves an object into an element and the old element out in one step, and `assign`
  moves one in and drops the old, so no slot is ever empty: a hole cannot be observed;
- `move` and `drop` move or drop an owner.

An element reference is rooted at its buffer's owner and carries an index. It stays valid while
the index is below the mark, which the operations other than `popOpt` preserve.

The invariant `Inv` says: owned variables agree with the store; every reference and pending value
is backed by a run-time one; the slots of a buffer hold distinct identities; every identity is held
in exactly one place (a variable, a buffer slot or a pending pop); and every identity is below the
counter. Preservation of `Inv` is the no-double-free statement: an object is moved or dropped from
the one place that holds it, and it is never copied.

The statements are for the operations above and their typing rules. Not modelled: integer
elements (see `CoreModel`), split buffers, interior paths into an object (an object has no fields),
capacity, copies, and the join of owned entries that a branch consumes on one side only (a match
here requires both arms to agree on every owner except the one it binds).
-/

namespace Iona.BufOwned

abbrev Ident := Nat

inductive OTy where
  | obj
  | buf
  deriving DecidableEq, Repr

inductive OEntry where
  | owned (t : OTy)
  /-- A reference to an element of the buffer `x`. -/
  | ref (m : Mode) (x : Var)
  /-- A pending element access of `x`: an optional reference, to be matched at once. -/
  | sum (m : Mode) (x : Var)
  /-- A pending pop: an optional owned object, to be matched at once. -/
  | psum
  | gone
  deriving DecidableEq

abbrev OCtx := Var → Option OEntry

structure OSt where
  Γ : OCtx
  nxt : Nat

inductive OCmd where
  | skip
  | seq (c₁ c₂ : OCmd)
  /-- `x` becomes a new object with a fresh identity. -/
  | mkObj (x : Var)
  /-- `x` becomes an empty buffer. -/
  | mkBuf (x : Var)
  /-- Move the object `y` into the slot at the mark of the buffer `x`. -/
  | push (x y : Var)
  /-- Element `k` of the buffer `x`, in mode `m`, as a pending sum. -/
  | elemOpt (y : Var) (m : Mode) (x : Var) (k : Nat)
  /-- Match the pending sum `y`; the reference is bound to `z` in the first arm only. -/
  | matchOpt (y z : Var) (c₁ c₂ : OCmd)
  /-- Pop the last object of the buffer `x` into the pending sum `y`. -/
  | popOpt (y x : Var)
  /-- Match the pending pop `y`; the object is bound to `z` in the first arm only. -/
  | matchPop (y z : Var) (c₁ c₂ : OCmd)
  /-- Move the object `y` into the element `r` and the old element into the fresh `z`. -/
  | replace (r y z : Var)
  /-- Move the object `y` into the element `r`; the old element is dropped. -/
  | assign (r y : Var)
  | move (x y : Var)
  | drop (x : Var)

/-! ## Typing -/

def setE (Γ : OCtx) (x : Var) (e : Option OEntry) : OCtx :=
  fun z => if z = x then e else Γ z

theorem setE_self {Γ : OCtx} {x : Var} {e : Option OEntry} : setE Γ x e x = e := by
  simp [setE]

theorem setE_ne {Γ : OCtx} {x z : Var} {e : Option OEntry} (h : z ≠ x) :
    setE Γ x e z = Γ z := by
  simp [setE, h]

def entryOrigin : OEntry → Option Var
  | .ref _ x => some x
  | .sum _ x => some x
  | _ => none

/-- Kill the references and pending sums into `x`: a consume or a resize of `x`. -/
def killRoot (x : Var) (Γ : OCtx) : OCtx :=
  fun z => match Γ z with
    | some e => if entryOrigin e = some x then some .gone else some e
    | none => none

/-- Before a pending sum or pop is consumed, the next command must match it. -/
def AtOnce (Γ : OCtx) (c : OCmd) : Prop :=
  (∀ y m x, Γ y = some (.sum m x) → ∃ z c₁ c₂, c = .matchOpt y z c₁ c₂) ∧
  (∀ y, Γ y = some .psum → ∃ z c₁ c₂, c = .matchPop y z c₁ c₂)

inductive Typ : OSt → OCmd → OSt → Prop where
  | skip (s : OSt) : Typ s .skip s
  | seq {s s₁ s₂ : OSt} {c₁ c₂ : OCmd} :
      Typ s c₁ s₁ → AtOnce s₁.Γ c₂ → Typ s₁ c₂ s₂ → Typ s (.seq c₁ c₂) s₂
  | mkObj {s : OSt} {x : Var} :
      s.Γ x = none → Typ s (.mkObj x) ⟨setE s.Γ x (some (.owned .obj)), s.nxt + 1⟩
  | mkBuf {s : OSt} {x : Var} :
      s.Γ x = none → Typ s (.mkBuf x) ⟨setE s.Γ x (some (.owned .buf)), s.nxt⟩
  | push {s : OSt} {x y : Var} :
      s.Γ x = some (.owned .buf) → s.Γ y = some (.owned .obj) →
      Typ s (.push x y) ⟨setE s.Γ y (some .gone), s.nxt⟩
  | elemOpt {s : OSt} {y : Var} {m : Mode} {x : Var} {k : Nat} :
      s.Γ y = none → s.Γ x = some (.owned .buf) →
      Typ s (.elemOpt y m x k) ⟨setE s.Γ y (some (.sum m x)), s.nxt⟩
  | matchOpt {s s₁ s₂ : OSt} {y z : Var} {c₁ c₂ : OCmd} {m : Mode} {x : Var} :
      s.Γ y = some (.sum m x) → s.Γ z = none →
      Typ ⟨setE (setE s.Γ y (some .gone)) z (some (.ref m x)), s.nxt⟩ c₁ s₁ →
      Typ ⟨setE s.Γ y (some .gone), s.nxt⟩ c₂ s₂ →
      (∀ w, w ≠ z → s₁.Γ w = s₂.Γ w) → s₂.Γ z = none → s₁.nxt = s₂.nxt →
      (∀ t, s₁.Γ z ≠ some (.owned t)) → s₁.Γ z ≠ some .psum →
      Typ s (.matchOpt y z c₁ c₂) ⟨setE s₁.Γ z none, s₁.nxt⟩
  | popOpt {s : OSt} {y x : Var} :
      s.Γ y = none → s.Γ x = some (.owned .buf) →
      Typ s (.popOpt y x) ⟨setE (killRoot x s.Γ) y (some .psum), s.nxt⟩
  | matchPop {s s₁ s₂ : OSt} {y z : Var} {c₁ c₂ : OCmd} :
      s.Γ y = some .psum → s.Γ z = none →
      Typ ⟨setE (setE s.Γ y (some .gone)) z (some (.owned .obj)), s.nxt⟩ c₁ s₁ →
      Typ ⟨setE s.Γ y (some .gone), s.nxt⟩ c₂ s₂ →
      (∀ w, w ≠ z → s₁.Γ w = s₂.Γ w) → s₂.Γ z = none → s₁.nxt = s₂.nxt →
      (∀ t, s₁.Γ z ≠ some (.owned t)) → s₁.Γ z ≠ some .psum →
      Typ s (.matchPop y z c₁ c₂) ⟨setE s₁.Γ z none, s₁.nxt⟩
  | replace {s : OSt} {r y z : Var} {x : Var} :
      s.Γ r = some (.ref .edit x) → s.Γ y = some (.owned .obj) → s.Γ z = none →
      Typ s (.replace r y z) ⟨setE (setE s.Γ y (some .gone)) z (some (.owned .obj)), s.nxt⟩
  | assign {s : OSt} {r y : Var} {x : Var} :
      s.Γ r = some (.ref .edit x) → s.Γ y = some (.owned .obj) →
      Typ s (.assign r y) ⟨setE s.Γ y (some .gone), s.nxt⟩
  | move {s : OSt} {x y : Var} {t : OTy} :
      s.Γ x = some (.owned t) → s.Γ y = none →
      Typ s (.move x y) ⟨setE (setE (killRoot x s.Γ) x (some .gone)) y (some (.owned t)), s.nxt⟩
  | drop {s : OSt} {x : Var} {t : OTy} :
      s.Γ x = some (.owned t) → Typ s (.drop x) ⟨setE (killRoot x s.Γ) x (some .gone), s.nxt⟩

/-! ## Run-time semantics -/

/-- A run-time value: an object with its identity, or a buffer with its fill mark and the identity
of each slot below the mark. -/
inductive OVal where
  | obj (i : Ident)
  | buf (len : Nat) (f : Nat → Ident)

def tyOf : OVal → OTy
  | .obj _ => .obj
  | .buf _ _ => .buf

abbrev OStore := Var → Option OVal

/-- A run-time element reference: the mode, the buffer, and the slot. -/
structure ORef where
  m : Mode
  root : Var
  idx : Nat

inductive RSlot where
  | ref (r : ORef)
  | opt (r : Option ORef)
  | popd (o : Option Ident)

abbrev ORenv := Var → Option RSlot

def setS (σ : OStore) (x : Var) (v : Option OVal) : OStore :=
  fun z => if z = x then v else σ z

def setR (R : ORenv) (x : Var) (v : Option RSlot) : ORenv :=
  fun z => if z = x then v else R z

theorem setS_self {σ : OStore} {x : Var} {v : Option OVal} : setS σ x v x = v := by
  simp [setS]

theorem setS_ne {σ : OStore} {x z : Var} {v : Option OVal} (h : z ≠ x) :
    setS σ x v z = σ z := by
  simp [setS, h]

theorem setR_self {R : ORenv} {x : Var} {v : Option RSlot} : setR R x v x = v := by
  simp [setR]

theorem setR_ne {R : ORenv} {x z : Var} {v : Option RSlot} (h : z ≠ x) :
    setR R x v z = R z := by
  simp [setR, h]

/-- Run a command from a store, an environment and the counter. -/
def bev : OCmd → OStore → ORenv → Nat → Option (OStore × ORenv × Nat)
  | .skip, σ, R, n => some (σ, R, n)
  | .seq c₁ c₂, σ, R, n =>
    match bev c₁ σ R n with
    | some (σ', R', n') => bev c₂ σ' R' n'
    | none => none
  | .mkObj x, σ, R, n => some (setS σ x (some (.obj n)), R, n + 1)
  | .mkBuf x, σ, R, n => some (setS σ x (some (.buf 0 fun _ => 0)), R, n)
  | .push x y, σ, R, n =>
    match σ x, σ y with
    | some (.buf len f), some (.obj i) =>
      some (setS (setS σ y none) x
        (some (.buf (len + 1) (fun j => if j = len then i else f j))), R, n)
    | _, _ => none
  | .elemOpt y m x k, σ, R, n =>
    match σ x with
    | some (.buf len _) =>
      some (σ, setR R y (some (.opt (if k < len then some ⟨m, x, k⟩ else none))), n)
    | _ => none
  | .matchOpt y z c₁ c₂, σ, R, n =>
    match R y with
    | some (.opt (some r)) => bev c₁ σ (setR (setR R y none) z (some (.ref r))) n
    | some (.opt none) => bev c₂ σ (setR R y none) n
    | _ => none
  | .popOpt y x, σ, R, n =>
    match σ x with
    | some (.buf len f) =>
      if len = 0 then some (σ, setR R y (some (.popd none)), n)
      else some (setS σ x (some (.buf (len - 1) f)),
        setR R y (some (.popd (some (f (len - 1))))), n)
    | _ => none
  | .matchPop y z c₁ c₂, σ, R, n =>
    match R y with
    | some (.popd (some i)) => bev c₁ (setS σ z (some (.obj i))) (setR R y none) n
    | some (.popd none) => bev c₂ σ (setR R y none) n
    | _ => none
  | .replace r y z, σ, R, n =>
    match R r with
    | some (.ref ⟨.edit, x, k⟩) =>
      match σ x, σ y with
      | some (.buf len f), some (.obj i) =>
        if k < len then
          some (setS (setS (setS σ y none) x
            (some (.buf len (fun j => if j = k then i else f j)))) z (some (.obj (f k))), R, n)
        else none
      | _, _ => none
    | _ => none
  | .assign r y, σ, R, n =>
    match R r with
    | some (.ref ⟨.edit, x, k⟩) =>
      match σ x, σ y with
      | some (.buf len f), some (.obj i) =>
        if k < len then
          some (setS (setS σ y none) x
            (some (.buf len (fun j => if j = k then i else f j))), R, n)
        else none
      | _, _ => none
    | _ => none
  | .move x y, σ, R, n =>
    match σ x with
    | some v => some (setS (setS σ x none) y (some v), R, n)
    | none => none
  | .drop x, σ, R, n =>
    match σ x with
    | some _ => some (setS σ x none, R, n)
    | none => none

/-! ## The invariant -/

/-- Where an identity can be held. -/
inductive Place where
  | var (x : Var)
  | slot (x : Var)
  | pend (y : Var)

def Holds (σ : OStore) (R : ORenv) : Place → Ident → Prop
  | .var x, i => σ x = some (.obj i)
  | .slot x, i => ∃ len f j, σ x = some (.buf len f) ∧ j < len ∧ f j = i
  | .pend y, i => R y = some (.popd (some i))

/-- A reference is backed by a slot of its buffer. -/
abbrev RefOk (σ : OStore) (r : ORef) : Prop :=
  ∃ len f, σ r.root = some (.buf len f) ∧ r.idx < len

def Inv (s : OSt) (σ : OStore) (R : ORenv) : Prop :=
  -- owned variables agree with the store, and nothing else holds a store slot
  (∀ x t, s.Γ x = some (.owned t) → ∃ v, σ x = some v ∧ tyOf v = t) ∧
  (∀ x v, σ x = some v → ∃ t, s.Γ x = some (.owned t)) ∧
  -- references and pending sums are backed by run-time ones
  (∀ y m x, s.Γ y = some (.ref m x) →
      ∃ r, R y = some (.ref r) ∧ r.m = m ∧ r.root = x ∧ RefOk σ r) ∧
  (∀ y m x, s.Γ y = some (.sum m x) →
      ∃ w, R y = some (.opt w) ∧ (∀ r, w = some r → r.m = m ∧ r.root = x ∧ RefOk σ r) ∧
        ∃ len f, σ x = some (.buf len f)) ∧
  (∀ y, s.Γ y = some .psum ↔ ∃ o, R y = some (.popd o)) ∧
  -- the slots of a buffer hold distinct identities
  (∀ x len f, σ x = some (.buf len f) → ∀ j j', j < len → j' < len → f j = f j' → j = j') ∧
  -- every identity is held in exactly one place, and below the counter
  (∀ i p q, Holds σ R p i → Holds σ R q i → p = q) ∧
  (∀ p i, Holds σ R p i → i < s.nxt)

/-! ## Helpers -/

theorem sigma_none {s : OSt} {σ : OStore} {x : Var}
    (I2 : ∀ x v, σ x = some v → ∃ t, s.Γ x = some (.owned t)) (hx : s.Γ x = none) :
    σ x = none := by
  cases h : σ x with
  | none => rfl
  | some v =>
    obtain ⟨t, ht⟩ := I2 x v h
    rw [hx] at ht
    cases ht

theorem ref_root_owned {s : OSt} {σ : OStore} {R : ORenv} {y x : Var} {m : Mode}
    (I : Inv s σ R) (h : s.Γ y = some (.ref m x)) : ∃ t, s.Γ x = some (.owned t) := by
  obtain ⟨-, I2, I3, -⟩ := I
  obtain ⟨r, -, -, hroot, len, f, hσ, -⟩ := I3 y m x h
  rw [hroot] at hσ
  exact I2 x _ hσ

theorem sum_root_owned {s : OSt} {σ : OStore} {R : ORenv} {y x : Var} {m : Mode}
    (I : Inv s σ R) (h : s.Γ y = some (.sum m x)) : ∃ t, s.Γ x = some (.owned t) := by
  obtain ⟨-, I2, -, I4, -⟩ := I
  obtain ⟨-, -, -, len, f, hσ⟩ := I4 y m x h
  exact I2 x _ hσ

theorem ref_root_ne {s : OSt} {σ : OStore} {R : ORenv} {y x x' : Var} {m : Mode}
    (I : Inv s σ R) (hx : s.Γ x = none) (h : s.Γ y = some (.ref m x')) : x' ≠ x := by
  intro e
  obtain ⟨t, ht⟩ := ref_root_owned I h
  rw [e, hx] at ht
  cases ht

theorem sum_root_ne {s : OSt} {σ : OStore} {R : ORenv} {y x x' : Var} {m : Mode}
    (I : Inv s σ R) (hx : s.Γ x = none) (h : s.Γ y = some (.sum m x')) : x' ≠ x := by
  intro e
  obtain ⟨t, ht⟩ := sum_root_owned I h
  rw [e, hx] at ht
  cases ht

/-- Killing the references into `x` leaves owned entries and pending pops alone. -/
theorem killRoot_owned {x w : Var} {Γ : OCtx} {t : OTy} (h : Γ w = some (.owned t)) :
    killRoot x Γ w = some (.owned t) := by
  simp [killRoot, h, entryOrigin]

theorem killRoot_psum {x w : Var} {Γ : OCtx} :
    killRoot x Γ w = some .psum ↔ Γ w = some .psum := by
  unfold killRoot
  cases h : Γ w with
  | none => simp
  | some e =>
    cases e with
    | psum => simp [entryOrigin]
    | owned t => simp [entryOrigin]
    | gone => simp [entryOrigin]
    | ref m x' => by_cases hx : x' = x <;> simp [entryOrigin, hx]
    | sum m x' => by_cases hx : x' = x <;> simp [entryOrigin, hx]

/-- A reference that survives a kill of `x` is not into `x`. -/
theorem killRoot_ref {x y : Var} {Γ : OCtx} {m : Mode} {x' : Var}
    (h : killRoot x Γ y = some (.ref m x')) : Γ y = some (.ref m x') ∧ x' ≠ x := by
  unfold killRoot at h
  cases hy : Γ y with
  | none => simp [hy] at h
  | some e =>
    rw [hy] at h
    by_cases hk : entryOrigin e = some x
    · simp [hk] at h
    · simp only [hk, if_false, Option.some.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      intro e'
      apply hk
      simp [entryOrigin, e']

theorem killRoot_sum {x y : Var} {Γ : OCtx} {m : Mode} {x' : Var}
    (h : killRoot x Γ y = some (.sum m x')) : Γ y = some (.sum m x') ∧ x' ≠ x := by
  unfold killRoot at h
  cases hy : Γ y with
  | none => simp [hy] at h
  | some e =>
    rw [hy] at h
    by_cases hk : entryOrigin e = some x
    · simp [hk] at h
    · simp only [hk, if_false, Option.some.injEq] at h
      subst h
      refine ⟨rfl, ?_⟩
      intro e'
      apply hk
      simp [entryOrigin, e']

/-- A subset of the holders of every identity, at the same places, keeps uniqueness and the
counter bound. -/
theorem uniq_of_subset {σ σ' : OStore} {R R' : ORenv} {n n' : Nat}
    (hu : ∀ i p q, Holds σ R p i → Holds σ R q i → p = q) (hb : ∀ p i, Holds σ R p i → i < n)
    (hsub : ∀ p i, Holds σ' R' p i → Holds σ R p i) (hn : n ≤ n') :
    (∀ i p q, Holds σ' R' p i → Holds σ' R' q i → p = q) ∧
      (∀ p i, Holds σ' R' p i → i < n') :=
  ⟨fun i p q hp hq => hu i p q (hsub p i hp) (hsub q i hq),
    fun p i hp => Nat.lt_of_lt_of_le (hb p i (hsub p i hp)) hn⟩

/-- Clearing a non-owned, non-pending entry (after its scope) keeps the invariant. -/
theorem inv_clear {Γ : OCtx} {n : Nat} {σ : OStore} {R : ORenv} {z : Var}
    (I : Inv ⟨Γ, n⟩ σ R) (hz1 : ∀ t, Γ z ≠ some (.owned t)) (hz2 : Γ z ≠ some .psum) :
    Inv ⟨setE Γ z none, n⟩ σ R := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  dsimp only at I1 I2 I3 I4 I5 I8
  have hσz : σ z = none := by
    cases h : σ z with
    | none => rfl
    | some v =>
      obtain ⟨t, ht⟩ := I2 z v h
      exact absurd ht (hz1 t)
  refine ⟨?_, ?_, ?_, ?_, ?_, I6, I7, I8⟩
  all_goals (try dsimp only)
  · intro w t h
    by_cases hw : w = z
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨v, hv, ht⟩ := I1 w t h
      exact ⟨v, hv, ht⟩
  · intro w v h
    by_cases hw : w = z
    · rw [hw, hσz] at h; cases h
    · obtain ⟨t, ht⟩ := I2 w v h
      exact ⟨t, by rw [setE_ne hw]; exact ht⟩
  · intro y m x h
    by_cases hy : y = z
    · rw [hy, setE_self] at h; cases h
    · rw [setE_ne hy] at h
      exact I3 y m x h
  · intro y m x h
    by_cases hy : y = z
    · rw [hy, setE_self] at h; cases h
    · rw [setE_ne hy] at h
      exact I4 y m x h
  · intro w
    by_cases hw : w = z
    · rw [hw, setE_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩
        exact absurd ((I5 z).2 ⟨o, ho⟩) hz2
    · rw [setE_ne hw]; exact I5 w

theorem inv_mkObj {s : OSt} {σ : OStore} {R : ORenv} {x : Var} (I : Inv s σ R)
    (hx : s.Γ x = none) :
    Inv ⟨setE s.Γ x (some (.owned .obj)), s.nxt + 1⟩ (setS σ x (some (.obj s.nxt))) R := by
  have hσx : σ x = none := sigma_none I.2.1 hx
  have J := I
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  have hold : ∀ p i, Holds (setS σ x (some (.obj s.nxt))) R p i →
      (p = .var x ∧ i = s.nxt) ∨ Holds σ R p i := by
    intro p i h
    cases p with
    | var z =>
      simp only [Holds] at h
      by_cases hz : z = x
      · rw [hz, setS_self] at h
        simp only [Option.some.injEq, OVal.obj.injEq] at h
        exact Or.inl ⟨by rw [hz], h.symm⟩
      · rw [setS_ne hz] at h
        exact Or.inr h
    | slot z =>
      simp only [Holds] at h
      by_cases hz : z = x
      · obtain ⟨len, f, j, hσz, -, -⟩ := h
        rw [hz, setS_self] at hσz
        cases hσz
      · obtain ⟨len, f, j, hσz, hj, hf⟩ := h
        rw [setS_ne hz] at hσz
        exact Or.inr ⟨len, f, j, hσz, hj, hf⟩
    | pend y => exact Or.inr h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro z t h
    by_cases hz : z = x
    · rw [hz, setE_self] at h
      simp only [Option.some.injEq, OEntry.owned.injEq] at h
      subst h
      exact ⟨.obj s.nxt, by rw [hz]; exact setS_self, rfl⟩
    · rw [setE_ne hz] at h
      obtain ⟨v, hv, ht⟩ := I1 z t h
      exact ⟨v, by rw [setS_ne hz]; exact hv, ht⟩
  · intro z v h
    by_cases hz : z = x
    · exact ⟨.obj, by rw [hz, setE_self]⟩
    · rw [setS_ne hz] at h
      obtain ⟨t, ht⟩ := I2 z v h
      exact ⟨t, by rw [setE_ne hz]; exact ht⟩
  · intro y m x' h
    by_cases hy : y = x
    · rw [hy, setE_self] at h; cases h
    · rw [setE_ne hy] at h
      obtain ⟨r, hR, hm, hroot, len, f, hσr, hlt⟩ := I3 y m x' h
      have hrx : r.root ≠ x := by
        rw [hroot]; exact ref_root_ne J hx h
      exact ⟨r, hR, hm, hroot, len, f, by rw [setS_ne hrx]; exact hσr, hlt⟩
  · intro y m x' h
    by_cases hy : y = x
    · rw [hy, setE_self] at h; cases h
    · rw [setE_ne hy] at h
      obtain ⟨w, hR, hw, len, f, hσ⟩ := I4 y m x' h
      have hne : x' ≠ x := sum_root_ne J hx h
      refine ⟨w, hR, fun r hr => ?_, len, f, by rw [setS_ne hne]; exact hσ⟩
      obtain ⟨hm, hroot, hok⟩ := hw r hr
      have hrx : r.root ≠ x := by rw [hroot]; exact hne
      obtain ⟨l, g, hg, hlt⟩ := hok
      exact ⟨hm, hroot, l, g, by rw [setS_ne hrx]; exact hg, hlt⟩
  · intro w
    by_cases hw : w = x
    · rw [hw, setE_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩
        have := (I5 x).2 ⟨o, ho⟩
        rw [hx] at this; cases this
    · rw [setE_ne hw]; exact I5 w
  · intro x' len f h j j' hj hj' hf
    by_cases hx' : x' = x
    · rw [hx', setS_self] at h
      cases h
    · rw [setS_ne hx'] at h
      exact I6 x' len f h j j' hj hj' hf
  · intro i p q hp hq
    rcases hold p i hp with ⟨hp1, hp2⟩ | hp0
    · rcases hold q i hq with ⟨hq1, -⟩ | hq0
      · rw [hp1, hq1]
      · exact absurd (lt_of_lt_of_eq (I8 q i hq0) hp2.symm) (Nat.lt_irrefl _)
    · rcases hold q i hq with ⟨hq1, hq2⟩ | hq0
      · exact absurd (lt_of_lt_of_eq (I8 p i hp0) hq2.symm) (Nat.lt_irrefl _)
      · exact I7 i p q hp0 hq0
  · intro p i h
    rcases hold p i h with ⟨-, hi⟩ | h0
    · exact hi ▸ Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (I8 p i h0)

theorem killRoot_owned_rev {x w : Var} {Γ : OCtx} {t : OTy}
    (h : killRoot x Γ w = some (.owned t)) : Γ w = some (.owned t) := by
  unfold killRoot at h
  cases hw : Γ w with
  | none => simp [hw] at h
  | some e =>
    rw [hw] at h
    by_cases hk : entryOrigin e = some x
    · simp [hk] at h
    · simp only [hk, if_false, Option.some.injEq] at h
      subst h
      rfl

/-- A pending pop is held in exactly one place: the pending sum itself. -/
theorem holds_sub_setS_none {σ : OStore} {R : ORenv} {x : Var} {p : Place} {i : Ident}
    (h : Holds (setS σ x none) R p i) : Holds σ R p i := by
  cases p with
  | var z =>
    simp only [Holds] at h ⊢
    by_cases hz : z = x
    · rw [hz, setS_self] at h; cases h
    · rwa [setS_ne hz] at h
  | slot z =>
    simp only [Holds] at h ⊢
    by_cases hz : z = x
    · obtain ⟨len, f, j, hσz, -, -⟩ := h
      rw [hz, setS_self] at hσz; cases hσz
    · obtain ⟨len, f, j, hσz, hj, hf⟩ := h
      rw [setS_ne hz] at hσz
      exact ⟨len, f, j, hσz, hj, hf⟩
  | pend y => exact h

theorem inv_mkBuf {s : OSt} {σ : OStore} {R : ORenv} {x : Var} (I : Inv s σ R)
    (hx : s.Γ x = none) :
    Inv ⟨setE s.Γ x (some (.owned .buf)), s.nxt⟩ (setS σ x (some (.buf 0 fun _ => 0))) R := by
  have hσx : σ x = none := sigma_none I.2.1 hx
  have J := I
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  have hsub : ∀ p i, Holds (setS σ x (some (.buf 0 fun _ => 0))) R p i → Holds σ R p i := by
    intro p i h
    cases p with
    | var z =>
      simp only [Holds] at h ⊢
      by_cases hz : z = x
      · rw [hz, setS_self] at h; cases h
      · rwa [setS_ne hz] at h
    | slot z =>
      simp only [Holds] at h ⊢
      by_cases hz : z = x
      · obtain ⟨len, f, j, hσz, hj, -⟩ := h
        rw [hz, setS_self] at hσz
        simp only [Option.some.injEq, OVal.buf.injEq] at hσz
        obtain ⟨h0, -⟩ := hσz
        rw [← h0] at hj
        exact absurd hj (Nat.not_lt_zero _)
      · obtain ⟨len, f, j, hσz, hj, hf⟩ := h
        rw [setS_ne hz] at hσz
        exact ⟨len, f, j, hσz, hj, hf⟩
    | pend y => exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro z t h
    by_cases hz : z = x
    · rw [hz, setE_self] at h
      simp only [Option.some.injEq, OEntry.owned.injEq] at h
      subst h
      exact ⟨.buf 0 fun _ => 0, by rw [hz]; exact setS_self, rfl⟩
    · rw [setE_ne hz] at h
      obtain ⟨v, hv, ht⟩ := I1 z t h
      exact ⟨v, by rw [setS_ne hz]; exact hv, ht⟩
  · intro z v h
    by_cases hz : z = x
    · exact ⟨.buf, by rw [hz, setE_self]⟩
    · rw [setS_ne hz] at h
      obtain ⟨t, ht⟩ := I2 z v h
      exact ⟨t, by rw [setE_ne hz]; exact ht⟩
  · intro y m x' h
    by_cases hy : y = x
    · rw [hy, setE_self] at h; cases h
    · rw [setE_ne hy] at h
      obtain ⟨r, hR, hm, hroot, len, f, hσr, hlt⟩ := I3 y m x' h
      have hrx : r.root ≠ x := by
        rw [hroot]; exact ref_root_ne J hx h
      exact ⟨r, hR, hm, hroot, len, f, by rw [setS_ne hrx]; exact hσr, hlt⟩
  · intro y m x' h
    by_cases hy : y = x
    · rw [hy, setE_self] at h; cases h
    · rw [setE_ne hy] at h
      obtain ⟨w, hR, hw, len, f, hσ⟩ := I4 y m x' h
      have hne : x' ≠ x := sum_root_ne J hx h
      refine ⟨w, hR, fun r hr => ?_, len, f, by rw [setS_ne hne]; exact hσ⟩
      obtain ⟨hm, hroot, hok⟩ := hw r hr
      have hrx : r.root ≠ x := by rw [hroot]; exact hne
      obtain ⟨l, g, hg, hlt⟩ := hok
      exact ⟨hm, hroot, l, g, by rw [setS_ne hrx]; exact hg, hlt⟩
  · intro w
    by_cases hw : w = x
    · rw [hw, setE_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩
        have := (I5 x).2 ⟨o, ho⟩
        rw [hx] at this; cases this
    · rw [setE_ne hw]; exact I5 w
  · intro x' len f h j j' hj hj' hf
    by_cases hx' : x' = x
    · rw [hx', setS_self] at h
      simp only [Option.some.injEq, OVal.buf.injEq] at h
      obtain ⟨h0, -⟩ := h
      rw [← h0] at hj
      exact absurd hj (Nat.not_lt_zero _)
    · rw [setS_ne hx'] at h
      exact I6 x' len f h j j' hj hj' hf
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).1
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).2

theorem inv_drop {s : OSt} {σ : OStore} {R : ORenv} {x : Var} {t : OTy} (I : Inv s σ R)
    (hx : s.Γ x = some (.owned t)) :
    Inv ⟨setE (killRoot x s.Γ) x (some .gone), s.nxt⟩ (setS σ x none) R := by
  have J := I
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  have hsub := fun p i (h : Holds (setS σ x none) R p i) => holds_sub_setS_none (x := x) h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro z t' h
    by_cases hz : z = x
    · rw [hz, setE_self] at h; cases h
    · rw [setE_ne hz] at h
      obtain ⟨v, hv, ht⟩ := I1 z t' (killRoot_owned_rev h)
      exact ⟨v, by rw [setS_ne hz]; exact hv, ht⟩
  · intro z v h
    by_cases hz : z = x
    · rw [hz, setS_self] at h; cases h
    · rw [setS_ne hz] at h
      obtain ⟨t', ht'⟩ := I2 z v h
      exact ⟨t', by rw [setE_ne hz]; exact killRoot_owned ht'⟩
  · intro y m x' h
    by_cases hy : y = x
    · rw [hy, setE_self] at h; cases h
    · rw [setE_ne hy] at h
      obtain ⟨hΓy, hne⟩ := killRoot_ref h
      obtain ⟨r, hR, hm, hroot, len, f, hσr, hlt⟩ := I3 y m x' hΓy
      have hrx : r.root ≠ x := by rw [hroot]; exact hne
      exact ⟨r, hR, hm, hroot, len, f, by rw [setS_ne hrx]; exact hσr, hlt⟩
  · intro y m x' h
    by_cases hy : y = x
    · rw [hy, setE_self] at h; cases h
    · rw [setE_ne hy] at h
      obtain ⟨hΓy, hne⟩ := killRoot_sum h
      obtain ⟨w, hR, hw, len, f, hσ⟩ := I4 y m x' hΓy
      refine ⟨w, hR, fun r hr => ?_, len, f, by rw [setS_ne hne]; exact hσ⟩
      obtain ⟨hm, hroot, hok⟩ := hw r hr
      have hrx : r.root ≠ x := by rw [hroot]; exact hne
      obtain ⟨l, g, hg, hlt⟩ := hok
      exact ⟨hm, hroot, l, g, by rw [setS_ne hrx]; exact hg, hlt⟩
  · intro w
    by_cases hw : w = x
    · rw [hw, setE_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩
        have := (I5 x).2 ⟨o, ho⟩
        rw [hx] at this; cases this
    · rw [setE_ne hw, killRoot_psum]; exact I5 w
  · intro x' len f h j j' hj hj' hf
    by_cases hx' : x' = x
    · rw [hx', setS_self] at h; cases h
    · rw [setS_ne hx'] at h
      exact I6 x' len f h j j' hj hj' hf
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).1
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).2

theorem inv_elemOpt {s : OSt} {σ : OStore} {R : ORenv} {y x : Var} {m : Mode} {k len : Nat}
    {f : Nat → Ident} (I : Inv s σ R) (hy : s.Γ y = none)
    (hσx : σ x = some (.buf len f)) :
    Inv ⟨setE s.Γ y (some (.sum m x)), s.nxt⟩ σ
      (setR R y (some (.opt (if k < len then some ⟨m, x, k⟩ else none)))) := by
  have hσy : σ y = none := sigma_none I.2.1 hy
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro z t h
    by_cases hz : z = y
    · rw [hz, setE_self] at h; cases h
    · rw [setE_ne hz] at h
      exact I1 z t h
  · intro z v h
    by_cases hz : z = y
    · rw [hz, hσy] at h; cases h
    · obtain ⟨t, ht⟩ := I2 z v h
      exact ⟨t, by rw [setE_ne hz]; exact ht⟩
  · intro z m' x' h
    by_cases hz : z = y
    · rw [hz, setE_self] at h; cases h
    · rw [setE_ne hz] at h
      obtain ⟨r, hR, hm, hroot, hok⟩ := I3 z m' x' h
      exact ⟨r, by rw [setR_ne hz]; exact hR, hm, hroot, hok⟩
  · intro z m' x' h
    by_cases hz : z = y
    · rw [hz, setE_self] at h
      simp only [Option.some.injEq, OEntry.sum.injEq] at h
      obtain ⟨hm', hx'⟩ := h
      subst hm' hx'
      refine ⟨if k < len then some ⟨m, x, k⟩ else none, by rw [hz, setR_self], ?_, len, f, hσx⟩
      intro r hr
      by_cases hk : k < len
      · rw [if_pos hk] at hr
        injection hr with hr
        subst hr
        exact ⟨rfl, rfl, len, f, hσx, hk⟩
      · rw [if_neg hk] at hr
        cases hr
    · rw [setE_ne hz] at h
      obtain ⟨w, hR, hw, hbuf⟩ := I4 z m' x' h
      exact ⟨w, by rw [setR_ne hz]; exact hR, hw, hbuf⟩
  · intro z
    by_cases hz : z = y
    · rw [hz, setE_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩
        rw [setR_self] at ho
        cases ho
    · rw [setE_ne hz, setR_ne hz]; exact I5 z
  · exact I6
  · have hsub : ∀ p i, Holds σ (setR R y (some (.opt (if k < len then some ⟨m, x, k⟩ else none)))) p i →
        Holds σ R p i := by
      intro p i h
      cases p with
      | var z => exact h
      | slot z => exact h
      | pend z =>
        simp only [Holds] at h ⊢
        by_cases hz : z = y
        · rw [hz, setR_self] at h; cases h
        · rw [setR_ne hz] at h; exact h
    exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).1
  · have hsub : ∀ p i, Holds σ (setR R y (some (.opt (if k < len then some ⟨m, x, k⟩ else none)))) p i →
        Holds σ R p i := by
      intro p i h
      cases p with
      | var z => exact h
      | slot z => exact h
      | pend z =>
        simp only [Holds] at h ⊢
        by_cases hz : z = y
        · rw [hz, setR_self] at h; cases h
        · rw [setR_ne hz] at h; exact h
    exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).2

/-- A reference that is valid before a push of `i` into the buffer `x` (at its mark) is valid
after it. -/
theorem refOk_push {σ : OStore} {x y : Var} {len : Nat} {f : Nat → Ident} {i : Ident}
    (hx : σ x = some (.buf len f)) (hy : σ y = some (.obj i)) (r : ORef) (h : RefOk σ r) :
    RefOk (setS (setS σ y none) x (some (.buf (len + 1) (fun j => if j = len then i else f j)))) r := by
  obtain ⟨l, g, hg, hlt⟩ := h
  by_cases hrx : r.root = x
  · rw [hrx, hx] at hg
    simp only [Option.some.injEq, OVal.buf.injEq] at hg
    obtain ⟨hl, -⟩ := hg
    exact ⟨len + 1, _, by rw [hrx]; exact setS_self, by omega⟩
  · have hry : r.root ≠ y := by
      intro e
      rw [e, hy] at hg
      simp at hg
    exact ⟨l, g, by rw [setS_ne hrx, setS_ne hry]; exact hg, hlt⟩

theorem inv_push {s : OSt} {σ : OStore} {R : ORenv} {x y : Var} {len : Nat} {f : Nat → Ident}
    {i : Ident} (I : Inv s σ R) (hx : s.Γ x = some (.owned .buf))
    (hy : s.Γ y = some (.owned .obj)) (hσx : σ x = some (.buf len f))
    (hσy : σ y = some (.obj i)) :
    Inv ⟨setE s.Γ y (some .gone), s.nxt⟩
      (setS (setS σ y none) x (some (.buf (len + 1) (fun j => if j = len then i else f j)))) R := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [hx] at hy
    simp at hy
  have hyx : y ≠ x := fun e => hxy e.symm
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  -- the holders after the push: the new slot, and the old holders other than the moved object
  have hsubP : ∀ p k, Holds (setS (setS σ y none) x
      (some (.buf (len + 1) (fun j => if j = len then i else f j)))) R p k →
      (p = .slot x ∧ (k = i ∨ Holds σ R p k)) ∨ (p ≠ .slot x ∧ Holds σ R p k) := by
    intro p k h
    cases p with
    | var z =>
      simp only [Holds] at h
      refine Or.inr ⟨fun hc => Place.noConfusion hc, ?_⟩
      simp only [Holds]
      by_cases hzx : z = x
      · rw [hzx, setS_self] at h; cases h
      · rw [setS_ne hzx] at h
        by_cases hzy : z = y
        · rw [hzy, setS_self] at h; cases h
        · rw [setS_ne hzy] at h; exact h
    | slot z =>
      simp only [Holds] at h
      by_cases hzx : z = x
      · obtain ⟨len', g', j, hσ', hj, hg⟩ := h
        rw [hzx, setS_self] at hσ'
        simp only [Option.some.injEq, OVal.buf.injEq] at hσ'
        obtain ⟨hl, hG⟩ := hσ'
        subst hG
        subst hl
        dsimp only at hg
        rw [hzx]
        by_cases hjl : j = len
        · refine Or.inl ⟨rfl, Or.inl ?_⟩
          simp [hjl] at hg
          exact hg.symm
        · refine Or.inl ⟨rfl, Or.inr ⟨len, f, j, hσx, by omega, ?_⟩⟩
          simpa [hjl] using hg
      · rw [setS_ne hzx] at h
        obtain ⟨len', g', j, hσ', hj, hg⟩ := h
        by_cases hzy : z = y
        · rw [hzy, setS_self] at hσ'; cases hσ'
        · rw [setS_ne hzy] at hσ'
          exact Or.inr ⟨fun hc => hzx (Place.slot.inj hc), len', g', j, hσ', hj, hg⟩
    | pend z =>
      exact Or.inr ⟨fun hc => Place.noConfusion hc, h⟩
  have hyNone : ∀ k, ¬ Holds (setS (setS σ y none) x
      (some (.buf (len + 1) (fun j => if j = len then i else f j)))) R (.var y) k := by
    intro k h
    simp only [Holds] at h
    rw [setS_ne hyx, setS_self] at h
    cases h
  have hvy : Holds σ R (.var y) i := hσy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro w t h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      by_cases hwx : w = x
      · have ht : t = .buf := by
          rw [hwx, hx] at h
          simp only [Option.some.injEq, OEntry.owned.injEq] at h
          exact h.symm
        exact ⟨.buf (len + 1) (fun j => if j = len then i else f j), by rw [hwx]; exact setS_self,
          by rw [ht]; rfl⟩
      · obtain ⟨v, hv, ht⟩ := I1 w t h
        exact ⟨v, by rw [setS_ne hwx, setS_ne hw]; exact hv, ht⟩
  · intro w v h
    by_cases hwx : w = x
    · exact ⟨.buf, by rw [hwx, setE_ne hxy]; exact hx⟩
    · by_cases hwy : w = y
      · rw [hwy, setS_ne hyx, setS_self] at h; cases h
      · rw [setS_ne hwx, setS_ne hwy] at h
        obtain ⟨t, ht⟩ := I2 w v h
        exact ⟨t, by rw [setE_ne hwy]; exact ht⟩
  · intro z m' x' h
    by_cases hz : z = y
    · rw [hz, setE_self] at h; cases h
    · rw [setE_ne hz] at h
      obtain ⟨r, hR, hm, hroot, hok⟩ := I3 z m' x' h
      exact ⟨r, hR, hm, hroot, refOk_push hσx hσy r hok⟩
  · intro z m' x' h
    by_cases hz : z = y
    · rw [hz, setE_self] at h; cases h
    · rw [setE_ne hz] at h
      obtain ⟨w, hR, hw, hbuf⟩ := I4 z m' x' h
      refine ⟨w, hR, fun r hr => ?_, ?_⟩
      · obtain ⟨hm, hroot, hok⟩ := hw r hr
        exact ⟨hm, hroot, refOk_push hσx hσy r hok⟩
      · obtain ⟨len', g', hg'⟩ := hbuf
        by_cases hx' : x' = x
        · exact ⟨len + 1, _, by rw [hx']; exact setS_self⟩
        · have hy' : x' ≠ y := by
            intro e
            rw [e, hσy] at hg'
            cases hg'
          exact ⟨len', g', by rw [setS_ne hx', setS_ne hy']; exact hg'⟩
  · intro w
    by_cases hw : w = y
    · rw [hw, setE_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩
        have := (I5 y).2 ⟨o, ho⟩
        rw [hy] at this; cases this
    · rw [setE_ne hw]; exact I5 w
  · intro x' len' g' h j j' hj hj' hf
    by_cases hx' : x' = x
    · rw [hx', setS_self] at h
      simp only [Option.some.injEq, OVal.buf.injEq] at h
      obtain ⟨hl, hG⟩ := h
      subst hG
      subst hl
      dsimp only at hf
      by_cases hjl : j = len <;> by_cases hj'l : j' = len
      · omega
      · exfalso
        simp only [hjl, hj'l, if_true, if_false] at hf
        exact Place.noConfusion (I7 i (.var y) (.slot x) hvy
          ⟨len, f, j', hσx, by omega, hf.symm⟩)
      · exfalso
        simp only [hjl, hj'l, if_true, if_false] at hf
        exact Place.noConfusion (I7 i (.var y) (.slot x) hvy
          ⟨len, f, j, hσx, by omega, hf⟩)
      · simp only [hjl, hj'l, if_false] at hf
        exact I6 x len f hσx j j' (by omega) (by omega) hf
    · rw [setS_ne hx'] at h
      by_cases hy' : x' = y
      · rw [hy', setS_self] at h; cases h
      · rw [setS_ne hy'] at h
        exact I6 x' len' g' h j j' hj hj' hf
  · intro k p q hp hq
    rcases hsubP p k hp with ⟨rfl, h1 | h1⟩ | ⟨hp1, hp2⟩ <;>
      rcases hsubP q k hq with ⟨rfl, h2 | h2⟩ | ⟨hq1, hq2⟩
    · rfl
    · rfl
    · have hqy := I7 k q (.var y) hq2 (by rw [h1]; exact hσy)
      subst hqy
      exact absurd hq (hyNone k)
    · rfl
    · rfl
    · exact absurd (I7 k (.slot x) q h1 hq2).symm hq1
    · have hpy := I7 k p (.var y) hp2 (by rw [h2]; exact hσy)
      subst hpy
      exact absurd hp (hyNone k)
    · exact absurd (I7 k p (.slot x) hp2 h2) hp1
    · exact I7 k p q hp2 hq2
  · intro p k h
    rcases hsubP p k h with ⟨rfl, h1 | h1⟩ | ⟨-, h2⟩
    · rw [h1]; exact I8 (.var y) i hvy
    · exact I8 _ k h1
    · exact I8 _ k h2


/-- A match arm retires its pending value `y`: the pending value is no longer held. -/
theorem inv_retire {Γ : OCtx} {n : Nat} {σ : OStore} {R : ORenv} {y : Var}
    (I : Inv ⟨Γ, n⟩ σ R) (hy : ∀ t, Γ y ≠ some (.owned t)) :
    Inv ⟨setE Γ y (some .gone), n⟩ σ (setR R y none) := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  dsimp only at I1 I2 I3 I4 I5 I8
  have hsub : ∀ p k, Holds σ (setR R y none) p k → Holds σ R p k := by
    intro p k h
    cases p with
    | var z => exact h
    | slot z => exact h
    | pend z =>
      simp only [Holds] at h ⊢
      by_cases hz : z = y
      · rw [hz, setR_self] at h; cases h
      · rw [setR_ne hz] at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, I6, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro w t h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      exact I1 w t h
  · intro w v h
    obtain ⟨t, ht⟩ := I2 w v h
    have hw : w ≠ y := by
      rintro rfl
      exact hy t ht
    exact ⟨t, by rw [setE_ne hw]; exact ht⟩
  · intro w m x h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨r, hR, hm, hroot, hok⟩ := I3 w m x h
      exact ⟨r, by rw [setR_ne hw]; exact hR, hm, hroot, hok⟩
  · intro w m x h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨r, hR, hr⟩ := I4 w m x h
      exact ⟨r, by rw [setR_ne hw]; exact hR, hr⟩
  · intro w
    by_cases hw : w = y
    · rw [hw, setE_self, setR_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩; cases ho
    · rw [setE_ne hw, setR_ne hw]; exact I5 w
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).1
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).2

/-- Binding a reference `r` into the buffer `x` to the fresh name `z`. -/
theorem inv_bind_ref {Γ : OCtx} {n : Nat} {σ : OStore} {R : ORenv} {z : Var} {m : Mode}
    {x : Var} {r : ORef} (I : Inv ⟨Γ, n⟩ σ R) (hz : Γ z = none) (hm : r.m = m)
    (hroot : r.root = x) (hr : RefOk σ r) :
    Inv ⟨setE Γ z (some (.ref m x)), n⟩ σ (setR R z (some (.ref r))) := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  dsimp only at I1 I2 I3 I4 I5 I8
  have hσz : σ z = none := sigma_none (s := ⟨Γ, n⟩) I2 hz
  have hsub : ∀ p k, Holds σ (setR R z (some (.ref r))) p k → Holds σ R p k := by
    intro p k h
    cases p with
    | var w => exact h
    | slot w => exact h
    | pend w =>
      simp only [Holds] at h ⊢
      by_cases hw : w = z
      · rw [hw, setR_self] at h; cases h
      · rw [setR_ne hw] at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, I6, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro w t h
    by_cases hw : w = z
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      exact I1 w t h
  · intro w v h
    by_cases hw : w = z
    · rw [hw, hσz] at h; cases h
    · obtain ⟨t, ht⟩ := I2 w v h
      exact ⟨t, by rw [setE_ne hw]; exact ht⟩
  · intro w m' x' h
    by_cases hw : w = z
    · rw [hw, setE_self] at h
      simp only [Option.some.injEq, OEntry.ref.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1 h2
      exact ⟨r, by rw [hw, setR_self], hm, hroot, hr⟩
    · rw [setE_ne hw] at h
      obtain ⟨r', hR, hm', hroot', hok⟩ := I3 w m' x' h
      exact ⟨r', by rw [setR_ne hw]; exact hR, hm', hroot', hok⟩
  · intro w m' x' h
    by_cases hw : w = z
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨w', hR, hw', hbuf⟩ := I4 w m' x' h
      exact ⟨w', by rw [setR_ne hw]; exact hR, hw', hbuf⟩
  · intro w
    by_cases hw : w = z
    · rw [hw, setE_self, setR_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩; cases ho
    · rw [setE_ne hw, setR_ne hw]; exact I5 w
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).1
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).2

/-- Binding a fresh object identity `i` (held by no place) to the fresh name `z`. -/
theorem inv_bind_obj {Γ : OCtx} {n : Nat} {σ : OStore} {R : ORenv} {z : Var} {i : Ident}
    (I : Inv ⟨Γ, n⟩ σ R) (hz : Γ z = none) (hi : i < n) (hfree : ∀ p, ¬ Holds σ R p i) :
    Inv ⟨setE Γ z (some (.owned .obj)), n⟩ (setS σ z (some (.obj i))) R := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  dsimp only at I1 I2 I3 I4 I5 I8
  have hσz : σ z = none := sigma_none (s := ⟨Γ, n⟩) I2 hz
  have hsubO : ∀ p k, Holds (setS σ z (some (.obj i))) R p k →
      (p = .var z ∧ k = i) ∨ (p ≠ .var z ∧ Holds σ R p k) := by
    intro p k h
    cases p with
    | var w =>
      simp only [Holds] at h
      by_cases hw : w = z
      · rw [hw, setS_self] at h
        simp only [Option.some.injEq, OVal.obj.injEq] at h
        exact Or.inl ⟨hw ▸ rfl, h.symm⟩
      · rw [setS_ne hw] at h
        exact Or.inr ⟨fun hc => hw (Place.var.inj hc), h⟩
    | slot w =>
      simp only [Holds] at h
      by_cases hw : w = z
      · rw [hw, setS_self] at h
        obtain ⟨len, f, j, hb, -, -⟩ := h
        cases hb
      · rw [setS_ne hw] at h
        exact Or.inr ⟨fun hc => Place.noConfusion hc, h⟩
    | pend w =>
      exact Or.inr ⟨fun hc => Place.noConfusion hc, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro w t h
    by_cases hw : w = z
    · rw [hw, setE_self] at h
      simp only [Option.some.injEq, OEntry.owned.injEq] at h
      subst h
      exact ⟨.obj i, by rw [hw]; exact setS_self, rfl⟩
    · rw [setE_ne hw] at h
      obtain ⟨v, hv, ht⟩ := I1 w t h
      exact ⟨v, by rw [setS_ne hw]; exact hv, ht⟩
  · intro w v h
    by_cases hw : w = z
    · exact ⟨.obj, by rw [hw, setE_self]⟩
    · rw [setS_ne hw] at h
      obtain ⟨t, ht⟩ := I2 w v h
      exact ⟨t, by rw [setE_ne hw]; exact ht⟩
  · intro w m x h
    by_cases hw : w = z
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨r, hR, hm, hroot, hok⟩ := I3 w m x h
      have hrz : r.root ≠ z := by
        intro e
        obtain ⟨len, f, hσr, -⟩ := hok
        rw [e, hσz] at hσr
        cases hσr
      refine ⟨r, hR, hm, hroot, ?_⟩
      obtain ⟨len, f, hσr, hlt⟩ := hok
      exact ⟨len, f, by rw [setS_ne hrz]; exact hσr, hlt⟩
  · intro w m x h
    by_cases hw : w = z
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨w', hR, hw', hbuf⟩ := I4 w m x h
      have hxz : x ≠ z := by
        intro e
        rw [e, hσz] at hbuf
        obtain ⟨len, f, hb⟩ := hbuf
        cases hb
      refine ⟨w', hR, fun r hr => ?_, ?_⟩
      · obtain ⟨hm, hroot, hok⟩ := hw' r hr
        have hrz : r.root ≠ z := by rw [hroot]; exact hxz
        obtain ⟨len, f, hσr, hlt⟩ := hok
        exact ⟨hm, hroot, len, f, by rw [setS_ne hrz]; exact hσr, hlt⟩
      · obtain ⟨len, f, hb⟩ := hbuf
        exact ⟨len, f, by rw [setS_ne hxz]; exact hb⟩
  · intro w
    by_cases hw : w = z
    · rw [hw, setE_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩
        have := (I5 z).2 ⟨o, ho⟩
        rw [hz] at this; cases this
    · rw [setE_ne hw]; exact I5 w
  · intro x' len f h j j' hj hj' hf
    by_cases hx' : x' = z
    · rw [hx', setS_self] at h; cases h
    · rw [setS_ne hx'] at h
      exact I6 x' len f h j j' hj hj' hf
  · intro k p q hp hq
    rcases hsubO p k hp with ⟨rfl, h1⟩ | ⟨hp1, hp2⟩ <;>
      rcases hsubO q k hq with ⟨rfl, h2⟩ | ⟨hq1, hq2⟩
    · rfl
    · exfalso
      exact hfree q (by rw [← h1]; exact hq2)
    · exfalso
      exact hfree p (by rw [← h2]; exact hp2)
    · exact I7 k p q hp2 hq2
  · intro p k h
    rcases hsubO p k h with ⟨rfl, h1⟩ | ⟨-, h2⟩
    · rw [h1]; exact hi
    · exact I8 p k h2


/-- A pop of the buffer `x` (fill mark `len`) leaves no slot below the new mark holding the popped
identity `f (len - 1)`: the slots hold distinct identities. -/
theorem pop_slot_absurd {σ : OStore} {R : ORenv} {x : Var} {len : Nat} {f : Nat → Ident}
    {k : Ident} (I6 : ∀ x len f, σ x = some (.buf len f) → ∀ j j', j < len → j' < len →
      f j = f j' → j = j')
    (hσx : σ x = some (.buf len f)) (hk : k = f (len - 1))
    (hq : Holds (setS σ x (some (.buf (len - 1) f))) R (.slot x) k) : False := by
  simp only [Holds, setS_self, Option.some.injEq, OVal.buf.injEq] at hq
  obtain ⟨len', g, j, ⟨hl, hG⟩, hj, hg⟩ := hq
  subst hG
  subst hl
  have hj' := I6 x len f hσx j (len - 1) (by omega) (by omega) (hg.trans hk)
  omega

theorem inv_popSome {s : OSt} {σ : OStore} {R : ORenv} {x y : Var} {len : Nat} {f : Nat → Ident}
    (I : Inv s σ R) (hx : s.Γ x = some (.owned .buf)) (hy : s.Γ y = none)
    (hσx : σ x = some (.buf len f)) (hlen : len ≠ 0) :
    Inv ⟨setE (killRoot x s.Γ) y (some .psum), s.nxt⟩ (setS σ x (some (.buf (len - 1) f)))
      (setR R y (some (.popd (some (f (len - 1)))))) := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [hx] at hy
    cases hy
  have hyx : y ≠ x := fun e => hxy e.symm
  have hi0 : Holds σ R (.slot x) (f (len - 1)) := ⟨len, f, len - 1, hσx, by omega, rfl⟩
  have I6' := I
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  have hsubP : ∀ p k, Holds (setS σ x (some (.buf (len - 1) f)))
      (setR R y (some (.popd (some (f (len - 1)))))) p k →
      (p = .pend y ∧ k = f (len - 1)) ∨ (p ≠ .pend y ∧ Holds σ R p k) := by
    intro p k h
    cases p with
    | var w =>
      simp only [Holds] at h
      refine Or.inr ⟨fun hc => Place.noConfusion hc, ?_⟩
      simp only [Holds]
      by_cases hw : w = x
      · rw [hw, setS_self] at h; cases h
      · rw [setS_ne hw] at h; exact h
    | slot w =>
      simp only [Holds] at h
      by_cases hw : w = x
      · obtain ⟨len', g, j, hb, hj, hg⟩ := h
        rw [hw, setS_self] at hb
        simp only [Option.some.injEq, OVal.buf.injEq] at hb
        obtain ⟨hl, hG⟩ := hb
        subst hG
        subst hl
        refine Or.inr ⟨fun hc => Place.noConfusion hc, ?_⟩
        simp only [Holds]
        rw [hw]
        exact ⟨len, f, j, hσx, by omega, hg⟩
      · rw [setS_ne hw] at h
        obtain ⟨len', g, j, hb, hj, hg⟩ := h
        exact Or.inr ⟨fun hc => Place.noConfusion hc, len', g, j, hb, hj, hg⟩
    | pend w =>
      simp only [Holds] at h
      by_cases hw : w = y
      · rw [hw, setR_self] at h
        simp only [Option.some.injEq, RSlot.popd.injEq] at h
        exact Or.inl ⟨by rw [hw], h.symm⟩
      · rw [setR_ne hw] at h
        exact Or.inr ⟨fun hc => hw (Place.pend.inj hc), h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro w t h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      have hΓw := killRoot_owned_rev h
      by_cases hwx : w = x
      · have ht : t = .buf := by
          rw [hwx, hx] at hΓw
          simp only [Option.some.injEq, OEntry.owned.injEq] at hΓw
          exact hΓw.symm
        exact ⟨.buf (len - 1) f, by rw [hwx]; exact setS_self, by rw [ht]; rfl⟩
      · obtain ⟨v, hv, ht⟩ := I1 w t hΓw
        exact ⟨v, by rw [setS_ne hwx]; exact hv, ht⟩
  · intro w v h
    by_cases hwx : w = x
    · exact ⟨.buf, by rw [hwx, setE_ne hxy]; exact killRoot_owned hx⟩
    · rw [setS_ne hwx] at h
      obtain ⟨t, ht⟩ := I2 w v h
      have hwy : w ≠ y := by
        rintro rfl
        rw [hy] at ht
        cases ht
      exact ⟨t, by rw [setE_ne hwy]; exact killRoot_owned ht⟩
  · intro w m' x' h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨hΓw, hne⟩ := killRoot_ref h
      obtain ⟨r, hR, hm, hroot, hok⟩ := I3 w m' x' hΓw
      have hrx : r.root ≠ x := by rw [hroot]; exact hne
      refine ⟨r, by rw [setR_ne hw]; exact hR, hm, hroot, ?_⟩
      obtain ⟨len', g, hg, hlt⟩ := hok
      exact ⟨len', g, by rw [setS_ne hrx]; exact hg, hlt⟩
  · intro w m' x' h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨hΓw, hne⟩ := killRoot_sum h
      obtain ⟨w', hR, hw', hbuf⟩ := I4 w m' x' hΓw
      refine ⟨w', by rw [setR_ne hw]; exact hR, fun r hr => ?_, ?_⟩
      · obtain ⟨hm, hroot, hok⟩ := hw' r hr
        have hrx : r.root ≠ x := by rw [hroot]; exact hne
        obtain ⟨len', g, hg, hlt⟩ := hok
        exact ⟨hm, hroot, len', g, by rw [setS_ne hrx]; exact hg, hlt⟩
      · obtain ⟨len', g, hg⟩ := hbuf
        exact ⟨len', g, by rw [setS_ne hne]; exact hg⟩
  · intro w
    by_cases hw : w = y
    · rw [hw, setE_self]
      constructor
      · intro _; exact ⟨some (f (len - 1)), by rw [setR_self]⟩
      · intro _; rfl
    · rw [setE_ne hw, setR_ne hw, killRoot_psum]; exact I5 w
  · intro x' len' g h j j' hj hj' hf
    by_cases hx' : x' = x
    · rw [hx', setS_self] at h
      simp only [Option.some.injEq, OVal.buf.injEq] at h
      obtain ⟨hl, hG⟩ := h
      subst hG
      subst hl
      exact I6 x len f hσx j j' (by omega) (by omega) hf
    · rw [setS_ne hx'] at h
      exact I6 x' len' g h j j' hj hj' hf
  · intro k p q hp hq
    rcases hsubP p k hp with ⟨rfl, h1⟩ | ⟨hp1, hp2⟩ <;>
      rcases hsubP q k hq with ⟨rfl, h2⟩ | ⟨hq1, hq2⟩
    · rfl
    · exfalso
      have hqs := I7 k q (.slot x) hq2 (by rw [h1]; exact hi0)
      subst hqs
      exact pop_slot_absurd I6 hσx h1 hq
    · exfalso
      have hps := I7 k p (.slot x) hp2 (by rw [h2]; exact hi0)
      subst hps
      exact pop_slot_absurd I6 hσx h2 hp
    · exact I7 k p q hp2 hq2
  · intro p k h
    rcases hsubP p k h with ⟨rfl, h1⟩ | ⟨-, h2⟩
    · rw [h1]; exact I8 (.slot x) _ hi0
    · exact I8 p k h2

theorem inv_popNone {s : OSt} {σ : OStore} {R : ORenv} {x y : Var}
    (I : Inv s σ R) (hx : s.Γ x = some (.owned .buf)) (hy : s.Γ y = none) :
    Inv ⟨setE (killRoot x s.Γ) y (some .psum), s.nxt⟩ σ
      (setR R y (some (.popd none))) := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [hx] at hy
    cases hy
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  have hsub : ∀ p k, Holds σ (setR R y (some (.popd none))) p k → Holds σ R p k := by
    intro p k h
    cases p with
    | var w => exact h
    | slot w => exact h
    | pend w =>
      simp only [Holds] at h ⊢
      by_cases hw : w = y
      · rw [hw, setR_self] at h; cases h
      · rw [setR_ne hw] at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, I6, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro w t h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨v, hv, ht⟩ := I1 w t (killRoot_owned_rev h)
      exact ⟨v, hv, ht⟩
  · intro w v h
    obtain ⟨t, ht⟩ := I2 w v h
    by_cases hwx : w = x
    · exact ⟨.buf, by rw [hwx, setE_ne hxy]; exact killRoot_owned hx⟩
    · have hwy : w ≠ y := by
        rintro rfl
        rw [hy] at ht
        cases ht
      exact ⟨t, by rw [setE_ne hwy]; exact killRoot_owned ht⟩
  · intro w m' x' h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨hΓw, hne⟩ := killRoot_ref h
      obtain ⟨r, hR, hm, hroot, hok⟩ := I3 w m' x' hΓw
      refine ⟨r, by rw [setR_ne hw]; exact hR, hm, hroot, ?_⟩
      exact hok
  · intro w m' x' h
    by_cases hw : w = y
    · rw [hw, setE_self] at h; cases h
    · rw [setE_ne hw] at h
      obtain ⟨hΓw, hne⟩ := killRoot_sum h
      obtain ⟨w', hR, hw', hbuf⟩ := I4 w m' x' hΓw
      exact ⟨w', by rw [setR_ne hw]; exact hR, hw', hbuf⟩
  · intro w
    by_cases hw : w = y
    · rw [hw, setE_self]
      constructor
      · intro _; exact ⟨none, by rw [setR_self]⟩
      · intro _; rfl
    · rw [setE_ne hw, setR_ne hw, killRoot_psum]; exact I5 w
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).1
  · exact (uniq_of_subset I7 I8 hsub (Nat.le_refl _)).2


/-- Moving an owner `x` to the fresh name `y`: the value moves, and every holder moves with it. -/
theorem inv_move {s : OSt} {σ : OStore} {R : ORenv} {x y : Var} {t : OTy} {v : OVal}
    (I : Inv s σ R) (hx : s.Γ x = some (.owned t)) (hy : s.Γ y = none) (hσx : σ x = some v) :
    Inv ⟨setE (setE (killRoot x s.Γ) x (some .gone)) y (some (.owned t)), s.nxt⟩
      (setS (setS σ x none) y (some v)) R := by
  have ht : tyOf v = t := by
    obtain ⟨v', hv', ht'⟩ := I.1 x t hx
    rw [hσx] at hv'
    simp only [Option.some.injEq] at hv'
    subst hv'
    exact ht'
  have hxy : x ≠ y := by
    rintro rfl
    rw [hx] at hy
    cases hy
  have hyx : y ≠ x := fun e => hxy e.symm
  have hσy : σ y = none := sigma_none (s := s) I.2.1 hy
  have hold_x : ∀ k, ¬ Holds (setS (setS σ x none) y (some v)) R (.var x) k := by
    intro k h
    simp only [Holds] at h
    rw [setS_ne hxy, setS_self] at h
    cases h
  have hold_xs : ∀ k, ¬ Holds (setS (setS σ x none) y (some v)) R (.slot x) k := by
    intro k h
    simp only [Holds] at h
    obtain ⟨len, f, j, hb, -, -⟩ := h
    rw [setS_ne hxy, setS_self] at hb
    cases hb
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  have hsubM : ∀ p k, Holds (setS (setS σ x none) y (some v)) R p k →
      (p = .var y ∧ Holds σ R (.var x) k) ∨ (p = .slot y ∧ Holds σ R (.slot x) k) ∨
        (p ≠ .var y ∧ p ≠ .slot y ∧ Holds σ R p k) := by
    intro p k h
    cases p with
    | var w =>
      simp only [Holds] at h
      by_cases hwy : w = y
      · rw [hwy, setS_self] at h
        simp only [Option.some.injEq] at h
        left
        refine ⟨by rw [hwy], ?_⟩
        simp only [Holds]
        rw [hσx, h]
      · rw [setS_ne hwy] at h
        by_cases hwx : w = x
        · rw [hwx, setS_self] at h; cases h
        · rw [setS_ne hwx] at h
          right; right
          exact ⟨fun hc => hwy (Place.var.inj hc), fun hc => Place.noConfusion hc, by
            simp only [Holds]; exact h⟩
    | slot w =>
      simp only [Holds] at h
      by_cases hwy : w = y
      · rw [hwy, setS_self] at h
        obtain ⟨len', g, j, hb, hj, hg⟩ := h
        right; left
        refine ⟨by rw [hwy], ?_⟩
        simp only [Holds]
        exact ⟨len', g, j, hσx.trans hb, hj, hg⟩
      · rw [setS_ne hwy] at h
        by_cases hwx : w = x
        · rw [hwx, setS_self] at h
          obtain ⟨len', g, j, hb, -, -⟩ := h
          cases hb
        · rw [setS_ne hwx] at h
          right; right
          exact ⟨fun hc => Place.noConfusion hc, fun hc => hwy (Place.slot.inj hc), by
            simp only [Holds]; exact h⟩
    | pend w =>
      right; right
      exact ⟨fun hc => Place.noConfusion hc, fun hc => Place.noConfusion hc, h⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro w t' h
    by_cases hwy : w = y
    · rw [hwy, setE_self] at h
      simp only [Option.some.injEq, OEntry.owned.injEq] at h
      subst h
      exact ⟨v, by rw [hwy, setS_self], ht⟩
    · rw [setE_ne hwy] at h
      by_cases hwx : w = x
      · rw [hwx, setE_self] at h; cases h
      · rw [setE_ne hwx] at h
        obtain ⟨v', hv', ht'⟩ := I1 w t' (killRoot_owned_rev h)
        exact ⟨v', by rw [setS_ne hwy, setS_ne hwx]; exact hv', ht'⟩
  · intro w v' h
    by_cases hwy : w = y
    · rw [hwy, setS_self] at h
      simp only [Option.some.injEq] at h
      exact ⟨t, by rw [hwy, setE_self]⟩
    · rw [setS_ne hwy] at h
      by_cases hwx : w = x
      · rw [hwx, setS_self] at h; cases h
      · rw [setS_ne hwx] at h
        obtain ⟨t', ht'⟩ := I2 w v' h
        have hwy' : w ≠ y := hwy
        exact ⟨t', by rw [setE_ne hwy', setE_ne (fun e => hwx e)]; exact killRoot_owned ht'⟩
  · intro w m x' h
    by_cases hwy : w = y
    · rw [hwy, setE_self] at h; cases h
    · rw [setE_ne hwy] at h
      by_cases hwx : w = x
      · rw [hwx, setE_self] at h; cases h
      · rw [setE_ne hwx] at h
        obtain ⟨hΓw, hne⟩ := killRoot_ref h
        obtain ⟨r, hR, hm, hroot, hok⟩ := I3 w m x' hΓw
        have hrx : r.root ≠ x := by rw [hroot]; exact hne
        have hry : r.root ≠ y := by
          intro e
          obtain ⟨len', g, hg, -⟩ := hok
          rw [e, hσy] at hg
          cases hg
        refine ⟨r, hR, hm, hroot, ?_⟩
        obtain ⟨len', g, hg, hlt⟩ := hok
        exact ⟨len', g, by rw [setS_ne hry, setS_ne hrx]; exact hg, hlt⟩
  · intro w m x' h
    by_cases hwy : w = y
    · rw [hwy, setE_self] at h; cases h
    · rw [setE_ne hwy] at h
      by_cases hwx : w = x
      · rw [hwx, setE_self] at h; cases h
      · rw [setE_ne hwx] at h
        obtain ⟨hΓw, hne⟩ := killRoot_sum h
        obtain ⟨w', hR, hw', hbuf⟩ := I4 w m x' hΓw
        refine ⟨w', hR, fun r hr => ?_, ?_⟩
        · obtain ⟨hm, hroot, hok⟩ := hw' r hr
          have hrx : r.root ≠ x := by rw [hroot]; exact hne
          have hry : r.root ≠ y := by
            intro e
            obtain ⟨len', g, hg, -⟩ := hok
            rw [e, hσy] at hg
            cases hg
          obtain ⟨len', g, hg, hlt⟩ := hok
          exact ⟨hm, hroot, len', g, by rw [setS_ne hry, setS_ne hrx]; exact hg, hlt⟩
        · obtain ⟨len', g, hg⟩ := hbuf
          have hx'y : x' ≠ y := by
            intro e
            rw [e, hσy] at hg
            cases hg
          exact ⟨len', g, by rw [setS_ne hx'y, setS_ne hne]; exact hg⟩
  · intro w
    by_cases hwy : w = y
    · rw [hwy, setE_self]
      constructor
      · intro h; cases h
      · rintro ⟨o, ho⟩
        have := (I5 y).2 ⟨o, ho⟩
        rw [hy] at this; cases this
    · rw [setE_ne hwy]
      by_cases hwx : w = x
      · rw [hwx, setE_self]
        constructor
        · intro h; cases h
        · rintro ⟨o, ho⟩
          have := (I5 x).2 ⟨o, ho⟩
          rw [hx] at this; cases this
      · rw [setE_ne hwx, killRoot_psum]; exact I5 w
  · intro x' len' g h j j' hj hj' hf
    by_cases hyy : x' = y
    · rw [hyy, setS_self] at h
      simp only [Option.some.injEq] at h
      exact I6 x len' g (by rw [hσx, h]) j j' hj hj' hf
    · rw [setS_ne hyy] at h
      by_cases hxx : x' = x
      · rw [hxx, setS_self] at h; cases h
      · rw [setS_ne hxx] at h
        exact I6 x' len' g h j j' hj hj' hf
  · intro k p q hp hq
    rcases hsubM p k hp with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨hp1, hp2, hp3⟩ <;>
      rcases hsubM q k hq with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨hq1, hq2, hq3⟩
    · rfl
    · exact Place.noConfusion (I7 k (.var x) (.slot x) h1 h2)
    · have e := I7 k (.var x) q h1 hq3
      subst e
      exact absurd hq (hold_x k)
    · exact Place.noConfusion (I7 k (.slot x) (.var x) h1 h2)
    · rfl
    · have e := I7 k (.slot x) q h1 hq3
      subst e
      exact absurd hq (hold_xs k)
    · have e := I7 k p (.var x) hp3 h2
      subst e
      exact absurd hp (hold_x k)
    · have e := I7 k p (.slot x) hp3 h2
      subst e
      exact absurd hp (hold_xs k)
    · exact I7 k p q hp3 hq3
  · intro p k h
    rcases hsubM p k h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨-, -, h2⟩
    · exact I8 (.var x) k h1
    · exact I8 (.slot x) k h1
    · exact I8 p k h2



/-- A buffer keeps its references when only its slots change, not its length. -/
theorem refOk_update {σ : OStore} {x y : Var} {len : Nat} {f g : Nat → Ident} {i : Ident}
    (hσx : σ x = some (.buf len f)) (hσy : σ y = some (.obj i)) (r : ORef) (hr : RefOk σ r) :
    RefOk (setS (setS σ y none) x (some (.buf len g))) r := by
  obtain ⟨len0, f0, hb, hlt⟩ := hr
  by_cases hrx : r.root = x
  · rw [hrx, hσx] at hb
    simp only [Option.some.injEq, OVal.buf.injEq] at hb
    obtain ⟨hl0, -⟩ := hb
    exact ⟨len, g, by rw [hrx, setS_self], by omega⟩
  · by_cases hry : r.root = y
    · rw [hry, hσy] at hb
      cases hb
    · exact ⟨len0, f0, by rw [setS_ne hrx, setS_ne hry]; exact hb, hlt⟩

/-- Holders after an element write of `x` (fill mark `len`, slots `f`) with the object `i` of `y`. -/
theorem holds_assign {σ : OStore} {R : ORenv} {x y : Var} {len : Nat} {f : Nat → Ident}
    {i : Ident} {k : Nat} (hxy : x ≠ y) (hσx : σ x = some (.buf len f))
    (hσy : σ y = some (.obj i)) :
    ∀ p i', Holds (setS (setS σ y none) x (some (.buf len (fun j => if j = k then i else f j)))) R
        p i' →
      (p = .slot x ∧ (i' = i ∨ ∃ j, j < len ∧ j ≠ k ∧ f j = i')) ∨
        (p ≠ .slot x ∧ p ≠ .var y ∧ Holds σ R p i') := by
  have hyx : y ≠ x := fun e => hxy e.symm
  intro p i' h
  cases p with
  | var w =>
    simp only [Holds] at h
    by_cases hwx : w = x
    · rw [hwx, setS_self] at h
      cases h
    · by_cases hwy : w = y
      · rw [hwy, setS_ne hyx, setS_self] at h
        cases h
      · rw [setS_ne hwx, setS_ne hwy] at h
        exact Or.inr ⟨fun hc => Place.noConfusion hc, fun hc => hwy (Place.var.inj hc),
          by simp only [Holds]; exact h⟩
  | slot w =>
    simp only [Holds] at h
    by_cases hwx : w = x
    · rw [hwx, setS_self] at h
      obtain ⟨len', g, j, hb, hj, hg⟩ := h
      simp only [Option.some.injEq, OVal.buf.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hg' : (if j = k then i else f j) = i' := hg
      by_cases hjk : j = k
      · rw [if_pos hjk] at hg'
        exact Or.inl ⟨by rw [hwx], Or.inl hg'.symm⟩
      · rw [if_neg hjk] at hg'
        exact Or.inl ⟨by rw [hwx], Or.inr ⟨j, hj, hjk, hg'⟩⟩
    · by_cases hwy : w = y
      · obtain ⟨len', g, j, hb, -, -⟩ := h
        rw [setS_ne hwx, hwy, setS_self] at hb
        cases hb
      · obtain ⟨len', g, j, hb, hj, hg⟩ := h
        rw [setS_ne hwx, setS_ne hwy] at hb
        exact Or.inr ⟨fun hc => hwx (Place.slot.inj hc), fun hc => Place.noConfusion hc,
          len', g, j, hb, hj, hg⟩
  | pend w =>
    simp only [Holds] at h
    exact Or.inr ⟨fun hc => Place.noConfusion hc, fun hc => Place.noConfusion hc, h⟩

theorem inv_assign {s : OSt} {σ : OStore} {R : ORenv} {x y : Var} {len : Nat} {f : Nat → Ident}
    {i : Ident} {k : Nat}
    (I : Inv s σ R) (hy : s.Γ y = some (.owned .obj)) (hσx : σ x = some (.buf len f))
    (hσy : σ y = some (.obj i)) :
    Inv ⟨setE s.Γ y (some .gone), s.nxt⟩
      (setS (setS σ y none) x (some (.buf len (fun j => if j = k then i else f j)))) R := by
  obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8⟩ := I
  have hxy : x ≠ y := by
    rintro rfl
    rw [hσy] at hσx
    cases hσx
  have hyH : Holds σ R (.var y) i := by simp only [Holds]; exact hσy
  have hA := holds_assign (R := R) (k := k) hxy hσx hσy
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try dsimp only)
  · intro w t h
    by_cases hwy : w = y
    · rw [hwy, setE_self] at h
      cases h
    · rw [setE_ne hwy] at h
      by_cases hwx : w = x
      · rw [hwx] at h
        have ht : t = .buf := by
          obtain ⟨v, hv, ht'⟩ := I1 x t h
          rw [hσx] at hv
          simp only [Option.some.injEq] at hv
          subst hv
          exact ht'.symm
        exact ⟨.buf len (fun j => if j = k then i else f j), by rw [hwx, setS_self], by rw [ht]; rfl⟩
      · obtain ⟨v, hv, ht⟩ := I1 w t h
        exact ⟨v, by rw [setS_ne hwx, setS_ne hwy]; exact hv, ht⟩
  · intro w v h
    by_cases hwx : w = x
    · obtain ⟨t, ht⟩ := I2 x _ hσx
      exact ⟨t, by rw [hwx, setE_ne hxy]; exact ht⟩
    · rw [setS_ne hwx] at h
      by_cases hwy : w = y
      · rw [hwy, setS_self] at h
        cases h
      · rw [setS_ne hwy] at h
        obtain ⟨t, ht⟩ := I2 w v h
        exact ⟨t, by rw [setE_ne hwy]; exact ht⟩
  · intro w m' x' h
    by_cases hwy : w = y
    · rw [hwy, setE_self] at h
      cases h
    · rw [setE_ne hwy] at h
      obtain ⟨r, hR, hm, hroot, hok⟩ := I3 w m' x' h
      exact ⟨r, hR, hm, hroot, refOk_update hσx hσy r hok⟩
  · intro w m' x' h
    by_cases hwy : w = y
    · rw [hwy, setE_self] at h
      cases h
    · rw [setE_ne hwy] at h
      obtain ⟨w', hR, hw', hbuf⟩ := I4 w m' x' h
      refine ⟨w', hR, fun r hr => ⟨(hw' r hr).1, (hw' r hr).2.1,
        refOk_update hσx hσy r (hw' r hr).2.2⟩, ?_⟩
      obtain ⟨len', f', hb⟩ := hbuf
      by_cases hx'x : x' = x
      · exact ⟨len, fun j => if j = k then i else f j, by rw [hx'x, setS_self]⟩
      · have hx'y : x' ≠ y := by
          rintro rfl
          rw [hσy] at hb
          cases hb
        exact ⟨len', f', by rw [setS_ne hx'x, setS_ne hx'y]; exact hb⟩
  · intro w
    by_cases hwy : w = y
    · rw [hwy, setE_self]
      constructor
      · intro h
        cases h
      · rintro ⟨o, ho⟩
        have := (I5 y).2 ⟨o, ho⟩
        rw [hy] at this
        cases this
    · rw [setE_ne hwy]
      exact I5 w
  · intro x' len' g' h j j' hj hj' hf
    by_cases hx'x : x' = x
    · rw [hx'x, setS_self] at h
      simp only [Option.some.injEq, OVal.buf.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hf' : (if j = k then i else f j) = (if j' = k then i else f j') := hf
      by_cases hjk : j = k <;> by_cases hj'k : j' = k
      · rw [hjk, hj'k]
      · rw [if_pos hjk, if_neg hj'k] at hf'
        exact absurd (I7 i (.var y) (.slot x) hyH ⟨len, f, j', hσx, hj', hf'.symm⟩)
          (fun e => Place.noConfusion e)
      · rw [if_neg hjk, if_pos hj'k] at hf'
        exact absurd (I7 i (.var y) (.slot x) hyH ⟨len, f, j, hσx, hj, hf'⟩)
          (fun e => Place.noConfusion e)
      · rw [if_neg hjk, if_neg hj'k] at hf'
        exact I6 x len f hσx j j' hj hj' hf'
    · rw [setS_ne hx'x] at h
      by_cases hx'y : x' = y
      · rw [hx'y, setS_self] at h
        cases h
      · rw [setS_ne hx'y] at h
        exact I6 x' len' g' h j j' hj hj' hf
  · intro i' p q hp hq
    rcases hA p i' hp with ⟨rfl, hc⟩ | ⟨hp1, hp2, hp3⟩ <;>
      rcases hA q i' hq with ⟨rfl, hc'⟩ | ⟨hq1, hq2, hq3⟩
    · rfl
    · rcases hc with hc | ⟨j, hj, hjk, hfj⟩
      · rw [hc] at hq3
        exact absurd (I7 i (.var y) q hyH hq3).symm hq2
      · exact absurd (I7 i' (.slot x) q ⟨len, f, j, hσx, hj, hfj⟩ hq3).symm hq1
    · rcases hc' with hc' | ⟨j, hj, hjk, hfj⟩
      · rw [hc'] at hp3
        exact absurd (I7 i (.var y) p hyH hp3).symm hp2
      · exact absurd (I7 i' (.slot x) p ⟨len, f, j, hσx, hj, hfj⟩ hp3).symm hp1
    · exact I7 i' p q hp3 hq3
  · intro p i' h
    rcases hA p i' h with ⟨rfl, hc⟩ | ⟨-, -, h2⟩
    · rcases hc with hc | ⟨j, hj, hjk, hfj⟩
      · rw [hc]
        exact I8 (.var y) i hyH
      · exact I8 (.slot x) i' ⟨len, f, j, hσx, hj, hfj⟩
    · exact I8 p i' h2

/-- Replacing the element `k` of `x` by the object of `y`, the old element moves to the fresh `z`. -/
theorem inv_replace {s : OSt} {σ : OStore} {R : ORenv} {x y z : Var} {len : Nat} {f : Nat → Ident}
    {i : Ident} {k : Nat}
    (I : Inv s σ R) (hy : s.Γ y = some (.owned .obj)) (hz : s.Γ z = none)
    (hσx : σ x = some (.buf len f)) (hσy : σ y = some (.obj i)) (hk : k < len) :
    Inv ⟨setE (setE s.Γ y (some .gone)) z (some (.owned .obj)), s.nxt⟩
      (setS (setS (setS σ y none) x (some (.buf len (fun j => if j = k then i else f j))))
        z (some (.obj (f k)))) R := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [hσy] at hσx
    cases hσx
  have hzy : z ≠ y := by
    rintro rfl
    rw [hy] at hz
    cases hz
  have J := inv_assign (k := k) I hy hσx hσy
  have hz' : (setE s.Γ y (some .gone)) z = none := by rw [setE_ne hzy]; exact hz
  have hyH : Holds σ R (.var y) i := by simp only [Holds]; exact hσy
  have hslot : Holds σ R (.slot x) (f k) := ⟨len, f, k, hσx, hk, rfl⟩
  have hfree : ∀ p, ¬ Holds (setS (setS σ y none) x (some (.buf len (fun j => if j = k then i else f j)))) R p (f k) := by
    intro p h
    rcases holds_assign (k := k) hxy hσx hσy p (f k) h with ⟨rfl, hc⟩ | ⟨hp1, -, h2⟩
    · rcases hc with hc | ⟨j, hj, hjk, hfj⟩
      · exact Place.noConfusion (I.2.2.2.2.2.2.1 i (.var y) (.slot x) hyH
          ⟨len, f, k, hσx, hk, hc⟩)
      · exact hjk (I.2.2.2.2.2.1 x len f hσx j k hj hk hfj)
    · exact hp1 (I.2.2.2.2.2.2.1 (f k) p (.slot x) h2 hslot)
  have hi : f k < s.nxt := I.2.2.2.2.2.2.2 (.slot x) (f k) hslot
  exact inv_bind_obj J hz' hi hfree

theorem obj_of_owned {s : OSt} {σ : OStore} {R : ORenv} {y : Var} (I : Inv s σ R)
    (hy : s.Γ y = some (.owned .obj)) : ∃ i, σ y = some (.obj i) := by
  obtain ⟨v, hv, ht⟩ := I.1 y .obj hy
  cases v with
  | obj i => exact ⟨i, hv⟩
  | buf len f => simp [tyOf] at ht

theorem buf_of_owned {s : OSt} {σ : OStore} {R : ORenv} {x : Var} (I : Inv s σ R)
    (hx : s.Γ x = some (.owned .buf)) : ∃ len f, σ x = some (.buf len f) := by
  obtain ⟨v, hv, ht⟩ := I.1 x .buf hx
  cases v with
  | obj i => simp [tyOf] at ht
  | buf len f => exact ⟨len, f, hv⟩

theorem inv_congr {t u : OSt} {σ : OStore} {R : ORenv} (hΓ : t.Γ = u.Γ) (hn : t.nxt = u.nxt)
    (I : Inv u σ R) : Inv t σ R := by
  cases t
  cases u
  dsimp only at hΓ hn
  subst hΓ
  subst hn
  exact I

theorem holds_setR_none {σ : OStore} {R : ORenv} {y : Var} {i : Ident} (p : Place)
    (h : Holds σ (setR R y none) p i) : p ≠ .pend y ∧ Holds σ R p i := by
  cases p with
  | var w => exact ⟨fun hc => Place.noConfusion hc, h⟩
  | slot w => exact ⟨fun hc => Place.noConfusion hc, h⟩
  | pend w =>
    simp only [Holds] at h
    by_cases hw : w = y
    · rw [hw, setR_self] at h
      cases h
    · rw [setR_ne hw] at h
      exact ⟨fun hc => hw (Place.pend.inj hc), by simp only [Holds]; exact h⟩

/-- Soundness of the owned-element model: every typed command runs from any store related to its
context, and ends in a store related to its output context. -/
theorem owned_sound {s s' : OSt} {c : OCmd} (h : Typ s c s') :
    ∀ {σ : OStore} {R : ORenv}, Inv s σ R →
      ∃ σ' R', bev c σ R s.nxt = some (σ', R', s'.nxt) ∧ Inv s' σ' R' := by
  induction h with
  | skip s =>
    intro σ R I
    exact ⟨σ, R, rfl, I⟩
  | seq h1 hat h2 ih1 ih2 =>
    intro σ R I
    obtain ⟨σ1, R1, e1, I1⟩ := ih1 I
    obtain ⟨σ2, R2, e2, I2⟩ := ih2 I1
    exact ⟨σ2, R2, by rw [bev, e1]; exact e2, I2⟩
  | mkObj hx =>
    intro σ R I
    exact ⟨_, R, rfl, inv_mkObj I hx⟩
  | mkBuf hx =>
    intro σ R I
    exact ⟨_, R, rfl, inv_mkBuf I hx⟩
  | push hx hy =>
    intro σ R I
    obtain ⟨len, f, hσx⟩ := buf_of_owned I hx
    obtain ⟨i, hσy⟩ := obj_of_owned I hy
    exact ⟨_, R, by simp [bev, hσx, hσy], inv_push I hx hy hσx hσy⟩
  | @elemOpt s y m x k hy hx =>
    intro σ R I
    obtain ⟨len, f, hσx⟩ := buf_of_owned I hx
    exact ⟨σ, setR R y (some (.opt (if k < len then some ⟨m, x, k⟩ else none))),
      by simp [bev, hσx], inv_elemOpt I hy hσx⟩
  | @matchOpt s s₁ s₂ y z c₁ c₂ m x hy hz h1 h2 hsame hs2 hn hz1 hz2 ih1 ih2 =>
    intro σ R I
    have hzy : z ≠ y := by
      rintro rfl
      rw [hy] at hz
      cases hz
    have hy' : ∀ t, s.Γ y ≠ some (.owned t) := by
      intro t h
      rw [hy] at h
      cases h
    have hzz : (setE s.Γ y (some .gone)) z = none := by rw [setE_ne hzy]; exact hz
    obtain ⟨w, hRy, hw, -⟩ := I.2.2.2.1 y m x hy
    cases w with
    | none =>
      have J := inv_retire I hy'
      obtain ⟨σ2, R2, e2, I2⟩ := ih2 J
      refine ⟨σ2, R2, ?_, ?_⟩
      · rw [bev, hRy]
        rw [← hn] at e2
        exact e2
      · exact inv_congr (t := ⟨setE s₁.Γ z none, s₁.nxt⟩) (u := s₂)
          (funext fun w => by
            show setE s₁.Γ z none w = s₂.Γ w
            by_cases hwz : w = z
            · rw [hwz, setE_self, hs2]
            · rw [setE_ne hwz]; exact hsame w hwz)
          hn I2
    | some r =>
      obtain ⟨hrm, hrroot, hrok⟩ := hw r rfl
      have J1 := inv_retire I hy'
      have J2 := inv_bind_ref J1 hzz hrm hrroot hrok
      obtain ⟨σ1, R1, e1, I1⟩ := ih1 J2
      refine ⟨σ1, R1, ?_, inv_clear I1 hz1 hz2⟩
      rw [bev, hRy]
      exact e1
  | @matchPop s s₁ s₂ y z c₁ c₂ hy hz h1 h2 hsame hs2 hn hz1 hz2 ih1 ih2 =>
    intro σ R I
    have hzy : z ≠ y := by
      rintro rfl
      rw [hy] at hz
      cases hz
    have hy' : ∀ t, s.Γ y ≠ some (.owned t) := by
      intro t h
      rw [hy] at h
      cases h
    have hzz : (setE s.Γ y (some .gone)) z = none := by rw [setE_ne hzy]; exact hz
    obtain ⟨o, hRy⟩ := (I.2.2.2.2.1 y).1 hy
    cases o with
    | none =>
      have J := inv_retire I hy'
      obtain ⟨σ2, R2, e2, I2⟩ := ih2 J
      refine ⟨σ2, R2, ?_, ?_⟩
      · rw [bev, hRy]
        rw [← hn] at e2
        exact e2
      · exact inv_congr (t := ⟨setE s₁.Γ z none, s₁.nxt⟩) (u := s₂)
          (funext fun w => by
            show setE s₁.Γ z none w = s₂.Γ w
            by_cases hwz : w = z
            · rw [hwz, setE_self, hs2]
            · rw [setE_ne hwz]; exact hsame w hwz)
          hn I2
    | some i =>
      have hpend : Holds σ R (.pend y) i := by simp only [Holds]; exact hRy
      have hi : i < s.nxt := I.2.2.2.2.2.2.2 (.pend y) i hpend
      have J1 := inv_retire I hy'
      have hfree : ∀ p, ¬ Holds σ (setR R y none) p i := by
        intro p hp
        obtain ⟨hne, hp'⟩ := holds_setR_none p hp
        exact hne (I.2.2.2.2.2.2.1 i p (.pend y) hp' hpend)
      have J2 := inv_bind_obj J1 hzz hi hfree
      obtain ⟨σ1, R1, e1, I1⟩ := ih1 J2
      refine ⟨σ1, R1, ?_, inv_clear I1 hz1 hz2⟩
      rw [bev, hRy]
      exact e1
  | @popOpt s y x hy hx =>
    intro σ R I
    obtain ⟨len, f, hσx⟩ := buf_of_owned I hx
    by_cases hlen : len = 0
    · exact ⟨σ, setR R y (some (.popd none)), by simp [bev, hσx, hlen], inv_popNone I hx hy⟩
    · exact ⟨setS σ x (some (.buf (len - 1) f)),
        setR R y (some (.popd (some (f (len - 1))))), by simp [bev, hσx, hlen],
        inv_popSome I hx hy hσx hlen⟩
  | replace hr hy hz =>
    intro σ R I
    obtain ⟨⟨m', rt, k⟩, hR, hm, hroot, hok⟩ := I.2.2.1 _ _ _ hr
    obtain ⟨len, f, hσr, hk⟩ := hok
    have hm' : m' = .edit := hm
    have hroot' : rt = _ := hroot
    subst hm'
    obtain ⟨i, hσy⟩ := obj_of_owned I hy
    exact ⟨_, R, by simp [bev, hR, hσr, hσy, hk], inv_replace I hy hz hσr hσy hk⟩
  | assign hr hy =>
    intro σ R I
    obtain ⟨⟨m', rt, k⟩, hR, hm, hroot, hok⟩ := I.2.2.1 _ _ _ hr
    obtain ⟨len, f, hσr, hk⟩ := hok
    have hm' : m' = .edit := hm
    subst hm'
    obtain ⟨i, hσy⟩ := obj_of_owned I hy
    exact ⟨_, R, by simp [bev, hR, hσr, hσy, hk], inv_assign (k := k) I hy hσr hσy⟩
  | move hx hy =>
    intro σ R I
    obtain ⟨v, hσx, -⟩ := I.1 _ _ hx
    exact ⟨_, R, by simp [bev, hσx], inv_move I hx hy hσx⟩
  | drop hx =>
    intro σ R I
    obtain ⟨v, hσx, -⟩ := I.1 _ _ hx
    exact ⟨_, R, by simp [bev, hσx], inv_drop I hx⟩

end Iona.BufOwned
