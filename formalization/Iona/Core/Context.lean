import Iona.Core.Syntax
import Iona.Store.Typing

/-!
Static contexts and their invalidation: boolean path tests, the kill rules
`killW` and `killC`, `consumeVar`, and the lemmas relating them to contexts.
-/

namespace Iona

/-- Boolean prefix test on step lists. -/
def stepsPre : List Step → List Step → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: s, y :: t => decide (x = y) && stepsPre s t

theorem stepsPre_iff : ∀ (s t : List Step), stepsPre s t = true ↔ ∃ r, t = s ++ r
  | [], t => by simp [stepsPre]
  | x :: s, [] => by simp [stepsPre]
  | x :: s, y :: t => by
    simp only [stepsPre, Bool.and_eq_true, decide_eq_true_eq, stepsPre_iff s t]
    constructor
    · rintro ⟨rfl, r, rfl⟩
      exact ⟨r, rfl⟩
    · rintro ⟨r, h⟩
      simp only [List.cons.injEq, List.cons_append] at h
      exact ⟨h.1.symm, r, h.2⟩

/-- Boolean form of `Path.Prefix`. -/
def pref (p q : Path) : Bool := decide (p.root = q.root) && stepsPre p.steps q.steps

theorem pref_iff (p q : Path) : pref p q = true ↔ Path.Prefix p q := by
  simp [pref, Path.Prefix, stepsPre_iff]

/-- Boolean form of `Path.StrictPrefix`. -/
def strictB (p q : Path) : Bool := pref p q && decide (p.steps.length < q.steps.length)

theorem strictB_iff (p q : Path) : strictB p q = true ↔ Path.StrictPrefix p q := by
  simp [strictB, Path.StrictPrefix, pref_iff]

/-- Boolean form of `Path.Comparable`. -/
def compB (p q : Path) : Bool := pref p q || pref q p

theorem compB_iff (p q : Path) : compB p q = true ↔ Path.Comparable p q := by
  simp [compB, Path.Comparable, pref_iff]

/-- A step list made only of product projections. -/
def plainS : List Step → Bool
  | [] => true
  | .fst :: s => plainS s
  | .snd :: s => plainS s
  | _ :: _ => false

/-- Product-only step lists are made of projections. -/
theorem plainS_mem : ∀ (s : List Step), plainS s = true → ∀ x ∈ s, x = .fst ∨ x = .snd
  | [], _, x, hx => by simp at hx
  | y :: s, h, x, hx => by
    cases y with
    | fst =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact plainS_mem s (by simpa [plainS] using h) x hx'
    | snd =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact Or.inr rfl
      · exact plainS_mem s (by simpa [plainS] using h) x hx'
    | inl => simp [plainS] at h
    | inr => simp [plainS] at h

/-- A context binds each variable to an owned value, a reference, or nothing. -/
def setC (Γ : Ctx) (x : Var) (e : Option Entry) : Ctx := fun z => if z = x then e else Γ z

/-- Static invalidation for a write at `p`: references strictly inside `p` die. -/
def killW (p : Path) (Γ : Ctx) : Ctx := fun z =>
  match Γ z with
  | some (.ref _ ps _) => if ps.any (strictB p) then some .gone else Γ z
  | _ => Γ z

/-- Static invalidation for a consume at `p`: references comparable with `p` die. -/
def killC (p : Path) (Γ : Ctx) : Ctx := fun z =>
  match Γ z with
  | some (.ref _ ps _) => if ps.any (compB p) then some .gone else Γ z
  | _ => Γ z

/-- A write-kill function: given the written path, the type written there and a context, the
context after the write. Closed programs use `killWT`; callee bodies use `killA`. -/
abbrev Kill := Path → Ty → Ctx → Ctx

/-- The closed-program write kill: `killW`, which ignores the written type. -/
def killWT : Kill := fun p _ Γ => killW p Γ

/-- Consume the owner in variable `y`, killing every reference into it. -/
def consumeVar (Γ : Ctx) (y : Var) : Ctx := killC ⟨y, []⟩ (setC Γ y (some .gone))

/-- The store typing induced by a context: exactly the owned variables. -/
def storeTyOf (Γ : Ctx) : StoreTy := fun z =>
  match Γ z with
  | some (.owned τ) => some τ
  | _ => none

/-- Update the runtime reference environment at one variable. -/
def setR (R : RefEnv) (x : Var) (e : Option (Mode × Path)) : RefEnv :=
  fun z => if z = x then e else R z

theorem setC_self (Γ : Ctx) (x : Var) (e : Option Entry) : setC Γ x e x = e := by
  simp [setC]

theorem setC_ne (Γ : Ctx) {x z : Var} (e : Option Entry) (h : z ≠ x) :
    setC Γ x e z = Γ z := by
  simp [setC, h]

theorem killC_nonref (p : Path) (Γ : Ctx) (z : Var)
    (h : ∀ m ps τ, Γ z ≠ some (.ref m ps τ)) : killC p Γ z = Γ z := by
  unfold killC
  cases hz : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m ps τ => exact absurd hz (h m ps τ)

theorem killW_nonref (p : Path) (Γ : Ctx) (z : Var)
    (h : ∀ m ps τ, Γ z ≠ some (.ref m ps τ)) : killW p Γ z = Γ z := by
  unfold killW
  cases hz : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m ps τ => exact absurd hz (h m ps τ)

theorem storeTyOf_killC (p : Path) (Γ : Ctx) : storeTyOf (killC p Γ) = storeTyOf Γ := by
  funext z
  unfold storeTyOf killC
  cases hz : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m ps τ => by_cases hc : ps.any (compB p) = true <;> simp [hc]

theorem storeTyOf_killW (p : Path) (Γ : Ctx) : storeTyOf (killW p Γ) = storeTyOf Γ := by
  funext z
  unfold storeTyOf killW
  cases hz : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m ps τ => by_cases hc : ps.any (strictB p) = true <;> simp [hc]

theorem killC_or (p : Path) (Γ : Ctx) (z : Var) :
    killC p Γ z = Γ z ∨ killC p Γ z = some .gone := by
  unfold killC
  cases hz : Γ z with
  | none => left; rfl
  | some e =>
    cases e with
    | owned τ => left; rfl
    | gone => left; rfl
    | ref m ps τ => by_cases hc : ps.any (compB p) = true <;> simp [hc]

theorem consumeVar_ne_eq (Γ : Ctx) (y z : Var) (h : z ≠ y) :
    consumeVar Γ y z = killC ⟨y, []⟩ Γ z := by
  unfold consumeVar killC
  rw [setC_ne _ _ h]

theorem consumeVar_ne_or (Γ : Ctx) (y z : Var) (h : z ≠ y) :
    consumeVar Γ y z = Γ z ∨ consumeVar Γ y z = some .gone := by
  rw [consumeVar_ne_eq _ _ _ h]
  exact killC_or _ _ _

theorem consumeVar_self (Γ : Ctx) (y : Var) : consumeVar Γ y y = some .gone := by
  unfold consumeVar killC
  simp [setC_self]

theorem consumeVar_of_nonref (Γ : Ctx) (y x : Var) (h : x ≠ y)
    (hx : ∀ m ps τ, Γ x ≠ some (.ref m ps τ)) : consumeVar Γ y x = Γ x := by
  rw [consumeVar_ne_eq _ _ _ h]
  exact killC_nonref _ _ _ hx

theorem consumeVar_ref (Γ : Ctx) (y z : Var) (m : Mode) (ps : List Path) (τ : Ty) (h : z ≠ y)
    (hz : Γ z = some (.ref m ps τ)) :
    consumeVar Γ y z = if ps.any (compB ⟨y, []⟩) = true then some .gone
      else some (.ref m ps τ) := by
  rw [consumeVar_ne_eq _ _ _ h]
  unfold killC
  simp [hz]

theorem storeTyOf_consumeVar_ne (Γ : Ctx) (y z : Var) (h : z ≠ y) :
    storeTyOf (consumeVar Γ y) z = storeTyOf Γ z := by
  have h1 : storeTyOf (consumeVar Γ y) = storeTyOf (setC Γ y (some .gone)) :=
    storeTyOf_killC _ _
  rw [h1]
  simp [storeTyOf, setC, h]

theorem storeTyOf_consumeVar_self (Γ : Ctx) (y : Var) :
    storeTyOf (consumeVar Γ y) y = none := by
  simp [storeTyOf, consumeVar_self]

theorem pathTy_congr {T T' : StoreTy} {q : Path} (h : T q.root = T' q.root) :
    pathTy T q = pathTy T' q := by
  unfold pathTy
  rw [h]

theorem setSlot_ne (σ : Store) (x z : Var) (o : Option Val) (h : z ≠ x) :
    setSlot σ x o z = σ z := by
  simp [setSlot, h]

theorem resolve_setSlot_ne (σ : Store) (x : Var) (o : Option Val) (q : Path) (h : q.root ≠ x) :
    resolve (setSlot σ x o) q = resolve σ q := by
  unfold resolve
  rw [setSlot_ne _ _ _ _ h]

theorem killW_or (p : Path) (Γ : Ctx) (z : Var) :
    killW p Γ z = Γ z ∨ killW p Γ z = some .gone := by
  unfold killW
  cases hz : Γ z with
  | none => left; rfl
  | some e =>
    cases e with
    | owned τ => left; rfl
    | gone => left; rfl
    | ref m ps τ => by_cases hc : ps.any (strictB p) = true <;> simp [hc]

theorem storeTy_setC_ref (Γ : Ctx) (r : Var) (m : Mode) (ps : List Path) (τ : Ty) (hr : Γ r = none) :
    storeTyOf (setC Γ r (some (.ref m ps τ))) = storeTyOf Γ := by
  funext z
  by_cases hz : z = r
  · rw [hz]; simp [storeTyOf, setC, hr]
  · simp [storeTyOf, setC, hz]

theorem setR_self (R : RefEnv) (x : Var) (e : Option (Mode × Path)) : setR R x e x = e := by
  simp [setR]

theorem setR_ne (R : RefEnv) (x z : Var) (e : Option (Mode × Path)) (h : z ≠ x) :
    setR R x e z = R z := by
  simp [setR, h]

theorem ne_of_some_none {Γ : Ctx} {z x : Var} {e : Entry} (hz : Γ z = some e)
    (hx : Γ x = none) : z ≠ x := by
  intro h
  rw [h, hx] at hz
  cases hz

theorem consumeVar_or (Γ : Ctx) (y z : Var) :
    consumeVar Γ y z = Γ z ∨ consumeVar Γ y z = some .gone := by
  by_cases h : z = y
  · rw [h]
    right
    exact consumeVar_self Γ y
  · exact consumeVar_ne_or Γ y z h

/-- A context entry that changes only to a non-owned entry stays non-owned. -/
theorem keeps_of_or {Δ Δ' : Ctx} {z : Var} {e : Entry}
    (h : Δ' z = Δ z ∨ Δ' z = some .gone) (hΔ : Δ z = some e) (hn : ∀ τ, e ≠ .owned τ) :
    ∃ e', Δ' z = some e' ∧ ∀ τ, e' ≠ .owned τ := by
  rcases h with h | h
  · exact ⟨e, h.trans hΔ, hn⟩
  · exact ⟨.gone, h, fun τ e' => by cases e'⟩

theorem consumeVar_keeps (Γ : Ctx) (y z : Var) {e : Entry} (hz : Γ z = some e)
    (hn : ∀ τ, e ≠ .owned τ) : ∃ e', consumeVar Γ y z = some e' ∧ ∀ τ, e' ≠ .owned τ :=
  keeps_of_or (consumeVar_or Γ y z) hz hn

theorem ne_of_none_owned {Γ : Ctx} {x y : Var} {τ : Ty} (hx : Γ x = none)
    (hy : Γ y = some (.owned τ)) : x ≠ y := by
  intro e
  rw [e, hy] at hx
  cases hx

theorem ne_of_owned_none {Γ : Ctx} {x y : Var} {τ : Ty} (hx : Γ x = some (.owned τ))
    (hy : Γ y = none) : x ≠ y := by
  intro e
  rw [e, hy] at hx
  cases hx

theorem nonref_of_none {Γ : Ctx} {x : Var} (hx : Γ x = none) :
    ∀ m ps τ, Γ x ≠ some (.ref m ps τ) := fun m ps τ e => by
  rw [hx] at e
  cases e

end Iona
