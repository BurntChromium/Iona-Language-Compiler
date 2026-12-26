import Iona.Core.Context

/-!
The join of control flow. A branch point (`case`, `matchRef`) has one result context `Γ'` that
must be reachable from each arm's context `Γi` by keeping an entry or ending a non-owned one:
an owned entry must agree exactly across the arms, and a reference that the arms disagree on
keeps the origins of all of them, so the joined reference may be any of its origins. An entry may
also end where the arms are not owned. `Γ'` is a premise of the typing rule, not a computed value.
-/

namespace Iona

/-- One entry of a join: the joined entry `e` is the arm's entry `e₁`, or it is `gone` where the
arm's entry is not owned, or it is a reference of the same mode and type whose origins include
every origin of the arm's reference: the joined reference may be any of its origins. -/
def BelowE (e e₁ : Option Entry) : Prop :=
  e = e₁ ∨ (e = some .gone ∧ ∀ τ, e₁ ≠ some (.owned τ)) ∨
    ∃ m ps ps₁ τ, e = some (.ref m ps τ) ∧ e₁ = some (.ref m ps₁ τ) ∧ ∀ p ∈ ps₁, p ∈ ps

/-- `Γ'` is below the arm context `Γ`: every entry of `Γ'` is the entry of `Γ`, or ends a
non-owned entry of `Γ`. -/
def Below (Γ' Γ : Ctx) : Prop := ∀ x, BelowE (Γ' x) (Γ x)

theorem below_refl (Γ : Ctx) : Below Γ Γ := fun _ => Or.inl rfl

/-- Ending a non-owned entry is below its context. -/
theorem below_end {Γ : Ctx} {y : Var} (hy : ∀ τ, Γ y ≠ some (.owned τ)) :
    Below (setC Γ y (some .gone)) Γ := by
  intro x
  by_cases hx : x = y
  · subst hx
    exact Or.inr (Or.inl ⟨by rw [setC_self], hy⟩)
  · rw [setC_ne _ _ hx]
    exact Or.inl rfl

theorem below_none {Γ' Γ : Ctx} (hb : Below Γ' Γ) {x : Var} (h : Γ' x = none) : Γ x = none := by
  rcases hb x with h1 | ⟨h1, -⟩ | ⟨m, ps, ps₁, τ, h1, -⟩
  · rw [← h1]
    exact h
  · rw [h1] at h
    cases h
  · rw [h1] at h
    cases h

theorem below_owned {Γ' Γ : Ctx} (hb : Below Γ' Γ) {x : Var} {τ : Ty}
    (h : Γ' x = some (.owned τ)) : Γ x = some (.owned τ) := by
  rcases hb x with h1 | ⟨h1, -⟩ | ⟨m, ps, ps₁, τ, h1, -⟩
  · rw [← h1]
    exact h
  · rw [h1] at h
    cases h
  · rw [h1] at h
    cases h

/-- An owned entry of the arm is the same owned entry below it. -/
theorem below_owned_of {Γ' Γ : Ctx} (hb : Below Γ' Γ) {x : Var} {τ : Ty}
    (h : Γ x = some (.owned τ)) : Γ' x = some (.owned τ) := by
  rcases hb x with h1 | ⟨-, hn⟩ | ⟨m, ps, ps₁, τ', -, h2, -⟩
  · exact h1.trans h
  · exact absurd h (hn τ)
  · rw [h2] at h
    cases h

/-- Below a context, the store typing is unchanged: owned entries agree, and every other entry
has no store type on either side. -/
theorem below_storeTyOf {Γ' Γ : Ctx} (hb : Below Γ' Γ) : storeTyOf Γ' = storeTyOf Γ := by
  funext z
  rcases hb z with h1 | ⟨h1, hn⟩ | ⟨m, ps, ps₁, τ, h1, h2, -⟩
  · simp only [storeTyOf, h1]
  · cases hz : Γ z with
    | none => simp [storeTyOf, h1, hz]
    | some e =>
      cases e with
      | owned τ => exact absurd hz (hn τ)
      | ref m q τ => simp [storeTyOf, h1, hz]
      | gone => simp [storeTyOf, h1, hz]
  · simp [storeTyOf, h1, h2]

/-- A non-owned entry stays non-owned below a context: it is kept or ended. -/
theorem below_keeps {Γ' Γ : Ctx} (hb : Below Γ' Γ) {z : Var} {e : Entry} (hz : Γ z = some e)
    (hn : ∀ τ, e ≠ .owned τ) : ∃ e', Γ' z = some e' ∧ ∀ τ, e' ≠ .owned τ := by
  rcases hb z with h1 | ⟨h1, -⟩ | ⟨m, ps, ps₁, τ, h1, h2, -⟩
  · exact ⟨e, h1.trans hz, hn⟩
  · exact ⟨.gone, h1, fun τ h => by cases h⟩
  · rw [h2] at hz
    exact ⟨_, h1, fun τ h => by cases h⟩

/-- Two arms that agree once the payload variable `y` is ended join to their common context: for
every other variable, each arm's entry is the joined entry. -/
theorem belowPair_of_eq {Γ₁ Γ₂ : Ctx} {y : Var}
    (h : setC Γ₁ y (some .gone) = setC Γ₂ y (some .gone)) :
    ∀ x, x ≠ y → BelowE (setC Γ₁ y (some .gone) x) (Γ₁ x) ∧
      BelowE (setC Γ₁ y (some .gone) x) (Γ₂ x) := by
  intro x hx
  have hx' : Γ₁ x = Γ₂ x := by
    have := congrFun h x
    rwa [setC_ne _ _ hx, setC_ne _ _ hx] at this
  rw [setC_ne _ _ hx]
  exact ⟨Or.inl rfl, Or.inl hx'⟩

end Iona
