import Iona.Store.Typing

/-!
Payload types: `Ty.inPayload t tw` says `t` is reached from `tw` by a path that
passes through at least one sum variant step. Its decidable twin `Ty.inPayloadB`
is proven equivalent, so the kill rules of the callee analysis can compute it.
-/

namespace Iona

/-- `t` is a payload type of `tw`: some step list with a variant step leads from `tw` to `t`. -/
def Ty.inPayload (t tw : Ty) : Prop :=
  ∃ s, (Step.inl ∈ s ∨ Step.inr ∈ s) ∧ Ty.at tw s = some t

/-- Boolean search for a type reachable from `τ` by any steps, including none. -/
def Ty.reachB (t : Ty) : Ty → Bool
  | .int => decide (Ty.int = t)
  | .prod a b => decide (Ty.prod a b = t) || Ty.reachB t a || Ty.reachB t b
  | .sum a b => decide (Ty.sum a b = t) || Ty.reachB t a || Ty.reachB t b

/-- Boolean form of `Ty.inPayload`: a variant step must be taken before reaching `t`. -/
def Ty.inPayloadB (t : Ty) : Ty → Bool
  | .int => false
  | .prod a b => Ty.inPayloadB t a || Ty.inPayloadB t b
  | .sum a b => Ty.reachB t a || Ty.reachB t b

theorem Ty.reachB_iff (t : Ty) : ∀ τ : Ty, Ty.reachB t τ = true ↔ ∃ s, Ty.at τ s = some t
  | .int => by
    constructor
    · intro h
      exact ⟨[], by simpa [Ty.reachB, Ty.at] using h⟩
    · rintro ⟨s, hs⟩
      cases s with
      | nil =>
        have he : Ty.int = t := by simpa [Ty.at] using hs
        subst he
        simp [Ty.reachB]
      | cons x s => simp [Ty.at] at hs
  | .prod a b => by
    constructor
    · intro h
      simp only [Ty.reachB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact ⟨[], by simp [Ty.at, h]⟩
      · obtain ⟨s, hs⟩ := (Ty.reachB_iff t a).mp h
        exact ⟨.fst :: s, by simpa [Ty.at] using hs⟩
      · obtain ⟨s, hs⟩ := (Ty.reachB_iff t b).mp h
        exact ⟨.snd :: s, by simpa [Ty.at] using hs⟩
    · rintro ⟨s, hs⟩
      cases s with
      | nil =>
        simp only [Ty.at, Option.some.injEq] at hs
        simp [Ty.reachB, hs]
      | cons x s =>
        cases x with
        | fst =>
          simp only [Ty.reachB, Bool.or_eq_true]
          exact Or.inl (Or.inr ((Ty.reachB_iff t a).mpr ⟨s, by simpa [Ty.at] using hs⟩))
        | snd =>
          simp only [Ty.reachB, Bool.or_eq_true]
          exact Or.inr ((Ty.reachB_iff t b).mpr ⟨s, by simpa [Ty.at] using hs⟩)
        | inl => simp [Ty.at] at hs
        | inr => simp [Ty.at] at hs
  | .sum a b => by
    constructor
    · intro h
      simp only [Ty.reachB, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (h | h) | h
      · exact ⟨[], by simp [Ty.at, h]⟩
      · obtain ⟨s, hs⟩ := (Ty.reachB_iff t a).mp h
        exact ⟨.inl :: s, by simpa [Ty.at] using hs⟩
      · obtain ⟨s, hs⟩ := (Ty.reachB_iff t b).mp h
        exact ⟨.inr :: s, by simpa [Ty.at] using hs⟩
    · rintro ⟨s, hs⟩
      cases s with
      | nil =>
        simp only [Ty.at, Option.some.injEq] at hs
        simp [Ty.reachB, hs]
      | cons x s =>
        cases x with
        | inl =>
          simp only [Ty.reachB, Bool.or_eq_true]
          exact Or.inl (Or.inr ((Ty.reachB_iff t a).mpr ⟨s, by simpa [Ty.at] using hs⟩))
        | inr =>
          simp only [Ty.reachB, Bool.or_eq_true]
          exact Or.inr ((Ty.reachB_iff t b).mpr ⟨s, by simpa [Ty.at] using hs⟩)
        | fst => simp [Ty.at] at hs
        | snd => simp [Ty.at] at hs

theorem Ty.inPayloadB_iff (t : Ty) : ∀ τ : Ty, Ty.inPayloadB t τ = true ↔ Ty.inPayload t τ
  | .int => by
    constructor
    · intro h; simp [Ty.inPayloadB] at h
    · rintro ⟨s, hv, hs⟩
      cases s with
      | nil => simp at hv
      | cons x s => simp [Ty.at] at hs
  | .prod a b => by
    constructor
    · intro h
      simp only [Ty.inPayloadB, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨s, hv, hs⟩ := (Ty.inPayloadB_iff t a).mp h
        exact ⟨.fst :: s, by simpa using hv, by simpa [Ty.at] using hs⟩
      · obtain ⟨s, hv, hs⟩ := (Ty.inPayloadB_iff t b).mp h
        exact ⟨.snd :: s, by simpa using hv, by simpa [Ty.at] using hs⟩
    · rintro ⟨s, hv, hs⟩
      cases s with
      | nil => simp at hv
      | cons x s =>
        cases x with
        | fst =>
          simp only [Ty.inPayloadB, Bool.or_eq_true]
          exact Or.inl ((Ty.inPayloadB_iff t a).mpr ⟨s, by simpa using hv, by simpa [Ty.at] using hs⟩)
        | snd =>
          simp only [Ty.inPayloadB, Bool.or_eq_true]
          exact Or.inr ((Ty.inPayloadB_iff t b).mpr ⟨s, by simpa using hv, by simpa [Ty.at] using hs⟩)
        | inl => simp [Ty.at] at hs
        | inr => simp [Ty.at] at hs
  | .sum a b => by
    constructor
    · intro h
      simp only [Ty.inPayloadB, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨s, hs⟩ := (Ty.reachB_iff t a).mp h
        exact ⟨.inl :: s, by simp, by simpa [Ty.at] using hs⟩
      · obtain ⟨s, hs⟩ := (Ty.reachB_iff t b).mp h
        exact ⟨.inr :: s, by simp, by simpa [Ty.at] using hs⟩
    · rintro ⟨s, hv, hs⟩
      cases s with
      | nil => simp at hv
      | cons x s =>
        cases x with
        | inl =>
          simp only [Ty.inPayloadB, Bool.or_eq_true]
          exact Or.inl ((Ty.reachB_iff t a).mpr ⟨s, by simpa [Ty.at] using hs⟩)
        | inr =>
          simp only [Ty.inPayloadB, Bool.or_eq_true]
          exact Or.inr ((Ty.reachB_iff t b).mpr ⟨s, by simpa [Ty.at] using hs⟩)
        | fst => simp [Ty.at] at hs
        | snd => simp [Ty.at] at hs

end Iona
