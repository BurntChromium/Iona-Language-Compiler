import Iona.Core.Locality

/-!
Commutation. Two commands whose traces are independent, a write of one never overlapping an access
of the other, give the same state in either order. Locality makes each command's effects the same
after the other has run, and updates at pairwise incomparable paths commute (`diamond_list`).
-/

namespace Iona

/-- No write of either trace overlaps any access of the other. -/
def Independent (t₁ t₂ : List Access) : Prop :=
  ∀ a ∈ t₁, ∀ b ∈ t₂, ((∃ q, a = .write q) ∨ (∃ q, b = .write q)) → ¬ Path.Comparable a.path b.path

/-- A single update at a path incomparable with every access of `t` leaves `t` in agreement. -/
theorem agree_one {t : List Access} {u : Upd} {σ σ₁ : Store} {R R₁ : RefEnv}
    (hc : ∀ a ∈ t, ¬ Path.Comparable u.path a.path) (ha : u.apply σ R = some (σ₁, R₁)) :
    Agree t σ R σ₁ R₁ := by
  intro a ha'
  have hc' := hc a ha'
  have hs : ∀ hsteps : a.path.steps = [], ¬ Path.Comparable u.path (loc a.path.root) := by
    intro hsteps
    have hp : a.path = loc a.path.root := by
      cases hpa : a.path with
      | mk r st =>
        rw [hpa] at hsteps
        simp only at hsteps
        subst hsteps
        rfl
    rw [← hp]
    exact hc'
  refine ⟨(apply_resolve hc' ha).symm, fun hsteps => ?_⟩
  exact ⟨(apply_slot_root (hs hsteps) ha).symm, (apply_ref (hs hsteps) ha).symm⟩

/-- Agreement carries through a list of updates, each at a path incomparable with `t`. -/
theorem agree_of_updates {t : List Access} : ∀ (U : List Upd) {σ σ₁ : Store} {R R₁ : RefEnv},
    (∀ u ∈ U, ∀ a ∈ t, ¬ Path.Comparable u.path a.path) →
    applyAll U σ R = some (σ₁, R₁) → Agree t σ R σ₁ R₁
  | [], σ, σ₁, R, R₁, _, h => by
    simp only [applyAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    intro a _
    exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
  | u :: us, σ, σ₁, R, R₁, hc, h => by
    rcases hu : u.apply σ R with _ | ⟨σ2, R2⟩
    · simp [applyAll, hu] at h
    · have h' : applyAll us σ2 R2 = some (σ₁, R₁) := by simpa [applyAll, hu] using h
      have h1 : Agree t σ R σ2 R2 := agree_one (fun a ha => hc u List.mem_cons_self a ha) hu
      have h2 : Agree t σ2 R2 σ₁ R₁ :=
        agree_of_updates us (fun v hv a ha => hc v (List.mem_cons_of_mem _ hv) a ha) h'
      intro a ha
      obtain ⟨e1, f1⟩ := h1 a ha
      obtain ⟨e2, f2⟩ := h2 a ha
      refine ⟨e1.trans e2, fun hs => ?_⟩
      obtain ⟨g1, g2⟩ := f1 hs
      obtain ⟨k1, k2⟩ := f2 hs
      exact ⟨g1.trans k1, g2.trans k2⟩

/-- Two update lists with pairwise incomparable paths commute, when both succeed from one state. -/
theorem applyAll_comm : ∀ (U₁ U₂ : List Upd) {σ : Store} {R : RefEnv} {σ₁ σ₂ : Store}
    {R₁ R₂ : RefEnv}, applyAll U₁ σ R = some (σ₁, R₁) → applyAll U₂ σ R = some (σ₂, R₂) →
    (∀ u ∈ U₁, ∀ v ∈ U₂, ¬ Path.Comparable u.path v.path) →
    ∃ σ₃ R₃, applyAll U₂ σ₁ R₁ = some (σ₃, R₃) ∧ applyAll U₁ σ₂ R₂ = some (σ₃, R₃)
  | [], U₂, σ, R, σ₁, σ₂, R₁, R₂, h1, h2, _ => by
    simp only [applyAll, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨σ₂, R₂, h2, by simp [applyAll]⟩
  | u :: us, U₂, σ, R, σ₁, σ₂, R₁, R₂, h1, h2, hc => by
    rcases hu : u.apply σ R with _ | ⟨σ', R'⟩
    · simp [applyAll, hu] at h1
    have h1' : applyAll us σ' R' = some (σ₁, R₁) := by simpa [applyAll, hu] using h1
    obtain ⟨σ3, R3, hU2, hu2⟩ :=
      diamond_list U₂ (fun v hv => hc u List.mem_cons_self v hv) hu h2
    obtain ⟨σ4, R4, hU2', hus⟩ :=
      applyAll_comm us U₂ h1' hU2 (fun u' hu' v hv => hc u' (List.mem_cons_of_mem _ hu') v hv)
    exact ⟨σ4, R4, hU2', by simp only [applyAll, hu2, Option.bind]; exact hus⟩

/-- (5) Commutation: independent commands give the same state in either order. -/
theorem commute {c₁ c₂ : Cmd} {σ σ₁ σ₂ : Store} {R R₁ R₂ : RefEnv} {t₁ t₂ : List Access}
    (ht₁ : trace σ R c₁ = some t₁) (ht₂ : trace σ R c₂ = some t₂)
    (he₁ : eval σ R c₁ = some (σ₁, R₁)) (he₂ : eval σ R c₂ = some (σ₂, R₂))
    (hI : Independent t₁ t₂) :
    ∃ s, eval σ R (.seq c₁ c₂) = some s ∧ eval σ R (.seq c₂ c₁) = some s := by
  rcases hU₁ : effects σ R c₁ with _ | U₁
  · rw [eval_effects, hU₁] at he₁
    simp at he₁
  rcases hU₂ : effects σ R c₂ with _ | U₂
  · rw [eval_effects, hU₂] at he₂
    simp at he₂
  have hA₁ : applyAll U₁ σ R = some (σ₁, R₁) := by
    have h := he₁
    rw [eval_effects, hU₁] at h
    exact h
  have hA₂ : applyAll U₂ σ R = some (σ₂, R₂) := by
    have h := he₂
    rw [eval_effects, hU₂] at h
    exact h
  -- the updates of each command are at paths incomparable with every access of the other
  have hI1 : ∀ u ∈ U₁, ∀ a ∈ t₂, ¬ Path.Comparable u.path a.path := fun u hu a ha =>
    hI _ (effects_traced ht₁ hU₁ u hu) a ha (Or.inl ⟨u.path, rfl⟩)
  have hI2 : ∀ v ∈ U₂, ∀ a ∈ t₁, ¬ Path.Comparable v.path a.path := fun v hv a ha hc =>
    hI a ha _ (effects_traced ht₂ hU₂ v hv) (Or.inr ⟨v.path, rfl⟩) (Or.symm hc)
  have hAg₁ : Agree t₂ σ R σ₁ R₁ := agree_of_updates U₁ hI1 hA₁
  have hAg₂ : Agree t₁ σ R σ₂ R₂ := agree_of_updates U₂ hI2 hA₂
  have hE₂ := (locality ht₂ hAg₁).2
  have hE₁ := (locality ht₁ hAg₂).2
  have hEff₂ : effects σ₁ R₁ c₂ = some U₂ := hE₂.trans hU₂
  have hEff₁ : effects σ₂ R₂ c₁ = some U₁ := hE₁.trans hU₁
  have hdis : ∀ u ∈ U₁, ∀ v ∈ U₂, ¬ Path.Comparable u.path v.path := fun u hu v hv =>
    hI _ (effects_traced ht₁ hU₁ u hu) _ (effects_traced ht₂ hU₂ v hv) (Or.inl ⟨u.path, rfl⟩)
  obtain ⟨σ3, R3, h3, h3'⟩ := applyAll_comm U₁ U₂ hA₁ hA₂ hdis
  have e12 : eval σ R (.seq c₁ c₂) = some (σ3, R3) := by
    have hev : eval σ₁ R₁ c₂ = applyAll U₂ σ₁ R₁ := by
      rw [eval_effects, hEff₂]
      rfl
    have hs : eval σ R (.seq c₁ c₂) = eval σ₁ R₁ c₂ := by simp only [eval, he₁]
    rw [hs, hev, h3]
  have e21 : eval σ R (.seq c₂ c₁) = some (σ3, R3) := by
    have hev : eval σ₂ R₂ c₁ = applyAll U₁ σ₂ R₂ := by
      rw [eval_effects, hEff₁]
      rfl
    have hs : eval σ R (.seq c₂ c₁) = eval σ₂ R₂ c₁ := by simp only [eval, he₂]
    rw [hs, hev, h3']
  exact ⟨(σ3, R3), e12, e21⟩

end Iona
