import Iona.Core.Invariant
import Iona.Core.Typing
import Iona.Core.Eval
import Iona.Core.CallEntry
import Iona.Core.CallReturn

/-!
Lemmas used by the frame soundness proof that do not depend on the induction over commands:
caller slots agreeing between two stores, caller paths keeping their types and values under
kills and fixed steps, and the static types of argument paths of a call.
-/

namespace Iona

/-- Two stores agree on every caller slot of the frame. -/
def CallerFixed (F : Frame) (σ' σ : Store) : Prop := ∀ z, F.T0 z ≠ none → σ' z = σ z

theorem fixed_refl (F : Frame) (σ : Store) : CallerFixed F σ σ := fun _ _ => rfl

theorem fixed_setSlot {F : Frame} {σ' σ : Store} (x : Var) (o : Option Val)
    (hT : F.T0 x = none) (h : CallerFixed F σ' σ) : CallerFixed F (setSlot σ' x o) σ := by
  intro z hz
  have hzx : z ≠ x := by
    intro e
    rw [e] at hz
    exact hz hT
  rw [setSlot_ne _ _ _ _ hzx]
  exact h z hz

theorem resolve_fixed {F : Frame} {σ' σ : Store} (h : CallerFixed F σ' σ) (p : Path)
    (hp : F.T0 p.root ≠ none) : resolve σ' p = resolve σ p := by
  unfold resolve
  rw [h p.root hp]

theorem T0_none_of_none {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var}
    (h : Inv F Γ σ R) (hx : Γ x = none) : F.T0 x = none := by
  obtain ⟨hwt, hnone, -, -, -⟩ := h
  rcases hwt x with ⟨-, h2⟩ | ⟨v, τ', hv, -, -⟩
  · have hs : storeTyOf Γ x = none := by simp [storeTyOf, hx]
    exact (fTy_of_none hs).symm.trans h2
  · rw [(hnone x hx).1] at hv
    cases hv

theorem T0_none_of_owned {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var} {τ : Ty}
    (h : Inv F Γ σ R) (hx : Γ x = some (.owned τ)) : F.T0 x = none := by
  cases hT : F.T0 x with
  | none => rfl
  | some a =>
    have := h.2.2.1 x (Or.inl (by rw [hT]; simp))
    rw [hx] at this
    cases this

/-- A root condition passes to a step-extension of the path. -/
theorem rootOK_ext {F : Frame} {Γ : Ctx} {p : Path} (s : Step) (h : RootOK F Γ p) :
    RootOK F Γ (p.ext s) := by
  rcases h with ⟨ha, τ₀, hτ⟩ | ⟨ha, hT⟩
  · exact Or.inl ⟨ha, τ₀, hτ⟩
  · refine Or.inr ⟨ha, ?_⟩
    rw [ι_ext]
    exact hT

/-- The static type of a caller path is its frame type, for a state satisfying `Inv`. -/
theorem pathTy_T0 {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {q : Path}
    (h : Inv F Γ σ R) (hq : F.T0 q.root ≠ none) : pathTy (fTy F Γ) q = pathTy F.T0 q := by
  have hg : Γ q.root = some .gone := h.2.2.1 q.root (Or.inl hq)
  exact pathTy_congr (fTy_of_none (by simp [storeTyOf, hg]))

/-- A caller path that resolves survives a store that agrees with the caller slots, at its
frame type. -/
theorem surv_of_fixed {F : Frame} {Γ : Ctx} {σ σ' : Store} {R : RefEnv}
    (hI : Inv F Γ σ R) (hfx : CallerFixed F σ' σ) (q : Path) (t : Ty)
    (hq : F.T0 q.root ≠ none) (hpt : pathTy F.T0 q = some t)
    (hres : ∃ u, resolve σ q = some u) :
    ∃ u', resolve σ' q = some u' ∧ HasTy u' t := by
  obtain ⟨u, hu⟩ := hres
  have hpt' : pathTy (fTy F Γ) q = some t := (pathTy_T0 hI hq).trans hpt
  exact ⟨u, by rw [resolve_fixed hfx q hq]; exact hu, resolve_wellTyped hI.1 hu hpt'⟩

/-- Both conjuncts of a step that changes caller slots by nothing: stability and survival. -/
theorem fixed_conj {F : Frame} {E : Row} {Γ : Ctx} {σ σ' : Store} {R : RefEnv}
    (hI : Inv F Γ σ R) (hfx : CallerFixed F σ' σ) :
    (∀ q : Path, F.T0 q.root ≠ none →
      (∀ w, E.canWrite w = true → ¬ Path.Comparable (F.ι w) q) → resolve σ' q = resolve σ q) ∧
    (∀ (q : Path) (t : Ty), F.T0 q.root ≠ none → pathTy F.T0 q = some t →
      (∃ u, resolve σ q = some u) → (∀ w, E.canWrite w = true → ¬ PayExt (F.ι w) q) →
      ∃ u', resolve σ' q = some u' ∧ HasTy u' t) :=
  ⟨fun q hq _ => resolve_fixed hfx q hq,
    fun q t hq hpt hres _ => surv_of_fixed hI hfx q t hq hpt hres⟩

/-- Survival through a store that is itself reached by a survival-preserving step. -/
theorem surv_comp {F : Frame} {Γ : Ctx} {σ σ2 σ' : Store} {R : RefEnv} {E : Row}
    (hI : Inv F Γ σ R) (hf : CallerFixed F σ2 σ)
    (hz : ∀ (q : Path) (t : Ty), F.T0 q.root ≠ none → pathTy F.T0 q = some t →
      (∃ u, resolve σ2 q = some u) → (∀ w, E.canWrite w = true → ¬ PayExt (F.ι w) q) →
      ∃ u', resolve σ' q = some u' ∧ HasTy u' t) :
    ∀ (q : Path) (t : Ty), F.T0 q.root ≠ none → pathTy F.T0 q = some t →
      (∃ u, resolve σ q = some u) → (∀ w, E.canWrite w = true → ¬ PayExt (F.ι w) q) →
      ∃ u', resolve σ' q = some u' ∧ HasTy u' t :=
  fun q t hq hpt hres hall => by
    obtain ⟨u2, h2, -⟩ := surv_of_fixed hI hf q t hq hpt hres
    exact hz q t hq hpt ⟨u2, h2⟩ hall

/-- A caller entry that is `none` has no static type in the caller's frame. -/
theorem fTy_none_of {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var}
    (I : Inv F Γ σ R) (hx : Γ x = none) : fTy F Γ x = none := by
  have hs : storeTyOf Γ x = none := by simp [storeTyOf, hx]
  rw [fTy_of_none hs]
  exact T0_none_of_none I hx

/-- The weak form of the kill interface: each entry is kept or made `gone`. -/
theorem kill_weak {F : Frame} {E : Row} (hK : KillSound F E.kill) :
    ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
      E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone :=
  fun w tw Δ z => (hK.keep w tw Δ z).elim Or.inl (fun h => Or.inr h.1)

/-- The static type of a path through an argument path: the parameter's type, stepped by the
callee path's steps. -/
theorem pathTy_argPath {F : Frame} {T : StoreTy} {ρ₁ : Var} {p₁ p₂ : Path} {t₁ t₂ : Ty}
    (h₁ : pathTy T (F.ι p₁) = some t₁) (h₂ : pathTy T (F.ι p₂) = some t₂) (w : Path)
    (hw : w.root = ρ₁ ∨ w.root = ρ₂) :
    pathTy T (F.ι (argPath ρ₁ p₁ p₂ w)) = Ty.at (if w.root = ρ₁ then t₁ else t₂) w.steps := by
  by_cases hr : w.root = ρ₁
  · have e : argPath ρ₁ p₁ p₂ w = ⟨p₁.root, p₁.steps ++ w.steps⟩ := by simp [argPath, hr]
    rw [e, ι_append, pathTy_append, if_pos hr]
    have h1' : pathTy T ⟨(F.ι p₁).root, (F.ι p₁).steps⟩ = some t₁ := h₁
    rw [h1']
    rfl
  · have hr2 : w.root = ρ₂ := hw.resolve_left hr
    have e : argPath ρ₁ p₁ p₂ w = ⟨p₂.root, p₂.steps ++ w.steps⟩ := by simp [argPath, hr]
    rw [e, ι_append, pathTy_append, if_neg hr]
    have h2' : pathTy T ⟨(F.ι p₂).root, (F.ι p₂).steps⟩ = some t₂ := h₂
    rw [h2']
    rfl

/-- A gone caller entry has the frame's own type, as the caller's owned locals do not include it. -/
theorem fTy_of_gone {F : Frame} {Γ : Ctx} {x : Var} (h : Γ x = some .gone) :
    fTy F Γ x = F.T0 x :=
  fTy_of_none (by simp [storeTyOf, h])

end Iona
