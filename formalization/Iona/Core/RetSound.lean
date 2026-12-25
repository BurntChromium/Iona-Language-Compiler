import Iona.Core.CallReturn
import Iona.Core.FrameLemmas

/-!
Lemmas for a call that returns a reference: the callee's reference result, given in the callee's
frame, is the caller's argument path rebased by `argPath`, and its type and resolution carry over.
-/

namespace Iona

/-- Setting a slot that is already empty changes nothing. -/
theorem setSlot_none_of {σ : Store} {x : Var} (h : σ x = none) : setSlot σ x none = σ := by
  funext z
  by_cases hz : z = x
  · subst hz
    simp [setSlot, h]
  · rw [setSlot_ne _ _ _ _ hz]

/-- A root of a path that is `RootOK` in a context has a type there. -/
theorem fTy_rootOK {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {q : Path}
    (I : Inv F Γ σ R) (h : RootOK F Γ q) : fTy F Γ (F.ι q).root ≠ none := by
  rcases h with ⟨ha, τ₀, hτ⟩ | ⟨ha, hT⟩
  · have hs : fTy F Γ q.root = some τ₀ := fTy_of_some (by simp [storeTyOf, hτ])
    rw [ι_of_free ha, hs]
    simp
  · have hg : Γ (F.ι q).root = some .gone := I.2.2.1 _ (Or.inl hT)
    rw [fTy_of_none (by simp [storeTyOf, hg])]
    exact hT

/-- The callee's frame types the caller's roots as the caller does: the callee owns nothing at a
caller root that has a type, so the root's type is the caller's. -/
theorem callee_fTy_root {F : Frame} {Γc : Ctx} {ρ₁ ρ₂ : Var} {p₁ p₂ : Path} {Δ' : Ctx}
    {σb : Store} {Rb : RefEnv} {r : Var}
    (Ib : Inv (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) Δ' σb Rb) (hr : fTy F Γc r ≠ none) :
    fTy (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) Δ' r = fTy F Γc r := by
  have hg : Δ' r = some .gone := Ib.2.2.1 r (Or.inl hr)
  rw [fTy_of_none (by simp [storeTyOf, hg])]
  rfl

end Iona
