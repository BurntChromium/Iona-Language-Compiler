import Iona.Core.FrameSoundness

/-!
The wrapper judgment `HasW`: a command is typed either by a `HasCmd` derivation, or by sequencing
two wrapped commands, or by weakening a wrapped command's result to any context below it. The
closure contract produces its havocked context by weakening, so `HasW` is the judgment the
higher-order bodies are checked in. Its soundness has the conclusion of `frame_sound`.
-/

namespace Iona

/-- The wrapper judgment. `lift` is a core derivation; `seq` sequences two wrapped commands;
`weaken` replaces the result by any context below it (`Below`). -/
inductive HasW : Row → Ctx → Cmd → Ctx → Prop where
  | lift {E : Row} {Γ : Ctx} {c : Cmd} {Γ' : Ctx} : HasCmd E Γ c Γ' → HasW E Γ c Γ'
  | seq {E : Row} {Γ Γ₁ Γ₂ : Ctx} {c₁ c₂ : Cmd} :
      HasW E Γ c₁ Γ₁ → HasW E Γ₁ c₂ Γ₂ → HasW E Γ (.seq c₁ c₂) Γ₂
  | weaken {E : Row} {Γ Γ₁ Γ' : Ctx} {c : Cmd} :
      HasW E Γ c Γ₁ → Below Γ' Γ₁ → HasW E Γ c Γ'

/-- Soundness of the wrapper judgment: the conclusion of `frame_sound`, as `FrameSound`. -/
theorem hasW_sound {E : Row} {Γ : Ctx} {c : Cmd} {Γ' : Ctx} (h : HasW E Γ c Γ') :
    FrameSound E Γ c Γ' := by
  induction h with
  | lift hc => exact frame_sound hc
  | seq _ _ ih1 ih2 =>
    intro F hK hD σ R hI
    obtain ⟨σ1, R1, e1, I1, S1, Z1⟩ := ih1 F hK hD σ R hI
    obtain ⟨σ2, R2, e2, I2, S2, Z2⟩ := ih2 F hK hD σ1 R1 I1
    exact ⟨σ2, R2, by simp [eval, e1, e2], I2,
      fun q hq hall => (S2 q hq hall).trans (S1 q hq hall),
      fun q t hq hpt hres hall => by
        obtain ⟨u1, h1, -⟩ := Z1 q t hq hpt hres hall
        exact Z2 q t hq hpt ⟨u1, h1⟩ hall⟩
  | weaken _ hb ih =>
    intro F hK hD σ R hI
    obtain ⟨σ', R', e, I, S, Z⟩ := ih F hK hD σ R hI
    exact ⟨σ', R', e, inv_below I hb, S, Z⟩

end Iona
