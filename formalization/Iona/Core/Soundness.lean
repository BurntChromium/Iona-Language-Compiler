import Iona.Core.FrameSoundness
import Iona.Core.KillSound

/-!
Soundness of the core (proof obligation P0b, extended by P0c): progress and preservation of
`Inv` under `HasCmd`, against `eval`. This is the closed instance of `frame_sound`.
-/

namespace Iona

/-- Progress and preservation together: a well-typed command runs from any invariant-respecting
state, and the state it reaches satisfies the invariant of the context it leaves. -/
theorem eval_sound {Γ : Ctx} {c : Cmd} {Γ' : Ctx} (h : HasCmd closed Γ c Γ') :
    ∀ (σ : Store) (R : RefEnv), Inv Frame.closed Γ σ R →
      ∃ σ' R', eval σ R c = some (σ', R') ∧ Inv Frame.closed Γ' σ' R' := by
  intro σ R hI
  obtain ⟨σ', R', e, I, -⟩ := frame_sound h Frame.closed killWT_sound
    (fun a b _ _ _ hd => by simp [closed] at hd) σ R hI
  exact ⟨σ', R', e, I⟩

end Iona
