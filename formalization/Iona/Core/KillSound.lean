import Iona.Core.Frame
import Iona.Core.Context

/-!
The closed-program write kill satisfies the `KillSound` interface of the closed frame: it only
turns references into `gone`, and a reference it leaves alone is not a strict extension of the
written path, so no payload extension of it can survive.
-/

namespace Iona

theorem ι_closed (q : Path) : Frame.closed.ι q = q :=
  ι_of_free (F := Frame.closed) rfl

/-- The closed frame's write kill is `killWT`, which is sound for `KillSound`. -/
theorem killWT_sound : KillSound Frame.closed killWT where
  keep := by
    intro w tw Γ z
    by_cases hr : ∃ m q t, Γ z = some (.ref m q t)
    · obtain ⟨m, q, t, hΓ⟩ := hr
      have hK : killWT w tw Γ z = if strictB w q = true then some .gone else Γ z := by
        simp [killWT, killW, hΓ]
      by_cases hs : strictB w q = true
      · exact Or.inr ⟨by simp [hK, hs], m, q, t, hΓ⟩
      · exact Or.inl (by simp [hK, hs])
    · exact Or.inl (killW_nonref w Γ z (fun m q t h => hr ⟨m, q, t, h⟩))
  survive := by
    intro Γ z m q t w tw _ hΓ hKz _ _ _ _ hpay
    obtain ⟨hroot, s, hs, hp⟩ := hpay
    simp only [ι_closed] at hroot hs
    have hs0 : s ≠ [] := by
      rintro rfl
      simp at hp
    have hlen : w.steps.length < q.steps.length := by
      rw [hs]
      cases s with
      | nil => exact absurd rfl hs0
      | cons a l => simp
    have hpre : stepsPre w.steps q.steps = true := (stepsPre_iff _ _).mpr ⟨s, hs⟩
    have hstr : strictB w q = true := by
      unfold strictB pref
      simp [hroot, hpre, hlen]
    simp [killWT, killW, hΓ, hstr] at hKz

end Iona
