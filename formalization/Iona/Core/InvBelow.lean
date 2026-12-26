import Iona.Core.Invariant
import Iona.Core.Join

/-!
The invariant under a join: a context below `Γ` (`Below`) keeps `Inv`. This one lemma serves every
branch point, and ending a payload reference at the end of a match is an instance of it.
-/

namespace Iona

theorem rootOK_below {F : Frame} {Γ' Γ : Ctx} {q : Path} (hb : Below Γ' Γ) (hR : RootOK F Γ q) :
    RootOK F Γ' q := by
  rcases hR with ⟨ha, τ₀, hτ⟩ | ⟨ha, hT⟩
  · exact Or.inl ⟨ha, τ₀, below_owned_of hb hτ⟩
  · exact Or.inr ⟨ha, hT⟩

theorem inv_below {F : Frame} {Γ Γ' : Ctx} {σ : Store} {R : RefEnv}
    (h : Inv F Γ σ R) (hb : Below Γ' Γ) : Inv F Γ' σ R := by
  obtain ⟨hwt, hnone, hT0, hgone, href⟩ := h
  have hFT : fTy F Γ' = fTy F Γ := fTy_congr (below_storeTyOf hb)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hFT]
    exact hwt
  · intro x hx
    exact hnone x (below_none hb hx)
  · intro x hx
    rcases hb x with h1 | ⟨h1, -⟩ | ⟨m₁, psJ, psA, τA, h1, h2, -⟩
    · rw [h1]
      exact hT0 x hx
    · exact h1
    · -- the arm's entry is gone here, so it cannot be a reference
      exact absurd (Option.some.inj ((hT0 x hx).symm.trans h2)) (by intro h; cases h)
  · intro x hx hT
    rcases hb x with h1 | ⟨-, hn⟩ | ⟨m₁, psJ, psA, τA, h1, h2, -⟩
    · rw [h1] at hx
      exact hgone x hx hT
    · cases hz : Γ x with
      | none => exact (hnone x hz).1
      | some e =>
        cases e with
        | owned τ => exact absurd hz (hn τ)
        | ref m ps τ => exact (href x m ps τ hz).1
        | gone => exact hgone x hz hT
    · rw [h1] at hx
      cases hx
  · intro x m ps τ hx
    rcases hb x with h1 | ⟨h1, -⟩ | ⟨m₁, psJ, psA, τA, h1, h2, hsub⟩
    · rw [h1] at hx
      obtain ⟨h1', p, hp, h2', h3, h4, h5⟩ := href x m ps τ hx
      refine ⟨h1', p, hp, h2', ?_, h4, rootOK_below hb h5⟩
      rw [hFT]
      exact h3
    · rw [h1] at hx
      cases hx
    · -- the arm's reference has fewer origins: its actual origin is one of the joined ones
      rw [h1] at hx
      obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hx)
      obtain ⟨h1', p, hp, h2', h3, h4, h5⟩ := href x m₁ psA τA h2
      refine ⟨h1', p, hsub p hp, h2', ?_, h4, rootOK_below hb h5⟩
      rw [hFT]
      exact h3


end Iona
