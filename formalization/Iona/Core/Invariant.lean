import Iona.Core.Context
import Iona.Store.Lemmas

/-!
The runtime invariant `Inv` relating a context, store and reference
environment, and the preservation lemmas for each operation.
-/

namespace Iona

/-- Runtime invariant: the store holds exactly the owned values of the context, with
the right types, and every live reference resolves at its recorded path. -/
def Inv (Γ : Ctx) (σ : Store) (R : RefEnv) : Prop :=
  WellTyped (storeTyOf Γ) σ ∧
  (∀ x, Γ x = none → σ x = none ∧ R x = none) ∧
  (∀ x, Γ x = some .gone → σ x = none) ∧
  (∀ x m q τ, Γ x = some (.ref m q τ) →
    σ x = none ∧ R x = some (m, q) ∧ pathTy (storeTyOf Γ) q = some τ ∧
    (∃ u, resolve σ q = some u) ∧ ∃ τ₀, Γ q.root = some (.owned τ₀))

theorem inv_owned {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var} {τ : Ty}
    (h : Inv Γ σ R) (hx : Γ x = some (.owned τ)) : ∃ v, σ x = some v ∧ HasTy v τ := by
  obtain ⟨hwt, -, -, -⟩ := h
  have h3 : storeTyOf Γ x = some τ := by simp [storeTyOf, hx]
  rcases hwt x with ⟨h1, h2⟩ | ⟨v, τ', hv, hτ', hty⟩
  · rw [h3] at h2
    simp at h2
  · rw [h3] at hτ'
    obtain rfl := Option.some.inj hτ'
    exact ⟨v, hv, hty⟩

theorem inv_consume {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var} {τ : Ty}
    (h : Inv Γ σ R) (_hy : Γ y = some (.owned τ)) :
    Inv (consumeVar Γ y) (setSlot σ y none) R := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = y
    · rw [hz]
      left
      exact ⟨by simp [setSlot], by rw [storeTyOf_consumeVar_self]⟩
    · rw [storeTyOf_consumeVar_ne _ _ _ hz, setSlot_ne _ _ _ _ hz]
      exact hwt z
  · intro z hz0
    by_cases hz : z = y
    · rw [hz, consumeVar_self] at hz0
      cases hz0
    · rcases consumeVar_ne_or Γ y z hz with h1 | h1
      · rw [setSlot_ne _ _ _ _ hz]
        exact hnone z (h1.symm.trans hz0)
      · rw [h1] at hz0
        cases hz0
  · intro z hz0
    by_cases hz : z = y
    · rw [hz]
      simp [setSlot]
    · rw [setSlot_ne _ _ _ _ hz]
      by_cases hr : ∃ m q τ, Γ z = some (.ref m q τ)
      · obtain ⟨m, q, τ', hq⟩ := hr
        exact (href z m q τ' hq).1
      · have hnr : ∀ m q τ', Γ z ≠ some (.ref m q τ') := fun m q τ' e => hr ⟨m, q, τ', e⟩
        rw [consumeVar_of_nonref Γ y z hz hnr] at hz0
        exact hgone z hz0
  · intro z m q τq hz0
    have hzy : z ≠ y := by
      intro e
      rw [e, consumeVar_self] at hz0
      cases hz0
    have hΓz : Γ z = some (.ref m q τq) := by
      rcases consumeVar_ne_or Γ y z hzy with h1 | h1
      · exact h1.symm.trans hz0
      · rw [h1] at hz0
        cases hz0
    have hnc : ¬ compB ⟨y, []⟩ q = true := by
      intro hc
      rw [consumeVar_ref Γ y z m q τq hzy hΓz, if_pos hc] at hz0
      cases hz0
    have hcomp : ¬ Path.Comparable ⟨y, []⟩ q := fun hc => hnc ((compB_iff _ _).mpr hc)
    obtain ⟨h1, h2, h3, h4, h5⟩ := href z m q τq hΓz
    have hne : q.root ≠ y := fun e => hcomp (Or.inl ⟨e.symm, q.steps, by simp⟩)
    refine ⟨by rw [setSlot_ne _ _ _ _ hzy]; exact h1, h2, ?_, ?_, ?_⟩
    · exact (pathTy_congr (storeTyOf_consumeVar_ne Γ y q.root hne)).trans h3
    · obtain ⟨u, hu⟩ := h4
      exact ⟨u, by rw [resolve_setSlot_ne _ _ _ _ hne]; exact hu⟩
    · obtain ⟨τ₀, hτ₀⟩ := h5
      refine ⟨τ₀, ?_⟩
      rw [consumeVar_of_nonref Γ y q.root hne
        (by intro m' q' τ' e; rw [hτ₀] at e; cases e)]
      exact hτ₀

theorem inv_bind {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var} {τ : Ty} {v : Val}
    (h : Inv Γ σ R) (hx : Γ x = none) (hv : HasTy v τ) :
    Inv (setC Γ x (some (.owned τ))) (setSlot σ x (some v)) R := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  have hTy : ∀ z, z ≠ x → storeTyOf (setC Γ x (some (.owned τ))) z = storeTyOf Γ z := by
    intro z hz
    simp [storeTyOf, setC, hz]
  have hTyx : storeTyOf (setC Γ x (some (.owned τ))) x = some τ := by
    simp [storeTyOf, setC_self]
  have hroot : ∀ q : Path, (∃ τ₀, Γ q.root = some (.owned τ₀)) → q.root ≠ x := by
    rintro q ⟨τ₀, hq⟩ e
    rw [e, hx] at hq
    cases hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = x
    · rw [hz]
      right
      exact ⟨v, τ, by simp [setSlot], hTyx, hv⟩
    · rw [hTy z hz, setSlot_ne _ _ _ _ hz]
      exact hwt z
  · intro z hz0
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      rw [setSlot_ne _ _ _ _ hz]
      exact hnone z hz0
  · intro z hz0
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      rw [setSlot_ne _ _ _ _ hz]
      exact hgone z hz0
  · intro z m q τq hz0
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      obtain ⟨h1, h2, h3, h4, h5⟩ := href z m q τq hz0
      have hne : q.root ≠ x := hroot q h5
      refine ⟨by rw [setSlot_ne _ _ _ _ hz]; exact h1, h2, ?_, ?_, ?_⟩
      · exact (pathTy_congr (hTy q.root hne)).trans h3
      · obtain ⟨u, hu⟩ := h4
        exact ⟨u, by rw [resolve_setSlot_ne _ _ _ _ hne]; exact hu⟩
      · obtain ⟨τ₀, hτ₀⟩ := h5
        exact ⟨τ₀, by rw [setC_ne _ _ hne]; exact hτ₀⟩

/-- Binding a reference to a valid path under a fresh name: the payload-reference
analogue of `inv_borrow`, with the path's resolution and static type given. -/
theorem inv_bindRef {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var} {m : Mode} {q : Path}
    {τ : Ty} (h : Inv Γ σ R) (hy : Γ y = none) (hq : ∃ τ₀, Γ q.root = some (.owned τ₀))
    (hpt : pathTy (storeTyOf Γ) q = some τ) (hres : ∃ u, resolve σ q = some u) :
    Inv (setC Γ y (some (.ref m q τ))) σ (setR R y (some (m, q))) := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  have hST := storeTy_setC_ref Γ y m q τ hy
  obtain ⟨τ₀, hτ₀⟩ := hq
  have hyr : q.root ≠ y := by
    intro e
    rw [e, hy] at hτ₀
    cases hτ₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hST]
    exact hwt
  · intro z hz0
    have hz : z ≠ y := by
      intro e
      rw [e, setC_self] at hz0
      cases hz0
    rw [setC_ne _ _ hz] at hz0
    rw [setR_ne _ _ _ _ hz]
    exact hnone z hz0
  · intro z hz0
    have hz : z ≠ y := by
      intro e
      rw [e, setC_self] at hz0
      cases hz0
    rw [setC_ne _ _ hz] at hz0
    exact hgone z hz0
  · intro z m' q' τq hz0
    by_cases hz : z = y
    · rw [hz, setC_self] at hz0
      simp only [Option.some.injEq, Entry.ref.injEq] at hz0
      obtain ⟨rfl, rfl, rfl⟩ := hz0
      refine ⟨by rw [hz]; exact (hnone y hy).1, by rw [hz, setR_self], ?_, hres, τ₀, ?_⟩
      · rw [hST]
        exact hpt
      · rw [setC_ne _ _ hyr]
        exact hτ₀
    · rw [setC_ne _ _ hz] at hz0
      obtain ⟨h1, h2, h3, h4, h5⟩ := href z m' q' τq hz0
      have hne : q'.root ≠ y := by
        obtain ⟨τ₁, hτ₁⟩ := h5
        intro e
        rw [e, hy] at hτ₁
        cases hτ₁
      refine ⟨h1, by rw [setR_ne _ _ _ _ hz]; exact h2, ?_, h4, ?_⟩
      · rw [hST]
        exact h3
      · obtain ⟨τ₁, hτ₁⟩ := h5
        exact ⟨τ₁, by rw [setC_ne _ _ hne]; exact hτ₁⟩

/-- Ending a reference's scope: setting a non-owned entry to gone keeps the invariant,
since the store has no value there. -/
theorem inv_end {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var}
    (h : Inv Γ σ R) (hy : ∀ τ, Γ y ≠ some (.owned τ)) :
    Inv (setC Γ y (some .gone)) σ R := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  have hσy : σ y = none := by
    cases hΓy : Γ y with
    | none => exact (hnone y hΓy).1
    | some e =>
      cases e with
      | owned τ => exact absurd hΓy (hy τ)
      | ref m q τ => exact (href y m q τ hΓy).1
      | gone => exact hgone y hΓy
  have hTy : ∀ z, z ≠ y → storeTyOf (setC Γ y (some .gone)) z = storeTyOf Γ z := by
    intro z hz
    simp [storeTyOf, setC, hz]
  have hTyy : storeTyOf (setC Γ y (some .gone)) y = none := by
    simp [storeTyOf, setC_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = y
    · subst hz
      left
      exact ⟨hσy, hTyy⟩
    · rw [hTy z hz]
      exact hwt z
  · intro x hx
    by_cases hxy : x = y
    · subst hxy
      rw [setC_self] at hx
      cases hx
    · rw [setC_ne _ _ hxy] at hx
      exact hnone x hx
  · intro x hx
    by_cases hxy : x = y
    · subst hxy
      exact hσy
    · rw [setC_ne _ _ hxy] at hx
      exact hgone x hx
  · intro x m q τ hx
    by_cases hxy : x = y
    · subst hxy
      rw [setC_self] at hx
      cases hx
    · rw [setC_ne _ _ hxy] at hx
      obtain ⟨h1, h2, h3, h4, h5⟩ := href x m q τ hx
      obtain ⟨τ₀, hτ₀⟩ := h5
      have hne : q.root ≠ y := by
        intro e
        rw [e] at hτ₀
        exact hy τ₀ hτ₀
      refine ⟨h1, h2, ?_, h4, τ₀, ?_⟩
      · exact (pathTy_congr (hTy q.root hne)).trans h3
      · rw [setC_ne _ _ hne]
        exact hτ₀

theorem inv_borrow {Γ : Ctx} {σ : Store} {R : RefEnv} {r : Var} {m : Mode} {p : Path}
    {τ₀ τ : Ty} (h : Inv Γ σ R) (hr : Γ r = none) (hp : Γ p.root = some (.owned τ₀))
    (hat : Ty.at τ₀ p.steps = some τ) (hpl : plainS p.steps = true) :
    Inv (setC Γ r (some (.ref m p τ))) σ (setR R r (some (m, p))) := by
  have hT : storeTyOf Γ p.root = some τ₀ := by simp [storeTyOf, hp]
  obtain ⟨v, hv, hvty⟩ := inv_owned h hp
  have hres : ∃ u, resolve σ p = some u := by
    obtain ⟨u, hu⟩ := get_fst_snd p.steps v τ₀ τ hvty (plainS_mem p.steps hpl) hat
    exact ⟨u, by unfold resolve; rw [hv]; exact hu⟩
  have hpt : pathTy (storeTyOf Γ) p = some τ := by
    unfold pathTy
    rw [hT]
    exact hat
  exact inv_bindRef h hr ⟨τ₀, hp⟩ hpt hres

theorem inv_write {Γ : Ctx} {σ σ' : Store} {R : RefEnv} {p : Path} {v : Val} {τ τ₀ : Ty}
    (h : Inv Γ σ R) (hpt : pathTy (storeTyOf Γ) p = some τ) (hv : HasTy v τ)
    (hpo : Γ p.root = some (.owned τ₀)) (hw : write σ p v = some σ') :
    Inv (killW p Γ) σ' R := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  have hT := storeTyOf_killW p Γ
  have hwt' := write_preserves_wellTyped hwt hpt hv hw
  have hne : ∀ z, (∀ τ', Γ z ≠ some (.owned τ')) → z ≠ p.root := by
    intro z hz e
    rw [e] at hz
    exact hz τ₀ hpo
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT]
    exact hwt'
  · intro z hz0
    rcases killW_or p Γ z with h1 | h1
    · have hz : Γ z = none := h1.symm.trans hz0
      have hzr : z ≠ p.root := hne z (fun τ' e => by rw [hz] at e; cases e)
      exact ⟨by rw [write_slot hw z hzr]; exact (hnone z hz).1, (hnone z hz).2⟩
    · rw [h1] at hz0
      cases hz0
  · intro z hz0
    by_cases hr : ∃ m q τ', Γ z = some (.ref m q τ')
    · obtain ⟨m, q, τ', hq⟩ := hr
      have hzr : z ≠ p.root := hne z (fun τ'' e => by rw [hq] at e; cases e)
      rw [write_slot hw z hzr]
      exact (href z m q τ' hq).1
    · have hnr : ∀ m q τ', Γ z ≠ some (.ref m q τ') := fun m q τ' e => hr ⟨m, q, τ', e⟩
      have hg : Γ z = some .gone := (killW_nonref p Γ z hnr).symm.trans hz0
      have hzr : z ≠ p.root := hne z (fun τ'' e => by rw [hg] at e; cases e)
      rw [write_slot hw z hzr]
      exact hgone z hg
  · intro z m q τq hz0
    have hΓ : Γ z = some (.ref m q τq) := by
      rcases killW_or p Γ z with h1 | h1
      · exact h1.symm.trans hz0
      · rw [h1] at hz0
        cases hz0
    have hns : ¬ strictB p q = true := by
      intro hc
      have hk : killW p Γ z = some .gone := by
        unfold killW
        rw [hΓ]
        simp [hc]
      rw [hk] at hz0
      cases hz0
    obtain ⟨h1, h2, h3, h4, h5⟩ := href z m q τq hΓ
    have hzr : z ≠ p.root := hne z (fun τ'' e => by rw [hΓ] at e; cases e)
    refine ⟨by rw [write_slot hw z hzr]; exact h1, h2, ?_, ?_, ?_⟩
    · rw [hT]
      exact h3
    · obtain ⟨u, hu⟩ := h4
      by_cases hc : Path.Comparable p q
      · rcases hc with hpq | hqp
        · have hqp : Path.Prefix q p :=
            prefix_of_not_strict hpq (fun hs => hns ((strictB_iff p q).mpr hs))
          obtain ⟨u', hu', -⟩ := write_prefix_typed hwt hpt hv hw hqp h3
          exact ⟨u', hu'⟩
        · obtain ⟨u', hu', -⟩ := write_prefix_typed hwt hpt hv hw hqp h3
          exact ⟨u', hu'⟩
      · rw [write_incomparable hw hc]
        exact ⟨u, hu⟩
    · obtain ⟨τ₁, hτ₁⟩ := h5
      refine ⟨τ₁, ?_⟩
      rw [killW_nonref p Γ q.root (by intro m' q' τ' e; rw [hτ₁] at e; cases e)]
      exact hτ₁

end Iona
