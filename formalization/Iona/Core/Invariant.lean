import Iona.Core.Frame
import Iona.Store.Lemmas

/-!
The runtime invariant `Inv F Γ σ R` relating a context, store and reference environment under a
frame `F`, and the preservation lemmas for each operation. Closed programs use `Frame.closed`.
References carry callee paths in `Γ` and concrete paths (`F.ι`) in `R`.
-/

namespace Iona

/-- Runtime invariant under a frame: the store holds the owned values of the context and the
caller slots of the frame, with the right types; abstract and caller names are not usable
locals; every live reference resolves at its concrete path. -/
def Inv (F : Frame) (Γ : Ctx) (σ : Store) (R : RefEnv) : Prop :=
  WellTyped (fTy F Γ) σ ∧
  (∀ x, Γ x = none → σ x = none ∧ R x = none) ∧
  (∀ x, (F.T0 x ≠ none ∨ F.isAbs x = true) → Γ x = some .gone) ∧
  (∀ x, Γ x = some .gone → F.T0 x = none → σ x = none) ∧
  (∀ x m q τ, Γ x = some (.ref m q τ) →
    σ x = none ∧ R x = some (m, F.ι q) ∧ pathTy (fTy F Γ) (F.ι q) = some τ ∧
    (∃ u, resolve σ (F.ι q) = some u) ∧ RootOK F Γ q)

theorem inv_owned {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var} {τ : Ty}
    (h : Inv F Γ σ R) (hx : Γ x = some (.owned τ)) : ∃ v, σ x = some v ∧ HasTy v τ := by
  obtain ⟨hwt, -, -, -, -⟩ := h
  have h3 : fTy F Γ x = some τ := fTy_of_some (by simp [storeTyOf, hx])
  rcases hwt x with ⟨h1, h2⟩ | ⟨v, τ', hv, hτ', hty⟩
  · rw [h3] at h2
    simp at h2
  · rw [h3] at hτ'
    obtain rfl := Option.some.inj hτ'
    exact ⟨v, hv, hty⟩

/-- Non-gone entries are free of caller slots and abstract names. -/
theorem nongone_free {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} (h : Inv F Γ σ R) :
    ∀ x, Γ x ≠ some .gone → F.T0 x = none ∧ F.isAbs x = false := by
  intro x hx
  obtain ⟨-, -, hT0, -, -⟩ := h
  by_cases h0 : F.T0 x = none
  · refine ⟨h0, ?_⟩
    cases ha : F.isAbs x with
    | false => rfl
    | true => exact absurd (hT0 x (Or.inr ha)) hx
  · exact absurd (hT0 x (Or.inl h0)) hx

/-- A reference's root is either an owned local or a caller slot (already gone locally). -/
theorem root_slot {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {q : Path}
    (h : Inv F Γ σ R) (hR : RootOK F Γ q) :
    (∃ τ₀, Γ (F.ι q).root = some (.owned τ₀) ∧ F.T0 (F.ι q).root = none) ∨
    (Γ (F.ι q).root = some .gone ∧ F.T0 (F.ι q).root ≠ none) := by
  obtain ⟨-, -, hT0, -, -⟩ := h
  rcases hR with ⟨ha, τ₀, hτ⟩ | ⟨-, hT⟩
  · rw [ι_of_free ha]
    left
    refine ⟨τ₀, hτ, ?_⟩
    cases hT : F.T0 q.root with
    | none => rfl
    | some a =>
      have := hT0 q.root (Or.inl (by rw [hT]; simp))
      rw [hτ] at this
      cases this
  · right
    exact ⟨hT0 _ (Or.inl hT), hT⟩

/-- A concrete root that is not an owned local of the frame and has no caller slot. -/
theorem iroot_ne {F : Frame} {Γ : Ctx} {q : Path} {x : Var} (hR : RootOK F Γ q)
    (hT : F.T0 x = none) (hq : ∀ τ₀, Γ q.root = some (.owned τ₀) → q.root ≠ x) :
    (F.ι q).root ≠ x := by
  rcases hR with ⟨ha, τ₀, hτ⟩ | ⟨-, hT'⟩
  · rw [ι_of_free ha]
    exact hq τ₀ hτ
  · intro e
    rw [e] at hT'
    exact hT' hT

theorem rootOK_setC {F : Frame} {Γ : Ctx} {q : Path} {y : Var} {e : Option Entry}
    (hy : ∀ τ₀, Γ y ≠ some (.owned τ₀)) (hR : RootOK F Γ q) : RootOK F (setC Γ y e) q := by
  rcases hR with ⟨ha, τ₀, hτ⟩ | ⟨ha, hT⟩
  · left
    have hne : q.root ≠ y := fun e' => by
      rw [e'] at hτ
      exact hy τ₀ hτ
    exact ⟨ha, τ₀, by rw [setC_ne _ _ hne]; exact hτ⟩
  · exact Or.inr ⟨ha, hT⟩

theorem storeTyOf_setC_ne (Γ : Ctx) (x : Var) (e : Option Entry) {z : Var} (hz : z ≠ x) :
    storeTyOf (setC Γ x e) z = storeTyOf Γ z := by
  simp [storeTyOf, setC, hz]

theorem storeTyOf_setC_gone (Γ : Ctx) (y : Var) (hy : ∀ τ, Γ y ≠ some (.owned τ)) :
    storeTyOf (setC Γ y (some .gone)) = storeTyOf Γ := by
  funext z
  by_cases hzy : z = y
  · have h0 : storeTyOf Γ y = none := by
      unfold storeTyOf
      cases hΓy : Γ y with
      | none => rfl
      | some e =>
        cases e with
        | owned τ => exact absurd hΓy (hy τ)
        | ref _ _ _ => rfl
        | gone => rfl
    rw [hzy, h0]
    simp [storeTyOf, setC_self]
  · exact storeTyOf_setC_ne Γ y _ hzy

theorem inv_consume {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var} {τ : Ty}
    (h : Inv F Γ σ R) (hy : Γ y = some (.owned τ)) :
    Inv F (consumeVar Γ y) (setSlot σ y none) R := by
  have hyT0 : F.T0 y = none := by
    cases hT : F.T0 y with
    | none => rfl
    | some a =>
      have := h.2.2.1 y (Or.inl (by rw [hT]; simp))
      rw [hy] at this
      cases this
  obtain ⟨hwt, hnone, hT0, hgone, href⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = y
    · rw [hz]
      left
      exact ⟨by simp [setSlot], by rw [fTy_of_none (storeTyOf_consumeVar_self Γ y)]; exact hyT0⟩
    · rw [fTy_pt (storeTyOf_consumeVar_ne Γ y z hz), setSlot_ne _ _ _ _ hz]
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
  · intro x hx
    by_cases hxy : x = y
    · rw [hxy, consumeVar_self]
    · rcases consumeVar_ne_or Γ y x hxy with h1 | h1
      · rw [h1]
        exact hT0 x hx
      · exact h1
  · intro z hz0 hTz
    by_cases hz : z = y
    · rw [hz]
      simp [setSlot]
    · rw [setSlot_ne _ _ _ _ hz]
      by_cases hr : ∃ m q τ', Γ z = some (.ref m q τ')
      · obtain ⟨m, q, τ', hq⟩ := hr
        exact (href z m q τ' hq).1
      · have hnr : ∀ m q τ', Γ z ≠ some (.ref m q τ') := fun m q τ' e => hr ⟨m, q, τ', e⟩
        rw [consumeVar_of_nonref Γ y z hz hnr] at hz0
        exact hgone z hz0 hTz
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
    have hne' : (F.ι q).root ≠ y := iroot_ne h5 hyT0 (fun _ _ => hne)
    refine ⟨by rw [setSlot_ne _ _ _ _ hzy]; exact h1, h2, ?_, ?_, ?_⟩
    · exact (pathTy_congr (fTy_pt (storeTyOf_consumeVar_ne Γ y (F.ι q).root hne'))).trans h3
    · obtain ⟨u, hu⟩ := h4
      exact ⟨u, by rw [resolve_setSlot_ne _ _ _ _ hne']; exact hu⟩
    · rcases h5 with ⟨ha, τ₀, hτ⟩ | ⟨ha, hT⟩
      · left
        refine ⟨ha, τ₀, ?_⟩
        rw [consumeVar_of_nonref Γ y q.root hne
          (by intro m' q' τ' e; rw [hτ] at e; cases e)]
        exact hτ
      · exact Or.inr ⟨ha, hT⟩

theorem inv_bind {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var} {τ : Ty} {v : Val}
    (h : Inv F Γ σ R) (hx : Γ x = none) (hv : HasTy v τ) :
    Inv F (setC Γ x (some (.owned τ))) (setSlot σ x (some v)) R := by
  have hx0 := nongone_free h x (by rw [hx]; simp)
  obtain ⟨hwt, hnone, hT0, hgone, href⟩ := h
  have hTyx : fTy F (setC Γ x (some (.owned τ))) x = some τ :=
    fTy_of_some (by simp [storeTyOf, setC_self])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = x
    · rw [hz]
      right
      exact ⟨v, τ, by simp [setSlot], hTyx, hv⟩
    · rw [fTy_pt (storeTyOf_setC_ne Γ x _ hz), setSlot_ne _ _ _ _ hz]
      exact hwt z
  · intro z hz0
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      rw [setSlot_ne _ _ _ _ hz]
      exact hnone z hz0
  · intro z hz
    by_cases hzx : z = x
    · exfalso
      rw [hzx] at hz
      rcases hz with hz | hz
      · exact hz hx0.1
      · rw [hx0.2] at hz
        cases hz
    · rw [setC_ne _ _ hzx]
      exact hT0 z hz
  · intro z hz0 hTz
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      rw [setSlot_ne _ _ _ _ hz]
      exact hgone z hz0 hTz
  · intro z m q τq hz0
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      obtain ⟨h1, h2, h3, h4, h5⟩ := href z m q τq hz0
      have hne : (F.ι q).root ≠ x := iroot_ne h5 hx0.1 (fun τ₀ hτ e => by
        rw [e, hx] at hτ
        cases hτ)
      refine ⟨by rw [setSlot_ne _ _ _ _ hz]; exact h1, h2, ?_, ?_, ?_⟩
      · exact (pathTy_congr (fTy_pt (storeTyOf_setC_ne Γ x _ hne))).trans h3
      · obtain ⟨u, hu⟩ := h4
        exact ⟨u, by rw [resolve_setSlot_ne _ _ _ _ hne]; exact hu⟩
      · exact rootOK_setC (fun τ₀ e => by rw [hx] at e; cases e) h5

/-- Binding a reference to a valid path under a fresh name: the payload-reference
analogue of `inv_borrow`, with the path's resolution, static type and root condition given. -/
theorem inv_bindRef {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var} {m : Mode}
    {q : Path} {τ : Ty} (h : Inv F Γ σ R) (hy : Γ y = none) (hR : RootOK F Γ q)
    (hpt : pathTy (fTy F Γ) (F.ι q) = some τ) (hres : ∃ u, resolve σ (F.ι q) = some u) :
    Inv F (setC Γ y (some (.ref m q τ))) σ (setR R y (some (m, F.ι q))) := by
  have hy0 := nongone_free h y (by rw [hy]; simp)
  have hFT : fTy F (setC Γ y (some (.ref m q τ))) = fTy F Γ :=
    fTy_congr (storeTy_setC_ref Γ y m q τ hy)
  obtain ⟨hwt, hnone, hT0, hgone, href⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hFT]
    exact hwt
  · intro z hz0
    have hz : z ≠ y := by
      intro e
      rw [e, setC_self] at hz0
      cases hz0
    rw [setC_ne _ _ hz] at hz0
    rw [setR_ne _ _ _ _ hz]
    exact hnone z hz0
  · intro z hz
    by_cases hzy : z = y
    · exfalso
      rw [hzy] at hz
      rcases hz with hz | hz
      · exact hz hy0.1
      · rw [hy0.2] at hz
        cases hz
    · rw [setC_ne _ _ hzy]
      exact hT0 z hz
  · intro z hz0 hTz
    have hz : z ≠ y := by
      intro e
      rw [e, setC_self] at hz0
      cases hz0
    rw [setC_ne _ _ hz] at hz0
    exact hgone z hz0 hTz
  · intro z m' q' τq hz0
    by_cases hz : z = y
    · rw [hz, setC_self] at hz0
      simp only [Option.some.injEq, Entry.ref.injEq] at hz0
      obtain ⟨rfl, rfl, rfl⟩ := hz0
      refine ⟨by rw [hz]; exact (hnone y hy).1, by rw [hz, setR_self], ?_, hres,
        rootOK_setC (fun τ₀ e => by rw [hy] at e; cases e) hR⟩
      · rw [hFT]
        exact hpt
    · rw [setC_ne _ _ hz] at hz0
      obtain ⟨h1, h2, h3, h4, h5⟩ := href z m' q' τq hz0
      refine ⟨h1, ?_, ?_, h4, rootOK_setC (fun τ₀ e => by rw [hy] at e; cases e) h5⟩
      · rw [setR_ne _ _ _ _ hz]
        exact h2
      · rw [hFT]
        exact h3

/-- Ending a reference's scope: setting a non-owned entry to gone keeps the invariant. -/
theorem inv_end {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var}
    (h : Inv F Γ σ R) (hy : ∀ τ, Γ y ≠ some (.owned τ)) :
    Inv F (setC Γ y (some .gone)) σ R := by
  obtain ⟨hwt, hnone, hT0, hgone, href⟩ := h
  have hσy : F.T0 y = none → σ y = none := by
    intro hT
    cases hΓy : Γ y with
    | none => exact (hnone y hΓy).1
    | some e =>
      cases e with
      | owned τ => exact absurd hΓy (hy τ)
      | ref m q τ => exact (href y m q τ hΓy).1
      | gone => exact hgone y hΓy hT
  have hFT : fTy F (setC Γ y (some .gone)) = fTy F Γ := fTy_congr (storeTyOf_setC_gone Γ y hy)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hFT]
    exact hwt
  · intro z hz0
    by_cases hzy : z = y
    · rw [hzy, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hzy] at hz0
      exact hnone z hz0
  · intro z hz
    by_cases hzy : z = y
    · rw [hzy, setC_self]
    · rw [setC_ne _ _ hzy]
      exact hT0 z hz
  · intro z hz0 hTz
    by_cases hzy : z = y
    · subst hzy
      exact hσy hTz
    · rw [setC_ne _ _ hzy] at hz0
      exact hgone z hz0 hTz
  · intro z m q τ hz0
    by_cases hzy : z = y
    · rw [hzy, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hzy] at hz0
      obtain ⟨h1, h2, h3, h4, h5⟩ := href z m q τ hz0
      refine ⟨h1, h2, ?_, h4, rootOK_setC hy h5⟩
      · rw [hFT]
        exact h3

theorem inv_borrow {F : Frame} {Γ : Ctx} {σ : Store} {R : RefEnv} {r : Var} {m : Mode} {p : Path}
    {τ₀ τ : Ty} (h : Inv F Γ σ R) (hr : Γ r = none) (hp : Γ p.root = some (.owned τ₀))
    (hat : Ty.at τ₀ p.steps = some τ) (hpl : plainS p.steps = true) :
    Inv F (setC Γ r (some (.ref m p τ))) σ (setR R r (some (m, F.ι p))) := by
  have hab : F.isAbs p.root = false := (nongone_free h p.root (by rw [hp]; simp)).2
  have hT : storeTyOf Γ p.root = some τ₀ := by simp [storeTyOf, hp]
  obtain ⟨v, hv, hvty⟩ := inv_owned h hp
  have hres : ∃ u, resolve σ (F.ι p) = some u := by
    rw [ι_of_free hab]
    obtain ⟨u, hu⟩ := get_fst_snd p.steps v τ₀ τ hvty (plainS_mem p.steps hpl) hat
    exact ⟨u, by unfold resolve; rw [hv]; exact hu⟩
  have hpt : pathTy (fTy F Γ) (F.ι p) = some τ := by
    rw [ι_of_free hab]
    unfold pathTy
    rw [fTy_of_some hT]
    exact hat
  exact inv_bindRef h hr (Or.inl ⟨hab, τ₀, hp⟩) hpt hres

/-- A write-kill that is sound for a frame keeps the store typing of every context. -/
theorem fTy_kill {F : Frame} {K : Kill} (hK : KillSound F K) (w : Path) (tw : Ty) (Γ : Ctx) :
    fTy F (K w tw Γ) = fTy F Γ := by
  funext z
  have h : storeTyOf (K w tw Γ) z = storeTyOf Γ z := by
    rcases hK.keep w tw Γ z with h1 | ⟨h1, m, q, t, hΓ⟩
    · unfold storeTyOf
      rw [h1]
    · unfold storeTyOf
      rw [h1]
      simp [hΓ]
  unfold fTy
  rw [h]

/-- A write-kill keeps owned entries owned, so root conditions survive it. -/
theorem rootOK_kill {F : Frame} {K : Kill} (hK : KillSound F K) {Γ : Ctx} {q : Path}
    (w : Path) (tw : Ty) (hR : RootOK F Γ q) : RootOK F (K w tw Γ) q := by
  rcases hR with ⟨ha, τ₀, hτ⟩ | ⟨ha, hT⟩
  · refine Or.inl ⟨ha, τ₀, ?_⟩
    rcases hK.keep w tw Γ q.root with h1 | ⟨-, m', q', t', hr⟩
    · exact h1.trans hτ
    · rw [hτ] at hr
      cases hr
  · exact Or.inr ⟨ha, hT⟩

/-- Writing a value at a path, under a sound write-kill. The write lands at the concrete path
`F.ι p`, whose root is an owned local or a caller slot (`RootOK`). -/
theorem inv_write {F : Frame} {K : Kill} (hK : KillSound F K) {Γ : Ctx} {σ σ' : Store}
    {R : RefEnv} {p : Path} {v : Val} {τ : Ty}
    (h : Inv F Γ σ R) (hpt : pathTy (fTy F Γ) (F.ι p) = some τ) (hv : HasTy v τ)
    (hroot : RootOK F Γ p) (hw : write σ (F.ι p) v = some σ') :
    Inv F (K p τ Γ) σ' R := by
  have hrs := root_slot h hroot
  have hzr : ∀ z, (Γ z = none ∨ (∃ m q t, Γ z = some (.ref m q t)) ∨
      (Γ z = some .gone ∧ F.T0 z = none)) → z ≠ (F.ι p).root := by
    intro z hz e
    subst e
    rcases hrs with ⟨τ₀, ho, -⟩ | ⟨hg, hT⟩
    · rcases hz with h1 | ⟨m, q, t, h1⟩ | ⟨h1, -⟩
      · rw [ho] at h1
        cases h1
      · rw [ho] at h1
        cases h1
      · rw [ho] at h1
        cases h1
    · rcases hz with h1 | ⟨m, q, t, h1⟩ | ⟨-, h2⟩
      · rw [hg] at h1
        cases h1
      · rw [hg] at h1
        cases h1
      · exact hT h2
  obtain ⟨hwt, hnone, hT0, hgone, href⟩ := h
  have hFT : fTy F (K p τ Γ) = fTy F Γ := fTy_kill hK p τ Γ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hFT]
    exact write_preserves_wellTyped hwt hpt hv hw
  · intro z hz0
    rcases hK.keep p τ Γ z with h1 | ⟨h1, -⟩
    · have hΓ : Γ z = none := h1.symm.trans hz0
      refine ⟨?_, (hnone z hΓ).2⟩
      rw [write_slot hw z (hzr z (Or.inl hΓ))]
      exact (hnone z hΓ).1
    · rw [h1] at hz0
      cases hz0
  · intro z hz
    rcases hK.keep p τ Γ z with h1 | ⟨h1, -⟩
    · rw [h1]
      exact hT0 z hz
    · exact h1
  · intro z hz0 hT
    rcases hK.keep p τ Γ z with h1 | ⟨h1, m, q, t, hΓ⟩
    · have hΓ : Γ z = some .gone := h1.symm.trans hz0
      rw [write_slot hw z (hzr z (Or.inr (Or.inr ⟨hΓ, hT⟩)))]
      exact hgone z hΓ hT
    · rw [write_slot hw z (hzr z (Or.inr (Or.inl ⟨m, q, t, hΓ⟩)))]
      exact (href z m q t hΓ).1
  · intro z m q t hz0
    rcases hK.keep p τ Γ z with h1 | ⟨h1, -⟩
    · have hΓ : Γ z = some (.ref m q t) := h1.symm.trans hz0
      obtain ⟨hs, hR, hpt', hres, hroot'⟩ := href z m q t hΓ
      obtain ⟨u, hu⟩ := hres
      have hnot := hK.survive Γ z m q t p τ (nongone_free ⟨hwt, hnone, hT0, hgone, href⟩)
        hΓ h1 hpt hpt' hroot' hroot
      obtain ⟨u', hu', -⟩ := write_survives hwt hpt hv hw hu hpt' hnot
      refine ⟨?_, hR, ?_, ⟨u', hu'⟩, rootOK_kill hK p τ hroot'⟩
      · rw [write_slot hw z (hzr z (Or.inr (Or.inl ⟨m, q, t, hΓ⟩)))]
        exact hs
      · rw [hFT]
        exact hpt'
    · rw [h1] at hz0
      cases hz0

end Iona
