import Iona.Core.Invariant
import Iona.Core.Typing
import Iona.Core.Eval

/-!
Soundness of a well-typed command under a frame and a row: progress, preservation of `Inv`, and
stability of the caller's store. A caller path is unchanged by a command when no writable path of
the row is comparable with it. Closed programs are the instance `Frame.closed` with the closed row.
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

/-- A write to `π` reaches `q` by a payload step: `q` is `π` followed by a path that passes
through a sum variant. -/
def PayExt (π q : Path) : Prop :=
  q.root = π.root ∧ ∃ s, q.steps = π.steps ++ s ∧ (Step.inl ∈ s ∨ Step.inr ∈ s)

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

/-- The frame soundness theorem: preservation of `Inv`, stability of caller paths outside the
writable paths, and survival of caller paths through the writes of the row. -/
theorem frame_sound {F : Frame} {E : Row} {Γ : Ctx} {c : Cmd} {Γ' : Ctx}
    (hK : KillSound F E.kill) (h : HasCmd E Γ c Γ') :
    ∀ (σ : Store) (R : RefEnv), Inv F Γ σ R →
      ∃ σ' R', eval σ R c = some (σ', R') ∧ Inv F Γ' σ' R' ∧
        (∀ q : Path, F.T0 q.root ≠ none →
          (∀ w, E.canWrite w = true → ¬ Path.Comparable (F.ι w) q) →
          resolve σ' q = resolve σ q) ∧
        (∀ (q : Path) (t : Ty), F.T0 q.root ≠ none → pathTy F.T0 q = some t →
          (∃ u, resolve σ q = some u) → (∀ w, E.canWrite w = true → ¬ PayExt (F.ι w) q) →
          ∃ u', resolve σ' q = some u' ∧ HasTy u' t) := by
  have hKw : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
      E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone :=
    fun w tw Δ z => (hK.keep w tw Δ z).elim Or.inl (fun h => Or.inr h.1)
  induction h with
  | skip Γ =>
    intro σ R hI
    exact ⟨σ, R, rfl, hI, fixed_conj hI (fixed_refl F σ)⟩
  | @seq Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro σ R hI
    obtain ⟨σ1, R1, e1, I1, S1, Z1⟩ := ih1 σ R hI
    obtain ⟨σ2, R2, e2, I2, S2, Z2⟩ := ih2 σ1 R1 I1
    exact ⟨σ2, R2, by simp [eval, e1, e2], I2,
      fun q hq hall => (S2 q hq hall).trans (S1 q hq hall),
      fun q t hq hpt hres hall => by
        obtain ⟨u1, h1, -⟩ := Z1 q t hq hpt hres hall
        exact Z2 q t hq hpt ⟨u1, h1⟩ hall⟩
  | @lit Γ x n hx =>
    intro σ R hI
    exact ⟨setSlot σ x (some (.int n)), R, rfl, inv_bind hI hx (HasTy.int n),
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx) (fixed_refl F σ))⟩
  | @move Γ x y τ hx hy =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    have hx' : consumeVar Γ y x = none :=
      (consumeVar_of_nonref Γ y x (ne_of_none_owned hx hy) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ y none) x (some v), R, by simp [eval, hv], inv_bind I1 hx' hty,
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx)
        (fixed_setSlot y none (T0_none_of_owned hI hy) (fixed_refl F σ)))⟩
  | @copy Γ x y τ hx hy hc =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    exact ⟨setSlot σ x (some v), R, by simp [eval, hv], inv_bind hI hx hty,
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx) (fixed_refl F σ))⟩
  | @pair Γ x a b τa τb hx ha hb =>
    intro σ R hI
    obtain ⟨va, hva, htya⟩ := inv_owned hI ha
    have I1 := inv_consume hI ha
    obtain ⟨vb, hvb, htyb⟩ := inv_owned I1 hb
    have I2 := inv_consume I1 hb
    have hba : b ≠ a := fun e => by
      rw [e, consumeVar_self] at hb
      cases hb
    have hσb : σ b = some vb := by
      rw [setSlot_ne _ _ _ _ hba] at hvb
      exact hvb
    have hx1 : consumeVar Γ a x = none :=
      (consumeVar_of_nonref Γ a x (ne_of_none_owned hx ha) (nonref_of_none hx)).trans hx
    have hx2 : consumeVar (consumeVar Γ a) b x = none :=
      (consumeVar_of_nonref _ b x (ne_of_none_owned hx1 hb) (nonref_of_none hx1)).trans hx1
    exact ⟨setSlot (setSlot (setSlot σ a none) b none) x (some (.pair va vb)), R,
      by simp [eval, hva, hσb], inv_bind I2 hx2 (HasTy.pair htya htyb),
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx)
        (fixed_setSlot b none (T0_none_of_owned I1 hb)
          (fixed_setSlot a none (T0_none_of_owned hI ha) (fixed_refl F σ))))⟩
  | @inl Γ x a τa t hx ha =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI ha
    have I1 := inv_consume hI ha
    have hx' : consumeVar Γ a x = none :=
      (consumeVar_of_nonref Γ a x (ne_of_none_owned hx ha) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ a none) x (some (.inl v)), R, by simp [eval, hv],
      inv_bind I1 hx' (HasTy.inl hty),
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx)
        (fixed_setSlot a none (T0_none_of_owned hI ha) (fixed_refl F σ)))⟩
  | @inr Γ x b τb s hx hb =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hb
    have I1 := inv_consume hI hb
    have hx' : consumeVar Γ b x = none :=
      (consumeVar_of_nonref Γ b x (ne_of_none_owned hx hb) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ b none) x (some (.inr v)), R, by simp [eval, hv],
      inv_bind I1 hx' (HasTy.inr hty),
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx)
        (fixed_setSlot b none (T0_none_of_owned hI hb) (fixed_refl F σ)))⟩
  | @unpair Γ a b x τa τb hx ha hb hab =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hx
    obtain ⟨va, vb, rfl, hta, htb⟩ : ∃ va vb, v = .pair va vb ∧ HasTy va τa ∧ HasTy vb τb := by
      cases hty with
      | pair h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    have I1 := inv_consume hI hx
    have ha1 : consumeVar Γ x a = none :=
      (consumeVar_of_nonref Γ x a (ne_of_none_owned ha hx) (nonref_of_none ha)).trans ha
    have I2 := inv_bind I1 ha1 hta
    have hb1 : setC (consumeVar Γ x) a (some (.owned τa)) b = none := by
      rw [setC_ne _ _ hab.symm]
      exact (consumeVar_of_nonref Γ x b (ne_of_none_owned hb hx) (nonref_of_none hb)).trans hb
    have I3 := inv_bind I2 hb1 htb
    exact ⟨setSlot (setSlot (setSlot σ x none) a (some va)) b (some vb), R,
      by simp [eval, hv], I3,
      fixed_conj hI (fixed_setSlot b _ (T0_none_of_none I2 hb1)
        (fixed_setSlot a _ (T0_none_of_none I1 ha1)
          (fixed_setSlot x none (T0_none_of_owned hI hx) (fixed_refl F σ))))⟩
  | @case Γ Γ₁ Γ₂ x y c₁ c₂ a b hx hy h1 h2 hΓ ih1 ih2 =>
    intro σ R hI
    obtain ⟨w, hw, hty⟩ := inv_owned hI hx
    have hy' : consumeVar Γ x y = none :=
      (consumeVar_of_nonref Γ x y (ne_of_none_owned hy hx) (nonref_of_none hy)).trans hy
    have I1 := inv_consume hI hx
    cases hty with
    | inl h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I', S, Z⟩ := ih1 _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, I',
        fun q hq hall => (S q hq hall).trans (resolve_fixed
          (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
            (T0_none_of_owned hI hx) (fixed_refl F σ))) q hq),
        surv_comp hI (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
          (T0_none_of_owned hI hx) (fixed_refl F σ))) Z⟩
    | inr h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I', S, Z⟩ := ih2 _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, by rw [hΓ]; exact I',
        fun q hq hall => (S q hq hall).trans (resolve_fixed
          (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
            (T0_none_of_owned hI hx) (fixed_refl F σ))) q hq),
        surv_comp hI (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
          (T0_none_of_owned hI hx) (fixed_refl F σ))) Z⟩
  | @borrow Γ r m p τ₀ τ hr hp hat hpl =>
    intro σ R hI
    have hι : F.ι p = p := ι_of_free (nongone_free hI p.root (by rw [hp]; simp)).2
    have I' := inv_borrow (m := m) hI hr hp hat hpl
    rw [hι] at I'
    exact ⟨σ, setR R r (some (m, p)), rfl, I', fixed_conj hI (fixed_refl F σ)⟩
  | @read Γ x r m p τ hx hr hc hrd =>
    intro σ R hI
    obtain ⟨-, hRr, hpt, hu, -⟩ := hI.2.2.2.2 r m p τ hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u τ := resolve_wellTyped hI.1 hu hpt
    exact ⟨setSlot σ x (some u), R, by simp [eval, hRr, hu], inv_bind hI hx hty,
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx) (fixed_refl F σ))⟩
  | @assign Γ r y p τ hr hy hcr hcw =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    obtain ⟨-, hRr, hpt, hu, hpo⟩ := I1.2.2.2.2 r .edit p τ hcr
    obtain ⟨u, hu'⟩ := hu
    obtain ⟨σ2, hw⟩ := write_exists v hu'
    have hyT := T0_none_of_owned hI hy
    exact ⟨σ2, R, by simp [eval, hRr, hv, hw], inv_write hK I1 hpt hty hpo hw,
      fun q hq hall => by
        rw [write_incomparable hw (hall p hcw)]
        exact resolve_fixed (fixed_setSlot y none hyT (fixed_refl F σ)) q hq,
      fun q t hq hpq hres hall => by
        obtain ⟨u, hu⟩ := hres
        have hu' : resolve (setSlot σ y none) q = some u := by
          rw [resolve_fixed (fixed_setSlot y none hyT (fixed_refl F σ)) q hq]
          exact hu
        have hτ : pathTy (fTy F (consumeVar Γ y)) q = some t := (pathTy_T0 I1 hq).trans hpq
        exact write_survives I1.1 hpt hty hw hu' hτ (hall p hcw)⟩
  | @drop Γ x τ hx =>
    intro σ R hI
    exact ⟨setSlot σ x none, R, rfl, inv_consume hI hx,
      fixed_conj hI (fixed_setSlot x none (T0_none_of_owned hI hx) (fixed_refl F σ))⟩
  | @matchRef Γ Γ₁ Γ₂ r y c₁ c₂ m p a b hr hy h1 h2 hΓ hrd ih1 ih2 =>
    intro σ R hI
    obtain ⟨-, hRr, hpt, hu, hpo⟩ := hI.2.2.2.2 r m p (.sum a b) hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u (.sum a b) := resolve_wellTyped hI.1 hu hpt
    rcases hasTy_sum_cases hty with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, (F.ι p).ext .inl))) c₁ := by
        simp [eval, hRr, hu]
      have hy1 : ∀ τ, Γ₁ y ≠ some (.owned τ) := by
        obtain ⟨e', he', hn'⟩ := hasCmd_keeps hKw h1 y (.ref m (p.ext .inl) a)
          (by rw [setC_self]) (fun τ h => by cases h)
        intro τ e
        exact hn' τ (Option.some.inj (he'.symm.trans e))
      have hpt' : pathTy (fTy F Γ) (F.ι (p.ext .inl)) = some a := by
        rw [ι_ext]
        exact pathTy_ext_inl hpt
      have hres : ∃ u', resolve σ (F.ι (p.ext .inl)) = some u' := by
        rw [ι_ext]
        exact ⟨w, resolve_ext_inl hu hw⟩
      have hb := inv_bindRef (m := m) (q := p.ext .inl) hI hy (rootOK_ext _ hpo) hpt' hres
      rw [ι_ext] at hb
      obtain ⟨σ1, R1, e1, I1, S1, Z1⟩ := ih1 σ _ hb
      refine ⟨σ1, R1, ?_, inv_end I1 hy1, S1, Z1⟩
      rw [hev]
      exact e1
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, (F.ι p).ext .inr))) c₂ := by
        simp [eval, hRr, hu]
      have hy2 : ∀ τ, Γ₂ y ≠ some (.owned τ) := by
        obtain ⟨e', he', hn'⟩ := hasCmd_keeps hKw h2 y (.ref m (p.ext .inr) b)
          (by rw [setC_self]) (fun τ h => by cases h)
        intro τ e
        exact hn' τ (Option.some.inj (he'.symm.trans e))
      have hpt' : pathTy (fTy F Γ) (F.ι (p.ext .inr)) = some b := by
        rw [ι_ext]
        exact pathTy_ext_inr hpt
      have hres : ∃ u', resolve σ (F.ι (p.ext .inr)) = some u' := by
        rw [ι_ext]
        exact ⟨w, resolve_ext_inr hu hw⟩
      have hb := inv_bindRef (m := m) (q := p.ext .inr) hI hy (rootOK_ext _ hpo) hpt' hres
      rw [ι_ext] at hb
      obtain ⟨σ2, R2, e2, I2, S2, Z2⟩ := ih2 σ _ hb
      refine ⟨σ2, R2, ?_, ?_, S2, Z2⟩
      · rw [hev]
        exact e2
      · rw [hΓ]
        exact inv_end I2 hy2
  | @reborrow Γ r s m p a b τ step hr hs hat =>
    intro σ R hI
    obtain ⟨-, hRs, hpt, hu, hpo⟩ := hI.2.2.2.2 s m p (.prod a b) hs
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u (.prod a b) := resolve_wellTyped hI.1 hu hpt
    have hfs : ∀ x ∈ [step], x = .fst ∨ x = .snd := by
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]
      cases step with
      | fst => exact Or.inl rfl
      | snd => exact Or.inr rfl
      | inl => simp [Ty.at] at hat
      | inr => simp [Ty.at] at hat
    obtain ⟨w, hw⟩ := get_fst_snd [step] u (.prod a b) τ hty hfs hat
    have hres : ∃ w', resolve σ (F.ι (p.ext step)) = some w' := by
      rw [ι_ext]
      exact ⟨w, by rw [resolve_ext, hu]; simp [hw]⟩
    have hpt' : pathTy (fTy F Γ) (F.ι (p.ext step)) = some τ := by
      rw [ι_ext, pathTy_ext, hpt]
      exact hat
    have hI' := inv_bindRef (m := m) (q := p.ext step) hI hr (rootOK_ext _ hpo) hpt' hres
    rw [ι_ext] at hI'
    exact ⟨σ, setR R r (some (m, (F.ι p).ext step)), by simp [eval, hRs], hI',
      fixed_conj hI (fixed_refl F σ)⟩

end Iona
