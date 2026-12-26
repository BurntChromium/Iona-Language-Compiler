import Iona.Core.Invariant
import Iona.Core.Typing
import Iona.Core.Eval
import Iona.Core.CallEntry
import Iona.Core.CallReturn
import Iona.Core.FrameLemmas
import Iona.Core.RetSound
import Iona.Core.FrameCall
import Iona.Core.InvBelow

/-!
Soundness of a well-typed command under a frame and a row: progress, preservation of `Inv`, and
stability of the caller's store. A caller path is unchanged by a command when no writable path of
the row is comparable with it. Closed programs are the instance `Frame.closed` with the closed row.
-/

namespace Iona

/-- The frame soundness theorem: preservation of `Inv`, stability of caller paths outside the
writable paths, and survival of caller paths through the writes of the row. -/
theorem frame_sound {E : Row} {Γ : Ctx} {c : Cmd} {Γ' : Ctx} (h : HasCmd E Γ c Γ') :
    ∀ (F : Frame) (_hK : KillSound F E.kill)
      (_hD : ∀ a b, a ≠ b → F.isAbs a = true → F.isAbs b = true → E.dis a b = true →
        ¬ Path.Comparable (F.θ a) (F.θ b))
      (σ : Store) (R : RefEnv), Inv F Γ σ R →
      ∃ σ' R', eval σ R c = some (σ', R') ∧ Inv F Γ' σ' R' ∧
        (∀ q : Path, F.T0 q.root ≠ none →
          (∀ w, E.canWrite w = true → ¬ Path.Comparable (F.ι w) q) →
          resolve σ' q = resolve σ q) ∧
        (∀ (q : Path) (t : Ty), F.T0 q.root ≠ none → pathTy F.T0 q = some t →
          (∃ u, resolve σ q = some u) → (∀ w, E.canWrite w = true → ¬ PayExt (F.ι w) q) →
          ∃ u', resolve σ' q = some u' ∧ HasTy u' t) := by
  induction h with
  | @skip E Γ =>
    intro F hK hD σ R hI
    exact ⟨σ, R, rfl, hI, fixed_conj hI (fixed_refl F σ)⟩
  | @seq E Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro F hK hD σ R hI
    obtain ⟨σ1, R1, e1, I1, S1, Z1⟩ := ih1 F hK hD σ R hI
    obtain ⟨σ2, R2, e2, I2, S2, Z2⟩ := ih2 F hK hD σ1 R1 I1
    exact ⟨σ2, R2, by simp [eval, e1, e2], I2,
      fun q hq hall => (S2 q hq hall).trans (S1 q hq hall),
      fun q t hq hpt hres hall => by
        obtain ⟨u1, h1, -⟩ := Z1 q t hq hpt hres hall
        exact Z2 q t hq hpt ⟨u1, h1⟩ hall⟩
  | @lit E Γ x n hx =>
    intro F hK hD σ R hI
    exact ⟨setSlot σ x (some (.int n)), R, rfl, inv_bind hI hx (HasTy.int n),
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx) (fixed_refl F σ))⟩
  | @move E Γ x y τ hx hy =>
    intro F hK hD σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    have hx' : consumeVar Γ y x = none :=
      (consumeVar_of_nonref Γ y x (ne_of_none_owned hx hy) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ y none) x (some v), R, by simp [eval, hv], inv_bind I1 hx' hty,
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx)
        (fixed_setSlot y none (T0_none_of_owned hI hy) (fixed_refl F σ)))⟩
  | @copy E Γ x y τ hx hy hc =>
    intro F hK hD σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    exact ⟨setSlot σ x (some v), R, by simp [eval, hv], inv_bind hI hx hty,
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx) (fixed_refl F σ))⟩
  | @pair E Γ x a b τa τb hx ha hb =>
    intro F hK hD σ R hI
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
  | @inl E Γ x a τa t hx ha =>
    intro F hK hD σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI ha
    have I1 := inv_consume hI ha
    have hx' : consumeVar Γ a x = none :=
      (consumeVar_of_nonref Γ a x (ne_of_none_owned hx ha) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ a none) x (some (.inl v)), R, by simp [eval, hv],
      inv_bind I1 hx' (HasTy.inl hty),
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx)
        (fixed_setSlot a none (T0_none_of_owned hI ha) (fixed_refl F σ)))⟩
  | @inr E Γ x b τb s hx hb =>
    intro F hK hD σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hb
    have I1 := inv_consume hI hb
    have hx' : consumeVar Γ b x = none :=
      (consumeVar_of_nonref Γ b x (ne_of_none_owned hx hb) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ b none) x (some (.inr v)), R, by simp [eval, hv],
      inv_bind I1 hx' (HasTy.inr hty),
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx)
        (fixed_setSlot b none (T0_none_of_owned hI hb) (fixed_refl F σ)))⟩
  | @unpair E Γ a b x τa τb hx ha hb hab =>
    intro F hK hD σ R hI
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
  | @case E Γ Γ₁ Γ₂ Γ' x y c₁ c₂ a b hx hy h1 h2 hb1 hb2 ih1 ih2 =>
    intro F hK hD σ R hI
    obtain ⟨w, hw, hty⟩ := inv_owned hI hx
    have hy' : consumeVar Γ x y = none :=
      (consumeVar_of_nonref Γ x y (ne_of_none_owned hy hx) (nonref_of_none hy)).trans hy
    have I1 := inv_consume hI hx
    cases hty with
    | inl h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I', S, Z⟩ := ih1 F hK hD _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, inv_below I' hb1,
        fun q hq hall => (S q hq hall).trans (resolve_fixed
          (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
            (T0_none_of_owned hI hx) (fixed_refl F σ))) q hq),
        surv_comp hI (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
          (T0_none_of_owned hI hx) (fixed_refl F σ))) Z⟩
    | inr h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I', S, Z⟩ := ih2 F hK hD _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, inv_below I' hb2,
        fun q hq hall => (S q hq hall).trans (resolve_fixed
          (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
            (T0_none_of_owned hI hx) (fixed_refl F σ))) q hq),
        surv_comp hI (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
          (T0_none_of_owned hI hx) (fixed_refl F σ))) Z⟩
  | @borrow E Γ r m p τ₀ τ hr hp hat hpl =>
    intro F hK hD σ R hI
    have hι : F.ι p = p := ι_of_free (nongone_free hI p.root (by rw [hp]; simp)).2
    have I' := inv_borrow (m := m) hI hr hp hat hpl
    rw [hι] at I'
    exact ⟨σ, setR R r (some (m, p)), rfl, I', fixed_conj hI (fixed_refl F σ)⟩
  | @read E Γ x r m P τ hx hr hc hrd =>
    intro F hK hD σ R hI
    obtain ⟨-, o, ho, hRr, hpt, hu, -⟩ := hI.2.2.2.2 r m P τ hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u τ := resolve_wellTyped hI.1 hu hpt
    exact ⟨setSlot σ x (some u), R, by simp [eval, hRr, hu], inv_bind hI hx hty,
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx) (fixed_refl F σ))⟩
  | @assign E Γ r y P τ hr hy hcr hcw =>
    intro F hK hD σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    obtain ⟨-, o, ho, hRr, hpt, hu, hpo⟩ := I1.2.2.2.2 r .edit P τ hcr
    obtain ⟨u, hu'⟩ := hu
    obtain ⟨σ2, hw⟩ := write_exists v hu'
    have hyT := T0_none_of_owned hI hy
    have hmem : (o, τ) ∈ P.map (fun p => (p, τ)) := List.mem_map.mpr ⟨o, ho, rfl⟩
    exact ⟨σ2, R, by simp [eval, hRr, hv, hw], inv_write_all hK I1 hmem hpt hty hpo hw,
      fun q hq hall => by
        rw [write_incomparable hw (hall o (hcw o ho))]
        exact resolve_fixed (fixed_setSlot y none hyT (fixed_refl F σ)) q hq,
      fun q t hq hpq hres hall => by
        obtain ⟨u, hu⟩ := hres
        have hu' : resolve (setSlot σ y none) q = some u := by
          rw [resolve_fixed (fixed_setSlot y none hyT (fixed_refl F σ)) q hq]
          exact hu
        have hτ : pathTy (fTy F (consumeVar Γ y)) q = some t := (pathTy_T0 I1 hq).trans hpq
        exact write_survives I1.1 hpt hty hw hu' hτ (hall o (hcw o ho))⟩
  | @drop E Γ x τ hx =>
    intro F hK hD σ R hI
    exact ⟨setSlot σ x none, R, rfl, inv_consume hI hx,
      fixed_conj hI (fixed_setSlot x none (T0_none_of_owned hI hx) (fixed_refl F σ))⟩
  | @matchRef E Γ Γ₁ Γ₂ Γ' r y c₁ c₂ m P a b hr hy h1 h2 hb1 hb2 _hΓ' hrd ih1 ih2 =>
    intro F hK hD σ R hI
    obtain ⟨-, o, ho, hRr, hpt, hu, hpo⟩ := hI.2.2.2.2 r m P (.sum a b) hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u (.sum a b) := resolve_wellTyped hI.1 hu hpt
    rcases hasTy_sum_cases hty with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, (F.ι o).ext .inl))) c₁ := by
        simp [eval, hRr, hu]
      have hpt' : pathTy (fTy F Γ) (F.ι (o.ext .inl)) = some a := by
        rw [ι_ext]
        exact pathTy_ext_inl hpt
      have hres : ∃ u', resolve σ (F.ι (o.ext .inl)) = some u' := by
        rw [ι_ext]
        exact ⟨w, resolve_ext_inl hu hw⟩
      have hb := inv_bindRef (m := m) (ps := P.map fun p => p.ext .inl) (q := o.ext .inl) hI hy
        (List.mem_map_of_mem ho) (rootOK_ext _ hpo) hpt' hres
      rw [ι_ext] at hb
      obtain ⟨σ1, R1, e1, I1, S1, Z1⟩ := ih1 F hK hD σ _ hb
      refine ⟨σ1, R1, ?_, inv_below I1 hb1, S1, Z1⟩
      rw [hev]
      exact e1
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, (F.ι o).ext .inr))) c₂ := by
        simp [eval, hRr, hu]
      have hpt' : pathTy (fTy F Γ) (F.ι (o.ext .inr)) = some b := by
        rw [ι_ext]
        exact pathTy_ext_inr hpt
      have hres : ∃ u', resolve σ (F.ι (o.ext .inr)) = some u' := by
        rw [ι_ext]
        exact ⟨w, resolve_ext_inr hu hw⟩
      have hb := inv_bindRef (m := m) (ps := P.map fun p => p.ext .inr) (q := o.ext .inr) hI hy
        (List.mem_map_of_mem ho) (rootOK_ext _ hpo) hpt' hres
      rw [ι_ext] at hb
      obtain ⟨σ2, R2, e2, I2, S2, Z2⟩ := ih2 F hK hD σ _ hb
      refine ⟨σ2, R2, ?_, inv_below I2 hb2, S2, Z2⟩
      rw [hev]
      exact e2
  | @reborrow E Γ r s m P a b τ step hr hs hat =>
    intro F hK hD σ R hI
    obtain ⟨-, o, ho, hRs, hpt, hu, hpo⟩ := hI.2.2.2.2 s m P (.prod a b) hs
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
    have hres : ∃ w', resolve σ (F.ι (o.ext step)) = some w' := by
      rw [ι_ext]
      exact ⟨w, by rw [resolve_ext, hu]; simp [hw]⟩
    have hpt' : pathTy (fTy F Γ) (F.ι (o.ext step)) = some τ := by
      rw [ι_ext, pathTy_ext, hpt]
      exact hat
    have hI' := inv_bindRef (m := m) (ps := P.map fun p => p.ext step) (q := o.ext step) hI hr
      (List.mem_map_of_mem ho) (rootOK_ext _ hpo) hpt' hres
    rw [ι_ext] at hI'
    exact ⟨σ, setR R r (some (m, (F.ι o).ext step)), by simp [eval, hRs], hI',
      fixed_conj hI (fixed_refl F σ)⟩
  | @refcopy E Γ r s m P τ hr hs =>
    intro F hK hD σ R hI
    obtain ⟨-, o, ho, hRs, hpt, hres, hro⟩ := hI.2.2.2.2 s m P τ hs
    have hI' := inv_bindRef (m := m) (ps := P) (q := o) hI hr ho hro hpt hres
    exact ⟨σ, setR R r (some (m, F.ι o)), by simp [eval, hRs], hI',
      fixed_conj hI (fixed_refl F σ)⟩
  | @call E Γ a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body m₁ m₂ P₁ P₂ t₁ t₂ t Δ' Γ'
      hxa hr1 hr2 hnd hnone hW hR hdis _hbody hret ihb =>
    exact call_sound hxa hr1 hr2 hnd hnone hW hR hdis ihb hret

end Iona
