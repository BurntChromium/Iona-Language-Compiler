import Iona.Core.Invariant
import Iona.Core.Typing
import Iona.Core.Eval
import Iona.Core.CallEntry
import Iona.Core.CallReturn
import Iona.Core.FrameLemmas
import Iona.Core.RetSound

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
  | @case E Γ Γ₁ Γ₂ x y c₁ c₂ a b hx hy h1 h2 hΓ ih1 ih2 =>
    intro F hK hD σ R hI
    obtain ⟨w, hw, hty⟩ := inv_owned hI hx
    have hy' : consumeVar Γ x y = none :=
      (consumeVar_of_nonref Γ x y (ne_of_none_owned hy hx) (nonref_of_none hy)).trans hy
    have I1 := inv_consume hI hx
    cases hty with
    | inl h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I', S, Z⟩ := ih1 F hK hD _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, I',
        fun q hq hall => (S q hq hall).trans (resolve_fixed
          (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
            (T0_none_of_owned hI hx) (fixed_refl F σ))) q hq),
        surv_comp hI (fixed_setSlot y _ (T0_none_of_none I1 hy') (fixed_setSlot x none
          (T0_none_of_owned hI hx) (fixed_refl F σ))) Z⟩
    | inr h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I', S, Z⟩ := ih2 F hK hD _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, by rw [hΓ]; exact I',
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
  | @read E Γ x r m p τ hx hr hc hrd =>
    intro F hK hD σ R hI
    obtain ⟨-, hRr, hpt, hu, -⟩ := hI.2.2.2.2 r m p τ hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u τ := resolve_wellTyped hI.1 hu hpt
    exact ⟨setSlot σ x (some u), R, by simp [eval, hRr, hu], inv_bind hI hx hty,
      fixed_conj hI (fixed_setSlot x _ (T0_none_of_none hI hx) (fixed_refl F σ))⟩
  | @assign E Γ r y p τ hr hy hcr hcw =>
    intro F hK hD σ R hI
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
  | @drop E Γ x τ hx =>
    intro F hK hD σ R hI
    exact ⟨setSlot σ x none, R, rfl, inv_consume hI hx,
      fixed_conj hI (fixed_setSlot x none (T0_none_of_owned hI hx) (fixed_refl F σ))⟩
  | @matchRef E Γ Γ₁ Γ₂ r y c₁ c₂ m p a b hr hy h1 h2 hΓ hrd ih1 ih2 =>
    intro F hK hD σ R hI
    obtain ⟨-, hRr, hpt, hu, hpo⟩ := hI.2.2.2.2 r m p (.sum a b) hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u (.sum a b) := resolve_wellTyped hI.1 hu hpt
    rcases hasTy_sum_cases hty with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, (F.ι p).ext .inl))) c₁ := by
        simp [eval, hRr, hu]
      have hy1 : ∀ τ, Γ₁ y ≠ some (.owned τ) := by
        obtain ⟨e', he', hn'⟩ := hasCmd_keeps h1 (kill_weak hK) y (.ref m (p.ext .inl) a)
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
      obtain ⟨σ1, R1, e1, I1, S1, Z1⟩ := ih1 F hK hD σ _ hb
      refine ⟨σ1, R1, ?_, inv_end I1 hy1, S1, Z1⟩
      rw [hev]
      exact e1
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, (F.ι p).ext .inr))) c₂ := by
        simp [eval, hRr, hu]
      have hy2 : ∀ τ, Γ₂ y ≠ some (.owned τ) := by
        obtain ⟨e', he', hn'⟩ := hasCmd_keeps h2 (kill_weak hK) y (.ref m (p.ext .inr) b)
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
      obtain ⟨σ2, R2, e2, I2, S2, Z2⟩ := ih2 F hK hD σ _ hb
      refine ⟨σ2, R2, ?_, ?_, S2, Z2⟩
      · rw [hev]
        exact e2
      · rw [hΓ]
        exact inv_end I2 hy2
  | @reborrow E Γ r s m p a b τ step hr hs hat =>
    intro F hK hD σ R hI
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

  | @refcopy E Γ r s m p τ hr hs =>
    intro F hK hD σ R hI
    obtain ⟨-, hRs, hpt, hres, hro⟩ := hI.2.2.2.2 s m p τ hs
    have hI' := inv_bindRef (m := m) (q := p) hI hr hro hpt hres
    exact ⟨σ, setR R r (some (m, F.ι p)), by simp [eval, hRs], hI',
      fixed_conj hI (fixed_refl F σ)⟩
  | @call E Γ a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body m₁ m₂ p₁ p₂ t₁ t₂ t Δ' Γ'
      hxa hr1 hr2 hnd hnone hW hR hdis hbody hret ihb =>
    intro F hK hD σ R hI
    obtain ⟨W, Rd, disj⟩ := decl
    obtain ⟨v, hv, hty⟩ := inv_owned hI hxa
    have I1 := inv_consume hI hxa
    obtain ⟨-, hRr1, hpt1, -, hrok1⟩ := I1.2.2.2.2 r₁ m₁ p₁ t₁ hr1
    obtain ⟨-, hRr2, hpt2, -, hrok2⟩ := I1.2.2.2.2 r₂ m₂ p₂ t₂ hr2
    have hnd' : [a₁, a₂, xp, ρ₁, ρ₂].Nodup := hnd.sublist (by simp)
    have hE := callee_entry I1 hr1 hr2
      ⟨hnone a₁ (by simp), hnone a₂ (by simp), hnone xp (by simp),
        hnone ρ₁ (by simp), hnone ρ₂ (by simp)⟩ hnd' hty
    have hout_c : consumeVar Γ xa out = none := hnone out (by simp)
    have hxp_c : consumeVar Γ xa xp = none := hnone xp (by simp)
    have hdst := hret.dst_none
    have hown := hret.own_out
    have hdst_c : consumeVar Γ xa dst = none := killAll_none hK dst _ _ hdst
    have hxa_T0 : F.T0 xa = none := T0_none_of_owned hI hxa
    -- the two parameters are disjoint in the caller whenever the callee declares them so
    have hdisj : disj = true →
        ¬ Path.Comparable (F.ι p₁) (F.ι p₂) := by
      intro hd
      obtain ⟨hinc, hwhy⟩ := hdis hd
      have hnabs : ∀ x τ, consumeVar Γ xa x = some (.owned τ) → F.isAbs x = true → False := by
        intro x τ hx ha
        have h := I1.2.2.1 x (Or.inr ha)
        rw [h] at hx
        cases hx
      have hwhy' : p₁.root = p₂.root ∨ ¬ (F.isAbs p₁.root = true ∧ F.isAbs p₂.root = true) ∨
          E.dis p₁.root p₂.root = true := by
        rcases hwhy with h | ⟨τ, h⟩ | ⟨τ, h⟩ | h
        · exact Or.inl h
        · exact Or.inr (Or.inl fun hh => hnabs _ _ h hh.1)
        · exact Or.inr (Or.inl fun hh => hnabs _ _ h hh.2)
        · exact Or.inr (Or.inr h)
      exact callee_args_disjoint hD
        hrok1 hrok2 hinc hwhy' (fun x hx => I1.2.2.1 x (Or.inl hx))
    -- the callee's frame is disjoint whenever the callee declares its parameters so
    have hD' : ∀ a b, a ≠ b → (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).isAbs a = true →
        (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).isAbs b = true →
        (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ disj) W Rd).dis a b = true →
        ¬ Path.Comparable ((calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).θ a)
          ((calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).θ b) := by
      intro a b hab ha hb hd
      have ha' : a = ρ₁ ∨ a = ρ₂ := by simpa [calleeFrame] using ha
      have hb' : b = ρ₁ ∨ b = ρ₂ := by simpa [calleeFrame] using hb
      have hne : ρ₁ ≠ ρ₂ := by
        intro e
        rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
        all_goals first
          | exact hab (h1.trans (e.trans h2.symm))
          | exact hab (h1.trans (e.symm.trans h2.symm))
          | exact hab (h1.trans h2.symm)
      have hd' : (disRel ρ₁ ρ₂ disj) a b = true := hd
      show ¬ Path.Comparable (F.ι (if a = ρ₁ then p₁ else p₂))
        (F.ι (if b = ρ₁ then p₁ else p₂))
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [if_pos h1, if_neg (fun h => hne.symm (h2.symm.trans h))]
        rw [h1, h2] at hd'
        have hj : disj = true := by simpa [disRel] using hd'
        exact hdisj hj
      · rw [if_neg (fun h => hne.symm (h1.symm.trans h)), if_pos h2]
        rw [h1, h2] at hd'
        have hj : disj = true := by simpa [disRel] using hd'
        exact fun hc => hdisj hj (Or.symm hc)
      · exact absurd (h1.trans h2.symm) hab
    have hK' : KillSound (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂)
        (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ disj) W Rd).kill := killA_sound hD'
    obtain ⟨σb, Rb, eb, Ib, Sb, Zb⟩ := ihb _ hK' hD' _ _ hE
    -- the caller's view of the callee's result, with the callee's writes applied as kills
    have hW' : ∀ w ∈ W, (w.1.root = ρ₁ ∨ w.1.root = ρ₂) ∧
        pathTy (fTy F (consumeVar Γ xa)) (F.ι (argPath ρ₁ p₁ p₂ w.1)) = some w.2 :=
      fun w hw => ⟨(hW w hw).1, by
        rw [pathTy_argPath hpt1 hpt2 w.1 (hW w hw).1]
        exact (hW w hw).2.1⟩
    -- an entry local to the callee has no caller type, so it is not a caller path
    have hlocal : ∀ (w q : Path), ¬ (w.root = ρ₁ ∨ w.root = ρ₂) →
        consumeVar Γ xa w.root = none → F.T0 q.root ≠ none →
        (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).ι w = w ∧ w.root ≠ q.root := by
      intro w q hw hcw hq
      refine ⟨ι_of_free (decide_eq_false hw), ?_⟩
      intro e
      have h := I1.2.2.1 q.root (Or.inl hq)
      rw [← e, hcw] at h
      cases h
    have hlocal' : ∀ (w q : Path), ¬ (w.root = ρ₁ ∨ w.root = ρ₂) →
        consumeVar Γ xa w.root = none → fTy F (consumeVar Γ xa) q.root ≠ none →
        (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).ι w = w ∧ w.root ≠ q.root := by
      intro w q hw hcw hq
      refine ⟨ι_of_free (decide_eq_false hw), ?_⟩
      intro e
      apply hq
      rw [← e]
      exact fTy_none_of I1 hcw
    have hcaller_return := caller_return hK I1 Ib hout_c hown hrok1 hrok2 hW'
      (by
        intro q t hq hpt hres hall
        have hqxp : q.root ≠ xp := fun e => by
          apply hq
          rw [e]
          exact fTy_none_of I1 hxp_c
        have hres' : ∃ u, resolve (setSlot (setSlot σ xa none) xp (some v)) q = some u := by
          rw [resolve_setSlot_ne _ _ _ _ hqxp]
          exact hres
        have hwS : ∀ w, (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ disj) W Rd).canWrite w = true →
            ¬ PayExt ((calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).ι w) q := by
          intro w hc
          by_cases hw : w.root = ρ₁ ∨ w.root = ρ₂
          · rw [callRow_canWrite_abs hw] at hc
            obtain ⟨x, hx, hxw⟩ := List.any_eq_true.mp hc
            have hxw' : x.1 = w := of_decide_eq_true hxw
            rw [← hxw']
            exact hall x hx
          · rw [callRow_canWrite_loc hw] at hc
            have hcw : consumeVar Γ xa w.root = none := by simpa using hc
            obtain ⟨hι, hne⟩ := hlocal' w q hw hcw hq
            rw [hι]
            intro hp
            exact hne (hp.1.symm)
        obtain ⟨u', hu', hty'⟩ := Zb q t hq hpt hres' hwS
        exact ⟨u', hu', hty'⟩)
    have hdst_T0 : F.T0 dst = none := T0_none_of_none I1 hdst_c
    have hout_T0 : F.T0 out = none := T0_none_of_none I1 hout_c
    have hxp_T0 : F.T0 xp = none := T0_none_of_none I1 hxp_c
    -- stability of the caller's store, for the callee's store after its body
    have stabB : ∀ q : Path, F.T0 q.root ≠ none →
        (∀ w, E.canWrite w = true → ¬ Path.Comparable (F.ι w) q) → resolve σb q = resolve σ q := by
      intro q hq hstab
      have hq' : fTy F (consumeVar Γ xa) q.root ≠ none := by
        rw [fTy_of_gone (I1.2.2.1 q.root (Or.inl hq))]
        exact hq
      have hqxp : q.root ≠ xp := fun e => hq (by rw [e]; exact hxp_T0)
      have hqxa : q.root ≠ xa := fun e => hq (by rw [e]; exact hxa_T0)
      have hwT : ∀ w, (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ disj) W Rd).canWrite w = true →
          ¬ Path.Comparable ((calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).ι w) q := by
        intro w hc
        by_cases hw : w.root = ρ₁ ∨ w.root = ρ₂
        · rw [callRow_canWrite_abs hw] at hc
          obtain ⟨x, hx, hxw⟩ := List.any_eq_true.mp hc
          have hxw' : x.1 = w := of_decide_eq_true hxw
          have hι : (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).ι w =
              F.ι (argPath ρ₁ p₁ p₂ x.1) := by
            rw [← hxw']
            exact iota_callee_arg x.1 (hW x hx).1
          rw [hι]
          exact hstab _ (hW x hx).2.2
        · rw [callRow_canWrite_loc hw] at hc
          have hcw : consumeVar Γ xa w.root = none := by simpa using hc
          obtain ⟨hι, hne⟩ := hlocal w q hw hcw hq
          rw [hι]
          intro hc'
          exact hne (hc'.elim (fun h => h.1) (fun h => h.1.symm))
      rw [Sb q hq' hwT, resolve_setSlot_ne _ _ _ _ hqxp, resolve_setSlot_ne _ _ _ _ hqxa]
    -- survival of the caller's paths through the callee's store
    have survB : ∀ (q : Path) (t : Ty), F.T0 q.root ≠ none → pathTy F.T0 q = some t →
        (∃ u, resolve σ q = some u) → (∀ w, E.canWrite w = true → ¬ PayExt (F.ι w) q) →
        ∃ u', resolve σb q = some u' ∧ HasTy u' t := by
      intro q t hq hpt hres hall
      have hq' : fTy F (consumeVar Γ xa) q.root ≠ none := by
        rw [fTy_of_gone (I1.2.2.1 q.root (Or.inl hq))]
        exact hq
      have hqxp : q.root ≠ xp := fun e => hq (by rw [e]; exact hxp_T0)
      have hqxa : q.root ≠ xa := fun e => hq (by rw [e]; exact hxa_T0)
      have hpt' : pathTy (fTy F (consumeVar Γ xa)) q = some t := (pathTy_T0 I1 hq).trans hpt
      have hres' : ∃ u, resolve (setSlot (setSlot σ xa none) xp (some v)) q = some u := by
        rw [resolve_setSlot_ne _ _ _ _ hqxp, resolve_setSlot_ne _ _ _ _ hqxa]
        exact hres
      have hwS : ∀ w, (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ disj) W Rd).canWrite w = true →
          ¬ PayExt ((calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).ι w) q := by
        intro w hc
        by_cases hw : w.root = ρ₁ ∨ w.root = ρ₂
        · rw [callRow_canWrite_abs hw] at hc
          obtain ⟨x, hx, hxw⟩ := List.any_eq_true.mp hc
          have hxw' : x.1 = w := of_decide_eq_true hxw
          rw [← hxw', iota_callee_arg x.1 (hW x hx).1]
          exact hall _ (hW x hx).2.2
        · rw [callRow_canWrite_loc hw] at hc
          have hcw : consumeVar Γ xa w.root = none := by simpa using hc
          obtain ⟨hι, hne⟩ := hlocal w q hw hcw hq
          rw [hι]
          intro hp
          exact hne hp.1.symm
      obtain ⟨u', hu', hty'⟩ := Zb q t hq' hpt' hres' hwS
      exact ⟨u', hu', hty'⟩
    cases hret with
    | @owned tr hout hown' hdst' =>
      obtain ⟨vr, hvr, htyr⟩ := inv_owned Ib hout
      have hev : eval σ R (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ (⟨W, Rd, disj⟩ : Decl) body) =
          some (setSlot (setSlot σb out none) dst (some vr), R) := by
        simp only [eval, hv, hRr1, hRr2, eb, hvr]
      refine ⟨setSlot (setSlot σb out none) dst (some vr), R, hev,
        inv_bind hcaller_return hdst' htyr, ?_, ?_⟩
      · intro q hq hstab
        have hqd : q.root ≠ dst := fun e => hq (by rw [e]; exact hdst_T0)
        have hqout : q.root ≠ out := fun e => hq (by rw [e]; exact hout_T0)
        rw [resolve_setSlot_ne _ _ _ _ hqd, resolve_setSlot_ne _ _ _ _ hqout]
        exact stabB q hq hstab
      · intro q t hq hpt hres hall
        have hqd : q.root ≠ dst := fun e => hq (by rw [e]; exact hdst_T0)
        have hqout : q.root ≠ out := fun e => hq (by rw [e]; exact hout_T0)
        obtain ⟨u', hu', hty'⟩ := survB q t hq hpt hres hall
        refine ⟨u', ?_, hty'⟩
        rw [resolve_setSlot_ne _ _ _ _ hqd, resolve_setSlot_ne _ _ _ _ hqout]
        exact hu'
    | @ref m q t hq hroot hno hdst' =>
      obtain ⟨hσo, hRo, hptc, hresc, -⟩ := Ib.2.2.2.2 out m q t hq
      have hι : (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).ι q =
          F.ι (argPath ρ₁ p₁ p₂ q) := iota_callee_arg q hroot
      rw [hι] at hRo hptc hresc
      have hfr : fTy F (consumeVar Γ xa) (F.ι (argPath ρ₁ p₁ p₂ q)).root ≠ none :=
        fTy_rootOK I1 (rootOK_argPath hrok1 hrok2 q)
      have hne : (F.ι (argPath ρ₁ p₁ p₂ q)).root ≠ out := fun e =>
        hfr (by rw [e]; exact fTy_none_of I1 hout_c)
      have hpt_c : pathTy (fTy F (consumeVar Γ xa)) (F.ι (argPath ρ₁ p₁ p₂ q)) = some t := by
        rw [← pathTy_congr (callee_fTy_root Ib hfr)]
        exact hptc
      have hres_out : ∃ u, resolve (setSlot σb out none) (F.ι (argPath ρ₁ p₁ p₂ q)) = some u := by
        rw [resolve_setSlot_ne _ _ _ _ hne]
        exact hresc
      have hI' := inv_bindRef (m := m) (q := argPath ρ₁ p₁ p₂ q) hcaller_return hdst'
        (killAll_rootOK hK _ _ (rootOK_argPath hrok1 hrok2 q))
        (by rw [killAll_fTy hK]; exact hpt_c) hres_out
      rw [setSlot_none_of hσo] at hI'
      have hev : eval σ R (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ (⟨W, Rd, disj⟩ : Decl) body) =
          some (σb, setR R dst (some (m, F.ι (argPath ρ₁ p₁ p₂ q)))) := by
        simp only [eval, hv, hRr1, hRr2, eb, hσo, hRo]
      refine ⟨σb, setR R dst (some (m, F.ι (argPath ρ₁ p₁ p₂ q))), hev, hI', ?_, ?_⟩
      · intro q' hq' hstab
        exact stabB q' hq' hstab
      · intro q' t' hq' hpt' hres' hall'
        exact survB q' t' hq' hpt' hres' hall'

end Iona
