import Iona.Core.Invariant
import Iona.Core.Typing
import Iona.Core.Eval
import Iona.Store.Typing
import Iona.Core.KillSound

/-!
Soundness of the core (proof obligation P0b, extended by P0c): progress and
preservation of `Inv` under `HasCmd`, against `eval`.
-/

namespace Iona

/-- Progress and preservation together: a well-typed command runs from any invariant-respecting
state, and the state it reaches satisfies the invariant of the context it leaves. -/
theorem eval_sound {Γ : Ctx} {c : Cmd} {Γ' : Ctx} (h : HasCmd closed Γ c Γ') :
    ∀ (σ : Store) (R : RefEnv), Inv Frame.closed Γ σ R →
      ∃ σ' R', eval σ R c = some (σ', R') ∧ Inv Frame.closed Γ' σ' R' := by
  induction h with
  | skip Γ =>
    intro σ R hI
    exact ⟨σ, R, rfl, hI⟩
  | @seq Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro σ R hI
    obtain ⟨σ1, R1, e1, I1⟩ := ih1 σ R hI
    obtain ⟨σ2, R2, e2, I2⟩ := ih2 σ1 R1 I1
    exact ⟨σ2, R2, by simp [eval, e1, e2], I2⟩
  | @lit Γ x n hx =>
    intro σ R hI
    exact ⟨setSlot σ x (some (.int n)), R, rfl, inv_bind hI hx (HasTy.int n)⟩
  | @move Γ x y τ hx hy =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    have hx' : consumeVar Γ y x = none :=
      (consumeVar_of_nonref Γ y x (ne_of_none_owned hx hy) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ y none) x (some v), R, by simp [eval, hv], inv_bind I1 hx' hty⟩
  | @copy Γ x y τ hx hy hc =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    exact ⟨setSlot σ x (some v), R, by simp [eval, hv], inv_bind hI hx hty⟩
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
      by simp [eval, hva, hσb], inv_bind I2 hx2 (HasTy.pair htya htyb)⟩
  | @inl Γ x a τa t hx ha =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI ha
    have I1 := inv_consume hI ha
    have hx' : consumeVar Γ a x = none :=
      (consumeVar_of_nonref Γ a x (ne_of_none_owned hx ha) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ a none) x (some (.inl v)), R, by simp [eval, hv],
      inv_bind I1 hx' (HasTy.inl hty)⟩
  | @inr Γ x b τb s hx hb =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hb
    have I1 := inv_consume hI hb
    have hx' : consumeVar Γ b x = none :=
      (consumeVar_of_nonref Γ b x (ne_of_none_owned hx hb) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ b none) x (some (.inr v)), R, by simp [eval, hv],
      inv_bind I1 hx' (HasTy.inr hty)⟩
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
      by simp [eval, hv], I3⟩
  | @case Γ Γ₁ Γ₂ x y c₁ c₂ a b hx hy h1 h2 hΓ ih1 ih2 =>
    intro σ R hI
    obtain ⟨w, hw, hty⟩ := inv_owned hI hx
    have hy' : consumeVar Γ x y = none :=
      (consumeVar_of_nonref Γ x y (ne_of_none_owned hy hx) (nonref_of_none hy)).trans hy
    have I1 := inv_consume hI hx
    cases hty with
    | inl h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I'⟩ := ih1 _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, I'⟩
    | inr h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I'⟩ := ih2 _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, by rw [hΓ]; exact I'⟩
  | @borrow Γ r m p τ₀ τ hr hp hat hpl =>
    intro σ R hI
    exact ⟨σ, setR R r (some (m, p)), rfl, inv_borrow hI hr hp hat hpl⟩
  | @read Γ x r m p τ hx hr hc hrd =>
    intro σ R hI
    obtain ⟨-, hRr, hpt, hu, -⟩ := hI.2.2.2.2 r m p τ hr
    simp only [ι_closed] at hRr hpt hu
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u τ := resolve_wellTyped hI.1 hu hpt
    exact ⟨setSlot σ x (some u), R, by simp [eval, hRr, hu], inv_bind hI hx hty⟩
  | @assign Γ r y p τ hr hy hcr hw =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    obtain ⟨-, hRr, hpt, hu, hpo⟩ := I1.2.2.2.2 r .edit p τ hcr
    simp only [ι_closed] at hRr
    obtain ⟨u, hu'⟩ := hu
    obtain ⟨σ2, hw⟩ := write_exists v hu'
    have hw' := hw
    simp only [ι_closed] at hw'
    exact ⟨σ2, R, by simp [eval, hRr, hv, hw'], inv_write killWT_sound I1 hpt hty hpo hw⟩
  | @drop Γ x τ hx =>
    intro σ R hI
    exact ⟨setSlot σ x none, R, rfl, inv_consume hI hx⟩
  | @matchRef Γ Γ₁ Γ₂ r y c₁ c₂ m p a b hr hy h1 h2 hΓ hrd ih1 ih2 =>
    intro σ R hI
    obtain ⟨-, hRr, hpt, hu, hpo⟩ := hI.2.2.2.2 r m p (.sum a b) hr
    simp only [ι_closed] at hRr hpt hu
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u (.sum a b) := resolve_wellTyped hI.1 hu hpt
    rcases hasTy_sum_cases hty with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, p.ext .inl))) c₁ := by
        simp [eval, hRr, hu]
      have hy1 : ∀ τ, Γ₁ y ≠ some (.owned τ) := by
        obtain ⟨e', he', hn'⟩ := hasCmd_keeps h1 y (.ref m (p.ext .inl) a)
          (by rw [setC_self]) (fun τ h => by cases h)
        intro τ e
        exact hn' τ (Option.some.inj (he'.symm.trans e))
      obtain ⟨σ1, R1, e1, I1⟩ := ih1 σ _
        (inv_bindRef (q := p.ext .inl) hI hy hpo (pathTy_ext_inl hpt)
          ⟨w, resolve_ext_inl hu hw⟩)
      refine ⟨σ1, R1, ?_, inv_end I1 hy1⟩
      rw [hev]
      exact e1
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, p.ext .inr))) c₂ := by
        simp [eval, hRr, hu]
      have hy2 : ∀ τ, Γ₂ y ≠ some (.owned τ) := by
        obtain ⟨e', he', hn'⟩ := hasCmd_keeps h2 y (.ref m (p.ext .inr) b)
          (by rw [setC_self]) (fun τ h => by cases h)
        intro τ e
        exact hn' τ (Option.some.inj (he'.symm.trans e))
      obtain ⟨σ2, R2, e2, I2⟩ := ih2 σ _
        (inv_bindRef (q := p.ext .inr) hI hy hpo (pathTy_ext_inr hpt)
          ⟨w, resolve_ext_inr hu hw⟩)
      refine ⟨σ2, R2, ?_, ?_⟩
      · rw [hev]
        exact e2
      · rw [hΓ]
        exact inv_end I2 hy2
  | @reborrow Γ r s m p a b τ step hr hs hat =>
    intro σ R hI
    obtain ⟨-, hRs, hpt, hu, hpo⟩ := hI.2.2.2.2 s m p (.prod a b) hs
    simp only [ι_closed] at hRs hpt hu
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
    have hres : ∃ w', resolve σ (p.ext step) = some w' :=
      ⟨w, by rw [resolve_ext, hu]; simp [hw]⟩
    have hpt' : pathTy (fTy Frame.closed Γ) (p.ext step) = some τ := by
      rw [pathTy_ext, hpt]
      exact hat
    exact ⟨σ, setR R r (some (m, p.ext step)), by simp [eval, hRs],
      inv_bindRef hI hr hpo hpt' hres⟩

end Iona
