import Iona.Oracle.Helpers

/-!
Soundness of the typing oracle: if `run E c Γ` returns `Γ'`, then `HasCmd E (toCtx Γ) c (toCtx Γ')`.
The proof is by induction on the command, one case per rule of `HasCmd`. The one hypothesis on the
row is `KillNone E`: its kill never binds a variable that is unbound.
-/

namespace Iona.Oracle

theorem pure_eq {α ε : Type} {a b : α} (h : (pure a : Except ε α) = .ok b) : a = b := by
  simpa [pure, Except.pure] using h

theorem copyable_of_B : ∀ τ : Ty, copyableB τ = true → Copyable τ
  | .int, _ => Copyable.int
  | .prod a b, h => by
    simp only [copyableB, Bool.and_eq_true] at h
    exact Copyable.prod (copyable_of_B a h.1) (copyable_of_B b h.2)
  | .sum a b, h => by
    simp only [copyableB, Bool.and_eq_true] at h
    exact Copyable.sum (copyable_of_B a h.1) (copyable_of_B b h.2)

/-! ### The join -/

theorem nonOwned_ne {e : Option Entry} (h : nonOwned e = true) (τ : Ty) : e ≠ some (.owned τ) := by
  intro he
  subst he
  simp [nonOwned] at h

/-- The joined entry is below each arm entry. -/
theorem below_of_joinE (e₁ e₂ r : Option Entry) (h : joinE e₁ e₂ = some r) :
    BelowE r e₁ ∧ BelowE r e₂ := by
  unfold joinE at h
  split at h
  · rename_i m ps τ m' ps' τ'
    split at h
    · rename_i hmt
      obtain ⟨rfl, rfl⟩ := hmt
      cases h
      refine ⟨Or.inr (Or.inr ⟨m, _, ps, τ, rfl, rfl, fun p hp => List.mem_append_left _ hp⟩),
        Or.inr (Or.inr ⟨m, _, ps', τ, rfl, rfl, fun p hp => ?_⟩)⟩
      by_cases hpp : p ∈ ps
      · exact List.mem_append_left _ hpp
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hp, by simpa using hpp⟩)
    · cases h
      exact ⟨Or.inr (Or.inl ⟨rfl, fun _ h' => by cases h'⟩),
        Or.inr (Or.inl ⟨rfl, fun _ h' => by cases h'⟩)⟩
  · split at h
    · rename_i heq
      cases h
      exact ⟨Or.inl rfl, Or.inl heq⟩
    · split at h
      · rename_i hn
        cases h
        have hn' := Bool.and_eq_true_iff.mp hn
        exact ⟨Or.inr (Or.inl ⟨rfl, nonOwned_ne hn'.1⟩), Or.inr (Or.inl ⟨rfl, nonOwned_ne hn'.2⟩)⟩
      · cases h

/-! ### The join as a context -/

theorem below_joinF {Γ₁ Γ₂ J : FCtx} (h : joinF Γ₁ Γ₂ = some J) :
    Below (toCtx J) (toCtx Γ₁) ∧ Below (toCtx J) (toCtx Γ₂) :=
  ⟨fun x => (below_of_joinE _ _ _ (joinF_spec h x)).1,
    fun x => (below_of_joinE _ _ _ (joinF_spec h x)).2⟩

/-! ### Call premises -/

theorem owned_of_isSome {Γc : FCtx} {z : Var} (h : (ownedTy (look Γc z)).isSome = true) :
    ∃ τ, toCtx Γc z = some (.owned τ) := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp h
  exact ⟨τ, ownedTy_eq _ _ hτ⟩

theorem declOK_spec {E : Row} {ρ₁ ρ₂ : Var} {t₁ t₂ : Ty} {P₁ P₂ : List Path}
    {W : List (Path × Ty)} {Rd : List Path}
    (h : declOK E ρ₁ ρ₂ t₁ t₂ P₁ P₂ W Rd = true) :
    (∀ w ∈ W, (w.1.root = ρ₁ ∨ w.1.root = ρ₂) ∧
        Ty.at (if w.1.root = ρ₁ then t₁ else t₂) w.1.steps = some w.2 ∧
        ∀ q ∈ argPaths ρ₁ P₁ P₂ w.1, E.canWrite q = true) ∧
    (∀ w ∈ Rd, (w.root = ρ₁ ∨ w.root = ρ₂) ∧ ∀ q ∈ argPaths ρ₁ P₁ P₂ w, E.canRead q = true) := by
  unfold declOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hW, hR⟩ := h
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := hW w hw
    exact ⟨h1, h2, h3⟩
  · exact hR w hw

theorem disjOK_spec {E : Row} {Γc : FCtx} {decl : Decl} {P₁ P₂ : List Path}
    (h : disjOK E Γc decl P₁ P₂ = true) :
    decl.disj = true → ∀ p ∈ P₁, ∀ p' ∈ P₂,
      ¬ Path.Comparable p p' ∧ (p.root = p'.root ∨ (∃ τ, toCtx Γc p.root = some (.owned τ)) ∨
        (∃ τ, toCtx Γc p'.root = some (.owned τ)) ∨ E.dis p.root p'.root = true) := by
  intro hd p hp p' hp'
  unfold disjOK at h
  simp only [hd, Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  have hh := h p hp p' hp'
  obtain ⟨hn, hor⟩ := hh
  refine ⟨fun hc => ?_, ?_⟩
  · have := (compB_iff p p').mpr hc
    simp_all
  · rcases hor with ((h1 | h2) | h3) | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl (owned_of_isSome h2))
    · exact Or.inr (Or.inr (Or.inl (owned_of_isSome h3)))
    · exact Or.inr (Or.inr (Or.inr h4))

/-! ### The result step -/

theorem retBind_sound {Γk Δ Γ' : FCtx} {out dst ρ₁ ρ₂ : Var} {P₁ P₂ : List Path}
    (h : retBind Γk Δ out dst ρ₁ ρ₂ P₁ P₂ = .ok Γ') :
    RetBind (toCtx Γk) (toCtx Δ) out dst ρ₁ ρ₂ P₁ P₂ (toCtx Γ') := by
  unfold retBind at h
  split at h
  · rename_i tr hl
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨v, hv, h⟩ := bind_ok h
    have ho := guardB_ok hu
    have hd : look Γk dst = none := of_decide_eq_true (guardB_ok hv)
    have hΓ := Except.ok.inj h
    subst hΓ
    rw [toCtx_put]
    exact RetBind.owned hl (fun x τ hx => all_entries_owned ho x τ hx) hd
  · rename_i m qs t hl
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨v, hv, h⟩ := bind_ok h
    obtain ⟨w, hw, h⟩ := bind_ok h
    have hq := List.all_eq_true.mp (guardB_ok hu)
    have hn := guardB_ok hv
    have hd : look Γk dst = none := of_decide_eq_true (guardB_ok hw)
    have hΓ := Except.ok.inj h
    subst hΓ
    rw [toCtx_put]
    exact RetBind.ref hl (fun q hqm => of_decide_eq_true (hq q hqm))
      (fun x τ hx => no_entries_owned hn x τ hx) hd
  · cases h

/-! ### Soundness -/

/-- Soundness of the oracle: a context the oracle returns is one the relation derives. -/
theorem run_sound (c : Cmd) : ∀ (E : Row) (Γ Γ' : FCtx), KillNone E →
    run E c Γ = .ok Γ' → HasCmd E (toCtx Γ) c (toCtx Γ') := by
  induction c with
  | skip =>
    intro E Γ Γ' _ h
    simp only [run, Except.ok.injEq] at h
    subst h
    exact HasCmd.skip _
  | seq c₁ c₂ ih₁ ih₂ =>
    intro E Γ Γ' hK h
    simp only [run] at h
    obtain ⟨Γ₁, h₁, h₂⟩ := bind_ok h
    exact HasCmd.seq (ih₁ E Γ Γ₁ hK h₁) (ih₂ E Γ₁ Γ' hK h₂)
  | lit x n =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hx : look Γ x = none := of_decide_eq_true (guardB_ok hu)
    have hΓ := pure_eq h
    subst hΓ
    rw [toCtx_put]
    exact HasCmd.lit hx
  | move x y =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hx : look Γ x = none := of_decide_eq_true (guardB_ok hu)
    obtain ⟨τ, hτ, h⟩ := bind_ok h
    have hy := ownedOr_ok hτ
    have hΓ := pure_eq h
    subst hΓ
    rw [toCtx_put, toCtx_consumeVarF]
    exact HasCmd.move hx hy
  | copy x y =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hx : look Γ x = none := of_decide_eq_true (guardB_ok hu)
    obtain ⟨τ, hτ, h⟩ := bind_ok h
    have hy := ownedOr_ok hτ
    obtain ⟨v, hv, h⟩ := bind_ok h
    have hc := copyable_of_B τ (guardB_ok hv)
    have hΓ := pure_eq h
    subst hΓ
    rw [toCtx_put]
    exact HasCmd.copy hx hy hc
  | pair x a b =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hx : look Γ x = none := of_decide_eq_true (guardB_ok hu)
    obtain ⟨τa, hτa, h⟩ := bind_ok h
    have ha := ownedOr_ok hτa
    obtain ⟨τb, hτb, h⟩ := bind_ok h
    have hb : consumeVar (toCtx Γ) a b = some (.owned τb) := by
      rw [← toCtx_consumeVarF, toCtx_look]
      exact ownedOr_ok hτb
    have hΓ := pure_eq h
    subst hΓ
    simp only [toCtx_put, toCtx_consumeVarF]
    exact HasCmd.pair hx ha hb
  | inl x a t =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hx : look Γ x = none := of_decide_eq_true (guardB_ok hu)
    obtain ⟨τa, hτa, h⟩ := bind_ok h
    have ha := ownedOr_ok hτa
    have hΓ := pure_eq h
    subst hΓ
    simp only [toCtx_put, toCtx_consumeVarF]
    exact HasCmd.inl t hx ha
  | inr x b s =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hx : look Γ x = none := of_decide_eq_true (guardB_ok hu)
    obtain ⟨τb, hτb, h⟩ := bind_ok h
    have hb := ownedOr_ok hτb
    have hΓ := pure_eq h
    subst hΓ
    simp only [toCtx_put, toCtx_consumeVarF]
    exact HasCmd.inr s hx hb
  | unpair a b x =>
    intro E Γ Γ' _ h
    simp only [run] at h
    split at h
    · rename_i τa τb hx
      obtain ⟨u1, hu1, h⟩ := bind_ok h
      obtain ⟨u2, hu2, h⟩ := bind_ok h
      obtain ⟨u3, hu3, h⟩ := bind_ok h
      have ha : look Γ a = none := of_decide_eq_true (guardB_ok hu1)
      have hb : look Γ b = none := of_decide_eq_true (guardB_ok hu2)
      have hab : a ≠ b := of_decide_eq_true (guardB_ok hu3)
      have hΓ := pure_eq h
      subst hΓ
      simp only [toCtx_put, toCtx_consumeVarF]
      exact HasCmd.unpair hx ha hb hab
    · cases h
  | «case» x y c₁ c₂ ih₁ ih₂ =>
    intro E Γ Γ' hK h
    simp only [run] at h
    split at h
    · rename_i a b hx
      obtain ⟨u, hu, h⟩ := bind_ok h
      have hy : look Γ y = none := of_decide_eq_true (guardB_ok hu)
      obtain ⟨Γ₁, h₁, h⟩ := bind_ok h
      obtain ⟨Γ₂, h₂, h⟩ := bind_ok h
      split at h
      · rename_i J hJ
        have hΓ := Except.ok.inj h
        subst hΓ
        have c1 := ih₁ E _ Γ₁ hK h₁
        have c2 := ih₂ E _ Γ₂ hK h₂
        simp only [toCtx_put, toCtx_consumeVarF] at c1 c2
        obtain ⟨b1, b2⟩ := below_joinF hJ
        exact HasCmd.case hx hy c1 c2 b1 b2
      · cases h
    · cases h
  | borrow r m p =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hr : look Γ r = none := of_decide_eq_true (guardB_ok hu)
    obtain ⟨τ₀, hτ₀, h⟩ := bind_ok h
    have hp := ownedOr_ok hτ₀
    split at h
    · cases h
    · rename_i τ hat
      obtain ⟨v, hv, h⟩ := bind_ok h
      have hpl := guardB_ok hv
      have hΓ := pure_eq h
      subst hΓ
      rw [toCtx_put]
      exact HasCmd.borrow hr hp hat hpl
  | read x r =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hx : look Γ x = none := of_decide_eq_true (guardB_ok hu)
    split at h
    · rename_i m P τ hr
      obtain ⟨v, hv, h⟩ := bind_ok h
      have hc := copyable_of_B τ (guardB_ok hv)
      obtain ⟨w, hw, h⟩ := bind_ok h
      have hrd := List.all_eq_true.mp (guardB_ok hw)
      have hΓ := pure_eq h
      subst hΓ
      rw [toCtx_put]
      exact HasCmd.read hx hr hc hrd
    · cases h
  | assign r y =>
    intro E Γ Γ' hK h
    simp only [run] at h
    split at h
    · rename_i P τ hr
      obtain ⟨τy, hτy, h⟩ := bind_ok h
      have hy := ownedOr_ok hτy
      obtain ⟨u1, hu1, h⟩ := bind_ok h
      have hτeq : τy = τ := of_decide_eq_true (guardB_ok hu1)
      subst hτeq
      obtain ⟨u2, hu2, h⟩ := bind_ok h
      have hc : consumeVar (toCtx Γ) y r = some (.ref .edit P τy) := by
        rw [← toCtx_consumeVarF, toCtx_look]
        exact of_decide_eq_true (guardB_ok hu2)
      obtain ⟨u3, hu3, h⟩ := bind_ok h
      have hw := List.all_eq_true.mp (guardB_ok hu3)
      have hΓ := Except.ok.inj h
      subst hΓ
      rw [toCtx_killAllF E.kill hK, toCtx_consumeVarF]
      exact HasCmd.assign hr hy hc hw
    · cases h
  | drop x =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.mp (guardB_ok hu)
    have hx := ownedTy_eq _ _ hτ
    have hΓ := pure_eq h
    subst hΓ
    rw [toCtx_consumeVarF]
    exact HasCmd.drop hx
  | matchRef r y c₁ c₂ ih₁ ih₂ =>
    intro E Γ Γ' hK h
    simp only [run] at h
    split at h
    · rename_i m P a b hr
      obtain ⟨u1, hu1, h⟩ := bind_ok h
      have hy : look Γ y = none := of_decide_eq_true (guardB_ok hu1)
      obtain ⟨u2, hu2, h⟩ := bind_ok h
      have hrd := List.all_eq_true.mp (guardB_ok hu2)
      obtain ⟨Γ₁, h₁, h⟩ := bind_ok h
      obtain ⟨Γ₂, h₂, h⟩ := bind_ok h
      obtain ⟨u3, hu3, h⟩ := bind_ok h
      have hn := Bool.and_eq_true_iff.mp (guardB_ok hu3)
      split at h
      · rename_i J hJ
        have hΓ := Except.ok.inj h
        subst hΓ
        have c1 := ih₁ E _ Γ₁ hK h₁
        have c2 := ih₂ E _ Γ₂ hK h₂
        simp only [toCtx_put] at c1 c2
        obtain ⟨b1, b2⟩ := below_joinF hJ
        have hB1 : Below (setC (toCtx J) y (some .gone)) (toCtx Γ₁) := by
          intro x
          by_cases hx : x = y
          · subst hx
            rw [setC_self]
            exact Or.inr (Or.inl ⟨rfl, nonOwned_ne hn.1⟩)
          · rw [setC_ne _ _ hx]
            exact b1 x
        have hB2 : Below (setC (toCtx J) y (some .gone)) (toCtx Γ₂) := by
          intro x
          by_cases hx : x = y
          · subst hx
            rw [setC_self]
            exact Or.inr (Or.inl ⟨rfl, nonOwned_ne hn.2⟩)
          · rw [setC_ne _ _ hx]
            exact b2 x
        rw [toCtx_put]
        exact HasCmd.matchRef hr hy c1 c2 hB1 hB2 (setC_self _ _ _) hrd
      · cases h
    · cases h
  | reborrow r s step =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hr : look Γ r = none := of_decide_eq_true (guardB_ok hu)
    split at h
    · rename_i m P a b hs
      split at h
      · rename_i τ hat
        have hΓ := pure_eq h
        subst hΓ
        rw [toCtx_put]
        exact HasCmd.reborrow step hr hs hat
      · cases h
    · cases h
  | refcopy r s =>
    intro E Γ Γ' _ h
    simp only [run] at h
    obtain ⟨u, hu, h⟩ := bind_ok h
    have hr : look Γ r = none := of_decide_eq_true (guardB_ok hu)
    split at h
    · rename_i m P τ hs
      have hΓ := Except.ok.inj h
      subst hΓ
      rw [toCtx_put]
      exact HasCmd.refcopy hr hs
    · cases h
  | call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body ih =>
    intro E Γ Γ' hK h
    simp only [run] at h
    obtain ⟨t, ht, h⟩ := bind_ok h
    have hxa := ownedOr_ok ht
    split at h
    · rename_i m₁ P₁ t₁ m₂ P₂ t₂ hr₁ hr₂
      obtain ⟨u1, hu1, h⟩ := bind_ok h
      have hnd : [a₁, a₂, xp, ρ₁, ρ₂, out].Nodup := of_decide_eq_true (guardB_ok hu1)
      obtain ⟨u2, hu2, h⟩ := bind_ok h
      have hfresh := List.all_eq_true.mp (guardB_ok hu2)
      obtain ⟨u3, hu3, h⟩ := bind_ok h
      have hdecl := declOK_spec (guardB_ok hu3)
      obtain ⟨u4, hu4, h⟩ := bind_ok h
      have hdis := disjOK_spec (guardB_ok hu4)
      obtain ⟨Δ, hΔ, h⟩ := bind_ok h
      have hret := retBind_sound h
      have hb := ih _ _ _ (callRow_keeps (toCtx (consumeVarF Γ xa)) ρ₁ ρ₂
        (disRel ρ₁ ρ₂ decl.disj) decl.W decl.Rd) hΔ
      rw [toCtx_calleeF, toCtx_consumeVarF] at hb
      rw [toCtx_killAllF E.kill hK, toCtx_consumeVarF] at hret
      have hr1 : consumeVar (toCtx Γ) xa r₁ = some (.ref m₁ P₁ t₁) := by
        rw [← toCtx_consumeVarF, toCtx_look]
        exact hr₁
      have hr2 : consumeVar (toCtx Γ) xa r₂ = some (.ref m₂ P₂ t₂) := by
        rw [← toCtx_consumeVarF, toCtx_look]
        exact hr₂
      have hnone : ∀ x ∈ [a₁, a₂, xp, ρ₁, ρ₂, out], consumeVar (toCtx Γ) xa x = none := by
        intro x hx
        rw [← toCtx_consumeVarF, toCtx_look]
        exact of_decide_eq_true (hfresh x hx)
      have hdisj : decl.disj = true →
          ∀ p ∈ P₁, ∀ p' ∈ P₂, ¬ Path.Comparable p p' ∧
            (p.root = p'.root ∨ (∃ τ, consumeVar (toCtx Γ) xa p.root = some (.owned τ)) ∨
              (∃ τ, consumeVar (toCtx Γ) xa p'.root = some (.owned τ)) ∨
              E.dis p.root p'.root = true) := by
        intro hd p hp p' hp'
        have := hdis hd p hp p' hp'
        rw [toCtx_consumeVarF] at this
        exact this
      exact HasCmd.call hxa hr1 hr2 hnd hnone hdecl.1 hdecl.2 hdisj hb hret
    · cases h

end Iona.Oracle
