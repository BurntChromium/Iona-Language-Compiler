import Iona.Core.FootprintBound

/-!
The access bound, by induction on the typing derivation. Every access of a well-typed command is
either rooted at a name of the command, or a row-allowed access at the instance of an abstract root
of the frame. A call's body is bounded by its own derivation, under the call row; its abstract
accesses are mapped to the caller paths of the declared writes and reads (`argPath`).
-/

namespace Iona

theorem callRow_canRead_abs {Γc : Ctx} {ρ₁ ρ₂ : Var} {dis' : Var → Var → Bool}
    {W : List (Path × Ty)} {Rd : List Path} {w : Path} (h : w.root = ρ₁ ∨ w.root = ρ₂) :
    (callRow Γc ρ₁ ρ₂ dis' W Rd).canRead w = Rd.any (fun x => decide (x = w)) := by
  simp [callRow, h]

theorem bnd_mono {S S' : List Var} {F : Frame} {E : Row} {a : Access} (h : Bnd S F E a)
    (hS : ∀ x ∈ S, x ∈ S') : Bnd S' F E a := by
  rcases h with h | h
  · exact Or.inl (hS _ h)
  · exact Or.inr h

theorem access_core {E : Row} {Γ Γ' : Ctx} {c : Cmd} (h : HasCmd E Γ c Γ') :
    ∀ (F : Frame) (_hK : KillSound F E.kill)
      (_hD : ∀ a b, a ≠ b → F.isAbs a = true → F.isAbs b = true → E.dis a b = true →
        ¬ Path.Comparable (F.θ a) (F.θ b))
      (σ : Store) (R : RefEnv) (S : List Var), (∀ x ∈ names c, x ∈ S) → Inv F Γ σ R →
      Own Γ S → ∀ t, trace σ R c = some t → ∀ a ∈ t, Bnd S F E a := by
  induction h with
  | skip Γ =>
    intro F hK hD σ R S hS hI hO t ht a ha
    simp only [trace, Option.some.injEq] at ht
    subst ht
    cases ha
  | @seq E Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro F hK hD σ R S hS hI hO t ht
    obtain ⟨σ1, R1, e1, I1, -, -⟩ := frame_sound h1 F hK hD σ R hI
    have hS1 : ∀ x ∈ names c₁, x ∈ S := fun x hx => hS x (by simp [names, hx])
    have hS2 : ∀ x ∈ names c₂, x ∈ S := fun x hx => hS x (by simp [names, hx])
    have hO1 := own_preserve h1 (kill_keep_of hK) S hS1 hO
    simp only [trace, e1] at ht
    cases hc1 : trace σ R c₁ with
    | none => simp [hc1] at ht
    | some t₁ =>
      cases hc2 : trace σ1 R1 c₂ with
      | none => simp [hc1, hc2] at ht
      | some t₂ =>
        simp only [hc1, hc2, Option.bind_some, Option.map_some, Option.some.injEq] at ht
        subst ht
        intro a ha
        rcases List.mem_append.mp ha with h' | h'
        · exact ih1 F hK hD σ R S hS1 hI hO t₁ hc1 a h'
        · exact ih2 F hK hD σ1 R1 S hS2 I1 hO1 t₂ hc2 a h'
  | @lit E Γ x n hx =>
    intro F hK hD σ R S hS hI hO t ht a ha
    simp only [trace, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_singleton] at ha
    subst ha
    exact bnd_of_name (hS x (by simp [names])) rfl
  | @move E Γ x y τ hx hy =>
    intro F hK hD σ R S hS hI hO t ht a ha
    obtain ⟨v, hv, -⟩ := inv_owned hI hy
    simp only [trace, hv, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact bnd_of_name (hS y (by simp [names])) rfl
    · exact bnd_of_name (hS x (by simp [names])) rfl
  | @copy E Γ x y τ hx hy hc =>
    intro F hK hD σ R S hS hI hO t ht a ha
    obtain ⟨v, hv, -⟩ := inv_owned hI hy
    simp only [trace, hv, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact bnd_of_name (hS y (by simp [names])) rfl
    · exact bnd_of_name (hS x (by simp [names])) rfl
  | @pair E Γ x a b τa τb hx ha hb =>
    intro F hK hD σ R S hS hI hO t ht a' ha'
    obtain ⟨va, hva, -⟩ := inv_owned hI ha
    have I1 := inv_consume hI ha
    obtain ⟨vb, hvb, -⟩ := inv_owned I1 hb
    have hba : b ≠ a := fun e => by
      rw [e, consumeVar_self] at hb
      cases hb
    have hσb : σ b = some vb := by
      rw [setSlot_ne _ _ _ _ hba] at hvb
      exact hvb
    simp only [trace, hva, hσb, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact bnd_of_name (hS a (by simp [names])) rfl
    · exact bnd_of_name (hS b (by simp [names])) rfl
    · exact bnd_of_name (hS x (by simp [names])) rfl
  | @inl E Γ x a τa t hx ha =>
    intro F hK hD σ R S hS hI hO t' ht a' ha'
    obtain ⟨v, hv, -⟩ := inv_owned hI ha
    simp only [trace, hv, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact bnd_of_name (hS a (by simp [names])) rfl
    · exact bnd_of_name (hS x (by simp [names])) rfl
  | @inr E Γ x b τb s hx hb =>
    intro F hK hD σ R S hS hI hO t' ht a' ha'
    obtain ⟨v, hv, -⟩ := inv_owned hI hb
    simp only [trace, hv, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl
    · exact bnd_of_name (hS b (by simp [names])) rfl
    · exact bnd_of_name (hS x (by simp [names])) rfl
  | @unpair E Γ a b x τa τb hx ha hb hab =>
    intro F hK hD σ R S hS hI hO t' ht a' ha'
    obtain ⟨v, hv, hty⟩ := inv_owned hI hx
    obtain ⟨va, vb, rfl, hta, htb⟩ : ∃ va vb, v = .pair va vb ∧ HasTy va τa ∧ HasTy vb τb := by
      cases hty with
      | pair h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    simp only [trace, hv, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha'
    rcases ha' with rfl | rfl | rfl
    · exact bnd_of_name (hS x (by simp [names])) rfl
    · exact bnd_of_name (hS a (by simp [names])) rfl
    · exact bnd_of_name (hS b (by simp [names])) rfl
  | @case E Γ Γ₁ Γ₂ Γ' x y c₁ c₂ a b hx hy h1 h2 hb1 hb2 ih1 ih2 =>
    intro F hK hD σ R S hS hI hO t ht
    obtain ⟨w, hw, hty⟩ := inv_owned hI hx
    have hy' : consumeVar Γ x y = none :=
      (consumeVar_of_nonref Γ x y (ne_of_none_owned hy hx) (nonref_of_none hy)).trans hy
    have I1 := inv_consume hI hx
    have hO0 := own_of_keep (fun z => consumeVar_keep' Γ x z) hO
    have hYa : Own (setC (consumeVar Γ x) y (some (.owned a))) S :=
      own_setC_owned hO0 (hS y (by simp [names]))
    have hYb : Own (setC (consumeVar Γ x) y (some (.owned b))) S :=
      own_setC_owned hO0 (hS y (by simp [names]))
    have hS1 : ∀ z ∈ names c₁, z ∈ S := fun z hz => hS z (by simp [names, hz])
    have hS2 : ∀ z ∈ names c₂, z ∈ S := fun z hz => hS z (by simp [names, hz])
    rcases hasTy_sum_cases hty with ⟨v, rfl, h'⟩ | ⟨v, rfl, h'⟩
    · have I2 := inv_bind I1 hy' h'
      simp only [trace, hw] at ht
      cases hc : trace (setSlot (setSlot σ x none) y (some v)) R c₁ with
      | none => simp [hc] at ht
      | some t₁ =>
        simp only [hc, Option.map_some, Option.some.injEq] at ht
        subst ht
        intro a' ha'
        rcases List.mem_append.mp ha' with h'' | h''
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h''
          rcases h'' with rfl | rfl
          · exact bnd_of_name (hS x (by simp [names])) rfl
          · exact bnd_of_name (hS y (by simp [names])) rfl
        · exact ih1 F hK hD _ R S hS1 I2 hYa t₁ hc a' h''
    · have I2 := inv_bind I1 hy' h'
      simp only [trace, hw] at ht
      cases hc : trace (setSlot (setSlot σ x none) y (some v)) R c₂ with
      | none => simp [hc] at ht
      | some t₂ =>
        simp only [hc, Option.map_some, Option.some.injEq] at ht
        subst ht
        intro a' ha'
        rcases List.mem_append.mp ha' with h'' | h''
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h''
          rcases h'' with rfl | rfl
          · exact bnd_of_name (hS x (by simp [names])) rfl
          · exact bnd_of_name (hS y (by simp [names])) rfl
        · exact ih2 F hK hD _ R S hS2 I2 hYb t₂ hc a' h''
  | @borrow E Γ r m p τ₀ τ hr hp hat hpl =>
    intro F hK hD σ R S hS hI hO t ht a ha
    simp only [trace, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_singleton] at ha
    subst ha
    exact bnd_of_name (hS r (by simp [names])) rfl
  | @read E Γ x r m P τ hx hr hc hrd =>
    intro F hK hD σ R S hS hI hO t ht
    obtain ⟨-, o, ho, hRr, -, hu, hro⟩ := hI.2.2.2.2 r m P τ hr
    obtain ⟨u, hu⟩ := hu
    simp only [trace, hRr, hu, Option.some.injEq] at ht
    subst ht
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact bnd_of_name (hS r (by simp [names])) rfl
    · exact bnd_of_origin hO hro rfl (ok_read (hrd o ho) _ (fun q h => by cases h))
    · exact bnd_of_name (hS x (by simp [names])) rfl
  | @assign E Γ r y P τ hr hy hcr hwr =>
    intro F hK hD σ R S hS hI hO t ht
    obtain ⟨v, hv, -⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    obtain ⟨-, o, ho, hRr, -, hu, hpo⟩ := I1.2.2.2.2 r .edit P τ hcr
    obtain ⟨u, hu'⟩ := hu
    obtain ⟨σ2, hw2⟩ := write_exists v hu'
    simp only [trace, hRr, hv, hw2, Option.some.injEq] at ht
    subst ht
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact bnd_of_name (hS r (by simp [names])) rfl
    · exact bnd_of_name (hS y (by simp [names])) rfl
    · exact bnd_of_origin (own_of_keep (fun z => consumeVar_keep' Γ y z) hO) hpo rfl
        (ok_write (hwr o ho) _)
  | @drop E Γ x τ hx =>
    intro F hK hD σ R S hS hI hO t ht a ha
    simp only [trace, Option.some.injEq] at ht
    subst ht
    simp only [List.mem_singleton] at ha
    subst ha
    exact bnd_of_name (hS x (by simp [names])) rfl
  | @matchRef E Γ Γ₁ Γ₂ Γ' r y c₁ c₂ m P a b hr hy h1 h2 hb1 hb2 hΓ' hrd ih1 ih2 =>
    intro F hK hD σ R S hS hI hO t ht
    obtain ⟨-, o, ho, hRr, hpt, hu, hpo⟩ := hI.2.2.2.2 r m P (.sum a b) hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u (.sum a b) := resolve_wellTyped hI.1 hu hpt
    have hS1 : ∀ z ∈ names c₁, z ∈ S := fun z hz => hS z (by simp [names, hz])
    have hS2 : ∀ z ∈ names c₂, z ∈ S := fun z hz => hS z (by simp [names, hz])
    have hOa : Own (setC Γ y (some (.ref m (P.map fun p => p.ext .inl) a))) S :=
      own_setC_nonowned hO (fun τ e => by cases e)
    have hOb : Own (setC Γ y (some (.ref m (P.map fun p => p.ext .inr) b))) S :=
      own_setC_nonowned hO (fun τ e => by cases e)
    rcases hasTy_sum_cases hty with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · simp only [trace, hRr, hu] at ht
      have hpt' : pathTy (fTy F Γ) (F.ι (o.ext .inl)) = some a := by
        rw [ι_ext]
        exact pathTy_ext_inl hpt
      have hres : ∃ u', resolve σ (F.ι (o.ext .inl)) = some u' := by
        rw [ι_ext]
        exact ⟨w, resolve_ext_inl hu hw⟩
      have hb := inv_bindRef (m := m) (ps := P.map fun p => p.ext .inl) (q := o.ext .inl) hI hy
        (List.mem_map_of_mem ho) (rootOK_ext _ hpo) hpt' hres
      rw [ι_ext] at hb
      cases hc : trace σ (setR R y (some (m, (F.ι o).ext .inl))) c₁ with
      | none => simp [hc] at ht
      | some t₁ =>
        simp only [hc, Option.map_some, Option.some.injEq] at ht
        subst ht
        intro a' ha'
        rcases List.mem_append.mp ha' with h'' | h''
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h''
          rcases h'' with rfl | rfl | rfl
          · exact bnd_of_name (hS r (by simp [names])) rfl
          · exact bnd_of_origin hO hpo rfl (ok_read (hrd o ho) _ (fun q h => by cases h))
          · exact bnd_of_name (hS y (by simp [names])) rfl
        · exact ih1 F hK hD σ _ S hS1 hb hOa t₁ hc a' h''
    · simp only [trace, hRr, hu] at ht
      have hpt' : pathTy (fTy F Γ) (F.ι (o.ext .inr)) = some b := by
        rw [ι_ext]
        exact pathTy_ext_inr hpt
      have hres : ∃ u', resolve σ (F.ι (o.ext .inr)) = some u' := by
        rw [ι_ext]
        exact ⟨w, resolve_ext_inr hu hw⟩
      have hb := inv_bindRef (m := m) (ps := P.map fun p => p.ext .inr) (q := o.ext .inr) hI hy
        (List.mem_map_of_mem ho) (rootOK_ext _ hpo) hpt' hres
      rw [ι_ext] at hb
      cases hc : trace σ (setR R y (some (m, (F.ι o).ext .inr))) c₂ with
      | none => simp [hc] at ht
      | some t₂ =>
        simp only [hc, Option.map_some, Option.some.injEq] at ht
        subst ht
        intro a' ha'
        rcases List.mem_append.mp ha' with h'' | h''
        · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at h''
          rcases h'' with rfl | rfl | rfl
          · exact bnd_of_name (hS r (by simp [names])) rfl
          · exact bnd_of_origin hO hpo rfl (ok_read (hrd o ho) _ (fun q h => by cases h))
          · exact bnd_of_name (hS y (by simp [names])) rfl
        · exact ih2 F hK hD σ _ S hS2 hb hOb t₂ hc a' h''
  | @reborrow E Γ r s m P a b τ step hr hs hat =>
    intro F hK hD σ R S hS hI hO t ht
    obtain ⟨-, o, ho, hRs, -, -, -⟩ := hI.2.2.2.2 s m P (.prod a b) hs
    simp only [trace, hRs, Option.some.injEq] at ht
    subst ht
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact bnd_of_name (hS s (by simp [names])) rfl
    · exact bnd_of_name (hS r (by simp [names])) rfl
  | @refcopy E Γ r s m P τ hr hs =>
    intro F hK hD σ R S hS hI hO t ht
    obtain ⟨-, o, ho, hRs, -, -, -⟩ := hI.2.2.2.2 s m P τ hs
    simp only [trace, hRs, Option.some.injEq] at ht
    subst ht
    intro a ha
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact bnd_of_name (hS s (by simp [names])) rfl
    · exact bnd_of_name (hS r (by simp [names])) rfl
  | @call E Γ a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body m₁ m₂ P₁ P₂ t₁ t₂ t Δ' Γ'
      hxa hr1 hr2 hnd hnone hW hR hdis hbody hret ihb =>
    intro F hK hD σ R S hS hI hO tt ht
    obtain ⟨W, Rd, disj⟩ := decl
    obtain ⟨v, hv, hty⟩ := inv_owned hI hxa
    have I1 := inv_consume hI hxa
    obtain ⟨-, p₁, hp1, hRr1, hpt1, hres1, hrok1⟩ := I1.2.2.2.2 r₁ m₁ P₁ t₁ hr1
    obtain ⟨-, p₂, hp2, hRr2, hpt2, hres2, hrok2⟩ := I1.2.2.2.2 r₂ m₂ P₂ t₂ hr2
    have hnd' : [a₁, a₂, xp, ρ₁, ρ₂].Nodup := hnd.sublist (by simp)
    have hE := callee_entry (m₁ := m₁) (m₂ := m₂) I1 hpt1 hres1 hpt2 hres2
      ⟨hnone a₁ (by simp), hnone a₂ (by simp), hnone xp (by simp),
        hnone ρ₁ (by simp), hnone ρ₂ (by simp)⟩ hnd' hty
    have hWa : ∀ w ∈ W, (w.1.root = ρ₁ ∨ w.1.root = ρ₂) ∧
        Ty.at (if w.1.root = ρ₁ then t₁ else t₂) w.1.steps = some w.2 ∧
        E.canWrite (argPath ρ₁ p₁ p₂ w.1) = true :=
      fun w hw => ⟨(hW w hw).1, (hW w hw).2.1, (hW w hw).2.2 _ (argPath_mem_argPaths w.1 hp1 hp2)⟩
    have hRa : ∀ w ∈ Rd, (w.root = ρ₁ ∨ w.root = ρ₂) ∧ E.canRead (argPath ρ₁ p₁ p₂ w) = true :=
      fun w hw => ⟨(hR w hw).1, (hR w hw).2 _ (argPath_mem_argPaths w hp1 hp2)⟩
    have hdisA : disj = true → ¬ Path.Comparable p₁ p₂ ∧
        (p₁.root = p₂.root ∨ (∃ τ, consumeVar Γ xa p₁.root = some (.owned τ)) ∨
          (∃ τ, consumeVar Γ xa p₂.root = some (.owned τ)) ∨ E.dis p₁.root p₂.root = true) :=
      fun h => hdis h p₁ hp1 p₂ hp2
    have hW := hWa
    have hR := hRa
    have hdis := hdisA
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
    obtain ⟨σb, Rb, eb, -, -, -⟩ := frame_sound hbody _ hK' hD' _ _ hE
    have hSb : ∀ x ∈ names body ++ [xp], x ∈ S := fun x hx => hS x (by
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_right _ h
      · rw [List.mem_singleton.mp h]
        simp [names])
    have hOb : Own (calleeCtx (consumeVar Γ xa) a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t)
        (names body ++ [xp]) :=
      own_calleeCtx _ _ _ _ _ _ _ _ _ _ _ _ (List.mem_append_right _ (List.mem_singleton_self xp))
    have hroot : ∀ q : Path, RootOK F (consumeVar Γ xa) q → F.isAbs q.root = false →
        q.root ∈ S := by
      intro q hq hq'
      rcases hq with ⟨-, τ, hτ⟩ | ⟨hab', -⟩
      · exact own_of_consume hO hτ
      · rw [hq'] at hab'
        cases hab'
    have hpre : ∀ a ∈ [Access.read (loc r₁), Access.read (loc r₂), Access.write (loc xa),
        Access.write (loc a₁), Access.write (loc a₂), Access.write (loc xp)], Bnd S F E a := by
      intro a ha
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact bnd_of_name (hS _ (by simp [names])) rfl
    have hsuf1 : ∀ a ∈ [Access.write (loc out), Access.write (loc dst)], Bnd S F E a := by
      intro a ha
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact bnd_of_name (hS _ (by simp [names])) rfl
    have hsuf2 : ∀ a ∈ [Access.read (loc out), Access.write (loc dst)], Bnd S F E a := by
      intro a ha
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact bnd_of_name (hS _ (by simp [names])) rfl
    cases hcb : trace (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, F.ι p₁))) a₂ (some (m₂, F.ι p₂))) body with
    | none => simp [trace, hv, hRr1, hRr2, eb, hcb] at ht
    | some tb =>
      have hbnd : ∀ a ∈ tb, Bnd S F E a := by
        intro a ha
        have hb := ihb (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂) hK' hD' _ _
          (names body ++ [xp]) (fun x hx => List.mem_append_left _ hx) hE hOb tb hcb a ha
        rcases hb with hl | ⟨p, hp, hab, hok⟩
        · exact Or.inl (hSb _ hl)
        · have hpr : p.root = ρ₁ ∨ p.root = ρ₂ := by simpa [calleeFrame] using hab
          have hpath : a.path = F.ι (argPath ρ₁ p₁ p₂ p) := by
            rw [hp, iota_callee_arg p hpr]
          by_cases hf : F.isAbs (argPath ρ₁ p₁ p₂ p).root = true
          · refine Or.inr ⟨argPath ρ₁ p₁ p₂ p, hpath, hf, ⟨fun q hq => ?_, fun q hq => ?_⟩⟩
            · have hc := hok.1 q hq
              rw [callRow_canWrite_abs hpr] at hc
              obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hc
              have hxp' : x.1 = p := of_decide_eq_true hxp
              rw [← hxp']
              exact (hWa x hx).2.2
            · rcases hok.2 q hq with hr | hw'
              · rw [callRow_canRead_abs hpr] at hr
                obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hr
                have hxp' : x = p := of_decide_eq_true hxp
                rw [← hxp']
                exact Or.inl (hRa x hx).2
              · rw [callRow_canWrite_abs hpr] at hw'
                obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hw'
                have hxp' : x.1 = p := of_decide_eq_true hxp
                rw [← hxp']
                exact Or.inr (hWa x hx).2.2
          · left
            have hwf : F.isAbs (argPath ρ₁ p₁ p₂ p).root = false := by simpa using hf
            rw [hpath, ι_of_free hwf]
            by_cases hq : p.root = ρ₁
            · have e : (argPath ρ₁ p₁ p₂ p).root = p₁.root := by simp [argPath, hq]
              rw [e] at hwf ⊢
              exact hroot p₁ hrok1 hwf
            · have e : (argPath ρ₁ p₁ p₂ p).root = p₂.root := by simp [argPath, hq]
              rw [e] at hwf ⊢
              exact hroot p₂ hrok2 hwf
      simp only [trace, hv, hRr1, hRr2, eb, hcb] at ht
      rcases hso : σb out with _ | vr
      · rcases hro : Rb out with _ | er
        · simp [hso, hro] at ht
        · simp only [hso, hro, Option.some.injEq] at ht
          subst ht
          intro a ha
          simp only [List.mem_append] at ha
          rcases ha with (ha | ha) | ha
          · exact hpre a ha
          · exact hbnd a ha
          · exact hsuf2 a ha
      · simp only [hso, Option.some.injEq] at ht
        subst ht
        intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact hpre a ha
        · exact hbnd a ha
        · exact hsuf1 a ha

/-- Theorem 1 (corrected). Every access of a well-typed command, traced from a store satisfying
`Inv` in which every owned local of `Γ` lies in `names c`, is rooted at a name of `c`, or is an
access that the frame's row allows at an abstract root. -/
theorem footprint_bound {E : Row} {Γ Γ' : Ctx} {c : Cmd} (h : HasCmd E Γ c Γ')
    (F : Frame) (hK : KillSound F E.kill)
    (hD : ∀ a b, a ≠ b → F.isAbs a = true → F.isAbs b = true → E.dis a b = true →
      ¬ Path.Comparable (F.θ a) (F.θ b))
    (σ : Store) (R : RefEnv) (hI : Inv F Γ σ R) (hO : Own Γ (names c))
    (t : List Access) (ht : trace σ R c = some t) :
    ∀ a ∈ t, a.path.root ∈ names c ∨
      ∃ p, a.path = F.ι p ∧ F.isAbs p.root = true ∧ Ok E p a :=
  access_core h F hK hD σ R (names c) (fun _ hx => hx) hI hO t ht

end Iona
