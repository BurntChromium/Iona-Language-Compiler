import Iona.Core.FootprintCore

/-!
Theorem 2: the footprint of a call, read off its typing derivation. The body is not consulted: each
access of the call is rooted at a name of the call, or lies at a caller path that a declared write
(any access) or declared read (reads only) reaches through `argPaths`.
-/

namespace Iona

/-- The caller origins of a reference argument `r` of a call with owned argument `xa`. -/
def refOrigins (Γ : Ctx) (xa r : Var) : List Path :=
  match consumeVar Γ xa r with
  | some (.ref _ P _) => P
  | _ => []

theorem call_footprint {E : Row} {Γ Γ' : Ctx} {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var}
    {decl : Decl} {body : Cmd}
    (h : HasCmd E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ')
    (F : Frame) (hC : ∀ x, F.isAbs x = false) (hK : KillSound F E.kill)
    (hD : ∀ a b, a ≠ b → F.isAbs a = true → F.isAbs b = true → E.dis a b = true →
      ¬ Path.Comparable (F.θ a) (F.θ b))
    (σ : Store) (R : RefEnv) (hI : Inv F Γ σ R)
    (t : List Access)
    (ht : trace σ R (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) = some t) :
    ∀ a ∈ t, a.path.root ∈ names (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) ∨
      (∃ w ∈ decl.W, a.path ∈
        argPaths ρ₁ (refOrigins Γ xa r₁) (refOrigins Γ xa r₂) w.1) ∨
      (∃ w ∈ decl.Rd, ∃ q, a = .read q ∧
        q ∈ argPaths ρ₁ (refOrigins Γ xa r₁) (refOrigins Γ xa r₂) w) := by
  cases h with
  | @call E Γ a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body m₁ m₂ P₁ P₂ t₁ t₂ t Δ' Γ'
      hxa hr1 hr2 hnd hnone hW hR hdis hbody hret =>
    have hro1 : refOrigins Γ xa r₁ = P₁ := by simp [refOrigins, hr1]
    have hro2 : refOrigins Γ xa r₂ = P₂ := by simp [refOrigins, hr2]
    rw [hro1, hro2]
    obtain ⟨v, hv, hty⟩ := inv_owned hI hxa
    have I1 := inv_consume hI hxa
    obtain ⟨-, p₁, hp1, hRr1, hpt1, hres1, hrok1⟩ := I1.2.2.2.2 r₁ m₁ P₁ t₁ hr1
    obtain ⟨-, p₂, hp2, hRr2, hpt2, hres2, hrok2⟩ := I1.2.2.2.2 r₂ m₂ P₂ t₂ hr2
    have hnd' : [a₁, a₂, xp, ρ₁, ρ₂].Nodup := hnd.sublist (by simp)
    have hE := callee_entry (m₁ := m₁) (m₂ := m₂) I1 hpt1 hres1 hpt2 hres2
      ⟨hnone a₁ (by simp), hnone a₂ (by simp), hnone xp (by simp),
        hnone ρ₁ (by simp), hnone ρ₂ (by simp)⟩ hnd' hty
    have hWa : ∀ w ∈ decl.W, (w.1.root = ρ₁ ∨ w.1.root = ρ₂) ∧
        Ty.at (if w.1.root = ρ₁ then t₁ else t₂) w.1.steps = some w.2 ∧
        E.canWrite (argPath ρ₁ p₁ p₂ w.1) = true :=
      fun w hw => ⟨(hW w hw).1, (hW w hw).2.1, (hW w hw).2.2 _ (argPath_mem_argPaths w.1 hp1 hp2)⟩
    have hRa : ∀ w ∈ decl.Rd, (w.root = ρ₁ ∨ w.root = ρ₂) ∧ E.canRead (argPath ρ₁ p₁ p₂ w) = true :=
      fun w hw => ⟨(hR w hw).1, (hR w hw).2 _ (argPath_mem_argPaths w hp1 hp2)⟩
    have hdisA : decl.disj = true → ¬ Path.Comparable p₁ p₂ ∧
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
    have hdisj : decl.disj = true →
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
        (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ decl.disj) decl.W decl.Rd).dis a b = true →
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
      have hd' : (disRel ρ₁ ρ₂ decl.disj) a b = true := hd
      show ¬ Path.Comparable (F.ι (if a = ρ₁ then p₁ else p₂))
        (F.ι (if b = ρ₁ then p₁ else p₂))
      rcases ha' with h1 | h1 <;> rcases hb' with h2 | h2
      · exact absurd (h1.trans h2.symm) hab
      · rw [if_pos h1, if_neg (fun h => hne.symm (h2.symm.trans h))]
        rw [h1, h2] at hd'
        have hj : decl.disj = true := by simpa [disRel] using hd'
        exact hdisj hj
      · rw [if_neg (fun h => hne.symm (h1.symm.trans h)), if_pos h2]
        rw [h1, h2] at hd'
        have hj : decl.disj = true := by simpa [disRel] using hd'
        exact fun hc => hdisj hj (Or.symm hc)
      · exact absurd (h1.trans h2.symm) hab
    have hK' : KillSound (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂)
        (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ decl.disj) decl.W decl.Rd).kill := killA_sound hD'
    obtain ⟨σb, Rb, eb, -, -, -⟩ := frame_sound hbody _ hK' hD' _ _ hE
    have hOb : Own (calleeCtx (consumeVar Γ xa) a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t)
        (names body ++ [xp]) :=
      own_calleeCtx _ _ _ _ _ _ _ _ _ _ _ _ (List.mem_append_right _ (List.mem_singleton_self xp))
    have hpre : ∀ a ∈ [Access.read (loc r₁), Access.read (loc r₂), Access.write (loc xa),
        Access.write (loc a₁), Access.write (loc a₂), Access.write (loc xp)],
        a.path.root ∈ names (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) := by
      intro a ha
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [names, Access.path, loc]
    have hsuf1 : ∀ a ∈ [Access.write (loc out), Access.write (loc dst)],
        a.path.root ∈ names (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) := by
      intro a ha
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [names, Access.path, loc]
    have hsuf2 : ∀ a ∈ [Access.read (loc out), Access.write (loc dst)],
        a.path.root ∈ names (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) := by
      intro a ha
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> simp [names, Access.path, loc]
    cases hcb : trace (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, F.ι p₁))) a₂ (some (m₂, F.ι p₂))) body with
    | none => simp [trace, hv, hRr1, hRr2, eb, hcb] at ht
    | some tb =>
      have hmem : ∀ x ∈ names body ++ [xp],
          x ∈ names (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) := by
        intro x hx
        rcases List.mem_append.mp hx with h' | h'
        · simp [names, h']
        · rw [List.mem_singleton.mp h']
          simp [names]
      have hbnd : ∀ a ∈ tb, a.path.root ∈ names (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body)
          ∨ (∃ w ∈ decl.W, a.path ∈ argPaths ρ₁ P₁ P₂ w.1)
          ∨ (∃ w ∈ decl.Rd, ∃ q, a = .read q ∧ q ∈ argPaths ρ₁ P₁ P₂ w) := by
        intro a ha
        have hb := access_core hbody (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂) hK' hD'
          _ _ (names body ++ [xp]) (fun x hx => List.mem_append_left _ hx) hE hOb tb hcb a ha
        rcases hb with hl | ⟨p, hp, hab, hok⟩
        · exact Or.inl (hmem _ hl)
        · have hpr : p.root = ρ₁ ∨ p.root = ρ₂ := by simpa [calleeFrame] using hab
          have hpath : a.path = F.ι (argPath ρ₁ p₁ p₂ p) := by
            rw [hp, iota_callee_arg p hpr]
          have hpath' : a.path = argPath ρ₁ p₁ p₂ p := by
            rw [hpath, ι_of_free (hC _)]
          have hm : argPath ρ₁ p₁ p₂ p ∈ argPaths ρ₁ P₁ P₂ p := argPath_mem_argPaths p hp1 hp2
          cases a with
          | write q =>
            have hc := hok.1 q rfl
            rw [callRow_canWrite_abs hpr] at hc
            obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hc
            have hxp' : x.1 = p := of_decide_eq_true hxp
            have hq : q = argPath ρ₁ p₁ p₂ p := hpath'
            exact Or.inr (Or.inl ⟨x, hx, by show q ∈ _; rw [hq, hxp']; exact hm⟩)
          | read q =>
            rcases hok.2 q rfl with hr | hw
            · rw [callRow_canRead_abs hpr] at hr
              obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hr
              have hxp' : x = p := of_decide_eq_true hxp
              have hq : q = argPath ρ₁ p₁ p₂ p := hpath'
              exact Or.inr (Or.inr ⟨x, hx, q, rfl, by rw [hq, hxp']; exact hm⟩)
            · rw [callRow_canWrite_abs hpr] at hw
              obtain ⟨x, hx, hxp⟩ := List.any_eq_true.mp hw
              have hxp' : x.1 = p := of_decide_eq_true hxp
              have hq : q = argPath ρ₁ p₁ p₂ p := hpath'
              exact Or.inr (Or.inl ⟨x, hx, by show q ∈ _; rw [hq, hxp']; exact hm⟩)
      simp only [trace, hv, hRr1, hRr2, eb, hcb] at ht
      rcases hso : σb out with _ | vr
      · rcases hro : Rb out with _ | er
        · simp [hso, hro] at ht
        · simp only [hso, hro, Option.some.injEq] at ht
          subst ht
          intro a ha
          simp only [List.mem_append] at ha
          rcases ha with (ha | ha) | ha
          · exact Or.inl (hpre a ha)
          · exact hbnd a ha
          · exact Or.inl (hsuf2 a ha)
      · simp only [hso, Option.some.injEq] at ht
        subst ht
        intro a ha
        simp only [List.mem_append] at ha
        rcases ha with (ha | ha) | ha
        · exact Or.inl (hpre a ha)
        · exact hbnd a ha
        · exact Or.inl (hsuf1 a ha)

end Iona
