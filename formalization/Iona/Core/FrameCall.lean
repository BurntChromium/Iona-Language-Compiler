import Iona.Core.Invariant
import Iona.Core.Typing
import Iona.Core.Eval
import Iona.Core.CallEntry
import Iona.Core.CallReturn
import Iona.Core.FrameLemmas
import Iona.Core.RetSound

/-!
Frame soundness for a call. The callee body is checked by its own derivation under the call row;
`FrameSound` is the statement of frame soundness for one derivation, and `call_sound` derives it
for a call from the body's statement and the result step `RetBind`. The body is inline, not
recursive. Split from `FrameSoundness` to keep both files short.
-/

namespace Iona

/-- The frame soundness statement for a derivation `HasCmd E Γ c Γ'`: under any frame that
respects the kill, and any declared disjointness, a well-typed store and reference environment
go to a store and environment that satisfy `Inv` for `Γ'`, with the caller's paths stable and
surviving. -/
def FrameSound (E : Row) (Γ : Ctx) (c : Cmd) (Γ' : Ctx) : Prop :=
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
        ∃ u', resolve σ' q = some u' ∧ HasTy u' t)

/-- Frame soundness for a call, from the callee body's frame soundness `ihb` and the result step. -/
theorem call_sound {E : Row} {Γ : Ctx} {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var} {decl : Decl}
    {body : Cmd} {m₁ m₂ : Mode} {P₁ P₂ : List Path} {t₁ t₂ t : Ty} {Δ' Γ' : Ctx}
    (hxa : Γ xa = some (.owned t))
    (hr1 : consumeVar Γ xa r₁ = some (.ref m₁ P₁ t₁))
    (hr2 : consumeVar Γ xa r₂ = some (.ref m₂ P₂ t₂))
    (hnd : [a₁, a₂, xp, ρ₁, ρ₂, out].Nodup)
    (hnone : ∀ x ∈ [a₁, a₂, xp, ρ₁, ρ₂, out], consumeVar Γ xa x = none)
    (hW : ∀ w ∈ decl.W, (w.1.root = ρ₁ ∨ w.1.root = ρ₂) ∧
      Ty.at (if w.1.root = ρ₁ then t₁ else t₂) w.1.steps = some w.2 ∧
      ∀ q ∈ argPaths ρ₁ P₁ P₂ w.1, E.canWrite q = true)
    (hR : ∀ w ∈ decl.Rd, (w.root = ρ₁ ∨ w.root = ρ₂) ∧ ∀ q ∈ argPaths ρ₁ P₁ P₂ w, E.canRead q = true)
    (hdis : decl.disj = true → ∀ p ∈ P₁, ∀ p' ∈ P₂,
      ¬ Path.Comparable p p' ∧
      (p.root = p'.root ∨ (∃ τ, consumeVar Γ xa p.root = some (.owned τ)) ∨
        (∃ τ, consumeVar Γ xa p'.root = some (.owned τ)) ∨ E.dis p.root p'.root = true))
    (ihb : FrameSound (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ decl.disj) decl.W decl.Rd)
      (calleeCtx (consumeVar Γ xa) a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t) body Δ')
    (hret : RetBind (killAll E.kill (callKills ρ₁ P₁ P₂ decl.W) (consumeVar Γ xa))
      Δ' out dst ρ₁ ρ₂ P₁ P₂ Γ') :
    FrameSound E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ' := by
  unfold FrameSound at ihb ⊢
  intro F hK hD σ R hI
  obtain ⟨W, Rd, disj⟩ := decl
  obtain ⟨v, hv, hty⟩ := inv_owned hI hxa
  have I1 := inv_consume hI hxa
  -- the actual origins of the two references: one origin of each set
  obtain ⟨-, p₁, hp1, hRr1, hpt1, hres1, hrok1⟩ := I1.2.2.2.2 r₁ m₁ P₁ t₁ hr1
  obtain ⟨-, p₂, hp2, hRr2, hpt2, hres2, hrok2⟩ := I1.2.2.2.2 r₂ m₂ P₂ t₂ hr2
  have hnd' : [a₁, a₂, xp, ρ₁, ρ₂].Nodup := hnd.sublist (by simp)
  have hE := callee_entry (m₁ := m₁) (m₂ := m₂) I1 hpt1 hres1 hpt2 hres2
    ⟨hnone a₁ (by simp), hnone a₂ (by simp), hnone xp (by simp),
      hnone ρ₁ (by simp), hnone ρ₂ (by simp)⟩ hnd' hty
  -- the declared writes, reads and disjointness, at the actual origins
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
  have hcaller_return := caller_return hK I1 Ib hout_c hown hp1 hp2 hrok1 hrok2 hW'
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
  | @ref m qs t hqs hroot hno hdst' =>
    obtain ⟨hσo, q, hq, hRo, hptc, hresc, -⟩ := Ib.2.2.2.2 out m qs t hqs
    have hroot' := hroot q hq
    have hι : (calleeFrame F (consumeVar Γ xa) ρ₁ ρ₂ p₁ p₂).ι q =
        F.ι (argPath ρ₁ p₁ p₂ q) := iota_callee_arg q hroot'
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
    have hI' := inv_bindRef (m := m) (ps := retOrigins ρ₁ P₁ P₂ qs)
      (q := argPath ρ₁ p₁ p₂ q) hcaller_return hdst' (argPath_mem_retOrigins hp1 hp2 hq)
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
