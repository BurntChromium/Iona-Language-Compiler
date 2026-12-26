import Iona.Core.CallEntry
import Iona.Core.Row

/-!
Returning from a callee. The callee's declared writes are applied to the caller's context as
caller kills, one per write, and the result is the caller's invariant with the output slot
cleared. A caller reference that survives every such kill keeps its resolution and type, because
`KillSound.survive` rules out each declared write reaching it. `caller_return` states this.
-/

namespace Iona

/-- The concrete image of a path extended by steps is the image of the path, extended. -/
theorem ι_append (F : Frame) (p : Path) (s : List Step) :
    F.ι ⟨p.root, p.steps ++ s⟩ = ⟨(F.ι p).root, (F.ι p).steps ++ s⟩ := by
  by_cases h : F.isAbs p.root = true
  · rw [ι_theta_root F p h, ι_theta_root F ⟨p.root, p.steps ++ s⟩ h]
    simp [List.append_assoc]
  · have h' : F.isAbs p.root = false := by simpa using h
    rw [ι_of_free (q := ⟨p.root, p.steps ++ s⟩) h', ι_of_free (q := p) h']

/-- Two paths with the same root have images with the same root. -/
theorem iota_root_eq (F : Frame) {p q : Path} (hr : q.root = p.root) :
    (F.ι q).root = (F.ι p).root := by
  by_cases ha : F.isAbs p.root = true
  · have hq : F.isAbs q.root = true := by rw [hr]; exact ha
    rw [ι_theta_root F p ha, ι_theta_root F q hq, hr]
  · have ha' : F.isAbs p.root = false := by simpa using ha
    have hq : F.isAbs q.root = false := by rw [hr]; exact ha'
    rw [ι_of_free (q := q) hq, ι_of_free (q := p) ha']
    exact hr

/-- A path with the same root as a root-ok path is root-ok. -/
theorem rootOK_of_root {F : Frame} {Γ : Ctx} {p q : Path} (hr : q.root = p.root)
    (h : RootOK F Γ p) : RootOK F Γ q := by
  unfold RootOK at h ⊢
  rcases h with ⟨ha, τ, hτ⟩ | ⟨ha, hT⟩
  · left
    exact ⟨by rw [hr]; exact ha, τ, by rw [hr]; exact hτ⟩
  · right
    exact ⟨by rw [hr]; exact ha, by rw [iota_root_eq F hr]; exact hT⟩

/-- The argument path of a declared write is root-ok whenever the parameter paths are. -/
theorem rootOK_argPath {F : Frame} {Γ : Ctx} {ρ₁ : Var} {p₁ p₂ : Path} (hp₁ : RootOK F Γ p₁)
    (hp₂ : RootOK F Γ p₂) (w : Path) : RootOK F Γ (argPath ρ₁ p₁ p₂ w) := by
  unfold argPath
  split
  · exact rootOK_of_root (p := p₁) rfl hp₁
  · exact rootOK_of_root (p := p₂) rfl hp₂

/-- The callee image of a parameter-rooted write is the caller image of its argument path. -/
theorem iota_callee_arg {F : Frame} {Γc : Ctx} {ρ₁ ρ₂ : Var} {p₁ p₂ : Path} (w : Path)
    (hw : w.root = ρ₁ ∨ w.root = ρ₂) :
    (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂).ι w = F.ι (argPath ρ₁ p₁ p₂ w) := by
  have ha : (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂).isAbs w.root = true := by
    simpa [calleeFrame] using hw
  rw [ι_theta_root (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) w ha]
  unfold argPath
  rw [ι_append]
  simp only [calleeFrame]

theorem killAll_fTy {F : Frame} {K : Kill} (hK : KillSound F K) :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx), fTy F (killAll K ws Γ) = fTy F Γ
  | [], _ => rfl
  | e :: ws, Γ => by
    show fTy F (killAll K ws (K e.1 e.2 Γ)) = fTy F Γ
    rw [killAll_fTy hK ws, fTy_kill hK]

/-- A kill never creates an entry: a `none` after the kills was `none` before. -/
theorem killAll_none {F : Frame} {K : Kill} (hK : KillSound F K) (x : Var) :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx), killAll K ws Γ x = none → Γ x = none
  | [], _, h => h
  | e :: ws, Γ, h => by
    have h' : killAll K ws (K e.1 e.2 Γ) x = none := h
    have h'' := killAll_none hK x ws _ h'
    rcases hK.keep e.1 e.2 Γ x with h1 | ⟨h1, -⟩
    · exact h1.symm.trans h''
    · rw [h1] at h''
      cases h''

/-- A gone entry stays gone under the kills. -/
theorem killAll_gone {F : Frame} {K : Kill} (hK : KillSound F K) (x : Var) :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx), Γ x = some .gone → killAll K ws Γ x = some .gone
  | [], _, h => h
  | e :: ws, Γ, h => by
    have h1 : K e.1 e.2 Γ x = some .gone := by
      rcases hK.keep e.1 e.2 Γ x with h1 | ⟨h1, -⟩
      · exact h1.trans h
      · exact h1
    exact killAll_gone hK x ws _ h1

/-- Each entry after the kills is either the entry before, or `gone`. -/
theorem killAll_or {F : Frame} {K : Kill} (hK : KillSound F K) (x : Var) :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx),
      killAll K ws Γ x = Γ x ∨ killAll K ws Γ x = some .gone
  | [], _ => Or.inl rfl
  | e :: ws, Γ => by
    rcases killAll_or hK x ws (K e.1 e.2 Γ) with h | h
    · rcases hK.keep e.1 e.2 Γ x with h1 | ⟨h1, -⟩
      · exact Or.inl (h.trans h1)
      · exact Or.inr (h.trans h1)
    · exact Or.inr h

theorem killAll_rootOK {F : Frame} {K : Kill} (hK : KillSound F K) {q : Path} :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx), RootOK F Γ q → RootOK F (killAll K ws Γ) q
  | [], _, h => h
  | e :: ws, _, h => killAll_rootOK hK ws _ (rootOK_kill hK e.1 e.2 h)

/-- The root of a path with a type has a static type in the store typing. -/
theorem pathTy_root_ne {T : StoreTy} {p : Path} {τ : Ty} (h : pathTy T p = some τ) :
    T p.root ≠ none := by
  unfold pathTy at h
  cases hT : T p.root with
  | none => simp [hT] at h
  | some _ => simp

/-- The writes a call performs at its actual origins: the declared writes, each at the origin the
actual reference denotes. -/
def callActual (ρ₁ : Var) (p₁ p₂ : Path) (W : List (Path × Ty)) : Path × Ty → Prop :=
  fun e => ∃ w ∈ W, e = (argPath ρ₁ p₁ p₂ w.1, w.2)

/-- An actual write of a call is one of its kills, for any origins containing the actual ones. -/
theorem mem_callKills {ρ₁ : Var} {P₁ P₂ : List Path} {p₁ p₂ : Path} {W : List (Path × Ty)}
    {w : Path × Ty} (hm₁ : p₁ ∈ P₁) (hm₂ : p₂ ∈ P₂) (hw : w ∈ W) :
    (argPath ρ₁ p₁ p₂ w.1, w.2) ∈ callKills ρ₁ P₁ P₂ W := by
  unfold callKills
  exact List.mem_flatMap.mpr ⟨w, hw, List.mem_map.mpr ⟨_, argPath_mem_argPaths w.1 hm₁ hm₂, rfl⟩⟩

/-- A reference that survives every kill of the list survived each step: its entry was
unchanged by the step, and the step's `survive` conclusion holds for the step's write. -/
theorem killAll_surv {F : Frame} {K : Kill} (hK : KillSound F K) (ws : List (Path × Ty))
    (A : Path × Ty → Prop) :
    ∀ {Γ : Ctx} {z : Var} {m : Mode} {ps : List Path} {t : Ty} {q : Path},
      (∀ x, Γ x ≠ some .gone → F.T0 x = none ∧ F.isAbs x = false) →
      (∀ e ∈ ws, A e → pathTy (fTy F Γ) (F.ι e.1) = some e.2 ∧ RootOK F Γ e.1) →
      q ∈ ps → pathTy (fTy F Γ) (F.ι q) = some t → RootOK F Γ q →
      killAll K ws Γ z = some (.ref m ps t) →
      Γ z = some (.ref m ps t) ∧ ∀ e ∈ ws, A e → ¬ PayExt (F.ι e.1) (F.ι q) := by
  induction ws with
  | nil =>
    intro Γ z m ps t q _ _ _ _ _ hk
    exact ⟨hk, by simp⟩
  | cons e ws ih =>
    intro Γ z m ps t q hpre hw hq hpq hR hk
    have hk' : killAll K ws (K e.1 e.2 Γ) z = some (.ref m ps t) := hk
    have hfty : fTy F (K e.1 e.2 Γ) = fTy F Γ := fTy_kill hK e.1 e.2 Γ
    have hpre' : ∀ x, K e.1 e.2 Γ x ≠ some .gone → F.T0 x = none ∧ F.isAbs x = false := by
      intro x hx
      rcases hK.keep e.1 e.2 Γ x with h1 | ⟨h1, -⟩
      · exact hpre x (fun h => hx (h1.trans h))
      · exact absurd h1 hx
    have hw' : ∀ e' ∈ ws, A e' → pathTy (fTy F (K e.1 e.2 Γ)) (F.ι e'.1) = some e'.2 ∧
        RootOK F (K e.1 e.2 Γ) e'.1 := by
      intro e' he' hA'
      obtain ⟨h1, h2⟩ := hw e' (List.mem_cons.mpr (Or.inr he')) hA'
      exact ⟨by rw [hfty]; exact h1, rootOK_kill hK e.1 e.2 h2⟩
    have hpq' : pathTy (fTy F (K e.1 e.2 Γ)) (F.ι q) = some t := by
      rw [hfty]; exact hpq
    have hR' : RootOK F (K e.1 e.2 Γ) q := rootOK_kill hK e.1 e.2 hR
    obtain ⟨hz', hrest⟩ := ih hpre' hw' hq hpq' hR' hk'
    have hcase : K e.1 e.2 Γ z = Γ z := by
      rcases hK.keep e.1 e.2 Γ z with h1 | ⟨h1, -⟩
      · exact h1
      · rw [h1] at hz'
        cases hz'
    have hΓz : Γ z = some (.ref m ps t) := hcase.symm.trans hz'
    -- the step's write is checked only when it is an actual write
    have hsurv_e : A e → ¬ PayExt (F.ι e.1) (F.ι q) := fun hA =>
      hK.survive Γ z m ps t e.1 e.2 hpre hΓz hcase q hq (hw e (by simp) hA).1 hpq hR
        (hw e (by simp) hA).2
    refine ⟨hΓz, ?_⟩
    intro e' he' hA'
    rcases List.mem_cons.mp he' with rfl | h
    · exact hsurv_e hA'
    · exact hrest e' h hA'

/-- (c) Returning from a callee re-establishes the caller's invariant, with every reference the
declared writes may have dangled killed. `hsurv` is the survival conjunct of `frame_sound`
for the callee body, specialised to the callee's `canWrite`. `W` lists the declared writes,
rooted at the parameter roots, each with its static type. -/
theorem caller_return {F : Frame} {K : Kill} (hK : KillSound F K) {Γc Δ' : Ctx}
    {σ σ' : Store} {R R' : RefEnv} {ρ₁ ρ₂ out : Var} {P₁ P₂ : List Path} {p₁ p₂ : Path}
    {W : List (Path × Ty)}
    (hI : Inv F Γc σ R)
    (hI' : Inv (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) Δ' σ' R')
    (hout : Γc out = none)
    (hown : ∀ x τ, Δ' x = some (.owned τ) → x = out)
    (hm₁ : p₁ ∈ P₁) (hm₂ : p₂ ∈ P₂)
    (hp₁ : RootOK F Γc p₁) (hp₂ : RootOK F Γc p₂)
    (hW : ∀ w ∈ W, (w.1.root = ρ₁ ∨ w.1.root = ρ₂) ∧
      pathTy (fTy F Γc) (F.ι (argPath ρ₁ p₁ p₂ w.1)) = some w.2)
    (hsurv : ∀ (q : Path) (t : Ty), fTy F Γc q.root ≠ none → pathTy (fTy F Γc) q = some t →
      (∃ u, resolve σ q = some u) →
      (∀ w ∈ W, ¬ PayExt ((calleeFrame F Γc ρ₁ ρ₂ p₁ p₂).ι w.1) q) →
      ∃ u', resolve σ' q = some u' ∧ HasTy u' t) :
    Inv F (killAll K (callKills ρ₁ P₁ P₂ W) Γc) (setSlot σ' out none) R := by
  -- the caller's typing and the callee's typing away from the output slot
  have hT0ng : ∀ x, Γc x ≠ some .gone → F.T0 x = none := by
    intro x hx
    cases hT : F.T0 x with
    | none => rfl
    | some a =>
      have := hI.2.2.1 x (Or.inl (by rw [hT]; simp))
      exact absurd this hx
  have hfnone : ∀ x, Γc x = none → fTy F Γc x = none := by
    intro x hx
    have hs : storeTyOf Γc x = none := by simp [storeTyOf, hx]
    rw [fTy_of_none hs]
    exact hT0ng x (by simp [hx])
  have hfT' : ∀ z, z ≠ out →
      fTy (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) Δ' z = fTy F Γc z := by
    intro z hz
    have hs : storeTyOf Δ' z = none := by
      unfold storeTyOf
      cases hΔ : Δ' z with
      | none => rfl
      | some e =>
        cases e with
        | owned τ => exact absurd (hown z τ hΔ) hz
        | ref _ _ _ => rfl
        | gone => rfl
    rw [fTy_of_none hs]
    rfl
  -- a caller slot not owned by the output is none in the store after the callee
  have hsig : ∀ z, z ≠ out → fTy F Γc z = none → setSlot σ' out none z = none := by
    intro z hz hT
    rw [setSlot_ne _ _ _ _ hz]
    cases hΔ : Δ' z with
    | none => exact (hI'.2.1 z hΔ).1
    | some e =>
      cases e with
      | owned τ => exact absurd (hown z τ hΔ) hz
      | ref m q τ => exact (hI'.2.2.2.2 z m q τ hΔ).1
      | gone => exact hI'.2.2.2.1 z hΔ hT
  have hK0 : fTy F (killAll K (callKills ρ₁ P₁ P₂ W) Γc) = fTy F Γc :=
    killAll_fTy hK _ _
  -- the writes of the callee, as caller paths, satisfy the chain's side conditions
  -- only the writes through the actual origins are performed, and they are checked
  have hw0 : ∀ e ∈ callKills ρ₁ P₁ P₂ W, callActual ρ₁ p₁ p₂ W e →
      pathTy (fTy F Γc) (F.ι e.1) = some e.2 ∧ RootOK F Γc e.1 := by
    intro e _ he
    obtain ⟨w, hw, rfl⟩ := he
    exact ⟨(hW w hw).2, rootOK_argPath hp₁ hp₂ w.1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- well-typed store
    intro z
    rw [hK0]
    by_cases hz : z = out
    · rw [hz]
      left
      exact ⟨by simp [setSlot], hfnone out hout⟩
    · rw [setSlot_ne _ _ _ _ hz]
      have hT := hfT' z hz
      have h := hI'.1 z
      rw [hT] at h
      exact h
  · -- unbound names are unbound in the caller and the store
    intro x hx
    have hΓx : Γc x = none := killAll_none hK x _ Γc hx
    refine ⟨?_, (hI.2.1 x hΓx).2⟩
    by_cases hxo : x = out
    · rw [hxo]
      simp [setSlot]
    · exact hsig x hxo (hfnone x hΓx)
  · -- gone names stay gone
    intro x hx
    exact killAll_gone hK x _ Γc (hI.2.2.1 x hx)
  · -- gone entries without a caller slot have no store value
    intro x hg hT
    have hs : storeTyOf (killAll K (callKills ρ₁ P₁ P₂ W) Γc) x = none := by
      simp [storeTyOf, hg]
    have hT' : fTy F Γc x = none := by
      rw [← hK0, fTy_of_none hs]
      exact hT
    by_cases hxo : x = out
    · rw [hxo]
      simp [setSlot]
    · exact hsig x hxo hT'
  · -- surviving references
    intro x m ps τ hx
    have hΓx : Γc x = some (.ref m ps τ) := by
      rcases killAll_or hK x _ Γc with h | h
      · exact h.symm.trans hx
      · rw [h] at hx
        cases hx
    obtain ⟨-, q, hq, hRx, hpt, hres, hroot⟩ := hI.2.2.2.2 x m ps τ hΓx
    obtain ⟨-, hnot⟩ := killAll_surv hK _ _ (nongone_free hI) hw0 hq hpt hroot hx
    have hxo : x ≠ out := fun e => by
      rw [e, hout] at hΓx
      cases hΓx
    have hTr : fTy F Γc (F.ι q).root ≠ none := pathTy_root_ne hpt
    have hrt : (F.ι q).root ≠ out := fun e => hTr (by rw [e]; exact hfnone out hout)
    refine ⟨?_, q, hq, hRx, ?_, ?_, killAll_rootOK hK _ Γc hroot⟩
    · exact hsig x hxo (by
        have hs : storeTyOf Γc x = none := by simp [storeTyOf, hΓx]
        rw [fTy_of_none hs]
        exact hT0ng x (by simp [hΓx]))
    · rw [hK0]
      exact hpt
    · obtain ⟨u, hu⟩ := hres
      have hnotPay : ∀ w ∈ W, ¬ PayExt ((calleeFrame F Γc ρ₁ ρ₂ p₁ p₂).ι w.1) (F.ι q) := by
        intro w hw
        rw [iota_callee_arg w.1 (hW w hw).1]
        exact hnot _ (mem_callKills hm₁ hm₂ hw) ⟨w, hw, rfl⟩
      obtain ⟨u', hu', -⟩ := hsurv (F.ι q) τ hTr hpt ⟨u, hu⟩ hnotPay
      exact ⟨u', by rw [resolve_setSlot_ne _ _ _ _ hrt]; exact hu'⟩

end Iona
