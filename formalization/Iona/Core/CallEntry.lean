import Iona.Core.Callee
import Iona.Core.Invariant

/-!
What a call establishes on entry to a callee. A callee body starts in `calleeCtx`: its two
reference parameters `a₁`, `a₂` point at the caller's paths `p₁`, `p₂`, which are named in the
callee by the abstract roots `ρ₁`, `ρ₂`, and its owned argument sits at `xp`. `callee_entry`
shows that the invariant `Inv` holds in the callee frame `calleeFrame`. `callee_args_disjoint`
shows that two parameters the caller declared disjoint have incomparable concrete images.
-/

namespace Iona

/-- The context a two-reference, one-owned-argument callee body starts in. -/
def calleeCtx (Γc : Ctx) (a₁ a₂ xp ρ₁ ρ₂ : Var) (m₁ m₂ : Mode) (t₁ t₂ t : Ty) : Ctx := fun z =>
  if z = a₁ then some (.ref m₁ ⟨ρ₁, []⟩ t₁)
  else if z = a₂ then some (.ref m₂ ⟨ρ₂, []⟩ t₂)
  else if z = xp then some (.owned t)
  else if z = ρ₁ ∨ z = ρ₂ then some .gone
  else match Γc z with
    | some _ => some .gone
    | none => none

/-- The callee's frame: everything the caller typed is a caller slot, and each abstract root
goes to the concrete image of the argument path. -/
def calleeFrame (F : Frame) (Γc : Ctx) (ρ₁ ρ₂ : Var) (p₁ p₂ : Path) : Frame :=
  ⟨fTy F Γc, fun z => decide (z = ρ₁ ∨ z = ρ₂), fun z => F.ι (if z = ρ₁ then p₁ else p₂)⟩

/-- The concrete image of a path with an abstract root: the instantiated root, with the
path's steps appended. -/
theorem ι_theta_root (F : Frame) (q : Path) (h : F.isAbs q.root = true) :
    F.ι q = ⟨(F.θ q.root).root, (F.θ q.root).steps ++ q.steps⟩ := by
  simp [Frame.ι, inst, h]

/-- (a) Entering a callee establishes the invariant of its frame. -/
theorem callee_entry {F : Frame} {Γc : Ctx} {σ : Store} {R : RefEnv} (hI : Inv F Γc σ R)
    {r₁ r₂ a₁ a₂ xp ρ₁ ρ₂ : Var} {m₁ m₂ : Mode} {p₁ p₂ : Path} {t₁ t₂ t : Ty} {v : Val}
    (h₁ : Γc r₁ = some (.ref m₁ p₁ t₁)) (h₂ : Γc r₂ = some (.ref m₂ p₂ t₂))
    (hfresh : Γc a₁ = none ∧ Γc a₂ = none ∧ Γc xp = none ∧ Γc ρ₁ = none ∧ Γc ρ₂ = none)
    (hdistinct : [a₁, a₂, xp, ρ₁, ρ₂].Nodup)
    (hv : HasTy v t) :
    Inv (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) (calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t)
      (setSlot σ xp (some v))
      (setR (setR R a₁ (some (m₁, F.ι p₁))) a₂ (some (m₂, F.ι p₂))) := by
  obtain ⟨hwt, hnone, hT0, hgone, href⟩ := hI
  obtain ⟨-, -, hpt₁, hres₁, -⟩ := href r₁ m₁ p₁ t₁ h₁
  obtain ⟨-, -, hpt₂, hres₂, -⟩ := href r₂ m₂ p₂ t₂ h₂
  obtain ⟨hfa1, hfa2, hfxp, hfr1, hfr2⟩ := hfresh
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    List.nodup_nil, or_false, not_false_eq_true, and_true] at hdistinct
  obtain ⟨⟨d12, dxa1, da1r1, da1r2⟩, ⟨dxa2, da2r1, da2r2⟩, ⟨dxr1, dxr2⟩, dr12⟩ := hdistinct
  -- a name outside the context is a caller slot or an abstract root only if it is gone
  have hkey : ∀ x, Γc x = none → F.T0 x = none ∧ F.isAbs x = false := by
    intro x hx
    refine ⟨?_, ?_⟩
    · cases hT : F.T0 x with
      | none => rfl
      | some a =>
        have := hT0 x (Or.inl (by rw [hT]; simp))
        rw [hx] at this
        cases this
    · cases ha : F.isAbs x with
      | false => rfl
      | true =>
        have := hT0 x (Or.inr ha)
        rw [hx] at this
        cases this
  have hfTnone : ∀ x, Γc x = none → fTy F Γc x = none := by
    intro x hx
    have hs : storeTyOf Γc x = none := by simp [storeTyOf, hx]
    rw [fTy_of_none hs]
    exact (hkey x hx).1
  -- the concrete images of the two abstract roots
  have hT1' : (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂).isAbs ρ₁ = true := by simp [calleeFrame]
  have hT2' : (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂).isAbs ρ₂ = true := by simp [calleeFrame]
  have hι1 : (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂).ι ⟨ρ₁, []⟩ = F.ι p₁ := by
    rw [ι_theta_root (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) ⟨ρ₁, []⟩ hT1']
    simp [calleeFrame]
  have hι2 : (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂).ι ⟨ρ₂, []⟩ = F.ι p₂ := by
    rw [ι_theta_root (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) ⟨ρ₂, []⟩ hT2']
    simp [calleeFrame, (Ne.symm dr12)]
  -- the callee context at the names it binds
  have hA1 : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t a₁ = some (.ref m₁ ⟨ρ₁, []⟩ t₁) := by
    simp [calleeCtx]
  have hA2 : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t a₂ = some (.ref m₂ ⟨ρ₂, []⟩ t₂) := by
    simp [calleeCtx, (Ne.symm d12)]
  have hXP : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t xp = some (.owned t) := by
    simp [calleeCtx, (Ne.symm dxa1), (Ne.symm dxa2)]
  have hR1 : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t ρ₁ = some .gone := by
    simp [calleeCtx, (Ne.symm da1r1), (Ne.symm da2r1), (Ne.symm dxr1)]
  have hR2 : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t ρ₂ = some .gone := by
    simp [calleeCtx, (Ne.symm da1r2), (Ne.symm da2r2), (Ne.symm dxr2)]
  -- the callee store typing agrees with the caller's away from xp
  have hsΓ : ∀ z, z ≠ xp →
      storeTyOf (calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t) z = none := by
    intro z hz
    by_cases h1 : z = a₁
    · simp [storeTyOf, calleeCtx, h1]
    by_cases h2 : z = a₂
    · simp [storeTyOf, calleeCtx, h2, (Ne.symm d12)]
    by_cases h3 : z = ρ₁ ∨ z = ρ₂
    · simp [storeTyOf, calleeCtx, h1, h2, hz, h3]
    cases hc : Γc z with
    | none => simp [storeTyOf, calleeCtx, h1, h2, hz, h3, hc]
    | some e => simp [storeTyOf, calleeCtx, h1, h2, hz, h3, hc]
  have hfT : ∀ z, z ≠ xp →
      fTy (calleeFrame F Γc ρ₁ ρ₂ p₁ p₂) (calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t) z
        = fTy F Γc z := by
    intro z hz
    rw [fTy_of_none (hsΓ z hz)]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = xp
    · rw [hz]
      right
      refine ⟨v, t, by simp [setSlot], ?_, hv⟩
      exact fTy_of_some (by simp [storeTyOf, hXP])
    · rw [hfT z hz, setSlot_ne _ _ _ _ hz]
      exact hwt z
  · intro x hx
    have hxa1 : x ≠ a₁ := fun e => by rw [e, hA1] at hx; cases hx
    have hxa2 : x ≠ a₂ := fun e => by rw [e, hA2] at hx; cases hx
    have hxxp : x ≠ xp := fun e => by rw [e, hXP] at hx; cases hx
    have hxr1 : x ≠ ρ₁ := fun e => by rw [e, hR1] at hx; cases hx
    have hxr2 : x ≠ ρ₂ := fun e => by rw [e, hR2] at hx; cases hx
    have hΓ : Γc x = none := by
      cases hc : Γc x with
      | none => rfl
      | some e =>
        have hg : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t x = some .gone := by
          simp [calleeCtx, hxa1, hxa2, hxxp, hxr1, hxr2, hc]
        rw [hg] at hx
        cases hx
    refine ⟨?_, ?_⟩
    · rw [setSlot_ne _ _ _ _ hxxp]
      exact (hnone x hΓ).1
    · simpa [setR, hxa1, hxa2] using (hnone x hΓ).2
  · intro x hx
    rcases hx with hT | hA
    · change fTy F Γc x ≠ none at hT
      have hne : Γc x ≠ none := by
        intro hc
        have hs : storeTyOf Γc x = none := by simp [storeTyOf, hc]
        rw [fTy_of_none hs] at hT
        have := hT0 x (Or.inl hT)
        rw [hc] at this
        cases this
      cases hc : Γc x with
      | none => exact absurd hc hne
      | some e =>
        have hxa1 : x ≠ a₁ := fun q => by rw [q, hfa1] at hc; cases hc
        have hxa2 : x ≠ a₂ := fun q => by rw [q, hfa2] at hc; cases hc
        have hxxp : x ≠ xp := fun q => by rw [q, hfxp] at hc; cases hc
        have hxr1 : x ≠ ρ₁ := fun q => by rw [q, hfr1] at hc; cases hc
        have hxr2 : x ≠ ρ₂ := fun q => by rw [q, hfr2] at hc; cases hc
        simp [calleeCtx, hxa1, hxa2, hxxp, hxr1, hxr2, hc]
    · have hA' : x = ρ₁ ∨ x = ρ₂ := by simpa [calleeFrame] using hA
      rcases hA' with h | h
      · rw [h]; exact hR1
      · rw [h]; exact hR2
  · intro x hg hT
    change fTy F Γc x = none at hT
    by_cases hx : x = xp
    · rw [hx, hXP] at hg
      cases hg
    · rw [setSlot_ne _ _ _ _ hx]
      cases hc : Γc x with
      | none => exact (hnone x hc).1
      | some e =>
        cases e with
        | owned τ =>
          have hs : storeTyOf Γc x = some τ := by simp [storeTyOf, hc]
          rw [fTy_of_some hs] at hT
          cases hT
        | ref m q τ => exact (href x m q τ hc).1
        | gone =>
          have hs : storeTyOf Γc x = none := by simp [storeTyOf, hc]
          rw [fTy_of_none hs] at hT
          exact hgone x hc hT
  · intro x m q τ hx
    by_cases h1 : x = a₁
    · rw [h1, hA1] at hx
      simp only [Option.some.injEq, Entry.ref.injEq] at hx
      obtain ⟨hm, hq, hτ⟩ := hx
      subst hq hτ hm
      rw [h1]
      have hT1 : fTy F Γc (F.ι p₁).root ≠ none := by
        unfold pathTy at hpt₁
        cases hT : fTy F Γc (F.ι p₁).root with
        | none => simp [hT] at hpt₁
        | some _ => simp
      have hrt : (F.ι p₁).root ≠ xp := by
        intro e
        apply hT1
        rw [e]
        exact hfTnone xp hfxp
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [setSlot_ne _ _ _ _ dxa1]
        exact (hnone a₁ hfa1).1
      · rw [hι1]
        simp [setR, d12]
      · rw [hι1]
        exact (pathTy_congr (q := F.ι p₁) (hfT _ hrt)).trans hpt₁
      · rw [hι1]
        obtain ⟨u, hu⟩ := hres₁
        exact ⟨u, by rw [resolve_setSlot_ne _ _ _ _ hrt]; exact hu⟩
      · unfold RootOK
        exact Or.inr ⟨by simp [calleeFrame], by rw [hι1]; exact hT1⟩
    · by_cases h2 : x = a₂
      · rw [h2, hA2] at hx
        simp only [Option.some.injEq, Entry.ref.injEq] at hx
        obtain ⟨hm, hq, hτ⟩ := hx
        subst hq hτ hm
        rw [h2]
        have hT2 : fTy F Γc (F.ι p₂).root ≠ none := by
          unfold pathTy at hpt₂
          cases hT : fTy F Γc (F.ι p₂).root with
          | none => simp [hT] at hpt₂
          | some _ => simp
        have hrt : (F.ι p₂).root ≠ xp := by
          intro e
          apply hT2
          rw [e]
          exact hfTnone xp hfxp
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [setSlot_ne _ _ _ _ dxa2]
          exact (hnone a₂ hfa2).1
        · rw [hι2]
          simp [setR]
        · rw [hι2]
          exact (pathTy_congr (q := F.ι p₂) (hfT _ hrt)).trans hpt₂
        · rw [hι2]
          obtain ⟨u, hu⟩ := hres₂
          exact ⟨u, by rw [resolve_setSlot_ne _ _ _ _ hrt]; exact hu⟩
        · unfold RootOK
          exact Or.inr ⟨by simp [calleeFrame], by rw [hι2]; exact hT2⟩
      · by_cases hxp : x = xp
        · rw [hxp, hXP] at hx
          cases hx
        by_cases hr : x = ρ₁ ∨ x = ρ₂
        · rcases hr with h | h
          · rw [h, hR1] at hx
            cases hx
          · rw [h, hR2] at hx
            cases hx
        cases hc : Γc x with
        | none =>
          have hg : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t x = none := by
            simp [calleeCtx, h1, h2, hxp, hr, hc]
          rw [hg] at hx
          cases hx
        | some e =>
          have hg : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t x = some .gone := by
            simp [calleeCtx, h1, h2, hxp, hr, hc]
          rw [hg] at hx
          cases hx

/-- (b) What a caller checks for two parameters declared disjoint gives disjoint images.
`dis` is the caller's own declared relation on its abstract roots. -/
theorem callee_args_disjoint {F : Frame} {Γc : Ctx} {dis : Var → Var → Bool} {p₁ p₂ : Path}
    (hF : ∀ a b, a ≠ b → F.isAbs a = true → F.isAbs b = true → dis a b = true →
      ¬ Path.Comparable (F.θ a) (F.θ b))
    (hroots : ∀ a, F.isAbs a = true → Γc a = some .gone)
    (h₁ : RootOK F Γc p₁) (h₂ : RootOK F Γc p₂)
    (hinc : ¬ Path.Comparable p₁ p₂)
    (hwhy : p₁.root = p₂.root ∨ ¬ (F.isAbs p₁.root = true ∧ F.isAbs p₂.root = true) ∨
      dis p₁.root p₂.root = true)
    (hslot : ∀ x, F.T0 x ≠ none → Γc x = some .gone) :
    ¬ Path.Comparable (F.ι p₁) (F.ι p₂) := by
  have croot : ∀ {p q : Path}, Path.Comparable p q → p.root = q.root := by
    intro p q h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · exact h.symm
  -- a local root is owned, and an abstract root's image is a caller slot, hence gone
  have hown : ∀ q, RootOK F Γc q → F.isAbs q.root = false →
      ∃ τ, Γc (F.ι q).root = some (.owned τ) := by
    intro q hq ha
    rcases hq with ⟨-, τ₀, hτ⟩ | ⟨ha', -⟩
    · rw [ι_of_free ha]
      exact ⟨τ₀, hτ⟩
    · rw [ha] at ha'
      cases ha'
  have hgn : ∀ q, RootOK F Γc q → F.isAbs q.root = true → Γc (F.ι q).root = some .gone := by
    intro q hq ha
    rcases hq with ⟨ha', -⟩ | ⟨-, hT⟩
    · rw [ha] at ha'
      cases ha'
    · exact hslot _ hT
  by_cases hr : p₁.root = p₂.root
  · by_cases hA : F.isAbs p₁.root = true
    · have hA2 : F.isAbs p₂.root = true := by rw [← hr]; exact hA
      have e1 : F.ι p₁ = ⟨(F.θ p₁.root).root, (F.θ p₁.root).steps ++ p₁.steps⟩ :=
        ι_theta_root F p₁ hA
      have e2 : F.ι p₂ = ⟨(F.θ p₁.root).root, (F.θ p₁.root).steps ++ p₂.steps⟩ := by
        rw [ι_theta_root F p₂ hA2, ← hr]
      rw [e1, e2]
      intro hc
      apply hinc
      rcases hc with ⟨-, t, ht⟩ | ⟨-, t, ht⟩
      · have h' : (F.θ p₁.root).steps ++ p₂.steps
            = (F.θ p₁.root).steps ++ (p₁.steps ++ t) := by
          simpa [List.append_assoc] using ht
        exact Or.inl ⟨hr, t, List.append_cancel_left h'⟩
      · have h' : (F.θ p₁.root).steps ++ p₁.steps
            = (F.θ p₁.root).steps ++ (p₂.steps ++ t) := by
          simpa [List.append_assoc] using ht
        exact Or.inr ⟨hr.symm, t, List.append_cancel_left h'⟩
    · have hA' : F.isAbs p₁.root = false := by simpa using hA
      have hA2 : F.isAbs p₂.root = false := by rw [← hr]; exact hA'
      rw [ι_of_free hA', ι_of_free hA2]
      exact hinc
  · by_cases hab : F.isAbs p₁.root = true ∧ F.isAbs p₂.root = true
    · -- both roots abstract: the declared disjointness of the roots applies
      have hdis : dis p₁.root p₂.root = true := by
        rcases hwhy with h | h | h
        · exact absurd h hr
        · exact absurd hab h
        · exact h
      intro hc
      apply hF _ _ hr hab.1 hab.2 hdis
      have P1 : Path.Prefix (F.θ p₁.root) (F.ι p₁) :=
        prefix_theta (isAbs := F.isAbs) (θ := F.θ) (x := p₁) hab.1
      have P2 : Path.Prefix (F.θ p₂.root) (F.ι p₂) :=
        prefix_theta (isAbs := F.isAbs) (θ := F.θ) (x := p₂) hab.2
      rcases hc with h | h
      · exact comparable_of_prefixes (prefix_trans P1 h) P2
      · exact Or.symm (comparable_of_prefixes (prefix_trans P2 h) P1)
    · -- at least one root is local: its concrete root differs from the other's
      cases h1 : F.isAbs p₁.root <;> cases h2 : F.isAbs p₂.root
      · intro hc
        have e := croot hc
        rw [ι_of_free h1, ι_of_free h2] at e
        exact hr e
      · obtain ⟨τ, hτ⟩ := hown p₁ h₁ h1
        intro hc
        have e := croot hc
        have hg := hgn p₂ h₂ h2
        rw [e, hg] at hτ
        cases hτ
      · obtain ⟨τ, hτ⟩ := hown p₂ h₂ h2
        intro hc
        have e := croot hc
        have hg := hgn p₁ h₁ h1
        rw [← e, hg] at hτ
        cases hτ
      · exact (hab ⟨h1, h2⟩).elim

end Iona
