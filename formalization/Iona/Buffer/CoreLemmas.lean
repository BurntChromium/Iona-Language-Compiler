import Iona.Buffer.CoreModel

/-!
Lemmas for the buffer core: apartness of parts, the context and store operations, and the
preservation of `Inv` by each kind of step (kill, add, clear, store update).
-/

namespace Iona.BufCore

open Iona.Buffer

/-! ## Apartness of parts -/

theorem apart_nil_right (p : Part) : apart p [] = false := by
  cases p <;> rfl

theorem apart_nil_left (q : Part) : apart [] q = false := by
  cases q <;> rfl

theorem apart_self : ∀ p : Part, apart p p = false
  | [] => rfl
  | a :: p => by simp [apart, apart_self p]

theorem apart_symm : ∀ p q : Part, apart p q = apart q p
  | [], q => by rw [apart_nil_left, apart_nil_right]
  | a :: p, [] => by rw [apart_nil_right, apart_nil_left]
  | a :: p, b :: q => by
    have ih := apart_symm p q
    simp only [apart]
    by_cases hab : a.id = b.id
    · simp only [hab, if_true]
      rw [ih]
      cases a with
      | mk ai ah => cases b with
        | mk bi bh =>
          simp only at hab
          subst hab
          cases ah <;> cases bh <;> simp
    · simp [hab, Ne.symm hab]

theorem apart_sides (id : Nat) : ∀ p : Part,
    apart (p ++ [⟨id, false⟩]) (p ++ [⟨id, true⟩]) = true
  | [] => by simp [apart]
  | a :: p => by simp [apart, apart_sides id p]

/-- A part that is apart from a child of `p` is apart from `p`, provided it is not below `p`. -/
theorem apart_of_child : ∀ (p q : Part) (s : Seg), apart (p ++ [s]) q = true →
    ¬ below p q → apart p q = true
  | [], q, s, h, hb => by
    cases q with
    | nil => simp [apart] at h
    | cons b q' => exact absurd ⟨b, q', by simp⟩ hb
  | a :: p, q, s, h, hb => by
    cases q with
    | nil => simp [apart] at h
    | cons b q' =>
      simp only [List.cons_append, apart] at h
      by_cases hid : a.id = b.id
      · simp only [hid, if_true] at h
        by_cases hh : a.high = b.high
        · have hab : a = b := by
            cases a; cases b; simp_all
          have h2 : apart (p ++ [s]) q' = true := by
            simp [hh] at h; exact h
          have hb' : ¬ below p q' := by
            rintro ⟨t, r, hq⟩
            apply hb
            refine ⟨t, r, ?_⟩
            subst hab
            simp [hq]
          have := apart_of_child p q' s h2 hb'
          simp [apart, hid, this]
        · simp [apart, hid, hh]
      · simp [hid] at h

/-! ## Disjointness of ranges -/

theorem disj_symm {a b : RRef} (h : Disj a b) : Disj b a := by
  unfold Disj at *; omega

theorem disj_sub {a a' b : RRef} (h : Disj a b) (hlo : a.lo ≤ a'.lo) (hhi : a'.hi ≤ a.hi) :
    Disj a' b := by
  unfold Disj at *; omega

/-! ## Context and store operations -/

theorem setE_ne {Γ : BCtx} {x z : Var} {e : Option BEntry} (h : z ≠ x) :
    setE Γ x e z = Γ z := by
  simp [setE, h]

theorem setE_self {Γ : BCtx} {x : Var} {e : Option BEntry} : setE Γ x e x = e := by
  simp [setE]

theorem setS_ne {σ : BStore} {x z : Var} {v : Option BVal} (h : z ≠ x) :
    setS σ x v z = σ z := by
  simp [setS, h]

theorem setS_self {σ : BStore} {x : Var} {v : Option BVal} : setS σ x v x = v := by
  simp [setS]

theorem setR_ne {R : REnv} {x z : Var} {v : Option RSlot} (h : z ≠ x) :
    setR R x v z = R z := by
  simp [setR, h]

theorem setR_self {R : REnv} {x : Var} {v : Option RSlot} : setR R x v x = v := by
  simp [setR]

theorem origOf_ref {Γ : BCtx} {y : Var} {m : Mode} {o : Origin} {k : BKind}
    (h : Γ y = some (.ref m o k)) : origOf Γ y = some o := by
  simp [origOf, h, entryOrigin]

theorem origOf_sum {Γ : BCtx} {y : Var} {m : Mode} {o : Origin}
    (h : Γ y = some (.sum m o)) : origOf Γ y = some o := by
  simp [origOf, h, entryOrigin]

theorem origOf_setE_ne {Γ : BCtx} {x z : Var} {e : Option BEntry} (h : z ≠ x) :
    origOf (setE Γ x e) z = origOf Γ z := by
  simp [origOf, setE, h]

theorem origOf_setE_ref {Γ : BCtx} {x : Var} {m : Mode} {o : Origin} {k : BKind} :
    origOf (setE Γ x (some (.ref m o k))) x = some o := by
  simp [origOf, setE, entryOrigin]

theorem origOf_setE_sum {Γ : BCtx} {x : Var} {m : Mode} {o : Origin} :
    origOf (setE Γ x (some (.sum m o))) x = some o := by
  simp [origOf, setE, entryOrigin]

theorem runRef_setR_self {R : REnv} {x : Var} {rr : RRef} :
    runRef (setR R x (some (.ref rr))) x = some rr := by
  simp [runRef, setR]

theorem runRef_setR_opt_self {R : REnv} {x : Var} {w : Option RRef} :
    runRef (setR R x (some (.opt w))) x = w := by
  cases w <;> simp [runRef, setR]

theorem runRef_setR_ne {R : REnv} {x z : Var} {v : Option RSlot} (h : z ≠ x) :
    runRef (setR R x v) z = runRef R z := by
  simp [runRef, setR, h]

theorem live_nil (cur : Splits) : live cur [] = true := rfl

/-! ## Killing -/

theorem killBy_owned {K : Origin → Prop} {Γ : BCtx} {z : Var} {t : BTy}
    (h : Γ z = some (.owned t)) : killBy K Γ z = some (.owned t) := by
  simp [killBy, h, entryOrigin]

theorem killBy_none {K : Origin → Prop} {Γ : BCtx} {z : Var} (h : Γ z = none) :
    killBy K Γ z = none := by
  simp [killBy, h]

theorem killBy_owned_back {K : Origin → Prop} {Γ : BCtx} {z : Var} {t : BTy}
    (h : killBy K Γ z = some (.owned t)) : Γ z = some (.owned t) := by
  unfold killBy at h
  cases hΓ : Γ z with
  | none => simp [hΓ] at h
  | some e0 =>
    simp only [hΓ] at h
    cases hO : entryOrigin e0 with
    | none =>
      simp only [hO, Option.some.injEq] at h
      rw [h]
    | some q =>
      simp only [hO] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq] at h
        rw [h]

theorem killBy_survive {K : Origin → Prop} {Γ : BCtx} {z : Var} {e : BEntry}
    (h : killBy K Γ z = some e) (hne : e ≠ .gone) :
    Γ z = some e ∧ ∀ o, entryOrigin e = some o → ¬ K o := by
  unfold killBy at h
  cases hΓ : Γ z with
  | none => simp [hΓ] at h
  | some e0 =>
    simp only [hΓ] at h
    cases hO : entryOrigin e0 with
    | none =>
      simp only [hO, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun o ho => by simp [hO] at ho⟩
    | some q =>
      simp only [hO] at h
      split at h
      · simp at h
        exact absurd h.symm hne
      · simp only [Option.some.injEq] at h
        subst h
        refine ⟨rfl, fun o ho => ?_⟩
        have hoq : o = q := by
          rw [hO] at ho
          exact (Option.some.inj ho).symm
        subst hoq
        assumption

theorem origOf_killBy {K : Origin → Prop} {Γ : BCtx} {z : Var} {o : Origin}
    (h : origOf (killBy K Γ) z = some o) : origOf Γ z = some o ∧ ¬ K o := by
  unfold origOf at h
  cases hk : killBy K Γ z with
  | none => simp [hk] at h
  | some e =>
    rw [hk] at h
    have hne : e ≠ .gone := by
      intro he; subst he; simp [entryOrigin] at h
    obtain ⟨h1, h2⟩ := killBy_survive hk hne
    refine ⟨?_, h2 o h⟩
    unfold origOf
    rw [h1]
    exact h

theorem killBy_nonowned {K : Origin → Prop} {Γ : BCtx} {z : Var} {e : BEntry}
    (h : Γ z = some e) (hn : ∀ t, e ≠ .owned t) :
    ∀ t, killBy K Γ z ≠ some (.owned t) := by
  intro t ht
  have := killBy_owned_back ht
  rw [h] at this
  exact hn t (Option.some.inj this)

/-- Conformance transfers to a state with the same live split and a store agreeing at the owner. -/
theorem conform_xfer {s s' : BSt} {σ σ' : BStore} {m : Mode} {o : Origin} {k : BKind}
    {r : RRef} (hC : Conform s σ m o k r) (hl : live (s'.SP o.1) o.2 = true)
    (hσ : σ' o.1 = σ o.1) : Conform s' σ' m o k r := by
  obtain ⟨h1, h2, _, ⟨xs, hx, h4, h5⟩, h6⟩ := hC
  exact ⟨h1, h2, hl, ⟨xs, by rw [hσ]; exact hx, h4, h5⟩, h6⟩

/-! ## Preservation by steps -/

/-- Killing a set of origins, with a store and split table that agree on the survivors. -/
theorem inv_kill {s : BSt} {σ σ' : BStore} {R : REnv} {K : Origin → Prop} {SP' : SplitTab}
    (hI : Inv s σ R)
    (hSP : ∀ q : Origin, ¬ K q → live (s.SP q.1) q.2 = true → live (SP' q.1) q.2 = true)
    (hσ : ∀ q : Origin, ¬ K q → σ' q.1 = σ q.1)
    (hown : ∀ z t, s.Γ z = some (.owned t) → ∃ v, σ' z = some v ∧ tyOf v = t)
    (hσ2 : ∀ z v, σ' z = some v → ∃ t, s.Γ z = some (.owned t)) :
    Inv ⟨killBy K s.Γ, SP', s.nxt⟩ σ' R := by
  obtain ⟨_, _, hC, hS, hP⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro x t hx
    exact hown x t (killBy_owned_back hx)
  · intro x v hv
    obtain ⟨t, ht⟩ := hσ2 x v hv
    exact ⟨t, killBy_owned ht⟩
  · intro y m o k hy
    obtain ⟨hy', hK⟩ := killBy_survive hy (by simp)
    have hKo : ¬ K o := hK o (by simp [entryOrigin])
    obtain ⟨r, hR, hCf⟩ := hC y m o k hy'
    exact ⟨r, hR, conform_xfer hCf (hSP o hKo hCf.2.2.1) (hσ o hKo)⟩
  · intro y m o hy
    obtain ⟨hy', hK⟩ := killBy_survive hy (by simp)
    have hKo : ¬ K o := hK o (by simp [entryOrigin])
    obtain ⟨w, hw, hroot, hW⟩ := hS y m o hy'
    refine ⟨w, hw, ?_, fun r hr => ?_⟩
    · obtain ⟨xs, hxs⟩ := hroot
      exact ⟨xs, by rw [hσ o hKo]; exact hxs⟩
    · exact conform_xfer (hW r hr) (hSP o hKo (hW r hr).2.2.1) (hσ o hKo)
  · intro y z o₁ o₂ a b h1 h2 h3 h4 ha hb
    exact hP y z o₁ o₂ a b (origOf_killBy h1).1 (origOf_killBy h2).1 h3 h4 ha hb

/-- Removing an owner whose references are all gone. -/
theorem inv_remove {s : BSt} {σ : BStore} {R : REnv} {x : Var} {t : BTy}
    (hI : Inv s σ R) (hx : s.Γ x = some (.owned t))
    (hroot : ∀ y o, origOf s.Γ y = some o → o.1 ≠ x) :
    Inv ⟨setE s.Γ x (some .gone), s.SP, s.nxt⟩ (setS σ x none) R := by
  obtain ⟨hA, hB, hC, hS, hP⟩ := hI
  have hyx : ∀ y m o k, s.Γ y = some (.ref m o k) → y ≠ x := by
    rintro y m o k hy rfl
    rw [hx] at hy
    simp [setE] at hy
  have hyx' : ∀ y m o, s.Γ y = some (.sum m o) → y ≠ x := by
    rintro y m o hy rfl
    rw [hx] at hy
    simp [setE] at hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro z t' hz
    have hzx : z ≠ x := by
      rintro rfl
      simp [setE] at hz
    rw [setE_ne hzx] at hz
    obtain ⟨v, hv, ht⟩ := hA z t' hz
    exact ⟨v, by rw [setS_ne hzx]; exact hv, ht⟩
  · intro z v hv
    have hzx : z ≠ x := by
      rintro rfl
      rw [setS_self] at hv
      simp [setS] at hv
    rw [setS_ne hzx] at hv
    obtain ⟨t', ht'⟩ := hB z v hv
    exact ⟨t', by rw [setE_ne hzx]; exact ht'⟩
  · intro y m o k hy
    have hyx0 : y ≠ x := by
      rintro rfl
      simp [setE] at hy
    rw [setE_ne hyx0] at hy
    obtain ⟨r, hR, hCf⟩ := hC y m o k hy
    have hox : o.1 ≠ x := hroot y o (origOf_ref hy)
    exact ⟨r, hR, conform_xfer hCf hCf.2.2.1 (setS_ne hox)⟩
  · intro y m o hy
    have hyx0 : y ≠ x := by
      rintro rfl
      simp [setE] at hy
    rw [setE_ne hyx0] at hy
    obtain ⟨w, hw, hroot', hW⟩ := hS y m o hy
    have hox : o.1 ≠ x := hroot y o (origOf_sum hy)
    refine ⟨w, hw, ?_, fun r hr => ?_⟩
    · obtain ⟨xs, hxs⟩ := hroot'
      exact ⟨xs, by rw [setS_ne hox]; exact hxs⟩
    · exact conform_xfer (hW r hr) (hW r hr).2.2.1 (setS_ne hox)
  · intro y z o₁ o₂ a b h1 h2 h3 h4 ha hb
    have hyx0 : y ≠ x := by
      rintro rfl
      unfold origOf at h1
      simp [setE, entryOrigin] at h1
    have hzx0 : z ≠ x := by
      rintro rfl
      unfold origOf at h2
      simp [setE, entryOrigin] at h2
    rw [origOf_setE_ne hyx0] at h1
    rw [origOf_setE_ne hzx0] at h2
    exact hP y z o₁ o₂ a b h1 h2 h3 h4 ha hb

/-- Adding an owner of a fresh variable, with a store value of the owned type. -/
theorem inv_add_owned {s : BSt} {σ : BStore} {R : REnv} {x : Var} {t : BTy} {v : BVal}
    {SP' : SplitTab} (hI : Inv s σ R) (hx : s.Γ x = none) (hv : tyOf v = t)
    (hSP : ∀ y, y ≠ x → SP' y = s.SP y) :
    Inv ⟨setE s.Γ x (some (.owned t)), SP', s.nxt⟩ (setS σ x (some v)) R := by
  obtain ⟨hA, hB, hC, hS, hP⟩ := hI
  -- no entry is rooted at x: a root is an owner buffer, and x is not owned in `s`
  have hnoroot : ∀ o : Origin, (∃ xs, σ o.1 = some (.buf xs)) → o.1 ≠ x := by
    rintro o ⟨xs, hxs⟩ hox
    obtain ⟨t', ht'⟩ := hB o.1 (.buf xs) hxs
    rw [hox, hx] at ht'
    simp at ht'
  have hrefroot : ∀ y m o k, s.Γ y = some (.ref m o k) → o.1 ≠ x := by
    intro y m o k hy
    obtain ⟨r, _, hCf⟩ := hC y m o k hy
    obtain ⟨xs, hxs, _, _⟩ := hCf.2.2.2.1
    exact hnoroot o ⟨xs, hxs⟩
  have hsumroot : ∀ y m o, s.Γ y = some (.sum m o) → o.1 ≠ x := by
    intro y m o hy
    obtain ⟨w, _, hr, _⟩ := hS y m o hy
    exact hnoroot o hr
  have hyx : ∀ y, y ≠ x → setE s.Γ x (some (.owned t)) y = s.Γ y := fun y hy => setE_ne hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro z t' hz
    by_cases hzx : z = x
    · subst hzx
      rw [setE_self] at hz
      have htt : t = t' := by simpa using hz
      subst htt
      exact ⟨v, setS_self, hv⟩
    · rw [setE_ne hzx] at hz
      obtain ⟨v', hv', ht'⟩ := hA z t' hz
      exact ⟨v', by rw [setS_ne hzx]; exact hv', ht'⟩
  · intro z v' hv'
    by_cases hzx : z = x
    · subst hzx
      exact ⟨t, setE_self⟩
    · rw [setS_ne hzx] at hv'
      obtain ⟨t', ht'⟩ := hB z v' hv'
      exact ⟨t', by rw [setE_ne hzx]; exact ht'⟩
  · intro y m o k hy
    by_cases hyx0 : y = x
    · subst hyx0
      rw [setE_self] at hy
      simp [setE] at hy
    · rw [setE_ne hyx0] at hy
      obtain ⟨r, hR, hCf⟩ := hC y m o k hy
      have hl : live (SP' o.1) o.2 = true := by
        rw [hSP o.1 (hrefroot y m o k hy)]
        exact hCf.2.2.1
      exact ⟨r, hR, conform_xfer hCf hl (setS_ne (hrefroot y m o k hy))⟩
  · intro y m o hy
    by_cases hyx0 : y = x
    · subst hyx0
      rw [setE_self] at hy
      simp [setE] at hy
    · rw [setE_ne hyx0] at hy
      obtain ⟨w, hw, hroot', hW⟩ := hS y m o hy
      have hox : o.1 ≠ x := hsumroot y m o hy
      refine ⟨w, hw, ?_, fun r hr => ?_⟩
      · obtain ⟨xs, hxs⟩ := hroot'
        exact ⟨xs, by rw [setS_ne hox]; exact hxs⟩
      · have hl : live (SP' o.1) o.2 = true := by
          rw [hSP o.1 hox]
          exact (hW r hr).2.2.1
        exact conform_xfer (hW r hr) hl (setS_ne hox)
  · intro y z o₁ o₂ a b h1 h2 h3 h4 ha hb
    have hyx0 : y ≠ x := by
      rintro rfl
      unfold origOf at h1
      simp [setE, entryOrigin] at h1
    have hzx0 : z ≠ x := by
      rintro rfl
      unfold origOf at h2
      simp [setE, entryOrigin] at h2
    rw [origOf_setE_ne hyx0] at h1
    rw [origOf_setE_ne hzx0] at h2
    exact hP y z o₁ o₂ a b h1 h2 h3 h4 ha hb


/-- Adding a reference entry to a fresh variable `r`, whose run-time reference is `rr`. Its
origin must be disjoint from every apart origin's range, which is the hypothesis `hP`. -/
theorem inv_add_ref {s : BSt} {σ : BStore} {R : REnv} {r : Var} {m : Mode} {o : Origin}
    {k : BKind} {rr : RRef} (hI : Inv s σ R) (hr : s.Γ r = none)
    (hC : Conform s σ m o k rr)
    (hP : ∀ z o' a, origOf s.Γ z = some o' → o'.1 = o.1 → apart o.2 o'.2 = true →
      runRef R z = some a → Disj rr a) :
    Inv ⟨setE s.Γ r (some (.ref m o k)), s.SP, s.nxt⟩ σ (setR R r (some (.ref rr))) := by
  obtain ⟨hA, hB, hC', hS', hP'⟩ := hI
  have hσr : σ r = none := by
    cases h : σ r with
    | none => rfl
    | some v =>
      obtain ⟨t, ht⟩ := hB r v h
      rw [hr] at ht
      simp at ht
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro z t hz
    have hzr : z ≠ r := by
      rintro rfl
      simp [setE] at hz
    rw [setE_ne hzr] at hz
    exact hA z t hz
  · intro z v hv
    have hzr : z ≠ r := by
      rintro rfl
      rw [hσr] at hv
      simp [setS] at hv
    obtain ⟨t, ht⟩ := hB z v hv
    exact ⟨t, by rw [setE_ne hzr]; exact ht⟩
  · intro y m' o' k' hy
    by_cases hyr : y = r
    · rw [hyr, setE_self] at hy
      simp only [Option.some.injEq, BEntry.ref.injEq] at hy
      obtain ⟨rfl, rfl, rfl⟩ := hy
      exact ⟨rr, by rw [hyr, setR_self], hC⟩
    · rw [setE_ne hyr] at hy
      obtain ⟨r0, hR0, hCf⟩ := hC' y m' o' k' hy
      exact ⟨r0, by rw [setR_ne hyr]; exact hR0, conform_xfer hCf hCf.2.2.1 rfl⟩
  · intro y m' o' hy
    by_cases hyr : y = r
    · rw [hyr, setE_self] at hy
      simp [setE] at hy
    · rw [setE_ne hyr] at hy
      obtain ⟨w, hw, hroot, hW⟩ := hS' y m' o' hy
      refine ⟨w, by rw [setR_ne hyr]; exact hw, hroot, fun r0 hr0 => ?_⟩
      exact conform_xfer (hW r0 hr0) (hW r0 hr0).2.2.1 rfl
  · intro y z o₁ o₂ a b h1 h2 h3 h4 ha hb
    by_cases hyr : y = r
    · rw [hyr, origOf_setE_ref] at h1
      cases h1
      rw [hyr, runRef_setR_self] at ha
      cases ha
      by_cases hzr : z = r
      · rw [hzr, origOf_setE_ref] at h2
        cases h2
        rw [apart_self] at h4
        exact absurd h4 (by simp)
      · rw [origOf_setE_ne hzr] at h2
        rw [runRef_setR_ne hzr] at hb
        exact hP z o₂ b h2 h3.symm h4 hb
    · rw [origOf_setE_ne hyr] at h1
      rw [runRef_setR_ne hyr] at ha
      by_cases hzr : z = r
      · rw [hzr, origOf_setE_ref] at h2
        cases h2
        rw [hzr, runRef_setR_self] at hb
        cases hb
        have h4' : apart o.2 o₁.2 = true := by rw [apart_symm]; exact h4
        exact disj_symm (hP y o₁ a h1 h3 h4' ha)
      · rw [origOf_setE_ne hzr] at h2
        rw [runRef_setR_ne hzr] at hb
        exact hP' y z o₁ o₂ a b h1 h2 h3 h4 ha hb

/-- Adding a pending sum to a fresh variable `y`: its element reference `w` must be disjoint from
every apart origin, as the caller's hypothesis `hP` gives. -/
theorem inv_add_sum {s : BSt} {σ : BStore} {R : REnv} {y : Var} {m : Mode} {o : Origin}
    {w : Option RRef} (hI : Inv s σ R) (hy : s.Γ y = none)
    (hroot : ∃ xs, σ o.1 = some (.buf xs))
    (hW : ∀ rr, w = some rr → Conform s σ m o .elem rr)
    (hP : ∀ z o' a, origOf s.Γ z = some o' → o'.1 = o.1 → apart o.2 o'.2 = true →
      runRef R z = some a → ∀ rr, w = some rr → Disj rr a) :
    Inv ⟨setE s.Γ y (some (.sum m o)), s.SP, s.nxt⟩ σ (setR R y (some (.opt w))) := by
  obtain ⟨hA, hB, hC, hS', hP'⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro z t hz
    have hzy : z ≠ y := by
      rintro rfl
      simp [setE] at hz
    rw [setE_ne hzy] at hz
    exact hA z t hz
  · intro z v hv
    have hzy : z ≠ y := by
      rintro rfl
      obtain ⟨t, ht⟩ := hB z v hv
      rw [hy] at ht
      simp at ht
    obtain ⟨t, ht⟩ := hB z v hv
    exact ⟨t, by rw [setE_ne hzy]; exact ht⟩
  · intro z m' o' k' hz
    have hzy : z ≠ y := by
      rintro rfl
      simp [setE] at hz
    rw [setE_ne hzy] at hz
    obtain ⟨r0, hR0, hCf⟩ := hC z m' o' k' hz
    exact ⟨r0, by rw [setR_ne hzy]; exact hR0, conform_xfer hCf hCf.2.2.1 rfl⟩
  · intro z m' o' hz
    by_cases hzy : z = y
    · rw [hzy, setE_self] at hz
      simp only [Option.some.injEq, BEntry.sum.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      exact ⟨w, by rw [hzy, setR_self], hroot, fun rr hrr => hW rr hrr⟩
    · rw [setE_ne hzy] at hz
      obtain ⟨w0, hw0, hroot0, hW0⟩ := hS' z m' o' hz
      refine ⟨w0, by rw [setR_ne hzy]; exact hw0, hroot0, fun r0 hr0 => ?_⟩
      exact conform_xfer (hW0 r0 hr0) (hW0 r0 hr0).2.2.1 rfl
  · intro z z' o₁ o₂ a b h1 h2 h3 h4 ha hb
    by_cases hz : z = y
    · rw [hz, origOf_setE_sum] at h1
      cases h1
      rw [hz, runRef_setR_opt_self] at ha
      by_cases hz' : z' = y
      · rw [hz', origOf_setE_sum] at h2
        cases h2
        rw [apart_self] at h4
        exact absurd h4 (by simp)
      · rw [origOf_setE_ne hz'] at h2
        rw [runRef_setR_ne hz'] at hb
        exact hP z' o₂ b h2 h3.symm h4 hb a ha
    · by_cases hz' : z' = y
      · rw [origOf_setE_ne hz] at h1
        rw [runRef_setR_ne hz] at ha
        rw [hz', origOf_setE_sum] at h2
        cases h2
        rw [hz', runRef_setR_opt_self] at hb
        have h4' : apart o.2 o₁.2 = true := by rw [apart_symm]; exact h4
        exact disj_symm (hP z o₁ a h1 h3 h4' ha b hb)
      · rw [origOf_setE_ne hz] at h1
        rw [origOf_setE_ne hz'] at h2
        rw [runRef_setR_ne hz] at ha
        rw [runRef_setR_ne hz'] at hb
        exact hP' z z' o₁ o₂ a b h1 h2 h3 h4 ha hb

/-- Marking a pending sum consumed: its variable becomes `gone` and its slot empty. -/
theorem inv_mark_sum {s : BSt} {σ : BStore} {R : REnv} {y : Var} {m : Mode} {o : Origin}
    (hI : Inv s σ R) (hy : s.Γ y = some (.sum m o)) :
    Inv ⟨setE s.Γ y (some .gone), s.SP, s.nxt⟩ σ (setR R y none) := by
  obtain ⟨hA, hB, hC, hS, hP⟩ := hI
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro z t hz
    have hzy : z ≠ y := by
      rintro rfl
      simp [setE] at hz
    rw [setE_ne hzy] at hz
    exact hA z t hz
  · intro z v hv
    have hzy : z ≠ y := by
      rintro rfl
      obtain ⟨t, ht⟩ := hB z v hv
      rw [hy] at ht
      simp at ht
    obtain ⟨t, ht⟩ := hB z v hv
    exact ⟨t, by rw [setE_ne hzy]; exact ht⟩
  · intro z m' o' k' hz
    have hzy : z ≠ y := by
      rintro rfl
      simp [setE] at hz
    rw [setE_ne hzy] at hz
    obtain ⟨r0, hR0, hCf⟩ := hC z m' o' k' hz
    exact ⟨r0, by rw [setR_ne hzy]; exact hR0, conform_xfer hCf hCf.2.2.1 rfl⟩
  · intro z m' o' hz
    have hzy : z ≠ y := by
      rintro rfl
      simp [setE] at hz
    rw [setE_ne hzy] at hz
    obtain ⟨w, hw, hroot, hW⟩ := hS z m' o' hz
    exact ⟨w, by rw [setR_ne hzy]; exact hw, hroot,
      fun r0 hr0 => conform_xfer (hW r0 hr0) (hW r0 hr0).2.2.1 rfl⟩
  · intro z z' o₁ o₂ a b h1 h2 h3 h4 ha hb
    have hzy : z ≠ y := by
      rintro rfl
      unfold origOf at h1
      simp [setE, entryOrigin] at h1
    have hz'y : z' ≠ y := by
      rintro rfl
      unfold origOf at h2
      simp [setE, entryOrigin] at h2
    rw [origOf_setE_ne hzy] at h1
    rw [origOf_setE_ne hz'y] at h2
    rw [runRef_setR_ne hzy] at ha
    rw [runRef_setR_ne hz'y] at hb
    exact hP z z' o₁ o₂ a b h1 h2 h3 h4 ha hb

/-- Clearing a variable that holds no owner, the end of a match arm's binding. -/
theorem inv_clear {s : BSt} {σ : BStore} {R : REnv} {z : Var}
    (hI : Inv s σ R) (hz : ∀ t, s.Γ z ≠ some (.owned t)) :
    Inv ⟨setE s.Γ z none, s.SP, s.nxt⟩ σ R := by
  obtain ⟨hA, hB, hC, hS, hP⟩ := hI
  have hσz : σ z = none := by
    cases h : σ z with
    | none => rfl
    | some v =>
      obtain ⟨t, ht⟩ := hB z v h
      exact absurd ht (hz t)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro x t hx
    have hxz : x ≠ z := by
      rintro rfl
      simp [setE] at hx
    rw [setE_ne hxz] at hx
    exact hA x t hx
  · intro x v hv
    have hxz : x ≠ z := by
      rintro rfl
      rw [hσz] at hv
      simp [setS] at hv
    obtain ⟨t, ht⟩ := hB x v hv
    exact ⟨t, by rw [setE_ne hxz]; exact ht⟩
  · intro y m' o' k' hy
    have hyz : y ≠ z := by
      rintro rfl
      simp [setE] at hy
    rw [setE_ne hyz] at hy
    obtain ⟨r0, hR0, hCf⟩ := hC y m' o' k' hy
    exact ⟨r0, hR0, conform_xfer hCf hCf.2.2.1 rfl⟩
  · intro y m' o' hy
    have hyz : y ≠ z := by
      rintro rfl
      simp [setE] at hy
    rw [setE_ne hyz] at hy
    obtain ⟨w, hw, hroot, hW⟩ := hS y m' o' hy
    exact ⟨w, hw, hroot, fun r0 hr0 => conform_xfer (hW r0 hr0) (hW r0 hr0).2.2.1 rfl⟩
  · intro y y' o₁ o₂ a b h1 h2 h3 h4 ha hb
    have hyz : y ≠ z := by
      rintro rfl
      unfold origOf at h1
      simp [setE, entryOrigin] at h1
    have hy'z : y' ≠ z := by
      rintro rfl
      unfold origOf at h2
      simp [setE, entryOrigin] at h2
    rw [origOf_setE_ne hyz] at h1
    rw [origOf_setE_ne hy'z] at h2
    exact hP y y' o₁ o₂ a b h1 h2 h3 h4 ha hb

/-- Replacing the buffer of an owner by one of the same length: nothing else changes. -/
theorem inv_setbuf {s : BSt} {σ : BStore} {R : REnv} {x : Var} {xs xs' : List Int}
    (hI : Inv s σ R) (hσx : σ x = some (.buf xs)) (hlen : xs'.length = xs.length) :
    Inv s (setS σ x (some (.buf xs'))) R := by
  obtain ⟨hA, hB, hC, hS, hP⟩ := hI
  have hconf : ∀ {m : Mode} {o : Origin} {k : BKind} {r : RRef},
      Conform s σ m o k r → Conform s (setS σ x (some (.buf xs'))) m o k r := by
    intro m o k r hCf
    by_cases hox : o.1 = x
    · obtain ⟨h1, h2, h3, ⟨ys, hys, h4, h5⟩, h6⟩ := hCf
      have e : ys = xs := by
        rw [hox, hσx] at hys
        exact (BVal.buf.inj (Option.some.inj hys)).symm
      refine ⟨h1, h2, h3, ⟨xs', ?_, h4, ?_⟩, h6⟩
      · rw [hox, setS_self]
      · rw [hlen, ← e]
        exact h5
    · exact conform_xfer hCf hCf.2.2.1 (setS_ne hox)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals try dsimp only
  · intro z t hz
    obtain ⟨v, hv, ht⟩ := hA z t hz
    by_cases hzx : z = x
    · rw [hzx, hσx] at hv
      have hv' : v = .buf xs := (Option.some.inj hv).symm
      subst hv'
      have htb : t = .buf := by rw [← ht]; rfl
      subst htb
      exact ⟨.buf xs', by rw [hzx, setS_self], rfl⟩
    · exact ⟨v, by rw [setS_ne hzx]; exact hv, ht⟩
  · intro z v hv
    by_cases hzx : z = x
    · obtain ⟨t, ht⟩ := hB x (.buf xs) hσx
      exact ⟨t, by rw [hzx]; exact ht⟩
    · rw [setS_ne hzx] at hv
      exact hB z v hv
  · intro y m' o' k' hy
    obtain ⟨r0, hR0, hCf⟩ := hC y m' o' k' hy
    exact ⟨r0, hR0, hconf hCf⟩
  · intro y m' o' hy
    obtain ⟨w, hw, hroot, hW⟩ := hS y m' o' hy
    refine ⟨w, hw, ?_, fun r0 hr0 => hconf (hW r0 hr0)⟩
    obtain ⟨ys, hys⟩ := hroot
    by_cases hox : o'.1 = x
    · exact ⟨xs', by rw [hox, setS_self]⟩
    · exact ⟨ys, by rw [setS_ne hox]; exact hys⟩
  · intro y y' o₁ o₂ a b h1 h2 h3 h4 ha hb
    exact hP y y' o₁ o₂ a b h1 h2 h3 h4 ha hb

end Iona.BufCore
