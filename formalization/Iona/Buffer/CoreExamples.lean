import Iona.Buffer.CoreSound

/-!
Negative and inhabitance results for the buffer core (roadmap 7a). Each negative theorem states
that a program is not typable, so the rule it breaks is the one the typing judgment enforces.
-/

namespace Iona.BufCore

open Iona.Buffer

theorem below_irrefl (p : Part) : ¬ below p p := by
  rintro ⟨s, r, h⟩
  have := congrArg List.length h
  simp only [List.length_append, List.length_cons] at this
  omega

/-- A killed reference becomes `gone`. -/
theorem killBy_gone {K : Origin → Prop} {Γ : BCtx} {z : Var} {m : Mode} {o : Origin} {k : BKind}
    (h : Γ z = some (.ref m o k)) (hK : K o) : killBy K Γ z = some .gone := by
  simp [killBy, h, entryOrigin, hK]

/-- A reference whose origin is not killed survives. -/
theorem killBy_keep {K : Origin → Prop} {Γ : BCtx} {z : Var} {m : Mode} {o : Origin} {k : BKind}
    (h : Γ z = some (.ref m o k)) (hK : ¬ K o) : killBy K Γ z = some (.ref m o k) := by
  simp [killBy, h, entryOrigin, hK]

/-- Splitting a place again kills the parts of its earlier split: the left part is no longer
usable as an element source. -/
theorem no_elem_after_resplit {s s' : BSt} {r l rr l2 rr2 y : Var} {m : Mode} {o : Origin}
    {k k2 k3 : Nat} (hr : s.Γ r = some (.ref m o .slice)) :
    ¬ Typ s (.seq (.split r l rr k) (.seq (.split r l2 rr2 k2) (.elemOpt y l k3))) s' := by
  intro h
  cases h with
  | seq h1 _ h2 =>
    cases h1 with
    | split hr1 hl1 hrr1 hne1 =>
      cases h2 with
      | seq h3 _ h4 =>
        cases h3 with
        | split hr2 hl2 hrr2 hne2 =>
          dsimp only at h4 hr2 hl2 hrr2
          cases h4 with
          | elemOpt hy hl3 =>
            rw [hr] at hr1
            cases hr1
            have hrl : r ≠ l := by rintro rfl; rw [hr] at hl1; cases hl1
            have hrrr : r ≠ rr := by rintro rfl; rw [hr] at hrr1; cases hrr1
            have hk : killBelow o s.Γ r = some (.ref m o .slice) :=
              killBy_keep (K := fun q => q.1 = o.1 ∧ below o.2 q.2) hr (fun h => below_irrefl _ h.2)
            rw [setE_ne hrrr, setE_ne hrl, hk] at hr2
            cases hr2
            have hlrr2 : l ≠ rr2 := by
              rintro rfl
              simp [setE, hne1] at hrr2
            have hll2 : l ≠ l2 := by
              rintro rfl
              simp [setE, hne1] at hl2
            have hb : below o.2 (o.2 ++ [⟨s.nxt, false⟩]) := ⟨⟨s.nxt, false⟩, [], rfl⟩
            simp [setE, killBelow, killBy, entryOrigin, hne1, hlrr2, hll2, hb] at hl3

/-- A reference that a resize kills cannot be read afterwards. -/
theorem no_read_after_resize {s s' : BSt} {x w z : Var} {m : Mode} {o : Origin} {n : Nat}
    (hz : s.Γ z = some (.ref m o .elem)) (ho : o.1 = x) :
    ¬ Typ s (.seq (.resize x n) (.read w z)) s' := by
  intro h
  cases h with
  | seq h1 _ h2 =>
    cases h1 with
    | resize hx =>
      cases h2 with
      | read hw hz' =>
        have hk : killRoot x s.Γ z = some .gone :=
          killBy_gone (K := fun q => q.1 = x) hz (by simp [ho])
        change killRoot x s.Γ z = _ at hz'
        rw [hk] at hz'
        cases hz'

/-- A pending reference-sum must be matched at once: any command other than the match on that
sum, placed after it, is untypable. This covers a sum bound to a variable and then used. -/
theorem sum_not_bound {s s' : BSt} {y r : Var} {k : Nat} {c : BCmd}
    (hc : ∀ z c₁ c₂, c ≠ .matchOpt y z c₁ c₂) :
    ¬ Typ s (.seq (.elemOpt y r k) c) s' := by
  intro h
  cases h with
  | seq h1 hA _ =>
    cases h1 with
    | elemOpt hy hr =>
      unfold AtOnce at hA
      obtain ⟨z, c₁, c₂, he⟩ := hA y _ _ setE_self
      exact hc z c₁ c₂ he

/-- A bare `elemOpt` leaves a pending reference-sum in its output context. -/
theorem elemOpt_pending {s s' : BSt} {y r : Var} {k : Nat} (h : Typ s (.elemOpt y r k) s') :
    ∃ m o, s'.Γ y = some (.sum m o) := by
  cases h with
  | elemOpt hy hr => exact ⟨_, _, setE_self⟩

/-- The rules are not vacuous: a fresh buffer can be created and borrowed. -/
theorem typ_inhabited :
    ∃ s', Typ ⟨fun _ => none, fun _ _ => none, 0⟩
      (.seq (.newBuf 0 2) (.borrow 1 .edit 0)) s' := by
  refine ⟨_, .seq (.newBuf rfl) ?_ (.borrow ?_ ?_)⟩
  · intro y m o h
    simp [setE] at h
  · simp [setE]
  · simp [setE]


end Iona.BufCore
