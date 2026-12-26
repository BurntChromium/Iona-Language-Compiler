import Iona.Core.Typing
import Iona.Core.InvBelow

/-!
Examples for the join of branch arms (`Below`). The arms of a `matchRef` may now end with
different contexts; the result keeps every entry the arms agree on, and ends an entry the arms
disagree on.

- A reborrow of a payload field inside each arm, read inside the arm, typechecks. Before the join
  the arms had to agree, so this was rejected.
- Reading that reference after the match is accepted: the arms made different references to the
  two components, and the join keeps the reference with both origins, so the read is typed. Before
  the join kept origin sets the join ended it, and this read was rejected.
- An owner consumed in one arm only is rejected. The control consumes it in both arms.

Rejections are proved by inverting the derivations and using the join, not by computing the whole
match. Checked, not used by the proofs.
-/

namespace Iona

/-- The sum of pairs of integers, as in the reborrow examples. -/
abbrev jS : Ty := .sum (.prod .int .int) (.prod .int .int)

/-- Reference 1 to the owned sum 2, and an owned integer 7. Slot 3 is free for the payload. -/
def jCtx : Ctx :=
  setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] jS))) 2 (some (.owned jS)))
    7 (some (.owned .int))

/-- The arm context of the first alternative: the payload is slot 3, the inl component. -/
def jC1 : Ctx := setC jCtx 3 (some (.ref .edit [((⟨2, []⟩ : Path).ext .inl)] (.prod .int .int)))

/-- The arm context of the second alternative: the payload is slot 3, the inr component. -/
def jC2 : Ctx := setC jCtx 3 (some (.ref .edit [((⟨2, []⟩ : Path).ext .inr)] (.prod .int .int)))

/-- An arm: reborrow the first component of the payload into slot 5, read it into slot 6. -/
def jArm : Cmd := .seq (.reborrow 5 3 .fst) (.read 6 5)

/-- The arm of the control: the same, then read the reference again into slot 8. -/
def jArmR : Cmd := .seq jArm (.read 8 5)

/-- The output of the first arm: slot 5 is the first component of the inl payload. -/
def jΓ₁ : Ctx :=
  setC (setC jC1 5 (some (.ref .edit [(⟨2, [.inl, .fst]⟩ : Path)] .int))) 6 (some (.owned .int))

/-- The output of the second arm: slot 5 is the first component of the inr payload. -/
def jΓ₂ : Ctx :=
  setC (setC jC2 5 (some (.ref .edit [(⟨2, [.inr, .fst]⟩ : Path)] .int))) 6 (some (.owned .int))

/-- The joined result of the plain arms: slot 3 is ended, and slot 5 is ended since the arms
hold different references there. -/
def jΓ' : Ctx := setC (setC jΓ₁ 3 (some .gone)) 5 (some .gone)

/-- The control's arm outputs and joined result: the extra read leaves slot 8 owned. -/
def jΓR₁ : Ctx := setC jΓ₁ 8 (some (.owned .int))
def jΓR₂ : Ctx := setC jΓ₂ 8 (some (.owned .int))
def jΓR' : Ctx := setC (setC jΓR₁ 3 (some .gone)) 5 (some .gone)

theorem jArm1_typed : HasCmd closed jC1 jArm jΓ₁ :=
  .seq (.reborrow (m := .edit) (P := [⟨2, [.inl]⟩]) (a := .int) (b := .int) (τ := .int) .fst
      (by decide) (by decide) (by decide))
    (.read (m := .edit) (P := [⟨2, [.inl, .fst]⟩]) (τ := .int) (by decide) (by decide) .int)

theorem jArm2_typed : HasCmd closed jC2 jArm jΓ₂ :=
  .seq (.reborrow (m := .edit) (P := [⟨2, [.inr]⟩]) (a := .int) (b := .int) (τ := .int) .fst
      (by decide) (by decide) (by decide))
    (.read (m := .edit) (P := [⟨2, [.inr, .fst]⟩]) (τ := .int) (by decide) (by decide) .int)

theorem jArmR1_typed : HasCmd closed jC1 jArmR jΓR₁ :=
  .seq jArm1_typed
    (.read (m := .edit) (P := [⟨2, [.inl, .fst]⟩]) (τ := .int) (by decide) (by decide) .int)

theorem jArmR2_typed : HasCmd closed jC2 jArmR jΓR₂ :=
  .seq jArm2_typed
    (.read (m := .edit) (P := [⟨2, [.inr, .fst]⟩]) (τ := .int) (by decide) (by decide) .int)

theorem jΓ₁_five : jΓ₁ 5 = some (.ref .edit [(⟨2, [.inl, .fst]⟩ : Path)] .int) := by decide

theorem jΓ₂_five : jΓ₂ 5 = some (.ref .edit [(⟨2, [.inr, .fst]⟩ : Path)] .int) := by decide

theorem jHj : ∀ x, x ≠ 3 → BelowE (jΓ' x) (jΓ₁ x) ∧ BelowE (jΓ' x) (jΓ₂ x) := by
  intro x hx
  by_cases h5 : x = 5
  · subst h5
    refine ⟨Or.inr (Or.inl ⟨by simp [jΓ', setC], fun τ h => ?_⟩),
      Or.inr (Or.inl ⟨by simp [jΓ', setC], fun τ h => ?_⟩)⟩
    · rw [jΓ₁_five] at h
      cases h
    · rw [jΓ₂_five] at h
      cases h
  · have e : jΓ₁ x = jΓ₂ x := by simp [jΓ₁, jΓ₂, jC1, jC2, setC, hx, h5]
    have f : jΓ' x = jΓ₁ x := by simp [jΓ', setC, hx, h5]
    exact ⟨Or.inl f, Or.inl (f.trans e)⟩

theorem jHyg : jΓ' 3 = some .gone := by simp [jΓ', setC]

theorem jΓR₁_five : jΓR₁ 5 = some (.ref .edit [(⟨2, [.inl, .fst]⟩ : Path)] .int) := by decide

theorem jΓR₂_five : jΓR₂ 5 = some (.ref .edit [(⟨2, [.inr, .fst]⟩ : Path)] .int) := by decide

theorem jHjR : ∀ x, x ≠ 3 → BelowE (jΓR' x) (jΓR₁ x) ∧ BelowE (jΓR' x) (jΓR₂ x) := by
  intro x hx
  by_cases h5 : x = 5
  · subst h5
    refine ⟨Or.inr (Or.inl ⟨by simp [jΓR', setC], fun τ h => ?_⟩),
      Or.inr (Or.inl ⟨by simp [jΓR', setC], fun τ h => ?_⟩)⟩
    · rw [jΓR₁_five] at h
      cases h
    · rw [jΓR₂_five] at h
      cases h
  · have e : jΓR₁ x = jΓR₂ x := by simp [jΓR₁, jΓR₂, jΓ₁, jΓ₂, jC1, jC2, setC, hx, h5]
    have f : jΓR' x = jΓR₁ x := by simp [jΓR', setC, hx, h5]
    exact ⟨Or.inl f, Or.inl (f.trans e)⟩

theorem jHygR : jΓR' 3 = some .gone := by simp [jΓR', setC]

/-- Accepted: each arm reborrows the payload and reads it inside the arm. -/
theorem join_inner_read_accepted : ∃ Γ', HasCmd closed jCtx (.matchRef 1 3 jArm jArm) Γ' :=
  ⟨jΓ', matchRef_intro closed_keeps (m := .edit) (P := [⟨2, []⟩]) (a := .prod .int .int)
    (b := .prod .int .int) (by decide) (by decide) jArm1_typed jArm2_typed jHj jHyg (by decide)⟩

/-- Control: the same reborrow with the read after it kept inside each arm, which the join keeps
(the reference is read in the arm, so it is not used after the match). -/
theorem join_read_inside_accepted : ∃ Γ', HasCmd closed jCtx (.matchRef 1 3 jArmR jArmR) Γ' :=
  ⟨jΓR', matchRef_intro closed_keeps (m := .edit) (P := [⟨2, []⟩]) (a := .prod .int .int)
    (b := .prod .int .int) (by decide) (by decide) jArmR1_typed jArmR2_typed jHjR jHygR
    (by decide)⟩

theorem jCtx_one : jCtx 1 = some (.ref .edit [⟨2, []⟩] jS) := by decide

theorem jC1_three : jC1 3 = some (.ref .edit [((⟨2, []⟩ : Path).ext .inl)] (.prod .int .int)) := by
  decide

theorem jC2_three : jC2 3 = some (.ref .edit [((⟨2, []⟩ : Path).ext .inr)] (.prod .int .int)) := by
  decide

/-- The output of the first arm is determined by its derivation. -/
theorem jArm1_out {Γ₁ : Ctx} (h : HasCmd closed jC1 jArm Γ₁) : Γ₁ = jΓ₁ := by
  cases h with
  | seq h11 h12 =>
    cases h11 with
    | @reborrow E Γ r s m P a b τ step hr hs hat =>
      obtain ⟨rfl, rfl, hab⟩ := Entry.ref.inj (Option.some.inj (hs.symm.trans jC1_three))
      obtain ⟨rfl, rfl⟩ := Ty.prod.inj hab
      obtain rfl := Option.some.inj ((by decide : Ty.at (.prod .int .int) [.fst] = some .int).symm.trans hat)
      cases h12 with
      | @read E' Γr x r' m' P' τ' hx hr' hc hrd =>
        obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj (hr'.symm.trans (setC_self _ _ _)))
        rfl

/-- The output of the second arm is determined by its derivation. -/
theorem jArm2_out {Γ₂ : Ctx} (h : HasCmd closed jC2 jArm Γ₂) : Γ₂ = jΓ₂ := by
  cases h with
  | seq h11 h12 =>
    cases h11 with
    | @reborrow E Γ r s m P a b τ step hr hs hat =>
      obtain ⟨rfl, rfl, hab⟩ := Entry.ref.inj (Option.some.inj (hs.symm.trans jC2_three))
      obtain ⟨rfl, rfl⟩ := Ty.prod.inj hab
      obtain rfl := Option.some.inj ((by decide : Ty.at (.prod .int .int) [.fst] = some .int).symm.trans hat)
      cases h12 with
      | @read E' Γr x r' m' P' τ' hx hr' hc hrd =>
        obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj (hr'.symm.trans (setC_self _ _ _)))
        rfl

/-- The joined result of the arms that keeps the reference both arms made: slot 5 holds either
origin, so the join keeps the reference with both origins instead of ending it. -/
def jΓU : Ctx :=
  setC jΓ' 5 (some (.ref .edit [(⟨2, [.inl, .fst]⟩ : Path), ⟨2, [.inr, .fst]⟩] .int))

theorem jHjU : ∀ x, x ≠ 3 → BelowE (jΓU x) (jΓ₁ x) ∧ BelowE (jΓU x) (jΓ₂ x) := by
  intro x hx
  by_cases h5 : x = 5
  · subst h5
    exact ⟨Or.inr (Or.inr ⟨.edit, [⟨2, [.inl, .fst]⟩, ⟨2, [.inr, .fst]⟩], [⟨2, [.inl, .fst]⟩],
        .int, by simp [jΓU, setC], jΓ₁_five, by decide⟩),
      Or.inr (Or.inr ⟨.edit, [⟨2, [.inl, .fst]⟩, ⟨2, [.inr, .fst]⟩], [⟨2, [.inr, .fst]⟩],
        .int, by simp [jΓU, setC], jΓ₂_five, by decide⟩)⟩
  · have e : jΓU x = jΓ' x := by simp [jΓU, setC, h5]
    rw [e]
    exact jHj x hx

/-- Positive: the read after the match is accepted. The arms made different references, and the
join keeps both origins, so slot 5 is a reference to either component and the read is typed. -/
theorem join_read_after_accepted : ∃ Γ', HasCmd closed jCtx
    (.seq (.matchRef 1 3 jArm jArm) (.read 8 5)) Γ' :=
  ⟨_, .seq (matchRef_intro closed_keeps (Γ' := jΓU) (m := .edit) (P := [⟨2, []⟩])
      (a := .prod .int .int) (b := .prod .int .int) (by decide) (by decide) jArm1_typed
      jArm2_typed jHjU (by decide) (by decide))
    (.read (m := .edit) (P := [⟨2, [.inl, .fst]⟩, ⟨2, [.inr, .fst]⟩]) (τ := .int) (by decide)
      (by decide) .int)⟩

/-- Negative: an owner consumed in one arm only. The joined entry for slot 7 would have to be both
`gone` (consumed in the first arm) and the owned integer (kept by the second). -/
theorem join_owner_one_arm_rejected : ¬ ∃ Γ', HasCmd closed jCtx
    (.matchRef 1 3 (.drop 7) .skip) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | matchRef hr0 hy h1 h2 hb1 hb2 hyg hrd =>
    obtain ⟨rfl, rfl, hS⟩ := Entry.ref.inj (Option.some.inj (hr0.symm.trans jCtx_one))
    obtain ⟨rfl, rfl⟩ := Ty.sum.inj hS
    cases h1 with
    | drop hx7 =>
      cases h2 with
      | skip _ =>
        have hD := below_owned_of (x := 7) (τ := .int) hb2 (by decide)
        have hG : Γ' 7 = some .gone := by
          rcases hb1 7 with k | ⟨k, -⟩ | ⟨m, ps, ps₁, τ', k, k2, -⟩
          · rw [consumeVar_self] at k
            exact k
          · exact k
          · rw [consumeVar_self] at k2
            cases k2
        rw [hG] at hD
        cases hD

/-- Control: the owner is consumed in both arms, so the join keeps it ended. -/
theorem join_owner_both_arms_accepted : ∃ Γ', HasCmd closed jCtx
    (.matchRef 1 3 (.drop 7) (.drop 7)) Γ' :=
  ⟨_, matchRef_eq closed_keeps (m := .edit) (P := [⟨2, []⟩]) (a := .prod .int .int)
    (b := .prod .int .int) (by decide) (by decide) (.drop (x := 7) (τ := .int) (by decide))
    (.drop (x := 7) (τ := .int) (by decide))
    (by funext z; by_cases hz : z = 3 <;> simp [setC, consumeVar, killC, hz])⟩

end Iona
