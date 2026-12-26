import Iona.Examples.Return

/-!
Returned references that depend on a payload, and the write that kills them.

Status: the controls are proved. The rejections are not: each needs the output of the getter call
(its `RetBind` and the body's returned path) inverted before the overwrite can be shown to kill the
returned reference. Until then, the rejected arms are not stated as theorems.

(ii) Inside a `matchRef` arm, the payload reference is passed to a getter, which returns a
reference to a field of it. The arm then overwrites the whole sum and reads the returned reference.
Intended: rejected, because the overwrite kills every reference below the sum. Control: the same
arm without the read, accepted (`pl_overwrite_control_accepted`).

(iv) A callee writes a sum through one parameter and returns a reference through the other, which
points at a payload of that sum. Not yet written.
-/

namespace Iona

/-- The sum of pairs of integers. -/
abbrev plS : Ty := .sum (.prod .int .int) (.prod .int .int)

/-- Reference 1 to the owned sum 2, an owned replacement 3 for the sum, and an owned int 5 for the
getter's owned argument. -/
def plCtx : Ctx :=
  setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] plS))) 2 (some (.owned plS)))
    3 (some (.owned plS))) 5 (some (.owned .int))

/-- The arm context: the payload of the match is slot 4, the inl component of sum 2. -/
def plC4 : Ctx := setC plCtx 4 (some (.ref .edit [((⟨2, []⟩ : Path).ext .inl)] (.prod .int .int)))

/-- The getter call on the payload 4 (the first parameter), with the reference 1 as the second
parameter, the owned int 5 as the owned argument, and the result in 8. -/
def plGetCall : Cmd := .call 7 13 4 1 9 5 6 8 30 31 declGet getBody

/-- Arm of (ii): the getter, then overwrite the whole sum, then read the returned reference. -/
def plArm : Cmd := .seq plGetCall (.seq (.assign 1 3) (.read 10 8))

/-- Control of (ii): the same arm without the read. -/
def plArmCtl : Cmd := .seq plGetCall (.assign 1 3)

theorem plCtx_one : plCtx 1 = some (.ref .edit [⟨2, []⟩] plS) := by decide

/-- The arm context of the second alternative: the payload is slot 4, the inr component. -/
def plC4R : Ctx := setC plCtx 4 (some (.ref .edit [((⟨2, []⟩ : Path).ext .inr)] (.prod .int .int)))

/-- The getter's body for any caller context that leaves slot 6 free: the callee context and the
row depend on the caller only through which slots are occupied. The output is the reference 6 to
the first field of parameter 7, with the owned argument 9 consumed. -/
theorem plBody_typed (Γc : Ctx) (h6 : Γc 6 = none) :
    HasCmd (callRow Γc 30 31 (disRel 30 31 false) [] [])
      (calleeCtx Γc 7 13 9 30 31 .edit .edit (.prod .int .int) plS .int) getBody
      (setC (consumeVar (calleeCtx Γc 7 13 9 30 31 .edit .edit (.prod .int .int) plS .int) 9)
        6 (some (.ref .edit [⟨30, [.fst]⟩] .int))) :=
  .seq (.drop (x := 9) (τ := .int) (by simp [calleeCtx]))
    (.reborrow (r := 6) (s := 7) (m := .edit) (P := [⟨30, []⟩]) (a := .int) (b := .int)
      (τ := .int) .fst (by simp [consumeVar, killC, setC, calleeCtx, h6])
      (by simp [consumeVar, killC, setC, calleeCtx, compB, pref, stepsPre])
      (by decide))

theorem plBody_noown (Γc : Ctx) : ∀ x τ,
    setC (consumeVar (calleeCtx Γc 7 13 9 30 31 .edit .edit (.prod .int .int) plS .int) 9) 6
      (some (.ref .edit [⟨30, [.fst]⟩] .int)) x ≠ some (.owned τ) := by
  intro x τ hx
  by_cases hx6 : x = 6
  · subst hx6
    rw [setC_self] at hx
    cases hx
  · rw [setC_ne _ _ hx6] at hx
    have h9 := consumeVar_owned hx
    exact h9.1 (calleeCtx_owned Γc 7 13 9 30 31 .edit .edit (.prod .int .int) plS .int x τ h9.2)

/-- The getter call on the payload of the first alternative. -/
theorem plCall1_typed : HasCmd closed plC4 plGetCall
    (setC (consumeVar plC4 5) 8 (some (.ref .edit [⟨2, [.inl, .fst]⟩] .int))) :=
  .call (E := closed) (Γ := plC4) (a₁ := 7) (a₂ := 13) (r₁ := 4) (r₂ := 1) (xp := 9) (xa := 5)
    (out := 6) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declGet) (body := getBody)
    (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, [.inl]⟩]) (P₂ := [⟨2, []⟩])
    (t₁ := .prod .int .int) (t₂ := plS) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) (plBody_typed (consumeVar plC4 5) (by decide))
    (RetBind.ref (m := .edit) (qs := [⟨30, [.fst]⟩]) (t := .int)
      (setC_self _ _ _) (by intro q hq; rw [List.mem_singleton] at hq; subst hq; exact Or.inl rfl) (plBody_noown (consumeVar plC4 5)) (by decide))

/-- The getter call on the payload of the second alternative. -/
theorem plCall2_typed : HasCmd closed plC4R plGetCall
    (setC (consumeVar plC4R 5) 8 (some (.ref .edit [⟨2, [.inr, .fst]⟩] .int))) :=
  .call (E := closed) (Γ := plC4R) (a₁ := 7) (a₂ := 13) (r₁ := 4) (r₂ := 1) (xp := 9) (xa := 5)
    (out := 6) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declGet) (body := getBody)
    (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, [.inr]⟩]) (P₂ := [⟨2, []⟩])
    (t₁ := .prod .int .int) (t₂ := plS) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) (plBody_typed (consumeVar plC4R 5) (by decide))
    (RetBind.ref (m := .edit) (qs := [⟨30, [.fst]⟩]) (t := .int)
      (setC_self _ _ _) (by intro q hq; rw [List.mem_singleton] at hq; subst hq; exact Or.inl rfl) (plBody_noown (consumeVar plC4R 5)) (by decide))

/-- Control of (ii) is accepted: both arms return the reference, then overwrite the sum, so the
arms agree once the payload is ended. -/
theorem pl_overwrite_control_accepted : ∃ Γ', HasCmd closed plCtx
    (.matchRef 1 4 plArmCtl plArmCtl) Γ' :=
  ⟨_, matchRef_eq closed_keeps (m := .edit) (P := [⟨2, []⟩]) (a := .prod .int .int)
    (b := .prod .int .int) (by decide) (by decide)
    (.seq plCall1_typed (.assign (r := 1) (y := 3) (P := [⟨2, []⟩]) (τ := plS)
      (by decide) (by decide) (by decide)))
    (.seq plCall2_typed (.assign (r := 1) (y := 3) (P := [⟨2, []⟩]) (τ := plS)
      (by decide) (by decide) (by decide)))
    (by
      funext z
      by_cases hz4 : z = 4
      · subst hz4
        simp [setC]
      · have h4 : plC4 z = plC4R z := by simp [plC4, plC4R, setC, hz4]
        rw [setC_ne _ _ hz4, setC_ne _ _ hz4]
        by_cases hz8 : z = 8
        · subst hz8
          simp (config := { decide := true })
        · by_cases hz3 : z = 3
          · subst hz3
            simp [closed, killWT, killAll, killW, killC, setC, consumeVar, List.foldl_cons, List.foldl_nil]
          · by_cases hz5 : z = 5
            · subst hz5
              simp [closed, killWT, killAll, killW, killC, setC, consumeVar, List.foldl_cons, List.foldl_nil]
            · simp only [closed, killWT, killAll, killW, killC, setC, consumeVar, List.foldl_cons, List.foldl_nil, List.map_cons, List.map_nil, hz3, hz5, hz8, h4, ↓reduceIte])⟩

end Iona
