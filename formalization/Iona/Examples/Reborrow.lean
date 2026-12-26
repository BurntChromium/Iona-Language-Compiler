import Iona.Core.Typing
import Iona.Core.Context

/-!
Examples for `reborrow`: a record inside a sum is reached by reference through a match,
projected to a reference of one component, and read before the sum is overwritten. Reading
the projection after the overwrite is rejected, and the control without that read is
accepted. Checked, not used by the proofs.
-/

namespace Iona

/-- A sum whose payloads are pairs of integers. -/
abbrev rbS : Ty := .sum (.prod .int .int) (.prod .int .int)

/-- An owned sum at 10, an edit reference to it at 1, and an owned sum at 2 to assign. -/
def exCtxRb : Ctx :=
  setC (setC (setC (fun _ => none) 10 (some (.owned rbS))) 1 (some (.ref .edit [⟨10, []⟩] rbS)))
    2 (some (.owned rbS))

/-- Positive: each arm projects the first component of the record, reads it, and then
overwrites the whole sum through the scrutinee. -/
theorem reborrow_typecheck : ∃ Γ', HasCmd closed exCtxRb
    (.matchRef 1 3
      (.seq (.reborrow 4 3 .fst) (.seq (.read 5 4) (.assign 1 2)))
      (.seq (.reborrow 4 3 .fst) (.seq (.read 5 4) (.assign 1 2)))) Γ' :=
  ⟨_, matchRef_eq closed_keeps (m := .edit) (P := [⟨10, []⟩]) (a := .prod .int .int) (b := .prod .int .int)
    (by decide) (by decide)
    (.seq (.reborrow (m := .edit) (P := [⟨10, [.inl]⟩]) (a := .int) (b := .int) (τ := .int)
        .fst (by decide) (by decide) (by decide))
      (.seq (.read (m := .edit) (P := [⟨10, [.inl, .fst]⟩]) (τ := .int) (by decide) (by decide)
          .int)
        (.assign (r := 1) (y := 2) (P := [⟨10, []⟩]) (τ := rbS) (by decide) (by decide)
          (by decide))))
    (.seq (.reborrow (m := .edit) (P := [⟨10, [.inr]⟩]) (a := .int) (b := .int) (τ := .int)
        .fst (by decide) (by decide) (by decide))
      (.seq (.read (m := .edit) (P := [⟨10, [.inr, .fst]⟩]) (τ := .int) (by decide) (by decide)
          .int)
        (.assign (r := 1) (y := 2) (P := [⟨10, []⟩]) (τ := rbS) (by decide) (by decide)
          (by decide))))
    (by
      funext z
      rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | z
      all_goals first
        | decide
        | simp [exCtxRb, setC, killWT, killAll, killW, consumeVar, killC])⟩

/-- Control: the same match with the read removed. Both arms overwrite the sum and end the
projection's scope by killing it. -/
theorem reborrow_control_typecheck : ∃ Γ', HasCmd closed exCtxRb
    (.matchRef 1 3
      (.seq (.reborrow 4 3 .fst) (.assign 1 2))
      (.seq (.reborrow 4 3 .fst) (.assign 1 2))) Γ' :=
  ⟨_, matchRef_eq closed_keeps (m := .edit) (P := [⟨10, []⟩]) (a := .prod .int .int) (b := .prod .int .int)
    (by decide) (by decide)
    (.seq (.reborrow (m := .edit) (P := [⟨10, [.inl]⟩]) (a := .int) (b := .int) (τ := .int)
        .fst (by decide) (by decide) (by decide))
      (.assign (r := 1) (y := 2) (P := [⟨10, []⟩]) (τ := rbS) (by decide) (by decide)
        (by decide)))
    (.seq (.reborrow (m := .edit) (P := [⟨10, [.inr]⟩]) (a := .int) (b := .int) (τ := .int)
        .fst (by decide) (by decide) (by decide))
      (.assign (r := 1) (y := 2) (P := [⟨10, []⟩]) (τ := rbS) (by decide) (by decide)
        (by decide)))
    (by
      funext z
      rcases z with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | z
      all_goals first
        | decide
        | simp [exCtxRb, setC, killWT, killAll, killW, consumeVar, killC])⟩

/-- Negative: each arm reads the projection after the overwrite, which kills it. -/
theorem reborrow_read_after_overwrite_rejected : ¬ ∃ Γ', HasCmd closed exCtxRb
    (.matchRef 1 3
      (.seq (.reborrow 4 3 .fst) (.seq (.assign 1 2) (.read 5 4)))
      (.seq (.reborrow 4 3 .fst) (.seq (.assign 1 2) (.read 5 4)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | matchRef hr hy h1 h2 hj =>
    cases h1 with
    | seq h11 h12 =>
      cases h12 with
      | seq h21 h22 =>
        cases h22 with
        | read hx hr' hc _ =>
          cases h21 with
          | assign hr1 hy1 hcr1 _ =>
            cases h11 with
            | reborrow _ hr2 hs2 hat2 =>
              simp [exCtxRb, setC, rbS, Entry.ref.injEq] at hr
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
              simp [setC, Path.ext, Entry.ref.injEq] at hs2
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hs2
              simp [setC, Entry.ref.injEq, exCtxRb, rbS] at hr1
              obtain ⟨rfl, -⟩ := hr1
              simp [killWT, killAll, killW, consumeVar, killC, setC, Path.ext, compB, pref, strictB,
                stepsPre] at hr'

end Iona
