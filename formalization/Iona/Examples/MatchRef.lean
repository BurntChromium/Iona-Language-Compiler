import Iona.Core.Typing
import Iona.Core.Context

/-!
Examples for the P0c by-reference match: a positive control and, for each
offending operation, a control and the negative that reads through the
payload reference. Checked, not used by the proofs.
-/

namespace Iona

/-- Context with one owned sum of integers at variable 0. -/
def exCtxSum : Ctx := fun z => if z = 0 then some (.owned (.sum .int .int)) else none

/-- Context with two owned sums of integers, at variables 0 and 5. -/
def exCtxSum2 : Ctx := fun z =>
  if z = 0 then some (.owned (.sum .int .int))
  else if z = 5 then some (.owned (.sum .int .int)) else none

/-- Context with two owned pairs whose first component is a sum, at variables 0 and 5. -/
def exCtxPair : Ctx := fun z =>
  if z = 0 then some (.owned (.prod (.sum .int .int) .int))
  else if z = 5 then some (.owned (.prod (.sum .int .int) .int)) else none

/-- Boundary control: borrow an edit reference to a sum, match it by reference, and in each
arm assign through the payload reference and read it back. A write through the payload
reference keeps it usable; the negatives below instead write or move the scrutinee's
root, which kills it. -/
theorem matchRef_typecheck : ∃ Γ', HasCmd closed exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2
        (.seq (.lit 3 5) (.seq (.assign 2 3) (.read 4 2)))
        (.seq (.lit 3 6) (.seq (.assign 2 3) (.read 4 2))))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .sum .int .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (matchRef_eq closed_keeps (m := .edit) (P := [⟨0, []⟩]) (a := .int) (b := .int) (by decide) (by decide)
      (.seq (.lit (by decide))
        (.seq (.assign (P := [⟨0, [.inl]⟩]) (τ := .int) (by decide) (by decide) (by decide))
          (.read (m := .edit) (P := [⟨0, [.inl]⟩]) (τ := .int) (by decide) (by decide) .int)))
      (.seq (.lit (by decide))
        (.seq (.assign (P := [⟨0, [.inr]⟩]) (τ := .int) (by decide) (by decide) (by decide))
          (.read (m := .edit) (P := [⟨0, [.inr]⟩]) (τ := .int) (by decide) (by decide) .int)))
      (by
        funext z
        rcases z with _ | _ | _ | _ | _ | _ | z
        all_goals first
          | decide
          | simp [exCtxSum, setC, killWT, killAll, killW, consumeVar, killC]))⟩

/-- Control for `matchRef_scrutinee_write_kills_payload`: both arms write the whole sum
through the scrutinee, and nothing reads the payload. Typechecks. -/
theorem matchRef_scrutinee_write_control : ∃ Γ', HasCmd closed exCtxSum2
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.assign 1 5) (.assign 1 5))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .sum .int .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (matchRef_eq closed_keeps (m := .edit) (P := [⟨0, []⟩]) (a := .int) (b := .int) (by decide) (by decide)
      (.assign (P := [⟨0, []⟩]) (τ := .sum .int .int) (by decide) (by decide) (by decide))
      (.assign (P := [⟨0, []⟩]) (τ := .sum .int .int) (by decide) (by decide) (by decide))
      (by
        funext z
        rcases z with _ | _ | _ | _ | _ | _ | z
        all_goals first
          | decide
          | simp [exCtxSum2, setC, killWT, killAll, killW, consumeVar, killC]))⟩

/-- Negative for `matchRef_scrutinee_write_control`: the same program with a read through
the payload reference after the write, in both arms. Untypeable: the write to the whole sum
kills the payload reference. -/
theorem matchRef_scrutinee_write_kills_payload : ¬ ∃ Γ', HasCmd closed exCtxSum2
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.seq (.assign 1 5) (.read 4 2))
        (.seq (.assign 1 5) (.read 4 2)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hb h2 =>
    cases hb
    cases h2 with
    | matchRef hr0 _ h1 _ _ =>
      simp [setC, Entry.ref.injEq] at hr0
      obtain ⟨rfl, rfl, -⟩ := hr0
      cases h1 with
      | seq h3 h4 =>
        cases h3 with
        | assign hr3 _ _ _ =>
          simp [setC, Entry.ref.injEq] at hr3
          obtain ⟨rfl, rfl⟩ := hr3
          cases h4 with
          | read _ hr _ _ =>
            simp [killWT, killAll, killW, consumeVar, killC, setC, Path.ext, compB, pref, strictB,
              stepsPre] at hr

/-- Control for `matchRef_pair_overwrite_kills_payload`: both arms overwrite the whole pair,
which is a strict prefix of the scrutinee. Typechecks. -/
theorem matchRef_pair_overwrite_control : ∃ Γ', HasCmd closed exCtxPair
    (.seq (.borrow 1 .edit ⟨0, [.fst]⟩)
      (.seq (.borrow 4 .edit ⟨0, []⟩)
        (.matchRef 1 2 (.assign 4 5) (.assign 4 5)))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .prod (.sum .int .int) .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (.seq (.borrow (τ₀ := .prod (.sum .int .int) .int) (τ := .prod (.sum .int .int) .int)
        (by decide) (by decide) (by decide) (by decide))
      (matchRef_eq closed_keeps (m := .edit) (P := [⟨0, [.fst]⟩]) (a := .int) (b := .int) (by decide) (by decide)
        (.assign (P := [⟨0, []⟩]) (τ := .prod (.sum .int .int) .int) (by decide) (by decide)
          (by decide))
        (.assign (P := [⟨0, []⟩]) (τ := .prod (.sum .int .int) .int) (by decide) (by decide)
          (by decide))
        (by
          funext z
          rcases z with _ | _ | _ | _ | _ | _ | z
          all_goals first
            | decide
            | simp [exCtxPair, setC, killWT, killAll, killW, consumeVar, killC])))⟩

/-- Negative for `matchRef_pair_overwrite_control`: the same program with a read through
the payload reference after the overwrite, in both arms. Untypeable: the write at the pair,
a strict prefix of the scrutinee, kills the payload reference. -/
theorem matchRef_pair_overwrite_kills_payload : ¬ ∃ Γ', HasCmd closed exCtxPair
    (.seq (.borrow 1 .edit ⟨0, [.fst]⟩)
      (.seq (.borrow 4 .edit ⟨0, []⟩)
        (.matchRef 1 2 (.seq (.assign 4 5) (.read 6 2))
          (.seq (.assign 4 5) (.read 6 2))))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hb1 h2 =>
    cases hb1
    cases h2 with
    | seq hb2 h4 =>
      cases hb2
      cases h4 with
      | matchRef hr0 _ h1 _ _ =>
        simp [setC, Entry.ref.injEq] at hr0
        obtain ⟨rfl, rfl, -⟩ := hr0
        cases h1 with
        | seq h5 h6 =>
          cases h5 with
          | assign hr5 _ _ _ =>
            simp [setC, Entry.ref.injEq] at hr5
            obtain ⟨rfl, rfl⟩ := hr5
            cases h6 with
            | read _ hr _ _ =>
              simp [killWT, killAll, killW, consumeVar, killC, setC, Path.ext, compB, pref, strictB,
                stepsPre] at hr

/-- Control for `matchRef_drop_root_kills_payload`: both arms drop the root owner, with
nothing reading the payload. Typechecks. -/
theorem matchRef_drop_root_control : ∃ Γ', HasCmd closed exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.drop 0) (.drop 0))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .sum .int .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (matchRef_eq closed_keeps (m := .edit) (P := [⟨0, []⟩]) (a := .int) (b := .int) (by decide) (by decide)
      (.drop (τ := .sum .int .int) (by decide)) (.drop (τ := .sum .int .int) (by decide))
      (by
        funext z
        rcases z with _ | _ | _ | _ | _ | _ | z
        all_goals first
          | decide
          | simp [exCtxSum, setC, consumeVar, killC]))⟩

/-- Negative for `matchRef_drop_root_control`: the same program with a read through the
payload reference after the drop, in both arms. Untypeable: consuming the root kills the
payload reference. -/
theorem matchRef_drop_root_kills_payload : ¬ ∃ Γ', HasCmd closed exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.seq (.drop 0) (.read 4 2))
        (.seq (.drop 0) (.read 4 2)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hb h2 =>
    cases hb
    cases h2 with
    | matchRef hr0 _ h1 _ _ =>
      simp [setC, Entry.ref.injEq] at hr0
      obtain ⟨rfl, rfl, -⟩ := hr0
      cases h1 with
      | seq h3 h4 =>
        cases h3 with
        | drop _ =>
          cases h4 with
          | read _ hr _ _ =>
            simp [consumeVar, killC, setC, Path.ext, compB, pref, stepsPre] at hr

/-- Control for `matchRef_move_root_kills_payload`: both arms move the root owner into
variable 3, with nothing reading the payload. Typechecks. -/
theorem matchRef_move_root_control : ∃ Γ', HasCmd closed exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.move 3 0) (.move 3 0))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .sum .int .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (matchRef_eq closed_keeps (m := .edit) (P := [⟨0, []⟩]) (a := .int) (b := .int) (by decide) (by decide)
      (.move (τ := .sum .int .int) (by decide) (by decide))
        (.move (τ := .sum .int .int) (by decide) (by decide))
      (by
        funext z
        rcases z with _ | _ | _ | _ | _ | _ | z
        all_goals first
          | decide
          | simp [exCtxSum, setC, consumeVar, killC]))⟩

/-- Negative for `matchRef_move_root_control`: the same program with a read through the
payload reference after the move, in both arms. Untypeable: moving the root kills the
payload reference. -/
theorem matchRef_move_root_kills_payload : ¬ ∃ Γ', HasCmd closed exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.seq (.move 3 0) (.read 4 2))
        (.seq (.move 3 0) (.read 4 2)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hb h2 =>
    cases hb
    cases h2 with
    | matchRef hr0 _ h1 _ _ =>
      simp [setC, Entry.ref.injEq] at hr0
      obtain ⟨rfl, rfl, -⟩ := hr0
      cases h1 with
      | seq h3 h4 =>
        cases h3 with
        | move _ _ =>
          cases h4 with
          | read _ hr _ _ =>
            simp [consumeVar, killC, setC, Path.ext, compB, pref, stepsPre] at hr

end Iona
