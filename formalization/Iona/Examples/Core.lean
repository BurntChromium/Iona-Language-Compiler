import Iona.Core.Typing
import Iona.Core.Context

/-!
Examples for the P0b core: contexts and typing derivations, including the
aliased edits and the write that kills a view. Checked, not used by the proofs.
-/

namespace Iona

/-- Context with one owned integer at variable 0. -/
def exCtx0 : Ctx := fun z => if z = 0 then some (.owned .int) else none

/-- Two owned pairs, at variables 0 and 1. -/
def exCtx1 : Ctx := fun z =>
  if z = 0 then some (.owned (.prod .int .int))
  else if z = 1 then some (.owned (.prod .int .int)) else none

/-- Two edit references to the same integer, one assign through either, then a read through
the other: well typed, since aliased writable references are allowed. -/
theorem aliased_edits_typecheck : ∃ Γ', HasCmd closed exCtx0
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.seq (.borrow 2 .edit ⟨0, []⟩)
        (.seq (.lit 3 2) (.seq (.assign 1 3) (.read 4 2))))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .int) (τ := .int) (by decide) (by decide) (by decide) (by decide))
    (.seq (.borrow (τ₀ := .int) (τ := .int) (by decide) (by decide) (by decide) (by decide))
      (.seq (.lit (by decide))
        (.seq (.assign (P := [⟨0, []⟩]) (τ := .int) (by decide) (by decide) (by decide))
          (.read (m := .edit) (P := [⟨0, []⟩]) (τ := .int) (by decide) (by decide) .int))))⟩

/-- A view of a field, then an assign that overwrites the whole pair: the view dies, so the
later read is ill typed. -/
theorem write_kills_extension : ¬ ∃ Γ', HasCmd closed exCtx1
    (.seq (.borrow 2 .edit ⟨0, []⟩)
      (.seq (.borrow 3 .view ⟨0, [.fst]⟩)
        (.seq (.assign 2 1) (.read 4 3)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq h1 h2 =>
    cases h1
    cases h2 with
    | seq h3 h4 =>
      cases h3
      cases h4 with
      | seq h5 h6 =>
        cases h5 with
        | assign hr5 hy5 hc5 _ =>
          cases h6 with
          | read hx hr hc _ =>
            obtain ⟨rfl, -⟩ := hr5
            simp_all [exCtx1, killWT, killAll, killW, consumeVar, killC, setC, compB, pref, strictB, stepsPre]

end Iona
