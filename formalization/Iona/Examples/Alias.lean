import Iona.Core.Typing
import Iona.Core.Alias
import Iona.Core.Eval

/-!
Examples for the callee write kill `killA`. Roots 10 and 11 are abstract parameter roots;
parameters 1 and 2 are references into them. The typed pairs show that a write through one
parameter kills an aliasing parameter only when the roots are not declared disjoint and the
read type is a payload of the written type. The last example is evaluated rather than typed:
two commands with disjoint write sets give different results in the two orders, because one
reads what the other writes. Checked, not used by the proofs.
-/

namespace Iona

/-- Roots 10 and 11 are the abstract parameter roots. -/
def isAbsEx (z : Var) : Bool := decide (z = 10 ∨ z = 11)

/-- No two roots are declared disjoint. -/
def disNone (_ _ : Var) : Bool := false

/-- Roots 10 and 11 are declared disjoint, in either order. -/
def disPair (a b : Var) : Bool := decide ((a = 10 ∧ b = 11) ∨ (a = 11 ∧ b = 10))

/-- Two edit integer parameters, into roots 10 and 11. -/
def exCtxAl1 : Ctx :=
  setC (setC (fun _ => none) 1 (some (.ref .edit [⟨10, []⟩] .int))) 2
    (some (.ref .edit [⟨11, []⟩] .int))

/-- An edit sum parameter into root 10 and a view integer parameter into root 11. -/
def exCtxAl2 : Ctx :=
  setC (setC (fun _ => none) 1 (some (.ref .edit [⟨10, []⟩] (.sum .int .int))))
    2 (some (.ref .view [⟨11, []⟩] .int))

/-- Write through one edit integer parameter, read the other: well typed, since the roots are
different and an integer is not a payload of an integer. -/
theorem alias_int_typecheck : ∃ Γ', HasCmd (Row.allow (killA isAbsEx disNone)) exCtxAl1
    (.seq (.lit 4 3) (.seq (.assign 1 4) (.read 5 2))) Γ' :=
  ⟨_, .seq (.lit (by decide))
    (.seq (.assign (r := 1) (y := 4) (P := [⟨10, []⟩]) (τ := .int) (by decide) (by decide)
        (by decide))
      (.read (m := .edit) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide) .int))⟩

/-- Write a sum through the edit parameter, then read the integer view parameter into the
other root: the write may change the payload the view refers to, so the view is killed and the
read is rejected. -/
theorem alias_sum_read_rejected : ¬ ∃ Γ', HasCmd (Row.allow (killA isAbsEx disNone)) exCtxAl2
    (.seq (.lit 4 1) (.seq (.inl 5 4 .int) (.seq (.assign 1 5) (.read 6 2)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | lit hx4 =>
      cases h2 with
      | seq h3 h4 =>
        cases h3 with
        | inl _ hx5 ha4 =>
          cases h4 with
          | seq h5 h6 =>
            cases h5 with
            | assign hr1 hy1 hcr1 _ =>
              cases h6 with
              | read hx6 hr hc _ =>
                simp [setC, consumeVar, killC, exCtxAl2, compB, pref, stepsPre,
                  Entry.ref.injEq, Entry.owned.injEq] at hr1 hy1 ha4
                obtain ⟨rfl, -⟩ := hr1
                subst ha4
                subst hy1
                simp [killAll, killA, setC, consumeVar, killC, compB, pref, strictB, stepsPre,
                  isAbsEx, disNone, Ty.inPayloadB, Ty.reachB, exCtxAl2] at hr

/-- Control for `alias_sum_read_rejected`: the same write without the read. -/
theorem alias_sum_control_typecheck : ∃ Γ', HasCmd (Row.allow (killA isAbsEx disNone)) exCtxAl2
    (.seq (.lit 4 1) (.seq (.inl 5 4 .int) (.assign 1 5))) Γ' :=
  ⟨_, .seq (.lit (by decide))
    (.seq (.inl (τa := .int) .int (by decide) (by decide))
      (.assign (r := 1) (y := 5) (P := [⟨10, []⟩]) (τ := .sum .int .int) (by decide)
        (by decide) (by decide)))⟩

/-- With the two roots declared disjoint, the same read after the write is well typed. -/
theorem alias_sum_disjoint_typecheck : ∃ Γ', HasCmd (Row.allow (killA isAbsEx disPair)) exCtxAl2
    (.seq (.lit 4 1) (.seq (.inl 5 4 .int) (.seq (.assign 1 5) (.read 6 2)))) Γ' :=
  ⟨_, .seq (.lit (by decide))
    (.seq (.inl (τa := .int) .int (by decide) (by decide))
      (.seq (.assign (r := 1) (y := 5) (P := [⟨10, []⟩]) (τ := .sum .int .int) (by decide)
          (by decide) (by decide))
        (.read (m := .view) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide) .int)))⟩

/-- Store with the written root 10 holding 0 and the value to write, 7, at 4. -/
def sOrd : Store := fun z => if z = 10 then some (.int 0) else if z = 4 then some (.int 7) else none

/-- Edit reference 1 and view reference 3, both into root 10. -/
def rOrd : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨10, []⟩) else if z = 3 then some (.view, ⟨10, []⟩) else none

/-- Write root 10 (set of writes: {10}), then read it into 6 (set of writes: {6}): 6 sees 7. -/
theorem order_write_then_read :
    (eval sOrd rOrd (.seq (.assign 1 4) (.read 6 3))).bind
      (fun p => resolve p.1 ⟨6, []⟩) = some (.int 7) := by
  decide

/-- The same two commands in the other order: 6 sees the old 0. The write sets are disjoint,
yet the results differ, because the read observes what the other command writes. -/
theorem order_read_then_write :
    (eval sOrd rOrd (.seq (.read 6 3) (.assign 1 4))).bind
      (fun p => resolve p.1 ⟨6, []⟩) = some (.int 0) := by
  decide

/-- Aliasing is covered: both parameters are instantiated at the same caller location 20, which
holds 0. The two-edit body (`alias_int_typecheck`) writes 3 through parameter 1 and reads 3
through parameter 2. Its declared kill does not kill parameter 2, because the roots are not
declared disjoint. -/
def sAlias : Store := fun z => if z = 20 then some (.int 0) else none

/-- Both edit parameters point at caller location 20. -/
def rAlias : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨20, []⟩) else if z = 2 then some (.edit, ⟨20, []⟩) else none

theorem alias_same_location_reads_written :
    (eval sAlias rAlias (.seq (.lit 4 3) (.seq (.assign 1 4) (.read 5 2)))).bind
      (fun p => resolve p.1 ⟨5, []⟩) = some (.int 3) := by
  decide

/-- Disjointness is necessary. Roots 10 and 11 are declared disjoint, but this instantiation
puts parameter 1 at caller location 20 and parameter 2 at its payload 20.inr. Location 20 holds
an `inr`, so the view of 20.inr is valid before the body runs. The body of
`alias_sum_disjoint_typecheck` writes an `inl` over it and then reads 20.inr: the read gets stuck. -/
def sNec : Store := fun z => if z = 20 then some (.inr (.int 5)) else none

/-- Parameter 1 is the edit sum at 20, parameter 2 the view of its `inr` payload. -/
def rNec : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨20, []⟩)
  else if z = 2 then some (.view, ⟨20, [.inr]⟩) else none

theorem disjoint_necessary_stuck :
    eval sNec rNec (.seq (.lit 4 1) (.seq (.inl 5 4 .int) (.seq (.assign 1 5) (.read 6 2))))
      = none := by
  decide

end Iona
