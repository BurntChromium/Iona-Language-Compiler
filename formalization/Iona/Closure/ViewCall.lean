import Iona.Closure.HiddenRoots
import Iona.Examples.Call

/-!
Counterexample to "calling a view closure kills nothing" (roadmap 10f, the spec's capture kinds).

The reading that holds is the one in `HiddenRoots.view_call_kills_nothing`: a call whose declaration
writes nothing kills no held reference. A view closure's captures are only read, but the closure's
other reference argument may be an edit reference chosen by the invoker. The receiving function
can pass its own edit parameter, which aliases the place a view capture reads, and the closure's
declared write through that argument kills the capture.

Here the capture is the view reference 3 to the payload `2.inl` (a hidden root of the receiving
function in the spec, a caller slot here, so the example is closed). The other argument is the edit
reference 1 to the whole sum 2. The closure writes its second parameter, so its declaration writes
the whole sum, and the call kills 3:

- the call is typable (`viewCall_typed`), and the caller context after it has 3 gone;
- at run time the store after the call has the sum at `2` holding `inr`, so `2.inl` does not resolve
  (`viewCall_dangles`): a context that kept 3 alive would say a reference resolves that does not;
- a read through 3 after the call is rejected by the typing (`viewCall_read_rejected`), and stuck at
  run time (`viewCall_read_stuck`). A rule that left 3 alive would accept the read and get stuck.

The control is `call_sum_read_rejected` in `Examples/Call.lean`, the same shape with an edit capture.
-/

namespace Iona
namespace ViewCall

/-- Caller context: 1 is an edit reference to the whole owned sum 2; 3 is a view reference to the
payload `2.inl`, the capture; 4 is the owned sum argument. Results go to 7 (the callee's output) and
8 (the destination). -/
def viewCtx : Ctx :=
  setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] (.sum .int .int))))
    2 (some (.owned (.sum .int .int)))) 3 (some (.ref .view [⟨2, [.inl]⟩] .int)))
    4 (some (.owned (.sum .int .int)))

/-- Caller store: slot 2 holds `inl 5`, the argument in slot 4 holds `inr 0`. -/
def viewσ : Store :=
  fun z => if z = 2 then some (.inl (.int 5)) else if z = 4 then some (.inr (.int 0)) else none

/-- Caller references: 1 is an edit reference to slot 2, 3 is the view of its payload. -/
def viewR : RefEnv :=
  fun z => if z = 1 then some (.edit, ⟨2, []⟩) else if z = 3 then some (.view, ⟨2, [.inl]⟩) else none

/-- The closure's declaration: it writes its second parameter, the whole sum, and reads nothing. -/
def viewDecl : Decl := ⟨[(⟨31, []⟩, .sum .int .int)], [], false⟩

/-- The closure body: write the argument 22 through its second parameter 21 (rooted at 31), then
produce 0 in 7. Its first parameter, the view capture 20 (rooted at 30), is only in scope. -/
def viewBody : Cmd := .seq (.assign 21 22) (.lit 7 0)

/-- The invocation: the view capture 3 is the first reference argument, the edit reference 1 the
second, the argument 4 moves to 22, the result 7 lands in 8. -/
def viewCallT : Cmd := .call 20 21 3 1 22 4 7 8 30 31 viewDecl viewBody

/-- The body is well typed on its callee context: its first parameter is a view, the second an
edit reference to the sum. -/
theorem viewBody_typed : ∃ Δ, HasCmd
    (callRow (consumeVar viewCtx 4) 30 31 (disRel 30 31 false) [(⟨31, []⟩, .sum .int .int)] [])
    (calleeCtx (consumeVar viewCtx 4) 20 21 22 30 31 .view .edit .int (.sum .int .int)
      (.sum .int .int)) viewBody Δ :=
  ⟨_, .seq (.assign (r := 21) (y := 22) (P := [⟨31, []⟩]) (τ := .sum .int .int) (by decide)
      (by decide) (by decide) (by decide))
    (.lit (x := 7) (n := 0) (by decide))⟩

/-- The output of the body: the result 7 is the only owned entry, and it is an int. -/
theorem viewBody_out {Γc : Ctx} {dis : Var → Var → Bool} {W : List (Path × Ty)} {Rd : List Path}
    {Δ : Ctx}
    (h : HasCmd (callRow Γc 30 31 dis W Rd)
      (calleeCtx Γc 20 21 22 30 31 .view .edit .int (.sum .int .int) (.sum .int .int)) viewBody Δ) :
    Δ 7 = some (.owned .int) ∧ ∀ x τ, Δ x = some (.owned τ) → x = 7 := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | assign hr hy hc hw =>
      cases h2 with
      | @lit E Γ x n hx =>
        refine ⟨setC_self _ _ _, fun x' τ hx' => ?_⟩
        by_cases hx7 : x' = 7
        · exact hx7
        · exfalso
          rw [setC_ne _ _ hx7] at hx'
          have h4 := consumeVar_owned (killAll_pre (fun w tw Γ z => callRow_kill_or w tw Γ z)
            (by intro h; cases h) _ _ _ hx')
          exact h4.1 (calleeCtx_owned Γc 20 21 22 30 31 .view .edit .int (.sum .int .int)
            (.sum .int .int) x' τ h4.2)

/-- The invocation is typable. Its caller context afterwards has the view capture 3 gone: the
declared write of the edit argument, the whole sum 2, kills the reference to its payload. -/
theorem viewCall_typed : ∃ Γ', HasCmd closed viewCtx viewCallT Γ' ∧ Γ' 3 = some .gone := by
  obtain ⟨Δ, hB⟩ := viewBody_typed
  obtain ⟨h7o, h7u⟩ := viewBody_out hB
  refine ⟨_, .call (E := closed) (Γ := viewCtx) (a₁ := 20) (a₂ := 21) (r₁ := 3) (r₂ := 1)
    (xp := 22) (xa := 4) (out := 7) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := viewDecl)
    (body := viewBody) (m₁ := .view) (m₂ := .edit) (P₁ := [⟨2, [.inl]⟩]) (P₂ := [⟨2, []⟩])
    (t₁ := .int) (t₂ := .sum .int .int) (t := .sum .int .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.owned h7o h7u (by decide)), ?_⟩
  decide

/-- Run time: the invocation runs from the caller state, and the store afterwards has the sum at
slot 2 overwritten by `inr`, so the payload path of the capture no longer resolves. -/
theorem viewCall_eval : (eval viewσ viewR viewCallT).isSome = true := by decide

theorem viewCall_dangles :
    (eval viewσ viewR viewCallT).bind (fun p => resolve p.1 ⟨2, [.inl]⟩) = none := by
  decide

/-- A read through the capture after the invocation is stuck at run time. -/
theorem viewCall_read_stuck : eval viewσ viewR (.seq viewCallT (.read 9 3)) = none := by
  decide

/-- The typing rejects that read: the invocation kills the capture, so the read finds no reference.
A rule that kept a view call from killing anything would accept it, and it is stuck. -/
theorem viewCall_read_rejected : ¬ ∃ Γ', HasCmd closed viewCtx (.seq viewCallT (.read 9 3)) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | call _ hr1 hr2 _ _ _ _ _ _ hret =>
      obtain ⟨v, hv⟩ := hret.setC_eq
      cases h2 with
      | @read E Γ x r m p τ hx hr hc hrd =>
        have e1 : consumeVar viewCtx 4 3 = some (.ref .view [⟨2, [.inl]⟩] .int) := by decide
        have e2 : consumeVar viewCtx 4 1 = some (.ref .edit [⟨2, []⟩] (.sum .int .int)) := by decide
        obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj (e1.symm.trans hr1))
        obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj (e2.symm.trans hr2))
        have hg : ∀ v', (setC (killAll closed.kill
            (callKills 30 [⟨2, [.inl]⟩] [⟨2, []⟩] viewDecl.W) (consumeVar viewCtx 4))
            8 (some v')) 3 = some .gone := by
          intro v'
          rw [setC_ne _ _ (by decide)]
          decide
        rw [hv, hg] at hr
        cases hr

/-! ### Control: the edit argument on a separate place

The same invocation with the edit reference 1 to a different owned sum, 5. Its declared write now
reaches only 5, so the capture 3 survives: the call is typable, the read through 3 is accepted, and
it runs. The only difference from the counterexample is the aliasing. -/

/-- Control context: 1 is an edit reference to the separate owned sum 5; 3 is the same view
capture as before. -/
def viewCtxSep : Ctx :=
  setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨5, []⟩] (.sum .int .int))))
    2 (some (.owned (.sum .int .int)))) 3 (some (.ref .view [⟨2, [.inl]⟩] .int)))
    4 (some (.owned (.sum .int .int)))) 5 (some (.owned (.sum .int .int)))

/-- Control store: 2 holds `inl 5`, 4 holds `inr 0`, 5 holds `inl 1`. -/
def viewσSep : Store :=
  fun z => if z = 2 then some (.inl (.int 5)) else if z = 4 then some (.inr (.int 0))
    else if z = 5 then some (.inl (.int 1)) else none

/-- Control references: 1 is an edit reference to 5, 3 the view of the payload of 2. -/
def viewRSep : RefEnv :=
  fun z => if z = 1 then some (.edit, ⟨5, []⟩) else if z = 3 then some (.view, ⟨2, [.inl]⟩) else none

/-- The body on the control context: the same body, checked against the control's callee context. -/
theorem viewBody_typedSep : ∃ Δ, HasCmd
    (callRow (consumeVar viewCtxSep 4) 30 31 (disRel 30 31 false) [(⟨31, []⟩, .sum .int .int)] [])
    (calleeCtx (consumeVar viewCtxSep 4) 20 21 22 30 31 .view .edit .int (.sum .int .int)
      (.sum .int .int)) viewBody Δ :=
  ⟨_, .seq (.assign (r := 21) (y := 22) (P := [⟨31, []⟩]) (τ := .sum .int .int) (by decide)
      (by decide) (by decide) (by decide))
    (.lit (x := 7) (n := 0) (by decide))⟩

theorem sep_call_typed : ∃ Γ', HasCmd closed viewCtxSep viewCallT Γ' ∧
    Γ' 3 = some (.ref .view [⟨2, [.inl]⟩] .int) ∧ Γ' 9 = none := by
  obtain ⟨Δ, hB⟩ := viewBody_typedSep
  obtain ⟨h7o, h7u⟩ := viewBody_out hB
  refine ⟨_, .call (E := closed) (Γ := viewCtxSep) (a₁ := 20) (a₂ := 21) (r₁ := 3) (r₂ := 1)
    (xp := 22) (xa := 4) (out := 7) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := viewDecl)
    (body := viewBody) (m₁ := .view) (m₂ := .edit) (P₁ := [⟨2, [.inl]⟩]) (P₂ := [⟨5, []⟩])
    (t₁ := .int) (t₂ := .sum .int .int) (t := .sum .int .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.owned h7o h7u (by decide)), ?_, ?_⟩
  · decide
  · decide

theorem sep_read_typed : ∃ Γ', HasCmd closed viewCtxSep (.seq viewCallT (.read 9 3)) Γ' := by
  obtain ⟨Γ1, h1, h3, h9⟩ := sep_call_typed
  exact ⟨_, .seq h1 (.read (m := .view) (P := [⟨2, [.inl]⟩]) (τ := .int) h9 h3 .int (by decide))⟩

/-- Control run: the read through the capture gives the payload of 2, which the invocation did not
write. -/
theorem sep_read_value :
    (eval viewσSep viewRSep (.seq viewCallT (.read 9 3))).bind (fun p => p.1 9) = some (.int 5) := by
  decide

end ViewCall
end Iona
