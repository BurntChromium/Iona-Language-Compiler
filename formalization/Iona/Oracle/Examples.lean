import Iona.Oracle.Sound
import Iona.Examples.Core
import Iona.Examples.Alias
import Iona.Examples.Call
import Iona.Examples.MatchRef
import Iona.Examples.Reborrow
import Iona.Examples.Join
import Iona.Examples.Origins
import Iona.Examples.Return
import Iona.Examples.ReturnPayload
import Iona.Examples.CallNested
import Iona.Examples.FrameCall


/-!
Checks of the typing oracle against the examples. A relation context in an example is encoded as
a finite list over a finite domain (`enc`), so the oracle can be run on it; `toCtx_enc` shows the
encoding denotes the same context, which lets soundness transfer each example's negative
theorem to the oracle: the oracle rejects. Positive examples are checked with `#guard`.
-/

namespace Iona.Oracle

/-- The finite encoding of a relation context over a domain. -/
def enc (Γ : Ctx) (dom : List Var) : FCtx :=
  dom.filterMap (fun x => (Γ x).map (fun e => (x, e)))

theorem look_enc (Γ : Ctx) : ∀ (dom : List Var) (z : Var),
    look (enc Γ dom) z = if z ∈ dom then Γ z else none
  | [], z => by simp [enc, look_nil]
  | x :: xs, z => by
    have ih := look_enc Γ xs z
    unfold enc at ih ⊢
    rw [List.filterMap_cons]
    cases hx : Γ x with
    | none =>
      simp only [Option.map_none]
      rw [ih]
      by_cases hz : z = x
      · subst hz; simp [hx]
      · simp [hz]
    | some e =>
      simp only [Option.map_some]
      rw [look_cons, ih]
      by_cases hz : z = x
      · subst hz; simp [hx]
      · simp [hz]

theorem toCtx_enc (Γ : Ctx) (dom : List Var) (h : ∀ z, z ∉ dom → Γ z = none) :
    toCtx (enc Γ dom) = Γ := by
  funext z
  rw [toCtx_look, look_enc]
  by_cases hz : z ∈ dom
  · simp [hz]
  · simp [hz, h z hz]

/-- The oracle's verdict on an encoded example. -/
def oracleOK (E : Row) (c : Cmd) (Γ : Ctx) (dom : List Var) : Bool :=
  match run E c (enc Γ dom) with
  | .ok _ => true
  | .error _ => false

/-- A row whose kill is `killA` keeps unbound variables unbound. -/
theorem keeps_killA (isAbs : Var → Bool) (dis : Var → Var → Bool) (cw cr : Path → Bool)
    (dd : Var → Var → Bool) : KillNone (⟨killA isAbs dis, cw, cr, dd⟩ : Row) :=
  fun w tw Γ z h => killA_none isAbs dis w tw Γ z h

/-- An example whose typing relation says no typing exists is rejected by the oracle. -/
theorem oracle_reject_of {E : Row} {c : Cmd} {Γ : Ctx} {dom : List Var} (hK : KillNone E)
    (hΓ : ∀ z, z ∉ dom → Γ z = none) (hnot : ¬ ∃ Γ', HasCmd E Γ c Γ') :
    ∀ r, run E c (enc Γ dom) ≠ .ok r := by
  intro r hr
  apply hnot
  exact ⟨toCtx r, by
    have := run_sound c E (enc Γ dom) r hK hr
    rwa [toCtx_enc Γ dom hΓ] at this⟩

/-! ### Core examples -/

/-- The finite domain the examples are encoded over: every variable an example names is below it. -/
abbrev exDom : List Var := List.range 128

#guard oracleOK closed
  (.seq (.borrow 1 .edit ⟨0, []⟩)
    (.seq (.borrow 2 .edit ⟨0, []⟩)
      (.seq (.lit 3 2) (.seq (.assign 1 3) (.read 4 2))))) exCtx0 exDom

theorem core_write_kills_extension_oracle_rejects :
    ∀ r, run closed
      (.seq (.borrow 2 .edit ⟨0, []⟩)
        (.seq (.borrow 3 .view ⟨0, [.fst]⟩)
          (.seq (.assign 2 1) (.read 4 3))))
      (enc exCtx1 exDom) ≠ .ok r :=
  oracle_reject_of closed_keeps
    (by
      intro z hz
      simp only [exDom, List.mem_range, Nat.not_lt] at hz
      simp only [exCtx1]
      repeat' split
      all_goals first | rfl | omega | (simp_all; done))
    write_kills_extension

#guard !oracleOK closed
  (.seq (.borrow 2 .edit ⟨0, []⟩)
    (.seq (.borrow 3 .view ⟨0, [.fst]⟩)
      (.seq (.assign 2 1) (.read 4 3)))) exCtx1 exDom

/-! Side goals: the encoded domain is `List.range 128`, and each named context is unbound from 128
upward. -/

theorem unbound_of_ge {Γ : Ctx} (h : ∀ z : Var, 128 ≤ z → Γ z = none) :
    ∀ z, z ∉ exDom → Γ z = none := by
  intro z hz
  apply h
  simp only [exDom, List.mem_range, Nat.not_lt] at hz
  exact hz

theorem dom_exCtxAl2_ge : ∀ z : Var, 128 ≤ z → exCtxAl2 z = none := by
  intro z hz
  simp only [exCtxAl2, setC]
  repeat' split
  all_goals first | rfl | (simp_all; done) | omega

theorem dom_callCtxBad_ge : ∀ z : Var, 128 ≤ z → callCtxBad z = none := by
  intro z hz
  simp only [callCtxBad, callCtx, setC]
  repeat' split
  all_goals first | rfl | (simp_all; done) | omega

theorem dom_callCtx_ge : ∀ z : Var, 128 ≤ z → callCtx z = none := by
  intro z hz
  simp only [callCtx, setC]
  repeat' split
  all_goals first | rfl | (simp_all; done) | omega

theorem dom_csCtx_ge : ∀ z : Var, 128 ≤ z → csCtx z = none := by
  intro z hz
  simp only [csCtx, setC]
  repeat' split
  all_goals first | rfl | (simp_all; done) | omega

theorem dom_cvSep_ge : ∀ z : Var, 128 ≤ z → cvSep z = none := by
  intro z hz
  simp only [cvSep, setC]
  repeat' split
  all_goals first | rfl | (simp_all; done) | omega

theorem dom_cvOver_ge : ∀ z : Var, 128 ≤ z → cvOver z = none := by
  intro z hz
  simp only [cvOver, cvSep, setC]
  repeat' split
  all_goals first | rfl | (simp_all; done) | omega

/-! ### Alias examples (`Alias.lean`) -/

theorem keeps_allow_killA (isAbs : Var → Bool) (dis : Var → Var → Bool) :
    KillNone (Row.allow (killA isAbs dis)) :=
  fun w tw Γ z h => killA_none isAbs dis w tw Γ z h

#guard oracleOK (Row.allow (killA isAbsEx disNone))
  (.seq (.lit 4 3) (.seq (.assign 1 4) (.read 5 2))) exCtxAl1 exDom   -- alias_int_typecheck

#guard !oracleOK (Row.allow (killA isAbsEx disNone))
  (.seq (.lit 4 1) (.seq (.inl 5 4 .int) (.seq (.assign 1 5) (.read 6 2)))) exCtxAl2 exDom

theorem alias_sum_read_oracle_rejects :
    ∀ r, run (Row.allow (killA isAbsEx disNone))
      (.seq (.lit 4 1) (.seq (.inl 5 4 .int) (.seq (.assign 1 5) (.read 6 2))))
      (enc exCtxAl2 exDom) ≠ .ok r :=
  oracle_reject_of (keeps_allow_killA isAbsEx disNone) (unbound_of_ge dom_exCtxAl2_ge) alias_sum_read_rejected

#guard oracleOK (Row.allow (killA isAbsEx disNone))
  (.seq (.lit 4 1) (.seq (.inl 5 4 .int) (.assign 1 5))) exCtxAl2 exDom   -- alias_sum_control_typecheck

#guard oracleOK (Row.allow (killA isAbsEx disPair))
  (.seq (.lit 4 1) (.seq (.inl 5 4 .int) (.seq (.assign 1 5) (.read 6 2)))) exCtxAl2 exDom   -- alias_sum_disjoint_typecheck

/-! ### Call examples (`Call.lean`) -/

#guard oracleOK closed callTerm callCtx exDom   -- call1_typed
#guard oracleOK closed callSumT csCtx exDom   -- call_sum_control_accepted
#guard oracleOK closed callTermIvOK cvSep exDom   -- call_declared_write_accepted
#guard oracleOK closed callTermDis cvSep exDom   -- call_separate_accepted
#guard !oracleOK closed callTerm callCtxBad exDom   -- call_move_with_ref_rejected
#guard !oracleOK closed (.seq callSumT (.read 15 3)) csCtx exDom   -- call_sum_read_rejected
#guard !oracleOK closed callTermIv cvSep exDom   -- call_undeclared_write_rejected
#guard !oracleOK closed callTermDis cvOver exDom   -- call_overlap_rejected
#guard !oracleOK closed callTermNoRd cvSep exDom   -- call_undeclared_read_rejected

/-! Callee bodies (`callBody_typed1`, `callBody_typed2`, `callBody_typedDis`, `callBody2_typedOK`,
`callSumBody_typed`): the body under its own row and calleeCtx. -/

#guard oracleOK (callRow (consumeVar callCtx 4) 10 11 (disRel 10 11 false) [(⟨10, []⟩, .int)] [⟨11, []⟩])
  callBody (calleeCtx (consumeVar callCtx 4) 7 8 9 10 11 .edit .edit .int .int .int) exDom
#guard oracleOK (callRow (consumeVar callΓ1 12) 10 11 (disRel 10 11 false) [(⟨10, []⟩, .int)] [⟨11, []⟩])
  callBody (calleeCtx (consumeVar callΓ1 12) 7 8 9 10 11 .edit .edit .int .int .int) exDom
#guard oracleOK (callRow (consumeVar cvSep 4) 10 11 (disRel 10 11 true) [(⟨10, []⟩, .int)] [⟨11, []⟩])
  callBody (calleeCtx (consumeVar cvSep 4) 7 8 9 10 11 .edit .edit .int .int .int) exDom
#guard oracleOK (callRow (consumeVar cvSep 4) 10 11 (disRel 10 11 false)
    [(⟨10, []⟩, .int), (⟨11, []⟩, .int)] [⟨10, []⟩])
  callBody2 (calleeCtx (consumeVar cvSep 4) 7 8 9 10 11 .edit .edit .int .int .int) exDom
#guard oracleOK (callRow (consumeVar csCtx 4) 30 31 (disRel 30 31 false) [(⟨30, []⟩, .sum .int .int)] [])
  callSumBody (calleeCtx (consumeVar csCtx 4) 20 21 22 30 31 .edit .edit (.sum .int .int) .int
    (.sum .int .int)) exDom

theorem call_move_oracle_rejects :
    ∀ r, run closed callTerm (enc callCtxBad exDom) ≠ .ok r :=
  oracle_reject_of closed_keeps (unbound_of_ge dom_callCtxBad_ge) call_move_with_ref_rejected

theorem call_sum_read_oracle_rejects :
    ∀ r, run closed (.seq callSumT (.read 15 3)) (enc csCtx exDom) ≠ .ok r :=
  oracle_reject_of closed_keeps (unbound_of_ge dom_csCtx_ge) call_sum_read_rejected

theorem call_undeclared_write_oracle_rejects :
    ∀ r, run closed callTermIv (enc cvSep exDom) ≠ .ok r :=
  oracle_reject_of closed_keeps (unbound_of_ge dom_cvSep_ge) call_undeclared_write_rejected

theorem call_overlap_oracle_rejects :
    ∀ r, run closed callTermDis (enc cvOver exDom) ≠ .ok r :=
  oracle_reject_of closed_keeps (unbound_of_ge dom_cvOver_ge) call_overlap_rejected

theorem call_undeclared_read_oracle_rejects :
    ∀ r, run closed callTermNoRd (enc cvSep exDom) ≠ .ok r :=
  oracle_reject_of closed_keeps (unbound_of_ge dom_cvSep_ge) call_undeclared_read_rejected

/-! ### MatchRef examples (`MatchRef.lean`) -/

#guard oracleOK closed (.seq (.borrow 1 .edit ⟨0, []⟩)
  (.matchRef 1 2 (.seq (.lit 3 5) (.seq (.assign 2 3) (.read 4 2)))
    (.seq (.lit 3 6) (.seq (.assign 2 3) (.read 4 2))))) exCtxSum exDom   -- matchRef_typecheck
#guard oracleOK closed (.seq (.borrow 1 .edit ⟨0, []⟩)
  (.matchRef 1 2 (.assign 1 5) (.assign 1 5))) exCtxSum2 exDom   -- matchRef_scrutinee_write_control
#guard !oracleOK closed (.seq (.borrow 1 .edit ⟨0, []⟩)
  (.matchRef 1 2 (.seq (.assign 1 5) (.read 4 2)) (.seq (.assign 1 5) (.read 4 2)))) exCtxSum2 exDom
  -- matchRef_scrutinee_write_kills_payload
#guard oracleOK closed (.seq (.borrow 1 .edit ⟨0, [.fst]⟩)
  (.seq (.borrow 4 .edit ⟨0, []⟩) (.matchRef 1 2 (.assign 4 5) (.assign 4 5)))) exCtxPair exDom
  -- matchRef_pair_overwrite_control
#guard !oracleOK closed (.seq (.borrow 1 .edit ⟨0, [.fst]⟩)
  (.seq (.borrow 4 .edit ⟨0, []⟩)
    (.matchRef 1 2 (.seq (.assign 4 5) (.read 6 2)) (.seq (.assign 4 5) (.read 6 2))))) exCtxPair exDom
  -- matchRef_pair_overwrite_kills_payload
#guard oracleOK closed (.seq (.borrow 1 .edit ⟨0, []⟩)
  (.matchRef 1 2 (.drop 0) (.drop 0))) exCtxSum exDom   -- matchRef_drop_root_control
#guard !oracleOK closed (.seq (.borrow 1 .edit ⟨0, []⟩)
  (.matchRef 1 2 (.seq (.drop 0) (.read 4 2)) (.seq (.drop 0) (.read 4 2)))) exCtxSum exDom
  -- matchRef_drop_root_kills_payload
#guard oracleOK closed (.seq (.borrow 1 .edit ⟨0, []⟩)
  (.matchRef 1 2 (.move 3 0) (.move 3 0))) exCtxSum exDom   -- matchRef_move_root_control
#guard !oracleOK closed (.seq (.borrow 1 .edit ⟨0, []⟩)
  (.matchRef 1 2 (.seq (.move 3 0) (.read 4 2)) (.seq (.move 3 0) (.read 4 2)))) exCtxSum exDom
  -- matchRef_move_root_kills_payload

/-! ### Reborrow examples (`Reborrow.lean`) -/

#guard oracleOK closed (.matchRef 1 3 (.seq (.reborrow 4 3 .fst) (.seq (.read 5 4) (.assign 1 2)))
  (.seq (.reborrow 4 3 .fst) (.seq (.read 5 4) (.assign 1 2)))) exCtxRb exDom   -- reborrow_typecheck
#guard oracleOK closed (.matchRef 1 3 (.seq (.reborrow 4 3 .fst) (.assign 1 2))
  (.seq (.reborrow 4 3 .fst) (.assign 1 2))) exCtxRb exDom   -- reborrow_control_typecheck
#guard !oracleOK closed (.matchRef 1 3 (.seq (.reborrow 4 3 .fst) (.seq (.assign 1 2) (.read 5 4)))
  (.seq (.reborrow 4 3 .fst) (.seq (.assign 1 2) (.read 5 4)))) exCtxRb exDom
  -- reborrow_read_after_overwrite_rejected

/-! ### Join examples (`Join.lean`) -/

#guard oracleOK closed (.matchRef 1 3 jArm jArm) jCtx exDom   -- join_inner_read_accepted
#guard oracleOK closed (.matchRef 1 3 jArmR jArmR) jCtx exDom   -- join_read_inside_accepted
#guard oracleOK closed (.seq (.matchRef 1 3 jArm jArm) (.read 8 5)) jCtx exDom   -- join_read_after_accepted
#guard !oracleOK closed (.matchRef 1 3 (.drop 7) .skip) jCtx exDom   -- join_owner_one_arm_rejected
#guard oracleOK closed (.matchRef 1 3 (.drop 7) (.drop 7)) jCtx exDom   -- join_owner_both_arms_accepted

/-! ### Origins examples (`Origins.lean`) -/

#guard oracleOK closed oProg oa exDom   -- origins_accepted
#guard oracleOK closed oProgC oa exDom   -- origins_control_accepted
#guard !oracleOK closed oProgB oa exDom   -- origins_write_a_rejected
#guard oracleOK closed (.seq cCall (.read 11 8)) cCtx exDom   -- c_accepted
#guard oracleOK closed (.seq cCall cCtl) cCtx exDom   -- c_control_accepted
#guard !oracleOK closed (.seq cCall cWrA) cCtx exDom   -- c_reject_a
#guard !oracleOK closed (.seq cCall cWrB) cCtx exDom   -- c_reject_b

/-! ### Return examples (`Return.lean`) -/

#guard oracleOK closed getTerm retCtx exDom   -- getTerm_typed
#guard oracleOK closed ctrlCall retCtx exDom   -- ctrl_return_accepted
#guard !oracleOK closed localCall retCtx exDom   -- local_return_rejected
#guard !oracleOK closed ownedCall retCtx exDom   -- owned_param_return_rejected
#guard oracleOK closed chainTerm retCtx exDom   -- chain_typed
#guard oracleOK closed sumCallBad sumCtx exDom   -- match_bad_accepted
#guard oracleOK closed sumCallGood sumCtx exDom   -- match_good_accepted
#guard oracleOK getRow getBody getCtx exDom   -- getBody_typed
#guard oracleOK getRow ctrlBody getCtx exDom   -- ctrl_body_typed
#guard oracleOK idRow idBody idCtx exDom   -- id_body_typed
#guard oracleOK sumRow matchBad sumGetCtx exDom   -- bad_body
#guard oracleOK sumRow matchGood sumGetCtx exDom   -- good_body

/-! ### ReturnPayload examples (`ReturnPayload.lean`) -/

#guard oracleOK closed plGetCall plC4 exDom   -- plCall1_typed
#guard oracleOK closed plGetCall plC4R exDom   -- plCall2_typed
#guard oracleOK closed (.matchRef 1 4 plArmCtl plArmCtl) plCtx exDom   -- pl_overwrite_control_accepted

/-! ### CallNested examples (`CallNested.lean`) -/

#guard oracleOK closed (outerTerm true) nestCtx exDom   -- nested_declared_disjoint_accepted
#guard !oracleOK closed (outerTerm false) nestCtx exDom   -- nested_undeclared_disjoint_rejected
#guard oracleOK (callRow (consumeVar gOuter 22) 50 51 (disRel 50 51 true) declInner.W declInner.Rd)
  innerBody gInnerCallee exDom   -- innerBody_typed
#guard oracleOK (callRow (consumeVar nestCtx 4) 30 31 (disRel 30 31 true) [(⟨30, []⟩, .int)] [⟨31, []⟩])
  innerCall gOuter exDom   -- innerCall_typed

/-! ### FrameCall examples (`FrameCall.lean`) -/

#guard oracleOK (Row.allow (killA isAbsEx disNone)) exBody exFrCtx exDom   -- exBody_typed
#guard !oracleOK noWrite10 (.seq (.lit 4 3) (.seq (.assign 1 4) (.read 5 2))) exFrCtx exDom
  -- exWriteOutside_rejected
#guard oracleOK noWrite10 (.seq (.lit 4 3) (.seq (.assign 2 4) (.read 5 2))) exFrCtx exDom
  -- exWriteOutside_control

end Iona.Oracle
