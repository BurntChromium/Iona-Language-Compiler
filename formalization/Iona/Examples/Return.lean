import Iona.Examples.CallNested

/-!
Returned references (P1b). A call may return a reference: the callee's result is bound to the
caller's `dst` as a reference whose path is the caller's argument path, rebased by `argPath`. The
returned reference must point into a parameter, and the callee may own nothing at its end.

A match joins its arms (`Below`). A reference that the arms make to different origins is kept by
the join with all of them, so a callee may return a reference that depends on the arm taken: the
caller's reference is to either argument. The examples here return plain references (fields,
whole parameters) and references to either of two parameters.

Each rejection has a control that differs only in the offending part.
-/

namespace Iona

/-- Caller context: record reference 1 (to owned record 2), reference 3 (to owned int 5), owned
argument 4. -/
def retCtx : Ctx :=
  setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] (.prod .int .int))))
    2 (some (.owned (.prod .int .int)))) 3 (some (.ref .edit [⟨5, []⟩] .int)))
    4 (some (.owned .int))) 5 (some (.owned .int))

/-- Caller store: the record 2 holds (5, 6). -/
def retσ : Store := fun z =>
  if z = 2 then some (.pair (.int 5) (.int 6)) else if z = 4 then some (.int 0)
  else if z = 5 then some (.int 0) else none

/-- Caller refenv: references 1 and 3. -/
def retR : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨2, []⟩) else if z = 3 then some (.edit, ⟨5, []⟩) else none

/-- No declared writes or reads. -/
def declGet : Decl := ⟨[], [], false⟩

/-- The getter: drop the owned parameter 9, then return a reference to the first field of the
record behind reference parameter 7 (rooted at 30). -/
def getBody : Cmd := .seq (.drop 9) (.reborrow 6 7 .fst)

/-- The getter called on record 2, and the caller reads the returned field through 8. -/
def getCall : Cmd := .call 7 13 1 3 9 4 6 8 30 31 declGet getBody
def getTerm : Cmd := .seq getCall (.read 10 8)

/-- The callee context and row of the getter. -/
def getCtx : Ctx := calleeCtx (consumeVar retCtx 4) 7 13 9 30 31 .edit .edit (.prod .int .int) .int .int
def getRow : Row := callRow (consumeVar retCtx 4) 30 31 (disRel 30 31 false) [] []

theorem getBody_typed : ∃ Δ, HasCmd getRow getCtx getBody Δ :=
  ⟨_, .seq (.drop (x := 9) (τ := .int) (by decide))
    (.reborrow (r := 6) (s := 7) (m := .edit) (P := [⟨30, []⟩]) (a := .int) (b := .int)
      (τ := .int) .fst (by decide) (by decide) (by decide))⟩

/-- The getter's output: the reference 6 to the first field of 30, and no owned entry. -/
theorem getBody_out {Δ : Ctx} (h : HasCmd getRow getCtx getBody Δ) :
    Δ 6 = some (.ref .edit [⟨30, [.fst]⟩] .int) ∧ ∀ x τ, Δ x ≠ some (.owned τ) := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | @drop E Γ x τ hx =>
      cases h2 with
      | @reborrow E' Γ' r s m p a b τ' step hr hs hat =>
        have e7 : consumeVar getCtx 9 7 = some (.ref .edit [⟨30, []⟩] (.prod .int .int)) := by
          decide
        obtain ⟨rfl, rfl, hab⟩ := Entry.ref.inj (Option.some.inj (e7.symm.trans hs))
        obtain ⟨rfl, rfl⟩ := Ty.prod.inj hab
        have hτ : τ' = .int := Option.some.inj (hat.symm.trans (by decide))
        subst hτ
        refine ⟨setC_self _ _ _, fun x τ'' hx' => ?_⟩
        by_cases hx6 : x = 6
        · subst hx6
          rw [setC_self] at hx'
          cases hx'
        · rw [setC_ne _ _ hx6] at hx'
          have h9 := consumeVar_owned hx'
          exact h9.1 (calleeCtx_owned (consumeVar retCtx 4) 7 13 9 30 31 .edit .edit
            (.prod .int .int) .int .int x τ'' h9.2)

/-- The getter, as a call of the caller: its result is the reference into the record's first field,
which the caller reads. -/
theorem getTerm_typed : ∃ Γ', HasCmd closed retCtx getTerm Γ' := by
  obtain ⟨Δ, hB⟩ := getBody_typed
  obtain ⟨h6, hno⟩ := getBody_out hB
  exact ⟨_, .seq (.call (E := closed) (Γ := retCtx) (a₁ := 7) (a₂ := 13) (r₁ := 1) (r₂ := 3)
    (xp := 9) (xa := 4) (out := 6) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declGet)
    (body := getBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨5, []⟩])
    (t₁ := .prod .int .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.ref h6
      (by intro q hq; rw [List.mem_singleton] at hq; subst hq; exact Or.inl rfl) hno (by decide)))
    (.read (x := 10) (r := 8) (m := .edit) (P := [⟨2, [.fst]⟩]) (τ := .int) (by decide) (by decide)
      .int)⟩

/-- Getter check: the caller reads the first field of record 2, which is 5. -/
theorem getTerm_value : (eval retσ retR getTerm).map (fun p => p.1 10) = some (some (.int 5)) := by
  rfl

/-- Owned entries of the getter's context after `drop 9` and a write of a non-owned entry at 6. -/
theorem noown_getter {v : Entry} (hv : ∀ τ, v ≠ .owned τ) (x : Var) (τ : Ty) :
    setC (consumeVar getCtx 9) 6 (some v) x ≠ some (.owned τ) := by
  intro hx'
  by_cases hx6 : x = 6
  · subst hx6
    rw [setC_self] at hx'
    exact hv τ (Option.some.inj hx')
  · rw [setC_ne _ _ hx6] at hx'
    have h9 := consumeVar_owned hx'
    exact h9.1 (calleeCtx_owned (consumeVar retCtx 4) 7 13 9 30 31 .edit .edit (.prod .int .int)
      .int .int x τ h9.2)

/-- A body that writes the reference 6 to the record parameter 7 after dropping 9 returns a
reference into the record, and owns nothing. -/
def ctrlBody : Cmd := .seq (.drop 9) (.refcopy 6 7)
def ctrlCall : Cmd := .call 7 13 1 3 9 4 6 8 30 31 declGet ctrlBody

theorem ctrl_body_typed : ∃ Δ, HasCmd getRow getCtx ctrlBody Δ :=
  ⟨_, .seq (.drop (x := 9) (τ := .int) (by decide))
    (.refcopy (r := 6) (s := 7) (m := .edit) (P := [⟨30, []⟩]) (τ := .prod .int .int)
      (by decide) (by decide))⟩

theorem ctrl_body_out {Δ : Ctx} (h : HasCmd getRow getCtx ctrlBody Δ) :
    Δ 6 = some (.ref .edit [⟨30, []⟩] (.prod .int .int)) ∧ ∀ x τ, Δ x ≠ some (.owned τ) := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | @drop E Γ x τ hx =>
      cases h2 with
      | @refcopy E' Γ' r s m p τ' hr hs =>
        have e7 : consumeVar getCtx 9 7 = some (.ref .edit [⟨30, []⟩] (.prod .int .int)) := by
          decide
        obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj (e7.symm.trans hs))
        exact ⟨setC_self _ _ _, fun x τ'' => noown_getter (by intro τ h; cases h) x τ''⟩

/-- Control: the same call, returning a reference to the parameter 7 rather than to a local, is
accepted. -/
theorem ctrl_return_accepted : ∃ Γ', HasCmd closed retCtx ctrlCall Γ' := by
  obtain ⟨Δ, hB⟩ := ctrl_body_typed
  obtain ⟨h6, hno⟩ := ctrl_body_out hB
  exact ⟨_, .call (E := closed) (Γ := retCtx) (a₁ := 7) (a₂ := 13) (r₁ := 1) (r₂ := 3)
    (xp := 9) (xa := 4) (out := 6) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declGet)
    (body := ctrlBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨5, []⟩])
    (t₁ := .prod .int .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.ref h6
      (by intro q hq; rw [List.mem_singleton] at hq; subst hq; exact Or.inl rfl) hno (by decide))⟩

/-- Rejected: the callee returns a reference to its own owned local 10, not to a parameter. -/
def localBody : Cmd := .seq (.drop 9) (.seq (.lit 10 5) (.borrow 6 .edit ⟨10, []⟩))
def localCall : Cmd := .call 7 13 1 3 9 4 6 8 30 31 declGet localBody

theorem local_return_rejected : ¬ ∃ Γ', HasCmd closed retCtx localCall Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | call _ _ _ _ _ _ _ _ hbody hret =>
    cases hbody with
    | seq h1 h2 =>
      cases h2 with
      | seq h3 h4 =>
        cases h4 with
        | @borrow E Γ r m p τ₀ τ hr hp hat hpl =>
          cases hret with
          | @owned tr h1' _ _ =>
            rw [setC_self] at h1'
            cases h1'
          | @ref m' q t h1' hroot _ _ =>
            rw [setC_self] at h1'
            obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj h1')
            exact absurd hroot (by decide)

/-- Rejected: the callee returns a reference to its owned parameter 9, which is not a parameter
reference. -/
def ownedBody : Cmd := .borrow 6 .edit ⟨9, []⟩
def ownedCall : Cmd := .call 7 13 1 3 9 4 6 8 30 31 declGet ownedBody

theorem owned_param_return_rejected : ¬ ∃ Γ', HasCmd closed retCtx ownedCall Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | call _ _ _ _ _ _ _ _ hbody hret =>
    cases hbody with
    | @borrow E Γ r m p τ₀ τ hr hp hat hpl =>
      cases hret with
      | @owned tr h1' _ _ =>
        rw [setC_self] at h1'
        cases h1'
      | @ref m' q t h1' hroot _ _ =>
        rw [setC_self] at h1'
        obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj h1')
        exact absurd hroot (by decide)

/-- Chained: the getter's reference 8 is passed as the reference argument of a second call, which
returns it again; the caller reads through the result, which is 5. -/
def retΓ1 : Ctx := setC (killAll closed.kill [] (consumeVar retCtx 4)) 8
  (some (.ref .edit [⟨2, [.fst]⟩] .int))
def retΓ2 : Ctx := setC retΓ1 11 (some (.owned .int))
def idCtx : Ctx := calleeCtx (consumeVar retΓ2 11) 20 21 22 30 31 .edit .edit .int .int .int
def idRow : Row := callRow (consumeVar retΓ2 11) 30 31 (disRel 30 31 false) [] []
def declId : Decl := ⟨[], [], false⟩
def idBody : Cmd := .seq (.drop 22) (.refcopy 23 20)
def idCall : Cmd := .call 20 21 8 3 22 11 23 12 30 31 declId idBody
def chainTerm : Cmd := .seq getCall (.seq (.lit 11 0) (.seq idCall (.read 13 12)))

theorem id_body_typed : ∃ Δ, HasCmd idRow idCtx idBody Δ :=
  ⟨_, .seq (.drop (x := 22) (τ := .int) (by decide))
    (.refcopy (r := 23) (s := 20) (m := .edit) (P := [⟨30, []⟩]) (τ := .int) (by decide) (by decide))⟩

theorem id_out {Δ : Ctx} (h : HasCmd idRow idCtx idBody Δ) :
    Δ 23 = some (.ref .edit [⟨30, []⟩] .int) ∧ ∀ x τ, Δ x ≠ some (.owned τ) := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | @drop E Γ x τ hx =>
      cases h2 with
      | @refcopy E' Γ' r s m p τ' hr hs =>
        have e20 : consumeVar idCtx 22 20 = some (.ref .edit [⟨30, []⟩] .int) := by decide
        obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj (e20.symm.trans hs))
        refine ⟨setC_self _ _ _, fun x τ'' hx' => ?_⟩
        by_cases hx23 : x = 23
        · subst hx23
          rw [setC_self] at hx'
          cases hx'
        · rw [setC_ne _ _ hx23] at hx'
          have h22 := consumeVar_owned hx'
          exact h22.1 (calleeCtx_owned (consumeVar retΓ2 11) 20 21 22 30 31 .edit .edit .int .int
            .int x τ'' h22.2)

theorem chain_typed : ∃ Γ', HasCmd closed retCtx chainTerm Γ' := by
  obtain ⟨Δ, hB⟩ := getBody_typed
  obtain ⟨h6, hno⟩ := getBody_out hB
  obtain ⟨Δ2, hB2⟩ := id_body_typed
  obtain ⟨h23, hno2⟩ := id_out hB2
  exact ⟨_, .seq (.call (E := closed) (Γ := retCtx) (a₁ := 7) (a₂ := 13) (r₁ := 1) (r₂ := 3)
    (xp := 9) (xa := 4) (out := 6) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declGet)
    (body := getBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨5, []⟩])
    (t₁ := .prod .int .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.ref h6
      (by intro q hq; rw [List.mem_singleton] at hq; subst hq; exact Or.inl rfl) hno (by decide)))
    (.seq (.lit (x := 11) (n := 0) (by decide))
      (.seq (.call (E := closed) (Γ := retΓ2) (a₁ := 20) (a₂ := 21) (r₁ := 8) (r₂ := 3)
        (xp := 22) (xa := 11) (out := 23) (dst := 12) (ρ₁ := 30) (ρ₂ := 31) (decl := declId)
        (body := idBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, [.fst]⟩]) (P₂ := [⟨5, []⟩])
        (t₁ := .int) (t₂ := .int) (t := .int)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (fun h => absurd h (by decide)) hB2 (RetBind.ref h23
      (by intro q hq; rw [List.mem_singleton] at hq; subst hq; exact Or.inl rfl) hno2 (by decide)))
        (.read (x := 13) (r := 12) (m := .edit) (P := [⟨2, [.fst]⟩]) (τ := .int) (by decide)
          (by decide) .int)))⟩

theorem chain_value : (eval retσ retR chainTerm).map (fun p => p.1 13) = some (some (.int 5)) := by
  rfl

/-- The matched sum: a `matchRef` on parameter 7 whose two arms both return a reference to the
sum parameter 7. -/
def sumCtx : Ctx :=
  setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] (.sum .int .int))))
    2 (some (.owned (.sum .int .int)))) 3 (some (.ref .edit [⟨2, []⟩] (.sum .int .int))))
    4 (some (.owned .int))
def declSumRd : Decl := ⟨[], [⟨30, []⟩], false⟩
def sumGetCtx : Ctx := calleeCtx (consumeVar sumCtx 4) 7 13 10 30 31 .edit .edit (.sum .int .int)
  (.sum .int .int) .int
def sumRow : Row := callRow (consumeVar sumCtx 4) 30 31 (disRel 30 31 false) [] [⟨30, []⟩]
def sumMid : Ctx := consumeVar sumGetCtx 10

/-- Accepted: the arms return references into different parameters (7 in one, 13 in the other).
The join keeps both origins of the result slot 6, so the callee returns a reference to either
parameter, and the caller's result is a reference to the argument it was made from. Before the
join kept origin sets this was rejected, since the join ended slot 6. -/
def matchBad : Cmd := .seq (.drop 10) (.matchRef 7 11 (.refcopy 6 7) (.refcopy 6 13))

/-- Control: both arms return parameter 7, so the join keeps the reference at 6. -/
def matchGood : Cmd := .seq (.drop 10) (.matchRef 7 11 (.refcopy 6 7) (.refcopy 6 7))

def sumCallBad : Cmd := .call 7 13 1 3 10 4 6 8 30 31 declSumRd matchBad
def sumCallGood : Cmd := .call 7 13 1 3 10 4 6 8 30 31 declSumRd matchGood

/-- The first arm's output: slot 6 is the reference to parameter 30. -/
def badArm1 : Ctx :=
  setC (setC sumMid 11 (some (.ref .edit [((⟨30, []⟩ : Path).ext .inl)] .int))) 6
    (some (.ref .edit [⟨30, []⟩] (.sum .int .int)))

/-- The second arm's output: slot 6 is the reference to parameter 31. -/
def badArm2 : Ctx :=
  setC (setC sumMid 11 (some (.ref .edit [((⟨30, []⟩ : Path).ext .inr)] .int))) 6
    (some (.ref .edit [⟨31, []⟩] (.sum .int .int)))

/-- The joined result: slot 6 is a reference to either parameter, and slot 11 is ended. -/
def badΔ : Ctx :=
  setC (setC sumMid 6 (some (.ref .edit [⟨30, []⟩, ⟨31, []⟩] (.sum .int .int)))) 11 (some .gone)

theorem bad_join : ∀ x, x ≠ 11 → BelowE (badΔ x) (badArm1 x) ∧ BelowE (badΔ x) (badArm2 x) := by
  intro x hx
  by_cases h6 : x = 6
  · subst h6
    exact ⟨Or.inr (Or.inr ⟨.edit, [⟨30, []⟩, ⟨31, []⟩], [⟨30, []⟩], .sum .int .int,
        by decide, by decide, by decide⟩),
      Or.inr (Or.inr ⟨.edit, [⟨30, []⟩, ⟨31, []⟩], [⟨31, []⟩], .sum .int .int,
        by decide, by decide, by decide⟩)⟩
  · have e1 : badΔ x = badArm1 x := by simp [badΔ, badArm1, setC, h6, hx]
    have e2 : badΔ x = badArm2 x := by simp [badΔ, badArm2, setC, h6, hx]
    exact ⟨by rw [e1]; exact Or.inl rfl, by rw [e2]; exact Or.inl rfl⟩

theorem bad_body : HasCmd sumRow sumGetCtx matchBad badΔ :=
  .seq (.drop (x := 10) (τ := .int) (by decide))
    (matchRef_intro (E := sumRow)
      (fun w tw Δ z => killA_or (fun z => decide (z = 30 ∨ z = 31)) (disRel 30 31 false) w tw Δ z)
      (Γ₁ := badArm1) (Γ₂ := badArm2) (r := 7) (y := 11) (m := .edit) (P := [⟨30, []⟩])
      (a := .int) (b := .int) (by decide) (by decide)
      (.refcopy (r := 6) (s := 7) (m := .edit) (P := [⟨30, []⟩]) (τ := .sum .int .int)
        (by decide) (by decide))
      (.refcopy (r := 6) (s := 13) (m := .edit) (P := [⟨31, []⟩]) (τ := .sum .int .int)
        (by decide) (by decide))
      bad_join (by decide) (by decide))

theorem bad_noown : ∀ x τ, badΔ x ≠ some (.owned τ) := by
  intro x τ hx'
  unfold badΔ at hx'
  by_cases hx11 : x = 11
  · subst hx11
    rw [setC_self] at hx'
    cases hx'
  · rw [setC_ne _ _ hx11] at hx'
    by_cases hx6 : x = 6
    · subst hx6
      rw [setC_self] at hx'
      cases hx'
    · rw [setC_ne _ _ hx6] at hx'
      have h10 := consumeVar_owned hx'
      exact h10.1 (calleeCtx_owned (consumeVar sumCtx 4) 7 13 10 30 31 .edit .edit
        (.sum .int .int) (.sum .int .int) .int x τ h10.2)

/-- Accepted: the callee returns a reference to either argument, and the caller's result is a
reference to the argument's origin in each case. Before the join kept origin sets this was
rejected. -/
theorem match_bad_accepted : ∃ Γ', HasCmd closed sumCtx sumCallBad Γ' := by
  have h6 : badΔ 6 = some (.ref .edit [⟨30, []⟩, ⟨31, []⟩] (.sum .int .int)) := by decide
  exact ⟨_, .call (E := closed) (Γ := sumCtx) (a₁ := 7) (a₂ := 13) (r₁ := 1) (r₂ := 3)
    (xp := 10) (xa := 4) (out := 6) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declSumRd)
    (body := matchBad) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨2, []⟩])
    (t₁ := .sum .int .int) (t₂ := .sum .int .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) bad_body
    (RetBind.ref h6 (by decide) bad_noown (by decide))⟩

/-- The good control's output: the arms' common context with `11` ended. -/
def goodΔ : Ctx :=
  setC (setC (setC sumMid 11 (some (.ref .edit [((⟨30, []⟩ : Path).ext .inl)] .int)))
    6 (some (.ref .edit [⟨30, []⟩] (.sum .int .int)))) 11 (some .gone)

theorem good_body : HasCmd sumRow sumGetCtx matchGood goodΔ :=
  .seq (.drop (x := 10) (τ := .int) (by decide))
    (matchRef_eq (E := sumRow)
      (fun w tw Δ z => killA_or (fun z => decide (z = 30 ∨ z = 31)) (disRel 30 31 false) w tw Δ z)
      (r := 7) (y := 11)
      (m := .edit) (P := [⟨30, []⟩]) (a := .int) (b := .int) (by decide) (by decide)
      (.refcopy (r := 6) (s := 7) (m := .edit) (P := [⟨30, []⟩]) (τ := .sum .int .int)
        (by decide) (by decide))
      (.refcopy (r := 6) (s := 7) (m := .edit) (P := [⟨30, []⟩]) (τ := .sum .int .int)
        (by decide) (by decide))
      (by funext z; by_cases hz : z = 11 <;> simp [setC, sumMid, hz]) (by decide))

theorem good_noown : ∀ x τ, goodΔ x ≠ some (.owned τ) := by
  intro x τ hx'
  unfold goodΔ at hx'
  by_cases hx11 : x = 11
  · subst hx11
    rw [setC_self] at hx'
    cases hx'
  · rw [setC_ne _ _ hx11] at hx'
    by_cases hx6 : x = 6
    · subst hx6
      rw [setC_self] at hx'
      cases hx'
    · rw [setC_ne _ _ hx6, setC_ne _ _ hx11] at hx'
      have h10 := consumeVar_owned hx'
      exact h10.1 (calleeCtx_owned (consumeVar sumCtx 4) 7 13 10 30 31 .edit .edit
        (.sum .int .int) (.sum .int .int) .int x τ h10.2)

theorem match_good_accepted : ∃ Γ', HasCmd closed sumCtx sumCallGood Γ' := by
  have h6 : goodΔ 6 = some (.ref .edit [⟨30, []⟩] (.sum .int .int)) := by decide
  exact ⟨_, .call (E := closed) (Γ := sumCtx) (a₁ := 7) (a₂ := 13) (r₁ := 1) (r₂ := 3)
    (xp := 10) (xa := 4) (out := 6) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declSumRd)
    (body := matchGood) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨2, []⟩])
    (t₁ := .sum .int .int) (t₂ := .sum .int .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) good_body
    (RetBind.ref h6
      (by intro q hq; rw [List.mem_singleton] at hq; subst hq; exact Or.inl rfl) good_noown (by decide))⟩

end Iona
