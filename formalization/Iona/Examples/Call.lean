import Iona.Core.Soundness

/-!
Call examples. The callee body `callBody` is checked under the call's row, with its parameters
bound as in `calleeCtx`. The body is inline, so a call is not recursive: the callee is a syntactic
subterm of the call. The positive examples are two parameters that alias one caller place, and a
second call of the same body. The rejected example is a call that moves an argument while a
reference into it is passed; it is paired with a control that differs only in that reference.
`eval_sound` is applied to the first call.

Design point, checked below: the callee's write set `W`, read set `Rd` and disjointness `dis'` are
implicit indices of `HasCmd.call`, chosen by the derivation, not part of the syntax. So a body that
writes outside what one derivation declares is accepted with a larger declaration. Soundness is
unaffected, since kills and checks are computed from the chosen declaration, but a declared
signature would have to be added to `Cmd.call` for the declaration to be checked.
-/

namespace Iona

/-- Caller context: owned ints at 2, 4 and 12; edit references 1 and 3 to slot 2. Slot 4 is the
argument moved into the callee, slot 12 the argument of the second call. -/
def callCtx : Ctx :=
  setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit ⟨2, []⟩ .int)))
    2 (some (.owned .int))) 3 (some (.ref .edit ⟨2, []⟩ .int))) 4 (some (.owned .int)))
    12 (some (.owned .int))

/-- Caller store: slot 2 holds 0, the argument in slot 4 holds 3. -/
def callσ0 : Store :=
  fun z => if z = 2 then some (.int 0) else if z = 4 then some (.int 3) else none

/-- Caller refenv: references 1 and 3 are edit references to slot 2. -/
def callR0 : RefEnv := fun z => if z = 1 ∨ z = 3 then some (.edit, ⟨2, []⟩) else none

/-- The callee body: write the parameter 9 through 7, which is rooted at 10, then read 8, rooted at
11, into the result 5. -/
def callBody : Cmd := .seq (.assign 7 9) (.read 5 8)

/-- The call of `callBody` with references 1 and 3 (both into slot 2), argument 4, result 5 and
destination 6. Parameters 7 and 8 and the abstract roots 10 and 11 are local to the callee. -/
def callTerm : Cmd := .call 7 8 1 3 9 4 5 6 10 11 callBody

/-- The context after the first call: the result is in 6; references 1 and 3 are untouched. -/
def callΓ1 : Ctx :=
  setC (killAll closed.kill [(argPath 10 ⟨2, []⟩ ⟨2, []⟩ ⟨10, []⟩, .int)] (consumeVar callCtx 4))
    6 (some (.owned .int))

/-- A kill leaves an owned entry owned: it only changes references. -/
theorem killA_owned {isAbs : Var → Bool} {dis : Var → Var → Bool} {w : Path} {tw : Ty} {Γ : Ctx}
    {z : Var} {τ : Ty} (h : killA isAbs dis w tw Γ z = some (.owned τ)) :
    Γ z = some (.owned τ) := by
  unfold killA at h
  generalize Γ z = e at h ⊢
  cases e with
  | none => cases h
  | some en =>
    cases en with
    | owned s => exact h
    | ref m q t => dsimp only at h; split at h <;> simp at h
    | gone => cases h

/-- The kill of a callee row leaves an owned entry owned. -/
theorem callRow_kill_owned {Γc : Ctx} {ρ₁ ρ₂ : Var} {dis : Var → Var → Bool} {W : List (Path × Ty)}
    {Rd : List Path} {w : Path} {tw : Ty} {Γ : Ctx} {z : Var} {τ : Ty}
    (h : (callRow Γc ρ₁ ρ₂ dis W Rd).kill w tw Γ z = some (.owned τ)) :
    Γ z = some (.owned τ) := by
  change killA (fun z => decide (z = ρ₁ ∨ z = ρ₂)) dis w tw Γ z = some (.owned τ) at h
  exact killA_owned h

/-- Consuming a variable leaves an owned entry owned, except the consumed variable itself. -/
theorem consumeVar_owned {Γ : Ctx} {y z : Var} {τ : Ty}
    (h : consumeVar Γ y z = some (.owned τ)) : z ≠ y ∧ Γ z = some (.owned τ) := by
  by_cases hz : z = y
  · rw [hz, consumeVar_self] at h
    cases h
  · refine ⟨hz, ?_⟩
    have h' : killC ⟨y, []⟩ (setC Γ y (some .gone)) z = some (.owned τ) := h
    unfold killC at h'
    rw [setC_ne _ _ hz] at h'
    generalize Γ z = e at h' ⊢
    cases e with
    | none => cases h'
    | some en =>
      cases en with
      | owned s => exact h'
      | ref m q t => dsimp only at h'; split at h' <;> simp at h'
      | gone => cases h'

/-- The only owned entry the callee context creates is its owned parameter. -/
theorem calleeCtx_owned (Γc : Ctx) (a₁ a₂ xp ρ₁ ρ₂ : Var) (m₁ m₂ : Mode) (t₁ t₂ t : Ty)
    (z : Var) (τ : Ty) (h : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t z = some (.owned τ)) :
    z = xp := by
  unfold calleeCtx at h
  by_cases h1 : z = a₁
  · rw [if_pos h1] at h
    cases h
  rw [if_neg h1] at h
  by_cases h2 : z = a₂
  · rw [if_pos h2] at h
    cases h
  rw [if_neg h2] at h
  by_cases h3 : z = xp
  · exact h3
  rw [if_neg h3] at h
  by_cases h4 : z = ρ₁ ∨ z = ρ₂
  · rw [if_pos h4] at h
    cases h
  rw [if_neg h4] at h
  rcases hΓ : Γc z with _ | e
  · simp [hΓ] at h
  · simp [hΓ] at h

/-- A kill leaves a reference that it does not kill unchanged. -/
theorem killA_ref {isAbs : Var → Bool} {dis : Var → Var → Bool} {w : Path} {tw : Ty} {Γ : Ctx}
    {z : Var} {m : Mode} {q : Path} {t : Ty} (h : killA isAbs dis w tw Γ z = some (.ref m q t)) :
    Γ z = some (.ref m q t) := by
  unfold killA at h
  generalize Γ z = e at h ⊢
  cases e with
  | none => cases h
  | some en =>
    cases en with
    | owned s => cases h
    | gone => cases h
    | ref m' q' t' =>
      dsimp only at h
      split at h
      · simp at h
      · exact h

/-- The kill of a callee row leaves an unkilled reference unchanged. -/
theorem callRow_kill_ref {Γc : Ctx} {ρ₁ ρ₂ : Var} {dis : Var → Var → Bool} {W : List (Path × Ty)}
    {Rd : List Path} {w : Path} {tw : Ty} {Γ : Ctx} {z : Var} {m : Mode} {q : Path} {t : Ty}
    (h : (callRow Γc ρ₁ ρ₂ dis W Rd).kill w tw Γ z = some (.ref m q t)) :
    Γ z = some (.ref m q t) := by
  change killA (fun z => decide (z = ρ₁ ∨ z = ρ₂)) dis w tw Γ z = some (.ref m q t) at h
  exact killA_ref h

/-- Consuming a variable leaves a reference into another variable unchanged. -/
theorem consumeVar_ref_keep {Γ : Ctx} {y z : Var} {m : Mode} {q : Path} {t : Ty}
    (h : consumeVar Γ y z = some (.ref m q t)) : Γ z = some (.ref m q t) := by
  by_cases hz : z = y
  · rw [hz, consumeVar_self] at h
    cases h
  · have h' : killC ⟨y, []⟩ (setC Γ y (some .gone)) z = some (.ref m q t) := h
    unfold killC at h'
    rw [setC_ne _ _ hz] at h'
    generalize Γ z = e at h' ⊢
    cases e with
    | none => cases h'
    | some en =>
      cases en with
      | owned s => cases h'
      | gone => cases h'
      | ref m' q' t' =>
        dsimp only at h'
        split at h'
        · simp at h'
        · exact h'

/-- The body is well typed on the first call's callee context. -/
theorem callBody_typed1 : ∃ Δ, HasCmd
    (callRow (consumeVar callCtx 4) 10 11 (fun _ _ => false) [(⟨10, []⟩, .int)] [⟨11, []⟩])
    (calleeCtx (consumeVar callCtx 4) 7 8 9 10 11 .edit .edit .int .int .int) callBody Δ :=
  ⟨_, .seq (.assign (r := 7) (y := 9) (p := ⟨10, []⟩) (τ := .int) (by decide) (by decide)
      (by decide) (by decide))
    (.read (m := .edit) (p := ⟨11, []⟩) (τ := .int) (by decide) (by decide) .int (by decide))⟩

/-- The body is well typed on the second call's callee context. -/
theorem callBody_typed2 : ∃ Δ, HasCmd
    (callRow (consumeVar callΓ1 12) 10 11 (fun _ _ => false) [(⟨10, []⟩, .int)] [⟨11, []⟩])
    (calleeCtx (consumeVar callΓ1 12) 7 8 9 10 11 .edit .edit .int .int .int) callBody Δ :=
  ⟨_, .seq (.assign (r := 7) (y := 9) (p := ⟨10, []⟩) (τ := .int) (by decide) (by decide)
      (by decide) (by decide))
    (.read (m := .edit) (p := ⟨11, []⟩) (τ := .int) (by decide) (by decide) .int (by decide))⟩

/-- The body output: the result 5 is the only owned entry, whatever the callee context and row. -/
theorem callBody_out {Γc : Ctx} {dis : Var → Var → Bool} {Δ : Ctx}
    (h : HasCmd (callRow Γc 10 11 dis [(⟨10, []⟩, .int)] [⟨11, []⟩])
      (calleeCtx Γc 7 8 9 10 11 .edit .edit .int .int .int) callBody Δ) :
    Δ 5 = some (.owned .int) ∧ ∀ x τ, Δ x = some (.owned τ) → x = 5 := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | assign hr hy hc hw =>
      cases h2 with
      | @read E Γ x r m p τ hx hr2 hc2 hrd =>
        have h8 := consumeVar_ref_keep (callRow_kill_ref hr2)
        simp [calleeCtx] at h8
        obtain ⟨-, -, rfl⟩ := h8
        refine ⟨setC_self _ _ _, fun x τ hx' => ?_⟩
        by_cases hx5 : x = 5
        · exact hx5
        · exfalso
          rw [setC_ne _ _ hx5] at hx'
          have h4 := consumeVar_owned (callRow_kill_owned hx')
          exact h4.1 (calleeCtx_owned Γc 7 8 9 10 11 .edit .edit .int .int .int x τ h4.2)

/-- The first call typechecks, with the two parameters aliasing caller slot 2. -/
theorem call1_typed : HasCmd closed callCtx callTerm callΓ1 := by
  obtain ⟨Δ, hB⟩ := callBody_typed1
  obtain ⟨h5o, h5u⟩ := callBody_out hB
  exact .call (E := closed) (Γ := callCtx) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 3)
    (xp := 9) (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (body := callBody)
    (m₁ := .edit) (m₂ := .edit) (p₁ := ⟨2, []⟩) (p₂ := ⟨2, []⟩) (t₁ := .int)
    (t₂ := .int) (t := .int) (tr := .int) (dis' := fun _ _ => false)
    (W := [(⟨10, []⟩, .int)]) (Rd := [⟨11, []⟩])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h) hB h5o h5u (by decide)

theorem call_typed : ∃ Γ', HasCmd closed callCtx callTerm Γ' := ⟨_, call1_typed⟩

/-- Two calls of the same body in sequence: the second call's argument is 12 and its result 13. -/
theorem twice_typed : ∃ Γ', HasCmd closed callCtx
    (.seq callTerm (.call 7 8 1 3 9 12 5 13 10 11 callBody)) Γ' := by
  obtain ⟨Δ, hB⟩ := callBody_typed2
  obtain ⟨h5o, h5u⟩ := callBody_out hB
  exact ⟨_, .seq call1_typed (.call (E := closed) (Γ := callΓ1) (a₁ := 7) (a₂ := 8) (r₁ := 1)
    (r₂ := 3) (xp := 9) (xa := 12) (out := 5) (dst := 13) (ρ₁ := 10) (ρ₂ := 11)
    (body := callBody) (m₁ := .edit) (m₂ := .edit) (p₁ := ⟨2, []⟩)
    (p₂ := ⟨2, []⟩) (t₁ := .int) (t₂ := .int) (t := .int) (tr := .int)
    (dis' := fun _ _ => false) (W := [(⟨10, []⟩, .int)]) (Rd := [⟨11, []⟩])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h) hB h5o h5u (by decide))⟩

/-- Applying the soundness theorem to the call: from any invariant-respecting state of the caller,
the call runs and the result satisfies the invariant of the context it leaves. -/
theorem call_sound : ∃ Γ', ∀ σ R, Inv Frame.closed callCtx σ R →
    ∃ σ' R', eval σ R callTerm = some (σ', R') ∧ Inv Frame.closed Γ' σ' R' := by
  obtain ⟨Γ', h⟩ := call_typed
  exact ⟨Γ', fun σ R hI => eval_sound h σ R hI⟩

/-- Running the call with both parameters aliasing slot 2: the body writes 3 into slot 2 and reads
it back, so destination 6 holds 3 and slot 2 holds 3. -/
theorem call_value : (eval callσ0 callR0 callTerm).map (fun p => (p.1 6, p.1 2)) =
    some (some (.int 3), some (.int 3)) := by
  rfl

/-- Rejected: the reference 1 points into argument 4, which the call moves, so it cannot be passed
as a parameter alongside the move. -/
def callCtxBad : Ctx := setC callCtx 1 (some (.ref .edit ⟨4, []⟩ .int))

theorem call_move_with_ref_rejected : ¬ ∃ Γ', HasCmd closed callCtxBad callTerm Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | call _ hr1 _ _ _ _ _ _ _ _ _ _ =>
    have hg : consumeVar callCtxBad 4 1 = some .gone := by decide
    rw [hg] at hr1
    cases hr1

/-- Control: the same call with reference 1 into slot 2, which the move of 4 does not touch. -/
theorem call_move_control_accepted : ∃ Γ', HasCmd closed callCtx callTerm Γ' := call_typed

/-- The body that writes through its second parameter and reads the first. -/
def callBody2 : Cmd := .seq (.assign 8 9) (.read 5 7)

/-- That body is well typed when root 11 is declared writable. -/
theorem callBody2_typed : ∃ Δ, HasCmd
    (callRow (consumeVar callCtx 4) 10 11 (fun _ _ => false) [(⟨11, []⟩, .int)] [⟨10, []⟩])
    (calleeCtx (consumeVar callCtx 4) 7 8 9 10 11 .edit .edit .int .int .int) callBody2 Δ :=
  ⟨_, .seq (.assign (r := 8) (y := 9) (p := ⟨11, []⟩) (τ := .int) (by decide) (by decide)
      (by decide) (by decide))
    (.read (m := .edit) (p := ⟨10, []⟩) (τ := .int) (by decide) (by decide) .int (by decide))⟩

/-- The output of `callBody2`: the result 5 is the only owned entry. -/
theorem callBody2_out {Γc : Ctx} {dis : Var → Var → Bool} {Δ : Ctx}
    (h : HasCmd (callRow Γc 10 11 dis [(⟨11, []⟩, .int)] [⟨10, []⟩])
      (calleeCtx Γc 7 8 9 10 11 .edit .edit .int .int .int) callBody2 Δ) :
    Δ 5 = some (.owned .int) ∧ ∀ x τ, Δ x = some (.owned τ) → x = 5 := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | assign hr hy hc hw =>
      cases h2 with
      | @read E Γ x r m p τ hx hr2 hc2 hrd =>
        have h7 := consumeVar_ref_keep (callRow_kill_ref hr2)
        simp [calleeCtx] at h7
        obtain ⟨-, -, rfl⟩ := h7
        refine ⟨setC_self _ _ _, fun x τ hx' => ?_⟩
        by_cases hx5 : x = 5
        · exact hx5
        · exfalso
          rw [setC_ne _ _ hx5] at hx'
          have h4 := consumeVar_owned (callRow_kill_owned hx')
          exact h4.1 (calleeCtx_owned Γc 7 8 9 10 11 .edit .edit .int .int .int x τ h4.2)

/-- Finding: a body writing through its second parameter is accepted when the derivation declares
root 11 writable. The declaration is an implicit index of `HasCmd.call`, not checked against the
body's writes, so this is not a rejection. -/
theorem call_outside_declared_accepted : ∃ Γ', HasCmd closed callCtx
    (.call 7 8 1 3 9 4 5 6 10 11 callBody2) Γ' := by
  obtain ⟨Δ, hB⟩ := callBody2_typed
  obtain ⟨h5o, h5u⟩ := callBody2_out hB
  exact ⟨_, .call (E := closed) (Γ := callCtx) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 3)
    (xp := 9) (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (body := callBody2)
    (m₁ := .edit) (m₂ := .edit) (p₁ := ⟨2, []⟩) (p₂ := ⟨2, []⟩) (t₁ := .int)
    (t₂ := .int) (t := .int) (tr := .int) (dis' := fun _ _ => false)
    (W := [(⟨11, []⟩, .int)]) (Rd := [⟨10, []⟩])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => by simp at h) hB h5o h5u (by decide)⟩

end Iona
