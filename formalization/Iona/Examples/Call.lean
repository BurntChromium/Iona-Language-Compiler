import Iona.Core.Soundness

/-!
Call examples. A call's callee signature is declared in the syntax (`Decl`: the writes with their
types, the reads, and whether the two reference parameters are declared disjoint). The callee body
is checked under that declaration, with its parameters bound as in `calleeCtx`. The body is inline,
so a call is not recursive: the callee is a syntactic subterm of the call.

Each rejection is paired with a control that differs only in the offending part:
- a read of a sum payload after a callee write to the whole sum (the read is the offence);
- a body write outside the declared writes (the declared writes are the offence);
- overlapping parameters declared disjoint (the overlap is the offence);
- a body read outside the declared reads (the declared reads are the offence);
- a move of an argument while a reference into it is passed (the reference is the offence).

`eval_sound` is applied to the first call. The nested call case is in `CallNested.lean`.
-/

namespace Iona

/-- Caller context: owned ints at 2, 4 and 12; edit references 1 and 3 to slot 2. -/
def callCtx : Ctx :=
  setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] .int)))
    2 (some (.owned .int))) 3 (some (.ref .edit [⟨2, []⟩] .int))) 4 (some (.owned .int)))
    12 (some (.owned .int))

/-- Caller store: slot 2 holds 0, the argument in slot 4 holds 3. -/
def callσ0 : Store :=
  fun z => if z = 2 then some (.int 0) else if z = 4 then some (.int 3) else none

/-- Caller refenv: references 1 and 3 are edit references to slot 2. -/
def callR0 : RefEnv := fun z => if z = 1 ∨ z = 3 then some (.edit, ⟨2, []⟩) else none

/-- Separate caller context: references 1 and 3 point to different owned ints, 2 and 13. -/
def cvSep : Ctx :=
  setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] .int)))
    2 (some (.owned .int))) 3 (some (.ref .edit [⟨13, []⟩] .int))) 13 (some (.owned .int)))
    4 (some (.owned .int))

/-- Overlapping caller context: reference 3 also points to slot 2. -/
def cvOver : Ctx := setC cvSep 3 (some (.ref .edit [⟨2, []⟩] .int))

/-- Sum caller context: slot 2 is an owned sum, reference 3 is a payload reference into it, and
reference 1 is the whole sum. Slot 4 is the argument of the sum call; 5 and 6 hold the second
parameter. -/
def csCtx : Ctx :=
  setC (setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] (.sum .int .int))))
    2 (some (.owned (.sum .int .int)))) 3 (some (.ref .edit [⟨2, [.inl]⟩] .int)))
    4 (some (.owned (.sum .int .int)))) 5 (some (.owned .int)))
    6 (some (.ref .edit [⟨5, []⟩] .int))

/-- The callee body: write the parameter 9 through 7 (rooted at 10), then read 8 (rooted at 11)
into the result 5. -/
def callBody : Cmd := .seq (.assign 7 9) (.read 5 8)

/-- The callee body that writes through its second parameter 8 (rooted at 11), then reads 7 into
the result 5. -/
def callBody2 : Cmd := .seq (.assign 8 9) (.read 5 7)

/-- The callee body of the sum call: write the sum 22 through 20 (rooted at 30), then 7 := 0. -/
def callSumBody : Cmd := .seq (.assign 20 22) (.lit 7 0)

/-- Declared signatures. -/
def declAlias : Decl := ⟨[(⟨10, []⟩, .int)], [⟨11, []⟩], false⟩
def declDis : Decl := ⟨[(⟨10, []⟩, .int)], [⟨11, []⟩], true⟩
def declNoRd : Decl := ⟨[(⟨10, []⟩, .int)], [], true⟩
def declIv : Decl := ⟨[(⟨10, []⟩, .int)], [⟨10, []⟩], false⟩
def declIvOK : Decl := ⟨[(⟨10, []⟩, .int), (⟨11, []⟩, .int)], [⟨10, []⟩], false⟩
def declSum : Decl := ⟨[(⟨30, []⟩, .sum .int .int)], [], false⟩

/-- Calls. Parameters 7, 8, 9 and roots 10, 11 are callee-local; the caller's references and
argument are as in the contexts above. -/
def callTerm : Cmd := .call 7 8 1 3 9 4 5 6 10 11 declAlias callBody
def callTermDis : Cmd := .call 7 8 1 3 9 4 5 6 10 11 declDis callBody
def callTermNoRd : Cmd := .call 7 8 1 3 9 4 5 6 10 11 declNoRd callBody
def callTermIv : Cmd := .call 7 8 1 3 9 4 5 6 10 11 declIv callBody2
def callTermIvOK : Cmd := .call 7 8 1 3 9 4 5 6 10 11 declIvOK callBody2
def callSumT : Cmd := .call 20 21 1 6 22 4 7 8 30 31 declSum callSumBody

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

/-- A call's row keeps every entry or ends it. -/
theorem callRow_kill_or {Γc : Ctx} {ρ₁ ρ₂ : Var} {dis : Var → Var → Bool} {W : List (Path × Ty)}
    {Rd : List Path} (w : Path) (tw : Ty) (Γ : Ctx) (z : Var) :
    (callRow Γc ρ₁ ρ₂ dis W Rd).kill w tw Γ z = Γ z ∨
      (callRow Γc ρ₁ ρ₂ dis W Rd).kill w tw Γ z = some .gone := by
  change killA (fun z => decide (z = ρ₁ ∨ z = ρ₂)) dis w tw Γ z = Γ z ∨
    killA (fun z => decide (z = ρ₁ ∨ z = ρ₂)) dis w tw Γ z = some .gone
  exact killA_or _ _ w tw Γ z

/-- An entry that a kill list does not end is the entry it started with: the list only ends
entries. -/
theorem killAll_pre {K : Kill} (hK : ∀ w tw Γ z, K w tw Γ z = Γ z ∨ K w tw Γ z = some .gone)
    {e : Entry} (he : e ≠ .gone) :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx) (z : Var),
      killAll K ws Γ z = some e → Γ z = some e
  | [], _, _, h => h
  | w :: ws, Γ, z, h => by
    have h1 := killAll_pre hK he ws (K w.1 w.2 Γ) z h
    rcases hK w.1 w.2 Γ z with h2 | h2
    · exact h2 ▸ h1
    · rw [h2] at h1
      exact absurd (Option.some.inj h1).symm he

/-- A kill leaves a reference that it does not kill unchanged. -/
theorem killA_ref {isAbs : Var → Bool} {dis : Var → Var → Bool} {w : Path} {tw : Ty} {Γ : Ctx}
    {z : Var} {m : Mode} {ps : List Path} {t : Ty} (h : killA isAbs dis w tw Γ z = some (.ref m ps t)) :
    Γ z = some (.ref m ps t) := by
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
    {Rd : List Path} {w : Path} {tw : Ty} {Γ : Ctx} {z : Var} {m : Mode} {ps : List Path} {t : Ty}
    (h : (callRow Γc ρ₁ ρ₂ dis W Rd).kill w tw Γ z = some (.ref m ps t)) :
    Γ z = some (.ref m ps t) := by
  change killA (fun z => decide (z = ρ₁ ∨ z = ρ₂)) dis w tw Γ z = some (.ref m ps t) at h
  exact killA_ref h

/-- Consuming a variable leaves a reference into another variable unchanged. -/
theorem consumeVar_ref_keep {Γ : Ctx} {y z : Var} {m : Mode} {ps : List Path} {t : Ty}
    (h : consumeVar Γ y z = some (.ref m ps t)) : Γ z = some (.ref m ps t) := by
  by_cases hz : z = y
  · rw [hz, consumeVar_self] at h
    cases h
  · have h' : killC ⟨y, []⟩ (setC Γ y (some .gone)) z = some (.ref m ps t) := h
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

/-- The output of a body of the shape `assign 7 9; read 5 8`: the result 5 is the only owned entry,
and it is an int, whatever the row and the callee context. -/
theorem callBody_out {Γc : Ctx} {dis : Var → Var → Bool} {W : List (Path × Ty)} {Rd : List Path}
    {Δ : Ctx}
    (h : HasCmd (callRow Γc 10 11 dis W Rd) (calleeCtx Γc 7 8 9 10 11 .edit .edit .int .int .int)
      callBody Δ) :
    Δ 5 = some (.owned .int) ∧ ∀ x τ, Δ x = some (.owned τ) → x = 5 := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | assign hr hy hc hw =>
      cases h2 with
      | @read E Γ x r m p τ hx hr2 hc2 hrd =>
        have h8 := consumeVar_ref_keep (killAll_pre (fun w tw Γ z => callRow_kill_or w tw Γ z)
          (by intro h; cases h) _ _ _ hr2)
        simp [calleeCtx] at h8
        obtain ⟨-, -, rfl⟩ := h8
        refine ⟨setC_self _ _ _, fun x τ hx' => ?_⟩
        by_cases hx5 : x = 5
        · exact hx5
        · exfalso
          rw [setC_ne _ _ hx5] at hx'
          have h4 := consumeVar_owned (killAll_pre (fun w tw Γ z => callRow_kill_or w tw Γ z)
          (by intro h; cases h) _ _ _ hx')
          exact h4.1 (calleeCtx_owned Γc 7 8 9 10 11 .edit .edit .int .int .int x τ h4.2)

/-- The output of `callBody2`: the result 5 is the only owned entry, and it is an int. -/
theorem callBody2_out {Γc : Ctx} {dis : Var → Var → Bool} {W : List (Path × Ty)} {Rd : List Path}
    {Δ : Ctx}
    (h : HasCmd (callRow Γc 10 11 dis W Rd) (calleeCtx Γc 7 8 9 10 11 .edit .edit .int .int .int)
      callBody2 Δ) :
    Δ 5 = some (.owned .int) ∧ ∀ x τ, Δ x = some (.owned τ) → x = 5 := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | assign hr hy hc hw =>
      cases h2 with
      | @read E Γ x r m p τ hx hr2 hc2 hrd =>
        have h7 := consumeVar_ref_keep (killAll_pre (fun w tw Γ z => callRow_kill_or w tw Γ z)
          (by intro h; cases h) _ _ _ hr2)
        simp [calleeCtx] at h7
        obtain ⟨-, -, rfl⟩ := h7
        refine ⟨setC_self _ _ _, fun x τ hx' => ?_⟩
        by_cases hx5 : x = 5
        · exact hx5
        · exfalso
          rw [setC_ne _ _ hx5] at hx'
          have h4 := consumeVar_owned (killAll_pre (fun w tw Γ z => callRow_kill_or w tw Γ z)
          (by intro h; cases h) _ _ _ hx')
          exact h4.1 (calleeCtx_owned Γc 7 8 9 10 11 .edit .edit .int .int .int x τ h4.2)

/-- The output of `callSumBody` with the sum parameter: the result 7 is the only owned entry. -/
theorem callSum_out {Γc : Ctx} {dis : Var → Var → Bool} {W : List (Path × Ty)} {Rd : List Path}
    {Δ : Ctx}
    (h : HasCmd (callRow Γc 30 31 dis W Rd)
      (calleeCtx Γc 20 21 22 30 31 .edit .edit (.sum .int .int) .int (.sum .int .int))
      callSumBody Δ) :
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
          exact h4.1 (calleeCtx_owned Γc 20 21 22 30 31 .edit .edit (.sum .int .int) .int
            (.sum .int .int) x' τ h4.2)

/-- The body of the first call is well typed on its callee context. -/
theorem callBody_typed1 : ∃ Δ, HasCmd
    (callRow (consumeVar callCtx 4) 10 11 (disRel 10 11 false) [(⟨10, []⟩, .int)] [⟨11, []⟩])
    (calleeCtx (consumeVar callCtx 4) 7 8 9 10 11 .edit .edit .int .int .int) callBody Δ :=
  ⟨_, .seq (.assign (r := 7) (y := 9) (P := [⟨10, []⟩]) (τ := .int) (by decide) (by decide)
      (by decide) (by decide))
    (.read (m := .edit) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide) .int (by decide))⟩

/-- The body of the second call is well typed on its callee context. -/
theorem callBody_typed2 : ∃ Δ, HasCmd
    (callRow (consumeVar callΓ1 12) 10 11 (disRel 10 11 false) [(⟨10, []⟩, .int)] [⟨11, []⟩])
    (calleeCtx (consumeVar callΓ1 12) 7 8 9 10 11 .edit .edit .int .int .int) callBody Δ :=
  ⟨_, .seq (.assign (r := 7) (y := 9) (P := [⟨10, []⟩]) (τ := .int) (by decide) (by decide)
      (by decide) (by decide))
    (.read (m := .edit) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide) .int (by decide))⟩

/-- The body of the disjoint call, on the separate context: declared disjoint. -/
theorem callBody_typedDis : ∃ Δ, HasCmd
    (callRow (consumeVar cvSep 4) 10 11 (disRel 10 11 true) [(⟨10, []⟩, .int)] [⟨11, []⟩])
    (calleeCtx (consumeVar cvSep 4) 7 8 9 10 11 .edit .edit .int .int .int) callBody Δ :=
  ⟨_, .seq (.assign (r := 7) (y := 9) (P := [⟨10, []⟩]) (τ := .int) (by decide) (by decide)
      (by decide) (by decide))
    (.read (m := .edit) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide) .int (by decide))⟩

/-- The body that writes 8 and reads 7, with both roots declared writable and 10 readable. -/
theorem callBody2_typedOK : ∃ Δ, HasCmd
    (callRow (consumeVar cvSep 4) 10 11 (disRel 10 11 false)
      [(⟨10, []⟩, .int), (⟨11, []⟩, .int)] [⟨10, []⟩])
    (calleeCtx (consumeVar cvSep 4) 7 8 9 10 11 .edit .edit .int .int .int) callBody2 Δ :=
  ⟨_, .seq (.assign (r := 8) (y := 9) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide)
      (by decide) (by decide))
    (.read (m := .edit) (P := [⟨10, []⟩]) (τ := .int) (by decide) (by decide) .int (by decide))⟩

/-- The body of the sum call is well typed on its callee context. -/
theorem callSumBody_typed : ∃ Δ, HasCmd
    (callRow (consumeVar csCtx 4) 30 31 (disRel 30 31 false) [(⟨30, []⟩, .sum .int .int)] [])
    (calleeCtx (consumeVar csCtx 4) 20 21 22 30 31 .edit .edit (.sum .int .int) .int
      (.sum .int .int)) callSumBody Δ :=
  ⟨_, .seq (.assign (r := 20) (y := 22) (P := [⟨30, []⟩]) (τ := .sum .int .int) (by decide)
      (by decide) (by decide) (by decide))
    (.lit (x := 7) (n := 0) (by decide))⟩

/-- The first call typechecks, with the two parameters aliasing caller slot 2. -/
theorem call1_typed : HasCmd closed callCtx callTerm callΓ1 := by
  obtain ⟨Δ, hB⟩ := callBody_typed1
  obtain ⟨h5o, h5u⟩ := callBody_out hB
  exact .call (E := closed) (Γ := callCtx) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 3) (xp := 9)
    (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := declAlias) (body := callBody)
    (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨2, []⟩]) (t₁ := .int) (t₂ := .int)
    (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.owned h5o h5u (by decide))

theorem call_typed : ∃ Γ', HasCmd closed callCtx callTerm Γ' := ⟨_, call1_typed⟩

/-- Two calls of the same body in sequence: the second call's argument is 12, its result 13. -/
theorem twice_typed : ∃ Γ', HasCmd closed callCtx
    (.seq callTerm (.call 7 8 1 3 9 12 5 13 10 11 declAlias callBody)) Γ' := by
  obtain ⟨Δ, hB⟩ := callBody_typed2
  obtain ⟨h5o, h5u⟩ := callBody_out hB
  exact ⟨_, .seq call1_typed (.call (E := closed) (Γ := callΓ1) (a₁ := 7) (a₂ := 8) (r₁ := 1)
    (r₂ := 3) (xp := 9) (xa := 12) (out := 5) (dst := 13) (ρ₁ := 10) (ρ₂ := 11)
    (decl := declAlias) (body := callBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩])
    (P₂ := [⟨2, []⟩]) (t₁ := .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.owned h5o h5u (by decide)))⟩

/-- Applying the soundness theorem to the call: from any invariant-respecting state of the caller,
the call runs and the result satisfies the invariant of the context it leaves. -/
theorem call_example_sound : ∃ Γ', ∀ σ R, Inv Frame.closed callCtx σ R →
    ∃ σ' R', eval σ R callTerm = some (σ', R') ∧ Inv Frame.closed Γ' σ' R' := by
  obtain ⟨Γ', h⟩ := call_typed
  exact ⟨Γ', fun σ R hI => eval_sound h σ R hI⟩

/-- Running the call with both parameters aliasing slot 2: the body writes 3 into slot 2 and reads
it back, so destination 6 holds 3 and slot 2 holds 3. -/
theorem call_value : (eval callσ0 callR0 callTerm).map (fun p => (p.1 6, p.1 2)) =
    some (some (.int 3), some (.int 3)) := by
  rfl

/-- Rejected: the call moves argument 4 while reference 1 points into it. -/
def callCtxBad : Ctx := setC callCtx 1 (some (.ref .edit [⟨4, []⟩] .int))

theorem call_move_with_ref_rejected : ¬ ∃ Γ', HasCmd closed callCtxBad callTerm Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | call _ hr1 _ _ _ _ _ _ _ _ =>
    have hg : consumeVar callCtxBad 4 1 = some .gone := by decide
    rw [hg] at hr1
    cases hr1

/-- Control: the same call with reference 1 into slot 2, which the move of 4 does not touch. -/
theorem call_move_control_accepted : ∃ Γ', HasCmd closed callCtx callTerm Γ' := call_typed

/-- Rejected (sum): the call writes the whole sum 2 and the caller then reads its payload reference
3, which the write killed. -/
theorem call_sum_read_rejected : ¬ ∃ Γ', HasCmd closed csCtx
    (.seq callSumT (.read 15 3)) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | call _ hr1 hr2 _ _ _ _ _ _ hret =>
      obtain ⟨v, hv⟩ := hret.setC_eq
      cases h2 with
      | @read E Γ x r m p τ hx hr hc hrd =>
        have e1 : consumeVar csCtx 4 1 = some (.ref .edit [⟨2, []⟩] (.sum .int .int)) := by decide
        have e2 : consumeVar csCtx 4 6 = some (.ref .edit [⟨5, []⟩] .int) := by decide
        obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj (e1.symm.trans hr1))
        obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj (e2.symm.trans hr2))
        have hg : ∀ v', (setC (killAll closed.kill
            (callKills 30 [⟨2, []⟩] [⟨5, []⟩] declSum.W) (consumeVar csCtx 4))
            8 (some v')) 3 = some .gone := by
          intro v'
          rw [setC_ne _ _ (by decide)]
          decide
        rw [hv, hg] at hr
        cases hr

/-- Control (sum): the same call without the read of the payload reference. -/
theorem call_sum_control_accepted : ∃ Γ', HasCmd closed csCtx callSumT Γ' := by
  obtain ⟨Δ, hB⟩ := callSumBody_typed
  obtain ⟨h7o, h7u⟩ := callSum_out hB
  exact ⟨_, .call (E := closed) (Γ := csCtx) (a₁ := 20) (a₂ := 21) (r₁ := 1) (r₂ := 6)
    (xp := 22) (xa := 4) (out := 7) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declSum)
    (body := callSumBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨5, []⟩])
    (t₁ := .sum .int .int) (t₂ := .int) (t := .sum .int .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.owned h7o h7u (by decide))⟩

/-- Rejected (write): the body writes through its second parameter, rooted at 11, which the
declaration does not list as writable. -/
theorem call_undeclared_write_rejected : ¬ ∃ Γ', HasCmd closed cvSep callTermIv Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | call _ _ _ _ _ _ _ _ hbody _ =>
    cases hbody with
    | seq h1 h2 =>
      cases h1 with
      | assign hr _ _ hw =>
        simp [calleeCtx] at hr
        obtain ⟨-, rfl, -⟩ := hr
        exact absurd hw (by decide)

/-- Control (write): the same body with 11 also declared writable. -/
theorem call_declared_write_accepted : ∃ Γ', HasCmd closed cvSep callTermIvOK Γ' := by
  obtain ⟨Δ, hB⟩ := callBody2_typedOK
  obtain ⟨h5o, h5u⟩ := callBody2_out hB
  exact ⟨_, .call (E := closed) (Γ := cvSep) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 3) (xp := 9)
    (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := declIvOK)
    (body := callBody2) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨13, []⟩])
    (t₁ := .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB (RetBind.owned h5o h5u (by decide))⟩

/-- Rejected (overlap): both parameters are declared disjoint, and both references point to slot
2, so the two arguments are comparable. -/
theorem call_overlap_rejected : ¬ ∃ Γ', HasCmd closed cvOver callTermDis Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | call _ hr1 hr2 _ _ _ _ hdis _ _ =>
    have e1 : consumeVar cvOver 4 1 = some (.ref .edit [⟨2, []⟩] .int) := by decide
    have e2 : consumeVar cvOver 4 3 = some (.ref .edit [⟨2, []⟩] .int) := by decide
    obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj (e1.symm.trans hr1))
    obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj (e2.symm.trans hr2))
    exact (hdis rfl ⟨2, []⟩ (List.mem_singleton_self _) ⟨2, []⟩ (List.mem_singleton_self _)).1 (Or.inl ⟨rfl, [], rfl⟩)

/-- Control (overlap): the same declaration on separate arguments, 2 and 13, is accepted. -/
theorem call_separate_accepted : ∃ Γ', HasCmd closed cvSep callTermDis Γ' := by
  obtain ⟨Δ, hB⟩ := callBody_typedDis
  obtain ⟨h5o, h5u⟩ := callBody_out hB
  exact ⟨_, .call (E := closed) (Γ := cvSep) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 3) (xp := 9)
    (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := declDis) (body := callBody)
    (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨13, []⟩]) (t₁ := .int) (t₂ := .int)
    (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp p' hp' => by
      rw [List.mem_singleton] at hp hp'
      subst hp hp'
      exact ⟨by rintro (h | h) <;> exact absurd h.1 (by decide),
        Or.inr (Or.inl ⟨.int, by decide⟩)⟩) hB (RetBind.owned h5o h5u (by decide))⟩

/-- Rejected (read): the body reads through its second parameter, rooted at 11, which the
declaration does not list as readable. -/
theorem call_undeclared_read_rejected : ¬ ∃ Γ', HasCmd closed cvSep callTermNoRd Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | call _ _ _ _ _ _ _ _ hbody _ =>
    cases hbody with
    | seq h1 h2 =>
      cases h1 with
      | assign hr _ _ _ =>
        cases h2 with
        | @read E Γ x r m p τ hx hr2 hc hrd =>
          have h8 := consumeVar_ref_keep (killAll_pre (fun w tw Γ z => callRow_kill_or w tw Γ z)
          (by intro h; cases h) _ _ _ hr2)
          simp [calleeCtx] at h8
          obtain ⟨-, rfl, -⟩ := h8
          exact absurd hrd (by decide)

end Iona
