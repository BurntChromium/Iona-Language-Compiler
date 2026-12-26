import Iona.Examples.Call

/-!
Nested call examples (case vii). The outer callee's body is an inner call. The inner call's
callee declares its two parameters disjoint, and passes them the outer callee's own two parameters
(rooted at 30 and 31). The inner disjointness premise is then only available through the outer
row, so it holds exactly when the outer declares its parameters disjoint too:

- outer declares them not disjoint: rejected (the inner premise `E.dis 30 31` is false);
- outer declares them disjoint: accepted.

The body is inline, so the nesting is syntactic and the rule is not recursive.
-/

namespace Iona

/-- Outer caller: reference 1 to owned 2, reference 6 to owned 13, owned argument 4. -/
def nestCtx : Ctx :=
  setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, []⟩] .int)))
    2 (some (.owned .int))) 6 (some (.ref .edit [⟨13, []⟩] .int))) 13 (some (.owned .int)))
    4 (some (.owned .int))

/-- Outer declared signature: write 30, read 31, disjointness given by `d`. -/
def declOuter (d : Bool) : Decl := ⟨[(⟨30, []⟩, .int)], [⟨31, []⟩], d⟩

/-- Inner declared signature: write 50, read 51, declared disjoint. -/
def declInner : Decl := ⟨[(⟨50, []⟩, .int)], [⟨51, []⟩], true⟩

/-- Inner body: write 40 (rooted at 50) from 42, then read 41 (rooted at 51) into 43. -/
def innerBody : Cmd := .seq (.assign 40 42) (.read 43 41)

/-- The inner call: its parameters 40 and 41 are passed the outer parameters 20 and 21 (rooted at
30 and 31), its result 43 is the outer destination 60. -/
def innerCall : Cmd := .call 40 41 20 21 42 22 43 60 50 51 declInner innerBody

/-- The outer call of the nested example. -/
def outerTerm (d : Bool) : Cmd := .call 20 21 1 6 22 4 60 8 30 31 (declOuter d) innerCall

/-- The context of the outer callee body. -/
def gOuter : Ctx := calleeCtx (consumeVar nestCtx 4) 20 21 22 30 31 .edit .edit .int .int .int

/-- The context of the inner callee body. -/
def gInnerCallee : Ctx :=
  calleeCtx (consumeVar gOuter 22) 40 41 42 50 51 .edit .edit .int .int .int

/-- Ownership is preserved through a fold of single kills of a call row. -/
theorem killAll_callRow_owned {Γc : Ctx} {ρ₁ ρ₂ : Var} {dis : Var → Var → Bool}
    {W : List (Path × Ty)} {Rd : List Path} :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx) (z : Var) (τ : Ty),
      killAll (callRow Γc ρ₁ ρ₂ dis W Rd).kill ws Γ z = some (.owned τ) →
        Γ z = some (.owned τ)
  | [], _, _, _, h => h
  | _ :: ws, _, z, τ, h => callRow_kill_owned (killAll_callRow_owned ws _ z τ h)

/-- The inner body, on the inner callee context: its output is the single owned int 43. -/
theorem innerBody_out {Γc : Ctx} {dis : Var → Var → Bool} {W : List (Path × Ty)}
    {Rd : List Path} {Δ : Ctx}
    (h : HasCmd (callRow Γc 50 51 dis W Rd) (calleeCtx Γc 40 41 42 50 51 .edit .edit .int .int .int)
      innerBody Δ) :
    Δ 43 = some (.owned .int) ∧ ∀ x τ, Δ x = some (.owned τ) → x = 43 := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | assign hr hy hc hw =>
      cases h2 with
      | @read E Γ x r m p τ hx hr2 hc2 hrd =>
        have h41 := consumeVar_ref_keep (killAll_pre (fun w tw Γ z => callRow_kill_or w tw Γ z)
          (by intro h; cases h) _ _ _ hr2)
        simp [calleeCtx] at h41
        obtain ⟨-, -, rfl⟩ := h41
        refine ⟨setC_self _ _ _, fun x' τ' hx' => ?_⟩
        by_cases hx43 : x' = 43
        · exact hx43
        · exfalso
          rw [setC_ne _ _ hx43] at hx'
          have h4 := consumeVar_owned (killAll_pre (fun w tw Γ z => callRow_kill_or w tw Γ z)
            (by intro h; cases h) _ _ _ hx')
          exact h4.1 (calleeCtx_owned Γc 40 41 42 50 51 .edit .edit .int .int .int x' τ' h4.2)

/-- The inner callee body is well typed on its context. -/
theorem innerBody_typed : ∃ Δ, HasCmd (callRow (consumeVar gOuter 22) 50 51
    (disRel 50 51 true) declInner.W declInner.Rd) gInnerCallee innerBody Δ :=
  ⟨_, .seq (.assign (r := 40) (y := 42) (P := [⟨50, []⟩]) (τ := .int) (by decide) (by decide)
      (by decide) (by decide))
    (.read (m := .edit) (P := [⟨51, []⟩]) (τ := .int) (by decide) (by decide) .int (by decide))⟩

/-- The inner call is well typed in the outer callee body, when the outer declares its parameters
disjoint (the inner premise then holds through the outer row). Its result is the owned int 60. -/
theorem innerCall_typed : ∃ Δ, HasCmd (callRow (consumeVar nestCtx 4) 30 31
    (disRel 30 31 true) [(⟨30, []⟩, .int)] [⟨31, []⟩]) gOuter innerCall Δ ∧ Δ 60 = some (.owned .int) := by
  obtain ⟨Δb, hB⟩ := innerBody_typed
  obtain ⟨h43o, h43u⟩ := innerBody_out hB
  exact ⟨_, .call (E := callRow (consumeVar nestCtx 4) 30 31 (disRel 30 31 true)
    [(⟨30, []⟩, .int)] [⟨31, []⟩]) (Γ := gOuter) (a₁ := 40) (a₂ := 41) (r₁ := 20) (r₂ := 21)
    (xp := 42) (xa := 22) (out := 43) (dst := 60) (ρ₁ := 50) (ρ₂ := 51) (decl := declInner)
    (body := innerBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨30, []⟩]) (P₂ := [⟨31, []⟩])
    (t₁ := .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp p' hp' => by
      rw [List.mem_singleton] at hp hp'
      subst hp hp'
      exact ⟨by rintro (h | h) <;> exact absurd h.1 (by decide),
      Or.inr (Or.inr (Or.inr (by decide)))⟩) hB (RetBind.owned h43o h43u (by decide)),
    setC_self _ _ _⟩

/-- The destination 60 of the inner call is the only owned entry of its result. -/
theorem innerCall_unique {Δ : Ctx}
    (h : HasCmd (callRow (consumeVar nestCtx 4) 30 31 (disRel 30 31 true)
      [(⟨30, []⟩, .int)] [⟨31, []⟩]) gOuter innerCall Δ) :
    ∀ x τ, Δ x = some (.owned τ) → x = 60 := by
  cases h with
  | call _ _ _ _ _ _ _ _ _ hret =>
    obtain ⟨v, rfl⟩ := hret.setC_eq
    intro x τ hx'
    by_cases hx : x = 60
    · exact hx
    · exfalso
      rw [setC_ne _ _ hx] at hx'
      have h4 := consumeVar_owned (killAll_callRow_owned _ _ x τ hx')
      exact h4.1 (calleeCtx_owned (consumeVar nestCtx 4) 20 21 22 30 31 .edit .edit .int .int
        .int x τ h4.2)

/-- Control: the nested call with the outer parameters declared disjoint is accepted. -/
theorem nested_declared_disjoint_accepted : ∃ Γ', HasCmd closed nestCtx (outerTerm true) Γ' := by
  obtain ⟨Δ, hB, h60o⟩ := innerCall_typed
  have h60u := innerCall_unique hB
  exact ⟨_, .call (E := closed) (Γ := nestCtx) (a₁ := 20) (a₂ := 21) (r₁ := 1) (r₂ := 6)
    (xp := 22) (xa := 4) (out := 60) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declOuter true)
    (body := innerCall) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨13, []⟩])
    (t₁ := .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun _ p hp p' hp' => by
      rw [List.mem_singleton] at hp hp'
      subst hp hp'
      exact ⟨by rintro (h | h) <;> exact absurd h.1 (by decide),
      Or.inr (Or.inl ⟨.int, by decide⟩)⟩) hB (RetBind.owned h60o h60u (by decide))⟩

/-- Rejected: the outer parameters are not declared disjoint, so the inner call's disjointness
premise (which needs the outer declaration) cannot hold. -/
theorem nested_undeclared_disjoint_rejected :
    ¬ ∃ Γ', HasCmd closed nestCtx (outerTerm false) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | call hxa hr1 hr2 _ _ _ _ _ hbody _ =>
    have e0 : nestCtx 4 = some (.owned .int) := by decide
    obtain rfl := Entry.owned.inj (Option.some.inj (hxa.symm.trans e0))
    have e1 : consumeVar nestCtx 4 1 = some (.ref .edit [⟨2, []⟩] .int) := by decide
    have e2 : consumeVar nestCtx 4 6 = some (.ref .edit [⟨13, []⟩] .int) := by decide
    obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj (e1.symm.trans hr1))
    obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj (e2.symm.trans hr2))
    cases hbody with
    | call _ hq1 hq2 _ _ _ _ hdis _ _ =>
      have f1 : consumeVar gOuter 22 20 = some (.ref .edit [⟨30, []⟩] .int) := by decide
      have f2 : consumeVar gOuter 22 21 = some (.ref .edit [⟨31, []⟩] .int) := by decide
      obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj (f1.symm.trans hq1))
      obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj (f2.symm.trans hq2))
      obtain ⟨-, hor⟩ := hdis rfl ⟨30, []⟩ (List.mem_singleton_self _) ⟨31, []⟩ (List.mem_singleton_self _)
      rcases hor with h30 | ⟨τ, hτ⟩ | ⟨τ, hτ⟩ | hd
      · exact absurd h30 (by decide)
      · exact absurd (calleeCtx_owned (consumeVar nestCtx 4) 20 21 22 30 31 .edit .edit .int
          .int .int _ τ (consumeVar_owned hτ).2) (consumeVar_owned hτ).1
      · exact absurd (calleeCtx_owned (consumeVar nestCtx 4) 20 21 22 30 31 .edit .edit .int
          .int .int _ τ (consumeVar_owned hτ).2) (consumeVar_owned hτ).1
      · exact absurd hd (by decide)

end Iona
