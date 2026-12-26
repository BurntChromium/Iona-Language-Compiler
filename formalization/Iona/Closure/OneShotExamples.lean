import Iona.Closure.OneShot

/-!
Examples for the one-shot closure model. A closure with no owned captures, whose body drops its
(empty) record and produces `0`, invoked once with two references (`2`, `3`) it captured. The
positive example shows the invocation rule is satisfiable; the negative cases are the general
theorems of `OneShot`, instantiated here.
-/

namespace Iona
namespace OneShot

/-- Owner `1` is the closure record (no captures, so the record is `int`); `2` and `3` are the
references it captured, with no origins; `4` is the destination. -/
def exCtx : Ctx := fun z =>
  if z = 1 then some (.owned .int)
  else if z = 2 then some (.ref .view [] .int)
  else if z = 3 then some (.ref .view [] .int)
  else none

/-- The closure: its body drops the callee's owned argument `7` and returns `0` in `8`. -/
def exCl : CloTy :=
  { a₁ := 5, a₂ := 6, xp := 7, out := 8, ρ₁ := 9, ρ₂ := 10, h₁ := 2, h₂ := 3,
    kind := .once, caps := [], decl := ⟨[], [], false⟩,
    body := .seq (.drop 7) (.lit 8 0) }

/-- The side table: owner `1` is the closure. -/
def exSG : Sig := fun z => if z = 1 then some exCl else none

/-- The record of the closure is `int`, the record of its empty capture list. -/
theorem exCl_record : exCl.recordTy = .int := rfl

/-- The three call-rule facts about the record and the references, with the modes and types the
references have. -/
theorem ex_hxa : exCtx 1 = some (.owned .int) := by decide

theorem ex_hr1 : consumeVar exCtx 1 2 = some (.ref .view [] .int) := by decide

theorem ex_hr2 : consumeVar exCtx 1 3 = some (.ref .view [] .int) := by decide

theorem ex_hnone : ∀ x ∈ [(5 : Var), 6, 7, 9, 10, 8], consumeVar exCtx 1 x = none := by decide

/-- The output context of the callee body: `7` is consumed, and `8` holds the result. -/
def exΔ : Ctx :=
  setC (consumeVar (calleeCtx (consumeVar exCtx 1) 5 6 7 9 10 .view .view .int .int .int) 7)
    8 (some (.owned .int))

/-- An owned entry after a consume was owned before it, and is not the consumed variable. -/
theorem consumeVar_owned_src {Γ : Ctx} {y x : Var} {τ : Ty} (h : consumeVar Γ y x = some (.owned τ)) :
    Γ x = some (.owned τ) ∧ x ≠ y := by
  by_cases hx : x = y
  · subst hx
    rw [consumeVar_self] at h
    cases h
  · refine ⟨?_, hx⟩
    rw [consumeVar_ne_eq _ _ _ hx] at h
    rcases killC_or ⟨y, []⟩ Γ x with h' | h'
    · rw [h'] at h
      exact h
    · rw [h'] at h
      cases h

/-- An owned entry of the callee context is the owned parameter. -/
theorem calleeCtx_owned_eq (Γc : Ctx) (a₁ a₂ xp ρ₁ ρ₂ : Var) (m₁ m₂ : Mode) (t₁ t₂ t : Ty)
    (x : Var) (τ : Ty) (h : calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t x = some (.owned τ)) :
    x = xp := by
  unfold calleeCtx at h
  by_cases h1 : x = a₁
  · rw [if_pos h1] at h
    cases h
  rw [if_neg h1] at h
  by_cases h2 : x = a₂
  · rw [if_pos h2] at h
    cases h
  rw [if_neg h2] at h
  by_cases h3 : x = xp
  · exact h3
  rw [if_neg h3] at h
  by_cases h4 : x = ρ₁ ∨ x = ρ₂
  · rw [if_pos h4] at h
    cases h
  rw [if_neg h4] at h
  split at h <;> cases h

/-- The result is the only owned entry of the callee's output. -/
theorem ex_uniq : ∀ x τ, exΔ x = some (.owned τ) → x = 8 := by
  intro x τ h
  unfold exΔ at h
  by_cases hx : x = 8
  · exact hx
  · rw [setC_ne _ _ hx] at h
    obtain ⟨h1, h2⟩ := consumeVar_owned_src h
    have h3 := calleeCtx_owned_eq _ _ _ _ _ _ _ _ _ _ _ x τ h1
    exact absurd h3 h2

/-- The invocation of the closure in owner `1`, with result in `4`, as a call derivation. -/
theorem ex_call : HasCmd closed exCtx (.call 5 6 2 3 7 1 8 4 9 10 exCl.decl exCl.body)
    (setC (consumeVar exCtx 1) 4 (some (.owned .int))) := by
  refine HasCmd.call (m₁ := .view) (m₂ := .view) (P₁ := []) (P₂ := []) (t₁ := .int)
    (t₂ := .int) (t := .int) (Δ' := exΔ) ex_hxa ex_hr1 ex_hr2 (by decide) ex_hnone ?_ ?_ ?_ ?_ ?_
  · intro w hw; cases hw
  · intro w hw; cases hw
  · intro h; cases h
  · exact HasCmd.seq (HasCmd.drop (x := 7) (τ := .int) (by decide)) (HasCmd.lit (by decide))
  · exact RetBind.owned (by decide) ex_uniq (by decide)

/-- Positive: invoking the closure once, with result in `4`, is typable. -/
theorem ex_invoke_typable : ∃ Γ', InvokeWith closed exSG exCtx 4 1 Γ' :=
  ⟨_, exCl, rfl, ex_hxa, ex_call⟩

/-- Negative, from `invoke_twice_rejected`: after the invocation, owner `1` is spent, so a second
invocation of it is untypable. -/
theorem ex_twice_rejected : ∀ Γ2, ¬ HasCmd closed (setC (consumeVar exCtx 1) 4 (some (.owned .int)))
    (.call 5 6 2 3 7 1 8 9 9 10 exCl.decl exCl.body) Γ2 :=
  fun _ => invoke_twice_rejected closed_keeps ex_call

/-- A context in which the captured reference `2` has been killed. -/
def exCtxGone : Ctx := fun z =>
  if z = 1 then some (.owned .int)
  else if z = 2 then some .gone
  else none

/-- Negative, from `captured_ref_gone_blocks`: a captured reference killed by a write or consume
makes the closure unusable. -/
theorem ex_gone_rejected : ∀ Γ', ¬ InvokeWith closed exSG exCtxGone 4 1 Γ' :=
  fun _ => captured_ref_gone_blocks (cl := exCl) rfl (by decide)

/-- Negative: an owner with no closure entry is not invocable, so a plain tuple of the record
type cannot be run with the closure's body. -/
theorem ex_plain_rejected : ∀ Γ', ¬ InvokeWith closed (fun _ => none) exCtx 4 1 Γ' := by
  rintro Γ' ⟨cl, h, -⟩
  cases h

/-! ### Creation, and a capture used after it -/

/-- Before creation: owner `1` is an int to capture, `3` is the fresh owner of the closure. -/
def exCtxC : Ctx := fun z => if z = 1 then some (.owned .int) else none

/-- A closure with one owned capture (`1`), no references and an empty body. -/
def exCapCl : CloTy :=
  { a₁ := 5, a₂ := 6, xp := 7, out := 8, ρ₁ := 9, ρ₂ := 10, h₁ := 2, h₂ := 3,
    kind := .once, caps := [(1, ⟨.int, false⟩)], decl := ⟨[], [], false⟩,
    body := .lit 8 0 }

/-- Creation of `exCapCl` in owner `3`: the capture `1` is moved in. -/
theorem ex_create : ∃ Γ' SG', CreateOnce (fun _ => none) exCtxC 3 exCapCl Γ' SG' := by
  refine ⟨_, _, ⟨rfl, rfl, ?_, ?_, ⟨consumeVar exCtxC 1, ?_, rfl⟩, rfl⟩⟩
  · intro w hw
    simp [exCapCl] at hw
    subst hw
    decide
  · intro w _; rfl
  · exact Captures.cons (by decide) (Captures.nil _)

/-- Negative: after creation the moved capture is gone, so using it as an owner is untypable. -/
theorem ex_moved_capture_rejected : ∀ Γ' SG' x, CreateOnce (fun _ => none) exCtxC 3 exCapCl Γ' SG' →
    ∀ Γ2, ¬ HasCmd closed Γ' (.move x 1) Γ2 := by
  intro Γ' SG' x h Γ2 hm
  have hg := (create_once_moves h).1 1 ⟨.int, false⟩ (by simp [exCapCl])
  cases hm with
  | move _ hy => rw [hg] at hy; cases hy

end OneShot
end Iona
