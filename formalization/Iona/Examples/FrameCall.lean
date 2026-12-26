import Iona.Core.FrameSoundness
import Iona.Core.Callee
import Iona.Examples.Alias

/-!
Frame examples (P1 step 2, stage 4). The callee body of `alias_int` is checked against a frame in
which both abstract roots 10 and 11 instantiate to one caller slot 20 holding an int. The initial
invariant is built explicitly, so the frame theorem is applied to a real state. The rejected and
control pair shows that a write outside the row's writable paths is not typed; the two commands
differ only in the offending write.
-/

namespace Iona

/-- Caller slot 20 holds an int; both abstract roots 10 and 11 instantiate to it. -/
def exFrame : Frame := ⟨fun z => if z = 20 then some .int else none, isAbsEx, fun _ => ⟨20, []⟩⟩

/-- Callee context: roots 10, 11 and the caller slot 20 are not locally usable; parameters 1 and 2
are edit references into roots 10 and 11. -/
def exFrCtx : Ctx :=
  setC (setC (setC (setC (setC (fun _ => none) 10 (some .gone)) 11 (some .gone)) 20 (some .gone))
    1 (some (.ref .edit [⟨10, []⟩] .int))) 2 (some (.ref .edit [⟨11, []⟩] .int))

/-- The caller store: slot 20 holds the int 0. -/
def exσ0 : Store := fun z => if z = 20 then some (.int 0) else none

/-- Parameters 1 and 2 both resolve to caller slot 20. -/
def exR0 : RefEnv := fun z => if z = 1 ∨ z = 2 then some (.edit, ⟨20, []⟩) else none

/-- The callee body: write 3 through parameter 1, read it through parameter 2. -/
def exBody : Cmd := .seq (.lit 4 3) (.seq (.assign 1 4) (.read 5 2))

/-- The body is well typed on the callee context, with the two parameters aliasing one slot. -/
theorem exBody_typed : ∃ Γ', HasCmd (Row.allow (killA isAbsEx disNone)) exFrCtx exBody Γ' :=
  ⟨_, .seq (.lit (by decide))
    (.seq (.assign (r := 1) (y := 4) (P := [⟨10, []⟩]) (τ := .int) (by decide) (by decide)
        (by decide))
      (.read (m := .edit) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide) .int))⟩

/-- Running the body writes slot 20 through parameter 1, and parameter 2 reads it back. -/
theorem exBody_result : (eval exσ0 exR0 exBody).map (fun p => p.1 5) = some (some (.int 3)) := by
  decide

/-- The frame's write kill is sound for its abstract roots: the two roots have no declared
disjointness, so the premise is vacuous. -/
theorem exKill : KillSound exFrame (killA exFrame.isAbs disNone) :=
  killA_sound (F := exFrame) (dis := disNone) (fun a b _ _ _ h => by simp [disNone] at h)

theorem exFrCtx_not_owned (x : Var) (τ : Ty) : exFrCtx x ≠ some (.owned τ) := by
  unfold exFrCtx setC
  repeat' split
  all_goals simp

theorem exFrCtx_ref (x : Var) (m : Mode) (ps : List Path) (τ : Ty)
    (h : exFrCtx x = some (.ref m ps τ)) : x = 1 ∨ x = 2 := by
  unfold exFrCtx setC at h
  repeat' split at h
  all_goals simp_all

theorem exFrCtx_storeTy (x : Var) : storeTyOf exFrCtx x = none := by
  unfold storeTyOf
  cases h : exFrCtx x with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => exact absurd h (exFrCtx_not_owned x τ)
    | ref _ _ _ => rfl
    | gone => rfl

/-- The explicit initial invariant of the callee check under `exFrame`: this is the non-vacuity
witness, showing the frame theorem applies to a real state. -/
theorem exInv0 : Inv exFrame exFrCtx exσ0 exR0 := by
  have hT : ∀ x, fTy exFrame exFrCtx x = if x = 20 then some .int else none :=
    fun x => fTy_of_none (exFrCtx_storeTy x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hT x]
    by_cases hx : x = 20
    · subst hx
      right
      exact ⟨.int 0, .int, by simp [exσ0], by simp, HasTy.int 0⟩
    · left
      exact ⟨by simp [exσ0, hx], by simp [hx]⟩
  · intro x hx
    by_cases h20 : x = 20
    · subst h20
      exact absurd hx (by decide)
    by_cases h1 : x = 1
    · subst h1
      exact absurd hx (by decide)
    by_cases h2 : x = 2
    · subst h2
      exact absurd hx (by decide)
    exact ⟨by simp [exσ0, h20], by simp [exR0, h1, h2]⟩
  · intro x hx
    rcases hx with h | h
    · have hx20 : x = 20 := by
        by_cases e : x = 20
        · exact e
        · exact absurd (show exFrame.T0 x = none by simp [exFrame, e]) h
      subst hx20
      decide
    · simp [exFrame, isAbsEx] at h
      rcases h with rfl | rfl <;> decide
  · intro x hx hT0
    by_cases h20 : x = 20
    · subst h20
      exact absurd hT0 (by decide)
    · simp [exσ0, h20]
  · intro x m ps τ hx
    rcases exFrCtx_ref x m ps τ hx with rfl | rfl
    · have e := hx
      simp [exFrCtx, setC] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨by simp [exσ0], ⟨10, []⟩, List.mem_singleton_self _, by decide, by decide,
        ⟨.int 0, by decide⟩, Or.inr ⟨by decide, by decide⟩⟩
    · have e := hx
      simp [exFrCtx, setC] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨by simp [exσ0], ⟨11, []⟩, List.mem_singleton_self _, by decide, by decide,
        ⟨.int 0, by decide⟩, Or.inr ⟨by decide, by decide⟩⟩

/-- The frame theorem applied to the body under the explicit initial state. -/
theorem frame_alias_int : ∃ Γ' σ' R', eval exσ0 exR0 exBody = some (σ', R') ∧
    Inv exFrame Γ' σ' R' ∧
    (∀ q : Path, exFrame.T0 q.root ≠ none →
      (∀ w, (Row.allow (killA isAbsEx disNone)).canWrite w = true →
        ¬ Path.Comparable (exFrame.ι w) q) →
      resolve σ' q = resolve exσ0 q) ∧
    (∀ (q : Path) (t : Ty), exFrame.T0 q.root ≠ none → pathTy exFrame.T0 q = some t →
      (∃ u, resolve exσ0 q = some u) →
      (∀ w, (Row.allow (killA isAbsEx disNone)).canWrite w = true →
        ¬ PayExt (exFrame.ι w) q) →
      ∃ u', resolve σ' q = some u' ∧ HasTy u' t) := by
  obtain ⟨Γ', h⟩ := exBody_typed
  obtain ⟨σ', R', e, I, S⟩ := frame_sound h exFrame exKill
    (fun a b _ _ _ hd => by simp [Row.allow] at hd) exσ0 exR0 exInv0
  exact ⟨Γ', σ', R', e, I, S⟩

/-- The row that may not write through root 10. -/
def noWrite10 : Row := ⟨killA isAbsEx disNone, fun w => decide (w.root ≠ 10), fun _ => true, fun _ _ => false⟩

/-- Rejected: the same body, but writing through parameter 1, which is rooted at 10, a path the
row does not allow writing. -/
theorem exWriteOutside_rejected : ¬ ∃ Γ', HasCmd noWrite10 exFrCtx
    (.seq (.lit 4 3) (.seq (.assign 1 4) (.read 5 2))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | lit hx4 =>
      cases h2 with
      | seq h3 h4 =>
        cases h3 with
        | assign hr hy hcr hw =>
          simp [exFrCtx, setC] at hr
          obtain ⟨hp, -⟩ := hr
          subst hp
          exact absurd hw (by decide)

/-- Control: the same body writing through parameter 2, rooted at 11, which the row allows. -/
theorem exWriteOutside_control : ∃ Γ', HasCmd noWrite10 exFrCtx
    (.seq (.lit 4 3) (.seq (.assign 2 4) (.read 5 2))) Γ' :=
  ⟨_, .seq (.lit (by decide))
    (.seq (.assign (r := 2) (y := 4) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide)
        (by decide))
      (.read (m := .edit) (P := [⟨11, []⟩]) (τ := .int) (by decide) (by decide) .int))⟩

end Iona
