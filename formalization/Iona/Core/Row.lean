import Iona.Core.Alias

/-!
Effect rows: the write-kill of a body together with the paths it may write and read, and the
declared disjointness of its parameter roots. `HasCmd` is indexed by one row, so a callee body
is checked against the row of its call. The closed row allows everything, uses the closed kill
and declares no disjointness.
-/

namespace Iona

/-- A row's effect: how a write invalidates references, which paths the body may write and
read, and which pairs of abstract roots it declares disjoint. -/
structure Row where
  kill : Kill
  canWrite : Path → Bool
  canRead : Path → Bool
  dis : Var → Var → Bool

/-- The row of a closed program: the closed kill, and every path may be read and written. -/
def closed : Row := ⟨killWT, fun _ => true, fun _ => true, fun _ _ => false⟩

/-- A row with the given kill and no restriction on reads or writes or disjointness. -/
def Row.allow (K : Kill) : Row := ⟨K, fun _ => true, fun _ => true, fun _ _ => false⟩

/-- The disjointness relation of a callee's two parameter roots: the declared flag, for the pair of
roots in either order, and false elsewhere. -/
def disRel (ρ₁ ρ₂ : Var) (d : Bool) : Var → Var → Bool :=
  fun a b => d && decide ((a = ρ₁ ∧ b = ρ₂) ∨ (a = ρ₂ ∧ b = ρ₁))

/-- The row a call's body is checked under. Its parameter roots are `ρ₁`, `ρ₂`, declared
disjoint by `dis'`; a write or read through a parameter root is allowed exactly when it is in
the declared lists `W` and `Rd` (rooted at the parameter roots); any other path is a body-local
name, allowed when the caller does not own it (`Γc` has no entry). -/
def callRow (Γc : Ctx) (ρ₁ ρ₂ : Var) (dis' : Var → Var → Bool) (W : List (Path × Ty))
    (Rd : List Path) : Row where
  kill := killA (fun z => decide (z = ρ₁ ∨ z = ρ₂)) dis'
  canWrite := fun w =>
    if decide (w.root = ρ₁ ∨ w.root = ρ₂) then W.any (fun x => decide (x.1 = w))
    else (Γc w.root).isNone
  canRead := fun w =>
    if decide (w.root = ρ₁ ∨ w.root = ρ₂) then Rd.any (fun x => decide (x = w))
    else (Γc w.root).isNone
  dis := dis'

theorem callRow_canWrite_abs {Γc : Ctx} {ρ₁ ρ₂ : Var} {dis' : Var → Var → Bool}
    {W : List (Path × Ty)} {Rd : List Path} {w : Path} (h : w.root = ρ₁ ∨ w.root = ρ₂) :
    (callRow Γc ρ₁ ρ₂ dis' W Rd).canWrite w = W.any (fun x => decide (x.1 = w)) := by
  simp [callRow, h]

theorem callRow_canWrite_loc {Γc : Ctx} {ρ₁ ρ₂ : Var} {dis' : Var → Var → Bool}
    {W : List (Path × Ty)} {Rd : List Path} {w : Path} (h : ¬ (w.root = ρ₁ ∨ w.root = ρ₂)) :
    (callRow Γc ρ₁ ρ₂ dis' W Rd).canWrite w = (Γc w.root).isNone := by
  simp [callRow, h]

@[simp] theorem closed_kill : closed.kill = killWT := rfl

@[simp] theorem allow_kill (K : Kill) : (Row.allow K).kill = K := rfl

/-- Apply a caller's kill once for each path the callee may write. -/
def killAll (K : Kill) (ws : List (Path × Ty)) (Γ : Ctx) : Ctx :=
  ws.foldl (fun Γ w => K w.1 w.2 Γ) Γ

/-- The callee path `w`, rooted at one of the two parameter roots, as a caller path. -/
def argPath (ρ₁ : Var) (p₁ p₂ : Path) (w : Path) : Path :=
  ⟨(if w.root = ρ₁ then p₁ else p₂).root, (if w.root = ρ₁ then p₁ else p₂).steps ++ w.steps⟩

end Iona
