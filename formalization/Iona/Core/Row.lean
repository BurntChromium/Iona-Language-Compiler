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

/-- The caller paths a callee path `w` may denote: `w` rebased onto each origin of its parameter. -/
def argPaths (ρ₁ : Var) (P₁ P₂ : List Path) (w : Path) : List Path :=
  (if w.root = ρ₁ then P₁ else P₂).map (fun p => ⟨p.root, p.steps ++ w.steps⟩)

/-- The caller path of the actual origins is one of the caller paths of the set. -/
theorem argPath_mem_argPaths {ρ₁ : Var} {P₁ P₂ : List Path} {p₁ p₂ : Path} (w : Path)
    (h₁ : p₁ ∈ P₁) (h₂ : p₂ ∈ P₂) : argPath ρ₁ p₁ p₂ w ∈ argPaths ρ₁ P₁ P₂ w := by
  by_cases hw : w.root = ρ₁
  · rw [argPath, argPaths, if_pos hw, if_pos hw]
    exact List.mem_map_of_mem h₁
  · rw [argPath, argPaths, if_neg hw, if_neg hw]
    exact List.mem_map_of_mem h₂

/-- The kill list of a call: each declared write, under every caller origin of its root. -/
def callKills (ρ₁ : Var) (P₁ P₂ : List Path) (W : List (Path × Ty)) : List (Path × Ty) :=
  W.flatMap (fun w => (argPaths ρ₁ P₁ P₂ w.1).map (fun q => (q, w.2)))

/-- For single origins, the call's kill list is the declared writes rebased on the two paths. -/
theorem callKills_singleton (ρ₁ : Var) (p₁ p₂ : Path) (W : List (Path × Ty)) :
    callKills ρ₁ [p₁] [p₂] W = W.map (fun w => (argPath ρ₁ p₁ p₂ w.1, w.2)) := by
  unfold callKills
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [List.flatMap_cons, List.map_cons, ← ih]
    by_cases hw : w.1.root = ρ₁ <;> simp [argPaths, argPath, hw]

/-- The origins of a returned reference: the caller paths of each callee origin. -/
def retOrigins (ρ₁ : Var) (P₁ P₂ : List Path) (qs : List Path) : List Path :=
  qs.flatMap (argPaths ρ₁ P₁ P₂)

/-- A callee origin rebased on the actual caller origins is one of the returned origins. -/
theorem argPath_mem_retOrigins {ρ₁ : Var} {P₁ P₂ qs : List Path} {p₁ p₂ q : Path}
    (h₁ : p₁ ∈ P₁) (h₂ : p₂ ∈ P₂) (hq : q ∈ qs) :
    argPath ρ₁ p₁ p₂ q ∈ retOrigins ρ₁ P₁ P₂ qs :=
  List.mem_flatMap.mpr ⟨q, hq, argPath_mem_argPaths q h₁ h₂⟩

end Iona

