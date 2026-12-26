import Iona.Core.Context
import Iona.Store.Lemmas

/-!
Frames: the caller's side of a callee check. A frame fixes the caller's store typing `T0`
(slots the callee cannot name), which of the callee's names are abstract roots (`isAbs`), and
the instantiation `θ` of each abstract root by a caller path. The invariant `Inv` is indexed by
a frame. The closed frame has no caller slots, no abstract roots and the identity
instantiation, so closed programs are the instance `Frame.closed`.

Recursion is out of scope, and callee bodies do not rename caller names.
-/

namespace Iona

/-- The concrete path of a callee path: an abstract root goes to its caller path, with the
callee steps appended; any other path is its own concrete path. -/
def inst (isAbs : Var → Bool) (θ : Var → Path) (q : Path) : Path :=
  if isAbs q.root then ⟨(θ q.root).root, (θ q.root).steps ++ q.steps⟩ else q

/-- The caller's side of a callee check. -/
structure Frame where
  T0 : StoreTy
  isAbs : Var → Bool
  θ : Var → Path

namespace Frame

/-- Instantiate a callee path in a frame. -/
def ι (F : Frame) (q : Path) : Path := inst F.isAbs F.θ q

/-- The closed frame: no caller slots, no abstract roots. -/
def closed : Frame := ⟨fun _ => none, fun _ => false, fun _ => ⟨0, []⟩⟩

end Frame

theorem ι_of_free {F : Frame} {q : Path} (h : F.isAbs q.root = false) : F.ι q = q := by
  simp [Frame.ι, inst, h]

theorem ι_ext (F : Frame) (p : Path) (s : Step) : F.ι (p.ext s) = (F.ι p).ext s := by
  by_cases h : F.isAbs p.root = true
  · simp [Frame.ι, inst, Path.ext, h, List.append_assoc]
  · have h' : F.isAbs p.root = false := by simpa using h
    simp [Frame.ι, inst, Path.ext, h']

/-- The caller's store typing seen through a frame: the owned locals of `Γ`, else the caller
slots of `F`. -/
def fTy (F : Frame) (Γ : Ctx) : StoreTy := fun x =>
  match storeTyOf Γ x with
  | some τ => some τ
  | none => F.T0 x

theorem fTy_of_some {F : Frame} {Γ : Ctx} {x : Var} {τ : Ty} (h : storeTyOf Γ x = some τ) :
    fTy F Γ x = some τ := by
  simp [fTy, h]

theorem fTy_of_none {F : Frame} {Γ : Ctx} {x : Var} (h : storeTyOf Γ x = none) :
    fTy F Γ x = F.T0 x := by
  simp [fTy, h]

theorem fTy_pt {F : Frame} {Γ Γ' : Ctx} {z : Var} (h : storeTyOf Γ' z = storeTyOf Γ z) :
    fTy F Γ' z = fTy F Γ z := by
  simp [fTy, h]

theorem fTy_congr {F : Frame} {Γ Γ' : Ctx} (h : storeTyOf Γ' = storeTyOf Γ) :
    fTy F Γ' = fTy F Γ := by
  funext z
  exact fTy_pt (congrFun h z)

/-- The root condition of a live reference `q`: either an owned local root (not abstract), or an
abstract root whose caller image lies in a caller slot. -/
def RootOK (F : Frame) (Γ : Ctx) (q : Path) : Prop :=
  (F.isAbs q.root = false ∧ ∃ τ₀, Γ q.root = some (.owned τ₀)) ∨
  (F.isAbs q.root = true ∧ F.T0 (F.ι q).root ≠ none)

/-- The write-kill interface that the invariant needs. `keep`: a kill only turns a reference into
`gone`, and leaves every other entry as it was. `survive`: a reference the kill leaves alone
keeps its concrete image out of any variant extension of the written image. -/
structure KillSound (F : Frame) (K : Kill) : Prop where
  keep : ∀ (w : Path) (tw : Ty) (Γ : Ctx) (z : Var),
    K w tw Γ z = Γ z ∨ (K w tw Γ z = some .gone ∧ ∃ m ps t, Γ z = some (.ref m ps t))
  /-- A kill that leaves a reference alone leaves each of its origins `q` alone: no origin's
  concrete image is a variant extension of the written image. -/
  survive : ∀ (Γ : Ctx) (z : Var) (m : Mode) (ps : List Path) (t : Ty) (w : Path) (tw : Ty),
    (∀ x, Γ x ≠ some .gone → F.T0 x = none ∧ F.isAbs x = false) →
    Γ z = some (.ref m ps t) → K w tw Γ z = Γ z →
    ∀ q ∈ ps, pathTy (fTy F Γ) (F.ι w) = some tw → pathTy (fTy F Γ) (F.ι q) = some t →
    RootOK F Γ q → RootOK F Γ w →
    ¬ ((F.ι q).root = (F.ι w).root ∧ ∃ s, (F.ι q).steps = (F.ι w).steps ++ s ∧
      (Step.inl ∈ s ∨ Step.inr ∈ s))

/-- A write to `π` reaches `q` by a payload step: `q` is `π` followed by a path that passes
through a sum variant. -/
def PayExt (π q : Path) : Prop :=
  q.root = π.root ∧ ∃ s, q.steps = π.steps ++ s ∧ (Step.inl ∈ s ∨ Step.inr ∈ s)

end Iona
