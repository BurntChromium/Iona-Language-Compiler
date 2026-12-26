import Iona.Core.Context
import Iona.Store.Payload

/-!
The write kill for callee bodies (P1 step 1). Parameters are references into roots the
caller owns; two different parameter roots may or may not be declared disjoint. A write
through one parameter kills every reference that extends the written path, and every
reference into another, not-disjoint abstract root whose type is a payload type of the
written type. Closed programs use `killWT` instead; `killA` with no abstract roots is `killW`.
-/

namespace Iona

/-- The callee write kill. `isAbs` marks abstract parameter roots and `dis` declares two roots
disjoint. An entry `ref _ q t` dies when the written path `w` strictly prefixes `q`, or when
`w` and `q` are in different abstract roots that are not declared disjoint and `t` is a payload
type of the written type `tw`. -/
def killA (isAbs : Var → Bool) (dis : Var → Var → Bool) : Kill := fun w tw Γ z =>
  match Γ z with
  | some (.ref _ ps t) =>
    if ps.any (fun q => strictB w q ||
        (isAbs w.root && isAbs q.root && decide (w.root ≠ q.root) &&
          !dis w.root q.root && Ty.inPayloadB t tw))
    then some .gone else Γ z
  | _ => Γ z

/-- With no abstract roots, the callee kill is the closed kill. -/
theorem killA_no_abs (dis : Var → Var → Bool) (w : Path) (tw : Ty) (Γ : Ctx) :
    killA (fun _ => false) dis w tw Γ = killWT w tw Γ := by
  funext z
  unfold killA killWT killW
  cases h : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m ps t => simp

/-- The callee kill keeps every entry or ends it: a kill only turns a reference into `gone`. -/
theorem killA_or (isAbs : Var → Bool) (dis : Var → Var → Bool) (w : Path) (tw : Ty) (Γ : Ctx)
    (z : Var) : killA isAbs dis w tw Γ z = Γ z ∨ killA isAbs dis w tw Γ z = some .gone := by
  unfold killA
  match hz : Γ z with
  | none => exact Or.inl rfl
  | some (.owned _) => exact Or.inl rfl
  | some .gone => exact Or.inl rfl
  | some (.ref m q t) =>
    dsimp only
    split <;> simp

end Iona
