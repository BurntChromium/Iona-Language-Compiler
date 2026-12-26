import Iona.Core.Typing
import Iona.Core.Join
import Iona.Core.Alias

/-!
The closure contract. A higher-order body meets an unknown closure only through its contract: the
caller paths `ws` the invocation may write, with their types, and the destination it binds.
`havocCtx` is the caller context after such an invocation. `havoc_below_call` says that the context
a real invocation produces lies above it (`Below`), when its declared writes are in `ws`.

The lemma uses one property of the write kill, `KillRef`: whether a write kills a reference depends
only on that reference's origins and type, and a non-reference is left alone. A kill that only
satisfies the keep-style interface of `KillSound` does not suffice, because its effect can depend on
the order of the writes. `killWT` and `killA` both satisfy `KillRef`.
-/

namespace Iona

/-- The property of a write kill that the contract uses, with the kill condition `cond`. For a
reference entry `ref m ps t`, the kill ends the entry exactly when `cond w tw ps t` holds, and
leaves it otherwise. A non-reference entry is left alone. The decision depends on the entry only. -/
def KillRef (K : Kill) (cond : Path → Ty → List Path → Ty → Bool) : Prop :=
  (∀ w tw Γ z m ps t, Γ z = some (.ref m ps t) →
      K w tw Γ z = if cond w tw ps t = true then some .gone else Γ z) ∧
  (∀ w tw Γ z, (∀ m ps t, Γ z ≠ some (.ref m ps t)) → K w tw Γ z = Γ z)

/-- A write kill with some local kill condition. -/
def KillLocal (K : Kill) : Prop := ∃ cond, KillRef K cond

/-- The closed kill is local: a reference dies when a written path lies strictly inside its
origin. -/
theorem killWT_local : KillRef killWT (fun w _ ps _ => ps.any (strictB w)) := by
  constructor
  · intro w tw Γ z m ps t hz
    simp [killWT, killW, hz]
  · intro w tw Γ z hz
    unfold killWT killW
    cases hΓ : Γ z with
    | none => rfl
    | some e =>
      cases e with
      | owned τ => rfl
      | gone => rfl
      | ref m ps t => exact absurd hΓ (hz m ps t)

/-- The callee kill is local, with the condition of `killA`. -/
theorem killA_local (isAbs : Var → Bool) (dis : Var → Var → Bool) :
    KillRef (killA isAbs dis) (fun w tw ps t => ps.any (fun q => strictB w q ||
      (isAbs w.root && isAbs q.root && decide (w.root ≠ q.root) && !dis w.root q.root &&
        Ty.inPayloadB t tw))) := by
  constructor
  · intro w tw Γ z m ps t hz
    simp [killA, hz]
  · intro w tw Γ z hz
    unfold killA
    cases hΓ : Γ z with
    | none => rfl
    | some e =>
      cases e with
      | owned τ => rfl
      | gone => rfl
      | ref m ps t => exact absurd hΓ (hz m ps t)

/-- A kill applied to a context leaves a non-reference entry as it was. -/
theorem killAll_nonref {K : Kill} {cond : Path → Ty → List Path → Ty → Bool}
    (hK : KillRef K cond) (z : Var) (ws : List (Path × Ty)) :
    ∀ Γ : Ctx, (∀ m ps t, Γ z ≠ some (.ref m ps t)) → killAll K ws Γ z = Γ z := by
  obtain ⟨-, hn⟩ := hK
  induction ws with
  | nil => intro Γ _; rfl
  | cons w ws ih =>
    intro Γ hz
    have h1 := hn w.1 w.2 Γ z hz
    show killAll K ws (K w.1 w.2 Γ) z = Γ z
    rw [ih _ (fun m ps t => by rw [h1]; exact hz m ps t), h1]

/-- The effect of a kill sequence on a reference entry: the entry is ended when some write in the
sequence has a kill condition that holds for its origins and type; otherwise it stays. -/
theorem killAll_ref {K : Kill} {cond : Path → Ty → List Path → Ty → Bool}
    (hK : KillRef K cond) (z : Var) (m : Mode) (ps : List Path) (t : Ty) :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx), Γ z = some (.ref m ps t) →
      killAll K ws Γ z =
        if ws.any (fun x => cond x.1 x.2 ps t) = true then some .gone else Γ z := by
  obtain ⟨hr, hn⟩ := hK
  intro ws
  induction ws with
  | nil => intro Γ _; simp [killAll]
  | cons w ws ih =>
    intro Γ hz
    by_cases hc : cond w.1 w.2 ps t = true
    · have h1 : K w.1 w.2 Γ z = some .gone := by
        rw [hr w.1 w.2 Γ z m ps t hz, if_pos hc]
      have hg : killAll K ws (K w.1 w.2 Γ) z = some .gone := by
        rw [killAll_nonref ⟨hr, hn⟩ z ws _ (fun m' ps' t' => by rw [h1]; exact fun e => by cases e),
          h1]
      show killAll K ws (K w.1 w.2 Γ) z = _
      rw [hg]
      simp [List.any_cons, hc]
    · have h1 : K w.1 w.2 Γ z = Γ z := by
        rw [hr w.1 w.2 Γ z m ps t hz, if_neg hc]
      show killAll K ws (K w.1 w.2 Γ) z = _
      have hc' : cond w.1 w.2 ps t = false := by simpa using hc
      rw [ih _ (by rw [h1]; exact hz), h1]
      simp only [List.any_cons, hc', Bool.false_or]

/-- A kill sequence over a larger list of writes is below one over a smaller list, provided the
kill condition is local (`KillRef`). The larger sequence may end references the smaller leaves
alive, and nothing else. -/
theorem killAll_below {K : Kill} {cond : Path → Ty → List Path → Ty → Bool}
    (hK : KillRef K cond) {ws0 ws : List (Path × Ty)} (hsub : ∀ x ∈ ws0, x ∈ ws) (Γ : Ctx) :
    Below (killAll K ws Γ) (killAll K ws0 Γ) := by
  intro z
  by_cases hr : ∃ m ps t, Γ z = some (.ref m ps t)
  · obtain ⟨m, ps, t, hz⟩ := hr
    rw [killAll_ref hK z m ps t ws Γ hz, killAll_ref hK z m ps t ws0 Γ hz]
    by_cases ha : ws0.any (fun x => cond x.1 x.2 ps t) = true
    · have hb : ws.any (fun x => cond x.1 x.2 ps t) = true := by
        obtain ⟨x, hx, hcx⟩ := List.any_eq_true.mp ha
        exact List.any_eq_true.mpr ⟨x, hsub x hx, hcx⟩
      rw [if_pos ha, if_pos hb]
      exact Or.inl rfl
    · rw [if_neg ha]
      by_cases hb : ws.any (fun x => cond x.1 x.2 ps t) = true
      · rw [if_pos hb]
        exact Or.inr (Or.inl ⟨rfl, fun τ h => by rw [hz] at h; cases h⟩)
      · rw [if_neg hb]
        exact Or.inl rfl
  · rw [killAll_nonref hK z ws Γ (fun m ps t h => hr ⟨m, ps, t, h⟩),
      killAll_nonref hK z ws0 Γ (fun m ps t h => hr ⟨m, ps, t, h⟩)]
    exact Or.inl rfl

/-- The caller context after an invocation that may perform any write in `ws`: the owned argument
`xa` is consumed, the writes are killed, and the result `dst` is bound as an owned value of type
`τd`. -/
def havocCtx (K : Kill) (ws : List (Path × Ty)) (Γ : Ctx) (xa dst : Var) (τd : Ty) : Ctx :=
  setC (killAll K ws (consumeVar Γ xa)) dst (some (.owned τd))

/-- The contract lemma. A call whose declared writes, as caller paths for the actual origins of
its reference arguments, all lie in `ws` produces a context above `havocCtx`, when its result is an
owned `τd`. The writes of the call are a subset of `ws`, and `killAll_below` absorbs the rest. -/
theorem havoc_below_call {E : Row} (hK : KillLocal E.kill) {Γ Γ' : Ctx}
    {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var} {decl : Decl} {body : Cmd}
    {ws : List (Path × Ty)} {τd : Ty}
    (h : HasCmd E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ')
    (hres : Γ' dst = some (.owned τd))
    (hW : ∀ m₁ P₁ t₁ m₂ P₂ t₂, consumeVar Γ xa r₁ = some (.ref m₁ P₁ t₁) →
      consumeVar Γ xa r₂ = some (.ref m₂ P₂ t₂) → ∀ e ∈ callKills ρ₁ P₁ P₂ decl.W, e ∈ ws) :
    Below (havocCtx E.kill ws Γ xa dst τd) Γ' := by
  obtain ⟨cond, hK⟩ := hK
  cases h with
  | call _ hr1 hr2 _ _ _ _ _ _ hret =>
    obtain ⟨v, rfl⟩ := hret.setC_eq
    rw [setC_self] at hres
    obtain rfl := Option.some.inj hres
    intro z
    by_cases hz : z = dst
    · rw [hz]
      unfold havocCtx
      rw [setC_self, setC_self]
      exact Or.inl rfl
    · unfold havocCtx
      rw [setC_ne _ _ hz, setC_ne _ _ hz]
      exact killAll_below hK (hW _ _ _ _ _ _ hr1 hr2) (consumeVar Γ xa) z

end Iona
