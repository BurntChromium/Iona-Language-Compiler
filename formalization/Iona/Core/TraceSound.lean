import Iona.Core.Trace

/-!
A trace exists exactly when the evaluation succeeds: `trace` checks the same guards as `eval` and
recurses on the same intermediate states.
-/

namespace Iona

/-- `trace` succeeds exactly when `eval` succeeds. -/
theorem trace_isSome_iff : ∀ (c : Cmd) (σ : Store) (R : RefEnv),
    (trace σ R c).isSome = (eval σ R c).isSome
  | .skip, σ, R => by simp [trace, eval]
  | .seq c₁ c₂, σ, R => by
    have h1 := trace_isSome_iff c₁ σ R
    have h2 := trace_isSome_iff c₂
    simp only [trace, eval]
    rcases hc : eval σ R c₁ with _ | ⟨σ', R'⟩ <;> rcases ht : trace σ R c₁ with _ | t₁ <;>
      simp_all
  | .lit x n, σ, R => by simp [trace, eval]
  | .move x y, σ, R => by
    cases h : σ y <;> simp [trace, eval, h]
  | .copy x y, σ, R => by
    cases h : σ y <;> simp [trace, eval, h]
  | .pair x a b, σ, R => by
    cases ha : σ a <;> cases hb : σ b <;> simp [trace, eval, ha, hb]
  | .inl x a t, σ, R => by
    cases h : σ a <;> simp [trace, eval, h]
  | .inr x b s, σ, R => by
    cases h : σ b <;> simp [trace, eval, h]
  | .unpair a b x, σ, R => by
    rcases hx : σ x with _ | v
    · simp [trace, eval, hx]
    · cases v <;> simp [trace, eval, hx]
  | .case x y c₁ c₂, σ, R => by
    rcases hx : σ x with _ | v
    · simp [trace, eval, hx]
    · cases v with
      | inl a =>
        simpa [trace, eval, hx] using trace_isSome_iff c₁ (setSlot (setSlot σ x none) y (some a)) R
      | inr b =>
        simpa [trace, eval, hx] using trace_isSome_iff c₂ (setSlot (setSlot σ x none) y (some b)) R
      | int n => simp [trace, eval, hx]
      | pair a b => simp [trace, eval, hx]
      | hole => simp [trace, eval, hx]
  | .borrow r m p, σ, R => by simp [trace, eval]
  | .read x r, σ, R => by
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [trace, eval, hR]
    · rcases hp : resolve σ p with _ | u <;> simp [trace, eval, hR, hp]
  | .assign r y, σ, R => by
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [trace, eval, hR]
    · rcases hy : σ y with _ | v
      · simp [trace, eval, hR, hy]
      · rcases hw : write (setSlot σ y none) p v with _ | σ2 <;> simp [trace, eval, hR, hy, hw]
  | .drop x, σ, R => by simp [trace, eval]
  | .matchRef r y c₁ c₂, σ, R => by
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [trace, eval, hR]
    · rcases hp : resolve σ p with _ | u
      · simp [trace, eval, hR, hp]
      · cases u with
        | inl a =>
          simpa [trace, eval, hR, hp] using
            trace_isSome_iff c₁ σ (setR R y (some (m, p.ext .inl)))
        | inr b =>
          simpa [trace, eval, hR, hp] using
            trace_isSome_iff c₂ σ (setR R y (some (m, p.ext .inr)))
        | int n => simp [trace, eval, hR, hp]
        | pair a b => simp [trace, eval, hR, hp]
        | hole => simp [trace, eval, hR, hp]
  | .reborrow r s step, σ, R => by
    cases hR : R s <;> simp [trace, eval, hR]
  | .refcopy r s, σ, R => by
    cases hR : R s <;> simp [trace, eval, hR]
  | .call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body, σ, R => by
    rcases hx : σ xa with _ | v
    · simp [trace, eval, hx]
    · rcases hr1 : R r₁ with _ | ⟨m₁, q₁⟩
      · simp [trace, eval, hx, hr1]
      · rcases hr2 : R r₂ with _ | ⟨m₂, q₂⟩
        · simp [trace, eval, hx, hr1, hr2]
        · have h := trace_isSome_iff body (setSlot (setSlot σ xa none) xp (some v))
            (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂)))
          simp only [trace, eval, hx, hr1, hr2]
          generalize hE : eval (setSlot (setSlot σ xa none) xp (some v))
            (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body = E at *
          generalize hT : trace (setSlot (setSlot σ xa none) xp (some v))
            (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body = T at *
          rcases E with _ | ⟨σ', R'⟩ <;> rcases T with _ | tb <;> simp at h ⊢
          rcases hs : σ' out with _ | vr <;> rcases hR' : R' out with _ | e <;> simp

end Iona
