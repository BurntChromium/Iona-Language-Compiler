import Iona.Core.Context

/-!
The reference-aware evaluator. Stuck cases return `none`; it performs no
invalidation.
-/

namespace Iona

/-- The reference-aware evaluator. Stuck cases return `none`; it performs no invalidation. -/
def eval : Store → RefEnv → Cmd → Option (Store × RefEnv)
  | σ, R, .skip => some (σ, R)
  | σ, R, .seq c₁ c₂ =>
    (match eval σ R c₁ with
      | some (σ', R') => eval σ' R' c₂
      | none => none)
  | σ, R, .lit x n => some (setSlot σ x (some (.int n)), R)
  | σ, R, .move x y =>
    (match σ y with
      | some v => some (setSlot (setSlot σ y none) x (some v), R)
      | none => none)
  | σ, R, .copy x y =>
    (match σ y with
      | some v => some (setSlot σ x (some v), R)
      | none => none)
  | σ, R, .pair x a b =>
    (match σ a, σ b with
      | some va, some vb =>
        some (setSlot (setSlot (setSlot σ a none) b none) x (some (.pair va vb)), R)
      | _, _ => none)
  | σ, R, .inl x a _ =>
    (match σ a with
      | some v => some (setSlot (setSlot σ a none) x (some (.inl v)), R)
      | none => none)
  | σ, R, .inr x b _ =>
    (match σ b with
      | some v => some (setSlot (setSlot σ b none) x (some (.inr v)), R)
      | none => none)
  | σ, R, .unpair a b x =>
    (match σ x with
      | some (.pair va vb) => some (setSlot (setSlot (setSlot σ x none) a (some va)) b (some vb), R)
      | _ => none)
  | σ, R, .case x y c₁ c₂ =>
    (match σ x with
      | some (.inl v) => eval (setSlot (setSlot σ x none) y (some v)) R c₁
      | some (.inr v) => eval (setSlot (setSlot σ x none) y (some v)) R c₂
      | _ => none)
  | σ, R, .borrow r m p => some (σ, setR R r (some (m, p)))
  | σ, R, .read x r =>
    (match R r with
      | some (_, p) =>
        (match resolve σ p with
          | some u => some (setSlot σ x (some u), R)
          | none => none)
      | none => none)
  | σ, R, .assign r y =>
    (match R r, σ y with
      | some (_, p), some v =>
        (match write (setSlot σ y none) p v with
          | some σ' => some (σ', R)
          | none => none)
      | _, _ => none)
  | σ, R, .drop x => some (setSlot σ x none, R)
  | σ, R, .matchRef r y c₁ c₂ =>
    (match R r with
      | some (m, p) =>
        (match resolve σ p with
          | some (.inl _) => eval σ (setR R y (some (m, p.ext .inl))) c₁
          | some (.inr _) => eval σ (setR R y (some (m, p.ext .inr))) c₂
          | _ => none)
      | none => none)
  | σ, R, .reborrow r s step =>
    (match R s with
      | some (m, p) => some (σ, setR R r (some (m, p.ext step)))
      | none => none)
  | σ, R, .refcopy r s =>
    (match R s with
      | some e => some (σ, setR R r (some e))
      | none => none)
  | σ, R, .call a₁ a₂ r₁ r₂ xp xa out dst _ _ _ body =>
    (match σ xa, R r₁, R r₂ with
      | some v, some (m₁, q₁), some (m₂, q₂) =>
        (match eval (setSlot (setSlot σ xa none) xp (some v))
            (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with
          | some (σ', R') =>
            (match σ' out, R' out with
              | some vr, _ => some (setSlot (setSlot σ' out none) dst (some vr), R)
              | none, some e => some (σ', setR R dst (some e))
              | none, none => none)
          | none => none)
      | _, _, _ => none)

end Iona
