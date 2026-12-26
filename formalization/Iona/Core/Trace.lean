import Iona.Core.Eval

/-!
Access traces. `trace σ R c` is the list of accesses that `eval σ R c` performs, or `none` when
`eval` is stuck. Each case mirrors the corresponding case of `eval`: the same guards, and the
same intermediate states for the subterms.

A local name `x` is the path `⟨x, []⟩`, whether it names a store slot or a `RefEnv` binding.
Binding, moving or consuming `x` is a write of it; using it without change is a read. An access
through a reference records the concrete path the reference resolves to.
-/

namespace Iona

/-- One access of an evaluation: a read or a write of a path. -/
inductive Access where
  | read (p : Path)
  | write (p : Path)
  deriving DecidableEq, Repr

/-- The path of a local name: its store slot, or its `RefEnv` binding. -/
def loc (x : Var) : Path := ⟨x, []⟩

/-- The path an access touches. -/
def Access.path : Access → Path
  | .read p => p
  | .write p => p

/-- The accesses of `eval σ R c`, or `none` exactly when `eval σ R c` is `none`. -/
def trace : Store → RefEnv → Cmd → Option (List Access)
  | _, _, .skip => some []
  | σ, R, .seq c₁ c₂ =>
    (match eval σ R c₁ with
      | some (σ', R') => (trace σ R c₁).bind (fun t₁ => (trace σ' R' c₂).map (fun t₂ => t₁ ++ t₂))
      | none => none)
  | _, _, .lit x _ => some [.write (loc x)]
  | σ, _, .move x y =>
    (match σ y with
      | some _ => some [.write (loc y), .write (loc x)]
      | none => none)
  | σ, _, .copy x y =>
    (match σ y with
      | some _ => some [.read (loc y), .write (loc x)]
      | none => none)
  | σ, _, .pair x a b =>
    (match σ a, σ b with
      | some _, some _ => some [.write (loc a), .write (loc b), .write (loc x)]
      | _, _ => none)
  | σ, _, .inl x a _ =>
    (match σ a with
      | some _ => some [.write (loc a), .write (loc x)]
      | none => none)
  | σ, _, .inr x b _ =>
    (match σ b with
      | some _ => some [.write (loc b), .write (loc x)]
      | none => none)
  | σ, _, .unpair a b x =>
    (match σ x with
      | some (.pair _ _) => some [.write (loc x), .write (loc a), .write (loc b)]
      | _ => none)
  | σ, R, .case x y c₁ c₂ =>
    (match σ x with
      | some (.inl v) =>
        (trace (setSlot (setSlot σ x none) y (some v)) R c₁).map
          (fun t => [.write (loc x), .write (loc y)] ++ t)
      | some (.inr v) =>
        (trace (setSlot (setSlot σ x none) y (some v)) R c₂).map
          (fun t => [.write (loc x), .write (loc y)] ++ t)
      | _ => none)
  | _, _, .borrow r _ _ => some [.write (loc r)]
  | σ, R, .read x r =>
    (match R r with
      | some (_, p) =>
        (match resolve σ p with
          | some _ => some [.read (loc r), .read p, .write (loc x)]
          | none => none)
      | none => none)
  | σ, R, .assign r y =>
    (match R r, σ y with
      | some (_, p), some v =>
        (match write (setSlot σ y none) p v with
          | some _ => some [.read (loc r), .write (loc y), .write p]
          | none => none)
      | _, _ => none)
  | _, _, .drop x => some [.write (loc x)]
  | σ, R, .matchRef r y c₁ c₂ =>
    (match R r with
      | some (m, p) =>
        (match resolve σ p with
          | some (.inl _) =>
            (trace σ (setR R y (some (m, p.ext .inl))) c₁).map
              (fun t => [.read (loc r), .read p, .write (loc y)] ++ t)
          | some (.inr _) =>
            (trace σ (setR R y (some (m, p.ext .inr))) c₂).map
              (fun t => [.read (loc r), .read p, .write (loc y)] ++ t)
          | _ => none)
      | none => none)
  | _, R, .reborrow r s _ =>
    (match R s with
      | some _ => some [.read (loc s), .write (loc r)]
      | none => none)
  | _, R, .refcopy r s =>
    (match R s with
      | some _ => some [.read (loc s), .write (loc r)]
      | none => none)
  | σ, R, .call a₁ a₂ r₁ r₂ xp xa out dst _ _ _ body =>
    (match σ xa, R r₁, R r₂ with
      | some v, some (m₁, q₁), some (m₂, q₂) =>
        (match eval (setSlot (setSlot σ xa none) xp (some v))
            (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body,
          trace (setSlot (setSlot σ xa none) xp (some v))
            (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with
          | some (σ', R'), some tb =>
            (match σ' out, R' out with
              | some _, _ =>
                some ([.read (loc r₁), .read (loc r₂), .write (loc xa), .write (loc a₁),
                  .write (loc a₂), .write (loc xp)] ++ tb ++ [.write (loc out), .write (loc dst)])
              | none, some _ =>
                some ([.read (loc r₁), .read (loc r₂), .write (loc xa), .write (loc a₁),
                  .write (loc a₂), .write (loc xp)] ++ tb ++ [.read (loc out), .write (loc dst)])
              | none, none => none)
          | _, _ => none)
      | _, _, _ => none)

end Iona
