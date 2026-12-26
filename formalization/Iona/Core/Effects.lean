import Iona.Core.Trace
import Iona.Core.TraceSound
import Iona.Core.Upd

/-!
The updates an evaluation performs. `effects σ R c` lists them case by case, mirroring `eval`:
`eval σ R c` is the list applied to `(σ, R)` (`eval_effects`), and every update writes a path that
`trace σ R c` records (`effects_traced`).

A `call` binds its parameter and its two reference names, runs the body's updates, then rebinds
every name the body's updates bind and both callee reference names to the caller's `R`. Only then
does it move the result, so the caller's `R` is restored before the result is bound.
-/

namespace Iona

/-- Rebind each listed name to the caller's `R` at that name. -/
def restoreR (R : RefEnv) (xs : List Var) : List Upd := xs.map (fun x => Upd.bind x (R x))

/-- The names an update list binds, in order. -/
def bindsOf : List Upd → List Var
  | [] => []
  | Upd.bind x _ :: us => x :: bindsOf us
  | Upd.slot _ _ :: us => bindsOf us
  | Upd.put _ _ :: us => bindsOf us

/-- The updates `eval σ R c` performs. Defined case by case, mirroring `eval`. A `call` ends by
binding every name its callee bound back to the caller's `R`, then moving the result. -/
def effects : Store → RefEnv → Cmd → Option (List Upd)
  | _, _, .skip => some []
  | σ, R, .seq c₁ c₂ =>
    (match effects σ R c₁ with
      | some U₁ =>
        (match applyAll U₁ σ R with
          | some (σ', R') => (effects σ' R' c₂).map (fun U₂ => U₁ ++ U₂)
          | none => none)
      | none => none)
  | _, _, .lit x n => some [Upd.slot x (some (.int n))]
  | σ, _, .move x y =>
    (match σ y with
      | some v => some [Upd.slot y none, Upd.slot x (some v)]
      | none => none)
  | σ, _, .copy x y =>
    (match σ y with
      | some v => some [Upd.slot x (some v)]
      | none => none)
  | σ, _, .pair x a b =>
    (match σ a, σ b with
      | some va, some vb =>
        some [Upd.slot a none, Upd.slot b none, Upd.slot x (some (.pair va vb))]
      | _, _ => none)
  | σ, _, .inl x a _ =>
    (match σ a with
      | some v => some [Upd.slot a none, Upd.slot x (some (.inl v))]
      | none => none)
  | σ, _, .inr x b _ =>
    (match σ b with
      | some v => some [Upd.slot b none, Upd.slot x (some (.inr v))]
      | none => none)
  | σ, _, .unpair a b x =>
    (match σ x with
      | some (.pair va vb) => some [Upd.slot x none, Upd.slot a (some va), Upd.slot b (some vb)]
      | _ => none)
  | σ, R, .case x y c₁ c₂ =>
    (match σ x with
      | some (.inl v) =>
        (effects (setSlot (setSlot σ x none) y (some v)) R c₁).map
          (fun U => Upd.slot x none :: Upd.slot y (some v) :: U)
      | some (.inr v) =>
        (effects (setSlot (setSlot σ x none) y (some v)) R c₂).map
          (fun U => Upd.slot x none :: Upd.slot y (some v) :: U)
      | _ => none)
  | _, _, .borrow r m p => some [Upd.bind r (some (m, p))]
  | σ, R, .read x r =>
    (match R r with
      | some (_, p) =>
        (match resolve σ p with
          | some u => some [Upd.slot x (some u)]
          | none => none)
      | none => none)
  | σ, R, .assign r y =>
    (match R r, σ y with
      | some (_, p), some v =>
        (match write (setSlot σ y none) p v with
          | some _ => some [Upd.slot y none, Upd.put p v]
          | none => none)
      | _, _ => none)
  | _, _, .drop x => some [Upd.slot x none]
  | σ, R, .matchRef r y c₁ c₂ =>
    (match R r with
      | some (m, p) =>
        (match resolve σ p with
          | some (.inl _) =>
            (effects σ (setR R y (some (m, p.ext .inl))) c₁).map
              (fun U => Upd.bind y (some (m, p.ext .inl)) :: U)
          | some (.inr _) =>
            (effects σ (setR R y (some (m, p.ext .inr))) c₂).map
              (fun U => Upd.bind y (some (m, p.ext .inr)) :: U)
          | _ => none)
      | none => none)
  | _, R, .reborrow r s step =>
    (match R s with
      | some (m, p) => some [Upd.bind r (some (m, p.ext step))]
      | none => none)
  | _, R, .refcopy r s =>
    (match R s with
      | some e => some [Upd.bind r e]
      | none => none)
  | σ, R, .call a₁ a₂ r₁ r₂ xp xa out dst _ _ _ body =>
    (match σ xa, R r₁, R r₂ with
      | some v, some (m₁, q₁), some (m₂, q₂) =>
        (match effects (setSlot (setSlot σ xa none) xp (some v))
            (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with
          | some Ub =>
            (match applyAll Ub (setSlot (setSlot σ xa none) xp (some v))
                (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) with
              | some (σ', R') =>
                (match σ' out, R' out with
                  | some vr, _ =>
                    some ([Upd.slot xa none, Upd.slot xp (some v),
                        Upd.bind a₁ (some (m₁, q₁)), Upd.bind a₂ (some (m₂, q₂))] ++ Ub ++
                      restoreR R (a₁ :: a₂ :: bindsOf Ub) ++
                      [Upd.slot out none, Upd.slot dst (some vr)])
                  | none, some e =>
                    some ([Upd.slot xa none, Upd.slot xp (some v),
                        Upd.bind a₁ (some (m₁, q₁)), Upd.bind a₂ (some (m₂, q₂))] ++ Ub ++
                      restoreR R (a₁ :: a₂ :: bindsOf Ub) ++
                      [Upd.bind dst (some e)])
                  | none, none => none)
              | none => none)
          | none => none)
      | _, _, _ => none)

theorem applyAll_append : ∀ (A B : List Upd) (σ : Store) (R : RefEnv),
    applyAll (A ++ B) σ R = (applyAll A σ R).bind (fun s => applyAll B s.1 s.2)
  | [], B, σ, R => by simp [applyAll]
  | u :: us, B, σ, R => by
    simp [applyAll, applyAll_append us B, Option.bind_assoc]

/-- Restoring a list of names to the caller's `R` sets each of them back, and keeps the rest. -/
theorem applyAll_restore (R : RefEnv) : ∀ (L : List Var) (σ : Store) (R' : RefEnv),
    applyAll (restoreR R L) σ R' = some (σ, fun z => if z ∈ L then R z else R' z)
  | [], σ, R' => by
    simp only [restoreR, List.map_nil, applyAll, Option.some.injEq, Prod.mk.injEq, true_and]
    funext z
    simp
  | x :: L, σ, R' => by
    have ih := applyAll_restore R L σ (setR R' x (R x))
    have hfun : (fun z => if z ∈ L then R z else setR R' x (R x) z) =
        (fun z => if z ∈ x :: L then R z else R' z) := by
      funext z
      by_cases hz : z = x
      · subst hz
        simp [setR]
      · simp [setR, hz]
    show applyAll (restoreR R L) σ (setR R' x (R x)) =
      some (σ, fun z => if z ∈ x :: L then R z else R' z)
    rw [ih, hfun]

/-- An update list leaves the `RefEnv` at every name it does not bind. -/
theorem applyAll_ref_unbound {z : Var} : ∀ (U : List Upd) (σ : Store) (R : RefEnv)
    (σ' : Store) (R' : RefEnv),
    applyAll U σ R = some (σ', R') → z ∉ bindsOf U → R' z = R z
  | [], σ, R, σ', R', h, _ => by
    simp only [applyAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rfl
  | Upd.slot x o :: us, σ, R, σ', R', h, hz => by
    simp only [applyAll, Upd.apply, Option.bind] at h
    exact applyAll_ref_unbound (z := z) us _ _ σ' R' h (by simpa [bindsOf] using hz)
  | Upd.put p v :: us, σ, R, σ', R', h, hz => by
    simp only [applyAll, Upd.apply] at h
    rcases hw : write σ p v with _ | σ2
    · simp [hw] at h
    · simp only [hw, Option.map_some, Option.bind_some] at h
      exact applyAll_ref_unbound (z := z) us _ _ σ' R' h (by simpa [bindsOf] using hz)
  | Upd.bind x e :: us, σ, R, σ', R', h, hz => by
    simp only [applyAll, Upd.apply, Option.bind] at h
    have hzx : z ≠ x := fun e' => hz (by simp [bindsOf, e'])
    have := applyAll_ref_unbound (z := z) us _ _ σ' R' h (fun h' => hz (by simp [bindsOf, h']))
    rw [this]
    simp [setR, hzx]

/-- Restoring the names of a list to the caller's `R` gives back `R`, when `R'` agrees with `R`
off the list. -/
theorem applyAll_restore' (R R' : RefEnv) (L : List Var) (σ : Store)
    (h : ∀ z, z ∉ L → R' z = R z) : applyAll (restoreR R L) σ R' = some (σ, R) := by
  have hf : (fun z => if z ∈ L then R z else R' z) = R := by
    funext z
    by_cases hz : z ∈ L
    · simp [hz]
    · simp [hz, h z hz]
  rw [applyAll_restore, hf]

/-- The parameter bindings of a call, in the order `eval` performs them. -/
theorem call_params (σ : Store) (R : RefEnv) (a₁ a₂ xp xa : Var) (v : Val) (e₁ e₂ : Option (Mode × Path)) :
    applyAll [Upd.slot xa none, Upd.slot xp (some v), Upd.bind a₁ e₁, Upd.bind a₂ e₂] σ R =
      some (setSlot (setSlot σ xa none) xp (some v), setR (setR R a₁ e₁) a₂ e₂) := rfl

/-- (1) Evaluation is applying the effects. -/
theorem eval_effects (σ : Store) (R : RefEnv) (c : Cmd) :
    eval σ R c = (effects σ R c).bind (fun U => applyAll U σ R) := by
  induction c generalizing σ R with
  | skip => rfl
  | seq c₁ c₂ ih₁ ih₂ =>
    simp only [eval, effects, ih₁]
    rcases hE : effects σ R c₁ with _ | U₁
    · rfl
    · simp only [Option.bind]
      rcases hA : applyAll U₁ σ R with _ | ⟨σ', R'⟩
      · rfl
      · show eval σ' R' c₂ = (Option.map (fun U₂ => U₁ ++ U₂) (effects σ' R' c₂)).bind
          (fun U => applyAll U σ R)
        rw [ih₂]
        rcases hE2 : effects σ' R' c₂ with _ | U₂
        · rfl
        · show applyAll U₂ σ' R' = applyAll (U₁ ++ U₂) σ R
          rw [applyAll_append, hA]
          rfl
  | lit x n => rfl
  | move x y =>
    rcases h : σ y with _ | v <;> simp [eval, effects, applyAll, Upd.apply, Option.bind, h]
  | copy x y =>
    rcases h : σ y with _ | v <;> simp [eval, effects, applyAll, Upd.apply, Option.bind, h]
  | pair x a b =>
    rcases ha : σ a with _ | va <;> rcases hb : σ b with _ | vb <;>
      simp [eval, effects, applyAll, Upd.apply, Option.bind, ha, hb]
  | inl x a t =>
    rcases h : σ a with _ | v <;> simp [eval, effects, applyAll, Upd.apply, Option.bind, h]
  | inr x b t =>
    rcases h : σ b with _ | v <;> simp [eval, effects, applyAll, Upd.apply, Option.bind, h]
  | unpair a b x =>
    rcases h : σ x with _ | v
    · simp [eval, effects, h]
    · cases v <;> simp [eval, effects, applyAll, Upd.apply, Option.bind, h]
  | case x y c₁ c₂ ih₁ ih₂ =>
    rcases hx : σ x with _ | v
    · simp [eval, effects, hx]
    · cases v with
      | inl a =>
        simp only [eval, effects, hx, ih₁]
        rcases effects (setSlot (setSlot σ x none) y (some a)) R c₁ with _ | U <;>
          simp [applyAll, Upd.apply, Option.bind]
      | inr b =>
        simp only [eval, effects, hx, ih₂]
        rcases effects (setSlot (setSlot σ x none) y (some b)) R c₂ with _ | U <;>
          simp [applyAll, Upd.apply, Option.bind]
      | int n => simp [eval, effects, hx]
      | pair a b => simp [eval, effects, hx]
      | hole => simp [eval, effects, hx]
  | borrow r m p => rfl
  | read x r =>
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [eval, effects, hR]
    · rcases hp : resolve σ p with _ | u <;>
        simp [eval, effects, hR, hp, applyAll, Upd.apply, Option.bind]
  | assign r y =>
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [eval, effects, hR]
    · rcases hy : σ y with _ | v
      · simp [eval, effects, hR, hy]
      · rcases hw : write (setSlot σ y none) p v with _ | σ2 <;>
          simp [eval, effects, hR, hy, hw, applyAll, Upd.apply, Option.bind]
  | drop x => rfl
  | matchRef r y c₁ c₂ ih₁ ih₂ =>
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [eval, effects, hR]
    · rcases hp : resolve σ p with _ | u
      · simp [eval, effects, hR, hp]
      · cases u with
        | inl a =>
          simp only [eval, effects, hR, hp, ih₁]
          rcases effects σ (setR R y (some (m, p.ext .inl))) c₁ with _ | U <;>
            simp [applyAll, Upd.apply, Option.bind]
        | inr b =>
          simp only [eval, effects, hR, hp, ih₂]
          rcases effects σ (setR R y (some (m, p.ext .inr))) c₂ with _ | U <;>
            simp [applyAll, Upd.apply, Option.bind]
        | int n => simp [eval, effects, hR, hp]
        | pair a b => simp [eval, effects, hR, hp]
        | hole => simp [eval, effects, hR, hp]
  | reborrow r s step =>
    rcases hR : R s with _ | ⟨m, p⟩ <;> simp [eval, effects, hR, applyAll, Upd.apply, Option.bind]
  | refcopy r s =>
    rcases hR : R s with _ | e <;> simp [eval, effects, hR, applyAll, Upd.apply, Option.bind]
  | call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body ih =>
    rcases hx : σ xa with _ | v
    · simp [eval, effects, hx]
    rcases h1 : R r₁ with _ | ⟨m₁, q₁⟩
    · simp [eval, effects, hx, h1]
    rcases h2 : R r₂ with _ | ⟨m₂, q₂⟩
    · simp [eval, effects, hx, h1, h2]
    simp only [eval, effects, hx, h1, h2, ih]
    rcases hE : effects (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with _ | Ub
    · simp [hE]
    rcases hA : applyAll Ub (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) with _ | ⟨σ', R'⟩
    · simp [hE, hA, Option.bind]
    have hback : ∀ z, z ∉ a₁ :: a₂ :: bindsOf Ub → R' z = R z := by
      intro z hz
      simp only [List.mem_cons, not_or] at hz
      rw [applyAll_ref_unbound Ub _ _ σ' R' hA hz.2.2, setR_ne _ _ _ _ hz.2.1, setR_ne _ _ _ _ hz.1]
    have hPU : applyAll ([Upd.slot xa none, Upd.slot xp (some v),
        Upd.bind a₁ (some (m₁, q₁)), Upd.bind a₂ (some (m₂, q₂))] ++ Ub) σ R = some (σ', R') := by
      rw [applyAll_append, call_params]
      exact hA
    have hfull : applyAll ([Upd.slot xa none, Upd.slot xp (some v),
        Upd.bind a₁ (some (m₁, q₁)), Upd.bind a₂ (some (m₂, q₂))] ++ Ub ++
        restoreR R (a₁ :: a₂ :: bindsOf Ub)) σ R = some (σ', R) := by
      rw [applyAll_append, hPU]
      exact applyAll_restore' R R' _ σ' hback
    have htail : ∀ tl : List Upd, applyAll ([Upd.slot xa none, Upd.slot xp (some v),
        Upd.bind a₁ (some (m₁, q₁)), Upd.bind a₂ (some (m₂, q₂))] ++ Ub ++
        restoreR R (a₁ :: a₂ :: bindsOf Ub) ++ tl) σ R = applyAll tl σ' R := by
      intro tl
      rw [applyAll_append, hfull]
      rfl
    rcases hσ : σ' out with _ | vr <;> rcases hR' : R' out with _ | e
    · simp [hA, hσ, hR']
    · simp only [hA, hσ, hR', Option.bind, htail, applyAll, Upd.apply]
      try rfl
    · simp only [hA, hσ, hR', Option.bind, htail, applyAll, Upd.apply]
      try rfl
    · simp only [hA, hσ, hR', Option.bind, htail, applyAll, Upd.apply]
      try rfl

end Iona
