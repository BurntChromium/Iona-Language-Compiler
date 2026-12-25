import Iona.Store.Basic

/-!
Static types of paths and well-typed stores: `Ty.at`, `pathTy`, `WellTyped`
and the lemmas that relate values to their static types.
-/

namespace Iona

/-! ## Static types of paths and well-typed stores -/

/-- The static type reached by a step list from a type; `none` when a step does not fit. -/
def Ty.at : Ty → List Step → Option Ty
  | τ, [] => some τ
  | .prod a _, .fst :: s => Ty.at a s
  | .prod _ b, .snd :: s => Ty.at b s
  | .sum a _, .inl :: s => Ty.at a s
  | .sum _ b, .inr :: s => Ty.at b s
  | _, _ => none

/-- Static type of each store slot. -/
abbrev StoreTy := Var → Option Ty

/-- Static type of the location a path names. -/
def pathTy (T : StoreTy) (p : Path) : Option Ty :=
  match T p.root with
  | some τ => Ty.at τ p.steps
  | none => none

/-- Every slot holds a value of its static type, or neither is present. -/
def WellTyped (T : StoreTy) (σ : Store) : Prop :=
  ∀ x, (σ x = none ∧ T x = none) ∨ ∃ v τ, σ x = some v ∧ T x = some τ ∧ HasTy v τ

theorem WellTyped.slot {T : StoreTy} {σ : Store} (h : WellTyped T σ) {x : Var} {R : Val}
    {τ : Ty} (hσ : σ x = some R) (hT : T x = some τ) : HasTy R τ := by
  rcases h x with ⟨h1, _⟩ | ⟨v, τ', hv, hτ', hty⟩
  · simp [hσ] at h1
  · rw [hσ] at hv
    rw [hT] at hτ'
    obtain rfl := Option.some.inj hv
    obtain rfl := Option.some.inj hτ'
    exact hty

theorem Ty.at_nil (τ : Ty) : Ty.at τ [] = some τ := by
  cases τ <;> rfl

theorem Ty.at_append (s r : List Step) : ∀ (τ : Ty),
    Ty.at τ (s ++ r) = (Ty.at τ s).bind (fun x => Ty.at x r) := by
  induction s with
  | nil => intro τ; simp [Ty.at_nil]
  | cons x s ih =>
    intro τ
    cases τ with
    | int => cases x <;> rfl
    | prod a b =>
      cases x with
      | fst => exact ih a
      | snd => exact ih b
      | inl => rfl
      | inr => rfl
    | sum a b =>
      cases x with
      | inl => exact ih a
      | inr => exact ih b
      | fst => rfl
      | snd => rfl

/-- Reading a value along a path gives a value of the path's static type. -/
theorem get_typed (s : List Step) : ∀ (R u : Val) (τ τ' : Ty),
    HasTy R τ → R.get s = some u → Ty.at τ s = some τ' → HasTy u τ' := by
  induction s with
  | nil =>
    intro R u τ τ' hR hget hat
    rw [get_nil_of_ne_hole hR.ne_hole] at hget
    rw [Ty.at_nil] at hat
    obtain rfl := Option.some.inj hget
    obtain rfl := Option.some.inj hat
    exact hR
  | cons x s ih =>
    intro R u τ τ' hR hget hat
    cases hR with
    | int n => cases x <;> simp [Val.get] at hget
    | pair ha hb =>
      cases x with
      | fst => exact ih _ _ _ _ ha hget hat
      | snd => exact ih _ _ _ _ hb hget hat
      | inl => simp [Val.get] at hget
      | inr => simp [Val.get] at hget
    | inl ha =>
      cases x with
      | inl => exact ih _ _ _ _ ha hget hat
      | _ => simp [Val.get] at hget
    | inr hb =>
      cases x with
      | inr => exact ih _ _ _ _ hb hget hat
      | _ => simp [Val.get] at hget

/-- A resolved value of a well-typed store has the static type of its path. -/
theorem resolve_wellTyped {T : StoreTy} {σ : Store} (hwt : WellTyped T σ) {q : Path}
    {u : Val} {τq : Ty} (hu : resolve σ q = some u) (hτq : pathTy T q = some τq) :
    HasTy u τq := by
  unfold resolve at hu
  unfold pathTy at hτq
  cases hσ : σ q.root with
  | none => simp [hσ] at hu
  | some R =>
    cases hT : T q.root with
    | none => simp [hT] at hτq
    | some τR =>
      simp only [hσ] at hu
      simp only [hT] at hτq
      exact get_typed q.steps R u τR τq (hwt.slot hσ hT) hu hτq

/-- Replacing a subtree by a value of its static type keeps the enclosing value well typed. -/
theorem set_typed (v : Val) (τ : Ty) (hv : HasTy v τ) (r : List Step) :
    ∀ (u u' : Val) (τq : Ty), HasTy u τq → Ty.at τq r = some τ →
      u.set r v = some u' → HasTy u' τq := by
  induction r with
  | nil =>
    intro u u' τq hu hat hset
    rw [set_nil_of_ne_hole hu.ne_hole] at hset
    rw [Ty.at_nil] at hat
    obtain rfl := Option.some.inj hset
    obtain rfl := Option.some.inj hat
    exact hv
  | cons x r ih =>
    intro u u' τq hu hat hset
    cases hu with
    | int n => cases x <;> simp [Val.set] at hset
    | pair ha hb =>
      cases x with
      | fst =>
        obtain ⟨a', ha', rfl⟩ := set_pair_fst hset
        exact HasTy.pair (ih _ _ _ ha hat ha') hb
      | snd =>
        obtain ⟨b', hb', rfl⟩ := set_pair_snd hset
        exact HasTy.pair ha (ih _ _ _ hb hat hb')
      | inl => simp [Val.set] at hset
      | inr => simp [Val.set] at hset
    | inl ha =>
      cases x with
      | inl =>
        obtain ⟨a', ha', rfl⟩ := set_inl hset
        exact HasTy.inl (ih _ _ _ ha hat ha')
      | _ => simp [Val.set] at hset
    | inr hb =>
      cases x with
      | inr =>
        obtain ⟨b', hb', rfl⟩ := set_inr hset
        exact HasTy.inr (ih _ _ _ hb hat hb')
      | _ => simp [Val.set] at hset

theorem pathTy_ext (T : StoreTy) (p : Path) (s : Step) :
    pathTy T (p.ext s) = (pathTy T p).bind (fun τ => Ty.at τ [s]) := by
  have hroot : (p.ext s).root = p.root := rfl
  have hsteps : (p.ext s).steps = p.steps ++ [s] := rfl
  unfold pathTy
  rw [hroot, hsteps]
  cases hT : T p.root with
  | none => rfl
  | some τR => exact Ty.at_append p.steps [s] τR

/-- Reading along steps that are all projections of a pair gives a value at the static type. -/
theorem get_fst_snd (s : List Step) : ∀ (v : Val) (τ τ' : Ty),
    HasTy v τ → (∀ x ∈ s, x = .fst ∨ x = .snd) → Ty.at τ s = some τ' → ∃ u, v.get s = some u := by
  induction s with
  | nil => intro v τ τ' hv _ _; exact ⟨v, get_nil_of_ne_hole hv.ne_hole⟩
  | cons x s ih =>
    intro v τ τ' hv hp hat
    have hx : x = .fst ∨ x = .snd := hp x (by simp)
    have hs : ∀ y ∈ s, y = .fst ∨ y = .snd := fun y hy => hp y (by simp [hy])
    cases x with
    | fst =>
      cases hv with
      | pair ha hb => exact ih _ _ _ ha hs hat
      | int => simp [Ty.at] at hat
      | inl => simp [Ty.at] at hat
      | inr => simp [Ty.at] at hat
    | snd =>
      cases hv with
      | pair ha hb => exact ih _ _ _ hb hs hat
      | int => simp [Ty.at] at hat
      | inl => simp [Ty.at] at hat
      | inr => simp [Ty.at] at hat
    | inl => simp at hx
    | inr => simp at hx

/-- The static type of a path extended by a step list, from the type of its prefix. -/
theorem pathTy_append (T : StoreTy) (r : Var) (s t : List Step) :
    pathTy T ⟨r, s ++ t⟩ = (pathTy T ⟨r, s⟩).bind (fun τ => Ty.at τ t) := by
  unfold pathTy
  cases hT : T r with
  | none => rfl
  | some τR => exact Ty.at_append s t τR

/-- A path whose root and steps are given as an extension is that path. -/
theorem path_eq_append {q π : Path} {t : List Step} (hroot : π.root = q.root)
    (ht : q.steps = π.steps ++ t) : q = ⟨π.root, π.steps ++ t⟩ := by
  cases q with
  | mk r ss =>
    simp only at hroot ht
    subst hroot
    subst ht
    rfl

theorem pathTy_ext_inl {T : StoreTy} {p : Path} {a b : Ty}
    (h : pathTy T p = some (.sum a b)) : pathTy T (p.ext .inl) = some a := by
  rw [pathTy_ext, h]
  simp [Ty.at]

theorem pathTy_ext_inr {T : StoreTy} {p : Path} {a b : Ty}
    (h : pathTy T p = some (.sum a b)) : pathTy T (p.ext .inr) = some b := by
  rw [pathTy_ext, h]
  simp [Ty.at]

end Iona
