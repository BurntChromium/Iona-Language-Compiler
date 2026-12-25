/-!
Value-tree stores for Iona's ownership model: paths, reads, writes and consumes.
Proves the store lemmas of proof obligation P0a (docs/iona-semantics.md).
-/

namespace Iona

inductive Ty where
  | int
  | prod (a b : Ty)
  | sum (a b : Ty)
  deriving DecidableEq, Repr

inductive Val where
  | int (n : Int)
  | pair (a b : Val)
  | inl (a : Val)
  | inr (b : Val)
  | hole  -- what a consumed (moved-out) location leaves behind
  deriving DecidableEq, Repr

inductive Step where
  | fst | snd  -- into a pair component
  | inl | inr  -- into a sum's payload, only if the value has that variant
  deriving DecidableEq, Repr

abbrev Var := Nat

structure Path where
  root : Var
  steps : List Step
  deriving DecidableEq, Repr

abbrev Store := Var → Option Val

/-- Read the subtree at `steps`; fails on a hole, a variant mismatch, or a step into an int. -/
def Val.get : Val → List Step → Option Val
  | .hole, _ => none
  | v, [] => some v
  | .pair a _, .fst :: s => a.get s
  | .pair _ b, .snd :: s => b.get s
  | .inl a, .inl :: s => a.get s
  | .inr b, .inr :: s => b.get s
  | _, _ => none

/-- Replace the subtree at `steps`; fails exactly where `get` fails. -/
def Val.set : Val → List Step → Val → Option Val
  | .hole, _, _ => none
  | _, [], w => some w
  | .pair a b, .fst :: s, w => (match a.set s w with
    | some a' => some (.pair a' b)
    | none => none)
  | .pair a b, .snd :: s, w => (match b.set s w with
    | some b' => some (.pair a b')
    | none => none)
  | .inl a, .inl :: s, w => (match a.set s w with
    | some a' => some (.inl a')
    | none => none)
  | .inr b, .inr :: s, w => (match b.set s w with
    | some b' => some (.inr b')
    | none => none)
  | _, _, _ => none

/-- The value a path points at in a store. -/
def resolve (σ : Store) (p : Path) : Option Val :=
  match σ p.root with
  | some v => v.get p.steps
  | none => none

/-- A store with one root slot replaced. -/
def setSlot (σ : Store) (x : Var) (o : Option Val) : Store :=
  fun y => if y = x then o else σ y

/-- Overwrite the value at a path with one of the same shape-compatible value. -/
def write (σ : Store) (p : Path) (v : Val) : Option Store :=
  match σ p.root with
  | some r => (match r.set p.steps v with
    | some r' => some (setSlot σ p.root (some r'))
    | none => none)
  | none => none

/-- Consume a path: an empty path empties its root; otherwise the subtree becomes a hole. -/
def consume (σ : Store) (p : Path) : Option Store :=
  match p.steps with
  | [] => (match σ p.root with
    | some _ => some (setSlot σ p.root none)
    | none => none)
  | _ :: _ => write σ p .hole

/-- A value has a type. Holes have none. -/
inductive HasTy : Val → Ty → Prop where
  | int (n : Int) : HasTy (.int n) .int
  | pair {a b : Val} {s t : Ty} : HasTy a s → HasTy b t → HasTy (.pair a b) (.prod s t)
  | inl {a : Val} {s t : Ty} : HasTy a s → HasTy (.inl a) (.sum s t)
  | inr {b : Val} {s t : Ty} : HasTy b t → HasTy (.inr b) (.sum s t)

/-- `p` is a prefix of `q`: same root, and `q`'s steps extend `p`'s. -/
abbrev Path.Prefix (p q : Path) : Prop := p.root = q.root ∧ ∃ t, q.steps = p.steps ++ t

/-- A prefix that is shorter than the path it prefixes. -/
abbrev Path.StrictPrefix (p q : Path) : Prop := Path.Prefix p q ∧ p.steps.length < q.steps.length

/-- Two paths are comparable when one is a prefix of the other. -/
abbrev Path.Comparable (p q : Path) : Prop := Path.Prefix p q ∨ Path.Prefix q p

/-! ## Helper lemmas on values -/

theorem HasTy.ne_hole {v : Val} {τ : Ty} (h : HasTy v τ) : v ≠ .hole := by
  intro e
  subst e
  cases h

theorem get_nil_of_ne_hole {w : Val} (hw : w ≠ .hole) : w.get [] = some w := by
  cases w with
  | hole => exact absurd rfl hw
  | _ => rfl

theorem set_nil_of_ne_hole {u : Val} (hu : u ≠ .hole) (v : Val) : u.set [] v = some v := by
  cases u with
  | hole => exact absurd rfl hu
  | _ => rfl

theorem get_append (s r : List Step) (v : Val) :
    v.get (s ++ r) = (v.get s).bind (fun x => x.get r) := by
  induction s generalizing v with
  | nil => cases v <;> rfl
  | cons x s ih =>
    cases v with
    | hole => rfl
    | int n => cases x <;> rfl
    | pair a b =>
      cases x with
      | fst => exact ih a
      | snd => exact ih b
      | inl => rfl
      | inr => rfl
    | inl a =>
      cases x with
      | inl => exact ih a
      | _ => rfl
    | inr b =>
      cases x with
      | inr => exact ih b
      | _ => rfl

theorem set_pair_fst {a b v' w : Val} {s : List Step}
    (h : (Val.pair a b).set (Step.fst :: s) w = some v') :
    ∃ a', a.set s w = some a' ∧ v' = Val.pair a' b := by
  cases hA : a.set s w with
  | none => simp [Val.set, hA] at h
  | some a' =>
    refine ⟨a', rfl, ?_⟩
    simp only [Val.set, hA, Option.some.injEq] at h
    exact h.symm

theorem set_pair_snd {a b v' w : Val} {s : List Step}
    (h : (Val.pair a b).set (Step.snd :: s) w = some v') :
    ∃ b', b.set s w = some b' ∧ v' = Val.pair a b' := by
  cases hB : b.set s w with
  | none => simp [Val.set, hB] at h
  | some b' =>
    refine ⟨b', rfl, ?_⟩
    simp only [Val.set, hB, Option.some.injEq] at h
    exact h.symm

theorem set_inl {a v' w : Val} {s : List Step}
    (h : (Val.inl a).set (Step.inl :: s) w = some v') :
    ∃ a', a.set s w = some a' ∧ v' = Val.inl a' := by
  cases hA : a.set s w with
  | none => simp [Val.set, hA] at h
  | some a' =>
    refine ⟨a', rfl, ?_⟩
    simp only [Val.set, hA, Option.some.injEq] at h
    exact h.symm

theorem set_inr {b v' w : Val} {s : List Step}
    (h : (Val.inr b).set (Step.inr :: s) w = some v') :
    ∃ b', b.set s w = some b' ∧ v' = Val.inr b' := by
  cases hB : b.set s w with
  | none => simp [Val.set, hB] at h
  | some b' =>
    refine ⟨b', rfl, ?_⟩
    simp only [Val.set, hB, Option.some.injEq] at h
    exact h.symm

/-- A replacement at one list of steps leaves the value at any list that is not
comparable with it unchanged. -/
theorem set_get_disjoint : ∀ (s t : List Step) (v v' w : Val),
    ¬ (∃ r, t = s ++ r) → ¬ (∃ r, s = t ++ r) → v.set s w = some v' → v'.get t = v.get t
  | [], t, _, _, _, h1, _, _ => (h1 ⟨t, rfl⟩).elim
  | x :: s, [], _, _, _, _, h2, _ => (h2 ⟨x :: s, rfl⟩).elim
  | x :: s, y :: t, v, v', w, h1, h2, hs => by
    by_cases hxy : x = y
    · subst y
      have h1' : ¬ ∃ r, t = s ++ r := fun ⟨r, h⟩ => h1 ⟨r, by simp [h]⟩
      have h2' : ¬ ∃ r, s = t ++ r := fun ⟨r, h⟩ => h2 ⟨r, by simp [h]⟩
      cases v with
      | hole => simp [Val.set] at hs
      | int n => simp [Val.set] at hs
      | pair a b =>
        cases x with
        | fst =>
          obtain ⟨a', ha', rfl⟩ := set_pair_fst hs
          exact set_get_disjoint s t a a' w h1' h2' ha'
        | snd =>
          obtain ⟨b', hb', rfl⟩ := set_pair_snd hs
          exact set_get_disjoint s t b b' w h1' h2' hb'
        | inl => simp [Val.set] at hs
        | inr => simp [Val.set] at hs
      | inl a =>
        cases x with
        | inl =>
          obtain ⟨a', ha', rfl⟩ := set_inl hs
          exact set_get_disjoint s t a a' w h1' h2' ha'
        | _ => simp [Val.set] at hs
      | inr b =>
        cases x with
        | inr =>
          obtain ⟨b', hb', rfl⟩ := set_inr hs
          exact set_get_disjoint s t b b' w h1' h2' hb'
        | _ => simp [Val.set] at hs
    · cases v with
      | hole => simp [Val.set] at hs
      | int n => simp [Val.set] at hs
      | pair a b =>
        cases x with
        | fst =>
          obtain ⟨a', _, rfl⟩ := set_pair_fst hs
          cases y <;> first | exact (hxy rfl).elim | simp [Val.get]
        | snd =>
          obtain ⟨b', _, rfl⟩ := set_pair_snd hs
          cases y <;> first | exact (hxy rfl).elim | simp [Val.get]
        | inl => simp [Val.set] at hs
        | inr => simp [Val.set] at hs
      | inl a =>
        cases x with
        | inl =>
          obtain ⟨a', _, rfl⟩ := set_inl hs
          cases y <;> first | exact (hxy rfl).elim | simp [Val.get]
        | _ => simp [Val.set] at hs
      | inr b =>
        cases x with
        | inr =>
          obtain ⟨b', _, rfl⟩ := set_inr hs
          cases y <;> first | exact (hxy rfl).elim | simp [Val.get]
        | _ => simp [Val.set] at hs

/-- A successful replacement of a non-hole value can be read back at the same path. -/
theorem set_get_self {w : Val} (hw : w ≠ .hole) (s : List Step) :
    ∀ (v v' : Val), v.set s w = some v' → v'.get s = some w := by
  induction s with
  | nil =>
    intro v v' h
    cases v with
    | hole => simp [Val.set] at h
    | _ =>
      simp only [Val.set, Option.some.injEq] at h
      subst h
      exact get_nil_of_ne_hole hw
  | cons x s ih =>
    intro v v' h
    cases v with
    | hole => simp [Val.set] at h
    | int n => cases x <;> simp [Val.set] at h
    | pair a b =>
      cases x with
      | fst =>
        obtain ⟨a', ha', rfl⟩ := set_pair_fst h
        exact ih a a' ha'
      | snd =>
        obtain ⟨b', hb', rfl⟩ := set_pair_snd h
        exact ih b b' hb'
      | inl => simp [Val.set] at h
      | inr => simp [Val.set] at h
    | inl a =>
      cases x with
      | inl =>
        obtain ⟨a', ha', rfl⟩ := set_inl h
        exact ih a a' ha'
      | _ => simp [Val.set] at h
    | inr b =>
      cases x with
      | inr =>
        obtain ⟨b', hb', rfl⟩ := set_inr h
        exact ih b b' hb'
      | _ => simp [Val.set] at h

/-- A successful replacement of a non-hole value yields a non-hole value. -/
theorem set_ne_hole (v : Val) (s : List Step) (w v' : Val) (hw : w ≠ .hole)
    (hs : v.set s w = some v') : v' ≠ .hole := by
  cases s with
  | nil =>
    cases v with
    | hole => simp [Val.set] at hs
    | _ =>
      simp only [Val.set, Option.some.injEq] at hs
      subst hs
      exact hw
  | cons x s =>
    cases v with
    | hole => simp [Val.set] at hs
    | int n => cases x <;> simp [Val.set] at hs
    | pair a b =>
      cases x with
      | fst =>
        obtain ⟨a', _, rfl⟩ := set_pair_fst hs
        intro h; cases h
      | snd =>
        obtain ⟨b', _, rfl⟩ := set_pair_snd hs
        intro h; cases h
      | inl => simp [Val.set] at hs
      | inr => simp [Val.set] at hs
    | inl a =>
      cases x with
      | inl =>
        obtain ⟨a', _, rfl⟩ := set_inl hs
        intro h; cases h
      | _ => simp [Val.set] at hs
    | inr b =>
      cases x with
      | inr =>
        obtain ⟨b', _, rfl⟩ := set_inr hs
        intro h; cases h
      | _ => simp [Val.set] at hs

/-- Splitting a write at `s ++ r` into a read at `s` and a write at `r` below it. -/
theorem set_append_get {w : Val} (hw : w ≠ .hole) (s r : List Step) :
    ∀ (R R' : Val), R.set (s ++ r) w = some R' →
      ∃ u u', R.get s = some u ∧ u.set r w = some u' ∧ R'.get s = some u' := by
  induction s with
  | nil =>
    intro R R' h
    have hR : R ≠ .hole := by
      rintro rfl
      simp [Val.set] at h
    have h' : R.set r w = some R' := h
    exact ⟨R, R', get_nil_of_ne_hole hR, h', get_nil_of_ne_hole (set_ne_hole R r w R' hw h')⟩
  | cons x s ih =>
    intro R R' h
    rw [List.cons_append] at h
    cases R with
    | hole => simp [Val.set] at h
    | int n => cases x <;> simp [Val.set] at h
    | pair a b =>
      cases x with
      | fst =>
        obtain ⟨a', ha', rfl⟩ := set_pair_fst h
        obtain ⟨u, u', h1, h2, h3⟩ := ih a a' ha'
        exact ⟨u, u', h1, h2, h3⟩
      | snd =>
        obtain ⟨b', hb', rfl⟩ := set_pair_snd h
        obtain ⟨u, u', h1, h2, h3⟩ := ih b b' hb'
        exact ⟨u, u', h1, h2, h3⟩
      | inl => simp [Val.set] at h
      | inr => simp [Val.set] at h
    | inl a =>
      cases x with
      | inl =>
        obtain ⟨a', ha', rfl⟩ := set_inl h
        obtain ⟨u, u', h1, h2, h3⟩ := ih a a' ha'
        exact ⟨u, u', h1, h2, h3⟩
      | _ => simp [Val.set] at h
    | inr b =>
      cases x with
      | inr =>
        obtain ⟨b', hb', rfl⟩ := set_inr h
        obtain ⟨u, u', h1, h2, h3⟩ := ih b b' hb'
        exact ⟨u, u', h1, h2, h3⟩
      | _ => simp [Val.set] at h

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

/-! ## Store lemmas (P0a) -/

/-- A same-type write leaves every path incomparable with the written path unchanged. -/
theorem write_incomparable {σ σ' : Store} {π q : Path} {v : Val}
    (hw : write σ π v = some σ') (hc : ¬ Path.Comparable π q) :
    resolve σ' q = resolve σ q := by
  unfold write at hw
  cases hR : σ π.root with
  | none => simp [hR] at hw
  | some R =>
    cases hS : R.set π.steps v with
    | none => simp [hR, hS] at hw
    | some R' =>
      simp only [hR, hS, Option.some.injEq] at hw
      subst hw
      by_cases hroot : q.root = π.root
      · have h1 : ¬ ∃ r, q.steps = π.steps ++ r :=
          fun ⟨r, h⟩ => hc (Or.inl ⟨hroot.symm, r, h⟩)
        have h2 : ¬ ∃ r, π.steps = q.steps ++ r :=
          fun ⟨r, h⟩ => hc (Or.inr ⟨hroot, r, h⟩)
        have hslot : setSlot σ π.root (some R') q.root = some R' := by
          simp [setSlot, hroot]
        have hold : σ q.root = some R := by rw [hroot]; exact hR
        simp only [resolve, hslot, hold]
        exact set_get_disjoint π.steps q.steps R R' v h1 h2 hS
      · have hslot : setSlot σ π.root (some R') q.root = σ q.root := by
          simp [setSlot, hroot]
        simp only [resolve, hslot]

/-- A write of a value of the static type of its path keeps the store well typed. -/
theorem write_preserves_wellTyped {T : StoreTy} {σ σ' : Store} {π : Path} {v : Val} {τ : Ty}
    (hwt : WellTyped T σ) (hπ : pathTy T π = some τ) (hv : HasTy v τ)
    (hw : write σ π v = some σ') : WellTyped T σ' := by
  unfold pathTy at hπ
  unfold write at hw
  cases hT : T π.root with
  | none => simp [hT] at hπ
  | some τR =>
    simp only [hT] at hπ
    cases hR : σ π.root with
    | none => simp [hR] at hw
    | some R =>
      cases hS : R.set π.steps v with
      | none => simp [hR, hS] at hw
      | some R' =>
        simp only [hR, hS, Option.some.injEq] at hw
        subst hw
        have hRty : HasTy R τR := hwt.slot hR hT
        have hR'ty : HasTy R' τR := set_typed v τ hv π.steps R R' τR hRty hπ hS
        intro x
        by_cases hx : x = π.root
        · subst hx
          right
          exact ⟨R', τR, by simp [setSlot], hT, hR'ty⟩
        · have hσx : setSlot σ π.root (some R') x = σ x := by simp [setSlot, hx]
          rw [hσx]
          exact hwt x

/-- A prefix of a written path still resolves after the write, at its static type. -/
theorem write_prefix_typed {T : StoreTy} {σ σ' : Store} {π q : Path} {v : Val} {τ τq : Ty}
    (hwt : WellTyped T σ) (hπ : pathTy T π = some τ) (hv : HasTy v τ)
    (hw : write σ π v = some σ') (hq : Path.Prefix q π) (hτq : pathTy T q = some τq) :
    ∃ u', resolve σ' q = some u' ∧ HasTy u' τq := by
  obtain ⟨hroot, t, ht⟩ := hq
  have hvne : v ≠ .hole := hv.ne_hole
  unfold pathTy at hπ hτq
  rw [hroot] at hτq
  unfold write at hw
  cases hT : T π.root with
  | none => simp [hT] at hπ
  | some τR =>
    simp only [hT] at hπ hτq
    cases hR : σ π.root with
    | none => simp [hR] at hw
    | some R =>
      cases hS : R.set π.steps v with
      | none => simp [hR, hS] at hw
      | some R' =>
        simp only [hR, hS, Option.some.injEq] at hw
        subst hw
        have hslot : setSlot σ π.root (some R') q.root = some R' := by
          simp [setSlot, hroot]
        have hRty : HasTy R τR := hwt.slot hR hT
        rw [ht] at hS hπ
        obtain ⟨u, u', h1, h2, h3⟩ := set_append_get hvne q.steps t R R' hS
        have hu : HasTy u τq := get_typed q.steps R u τR τq hRty h1 hτq
        have hat : Ty.at τq t = some τ := by
          rw [Ty.at_append, hτq] at hπ
          exact hπ
        refine ⟨u', ?_, set_typed v τ hv t u u' τq hu hat h2⟩
        simp only [resolve, hslot]
        exact h3

/-- A successful write at a path reads back as the written value. -/
theorem write_self {σ σ' : Store} {π : Path} {v : Val}
    (hw : write σ π v = some σ') (hv : v ≠ .hole) : resolve σ' π = some v := by
  unfold write at hw
  cases hR : σ π.root with
  | none => simp [hR] at hw
  | some R =>
    cases hS : R.set π.steps v with
    | none => simp [hR, hS] at hw
    | some R' =>
      simp only [hR, hS, Option.some.injEq] at hw
      subst hw
      have hslot : setSlot σ π.root (some R') π.root = some R' := by
        simp [setSlot]
      simp only [resolve, hslot]
      exact set_get_self hv π.steps R R' hS

/-- A consume at a path leaves every path incomparable with it unchanged. -/
theorem consume_incomparable {σ σ' : Store} {π q : Path}
    (hw : consume σ π = some σ') (hc : ¬ Path.Comparable π q) :
    resolve σ' q = resolve σ q := by
  cases hs : π.steps with
  | cons x l =>
    have hw' : write σ π .hole = some σ' := by simpa [consume, hs] using hw
    exact write_incomparable hw' hc
  | nil =>
    have hne : q.root ≠ π.root :=
      fun hroot => hc (Or.inl ⟨hroot.symm, q.steps, by simp [hs]⟩)
    simp only [consume, hs] at hw
    cases hR : σ π.root with
    | none => simp [hR] at hw
    | some R =>
      simp only [hR, Option.some.injEq] at hw
      subst hw
      have hslot : setSlot σ π.root none q.root = σ q.root := by
        simp [setSlot, hne]
      simp only [resolve, hslot]

/-! ## Counterexamples to the unrestricted kill rules -/

/-- Store with one slot holding `inl (inl 1)`. -/
def exStoreA : Store := fun x => if x = 0 then some (.inl (.inl (.int 1))) else none

/-- A same-type write at a sum path can leave a deeper reference dangling: the write
changes the variant, so the reference that went through the old variant is lost. -/
theorem write_extension_can_dangle : ∃ (σ σ' : Store) (π q : Path) (v old : Val) (τ : Ty),
    Path.StrictPrefix π q ∧ write σ π v = some σ' ∧ resolve σ π = some old ∧
      HasTy old τ ∧ HasTy v τ ∧ resolve σ q ≠ none ∧ resolve σ' q = none :=
  ⟨exStoreA, setSlot exStoreA 0 (some (.inl (.inr (.int 2)))), ⟨0, [.inl]⟩, ⟨0, [.inl, .inl]⟩,
    .inr (.int 2), .inl (.int 1), .sum .int .int,
    ⟨⟨rfl, [.inl], rfl⟩, by decide⟩, rfl, by decide,
    HasTy.inl (HasTy.int 1), HasTy.inr (HasTy.int 2), by decide, by decide⟩

/-- Store with one slot holding the pair `(1, 2)`. -/
def exStoreB : Store := fun x => if x = 0 then some (.pair (.int 1) (.int 2)) else none

/-- Consuming a pair component leaves the enclosing pair visible, with a hole inside it. -/
theorem consume_prefix_sees_hole : ∃ (σ σ' : Store) (π q : Path) (τ : Ty) (u u' : Val),
    Path.StrictPrefix q π ∧ consume σ π = some σ' ∧ resolve σ q = some u ∧ HasTy u τ ∧
      resolve σ' q = some u' ∧ ∀ τ', ¬ HasTy u' τ' :=
  ⟨exStoreB, setSlot exStoreB 0 (some (.pair .hole (.int 2))), ⟨0, [.fst]⟩, ⟨0, []⟩,
    .prod .int .int, .pair (.int 1) (.int 2), .pair .hole (.int 2),
    ⟨⟨rfl, [.fst], rfl⟩, by decide⟩, rfl, by decide,
    HasTy.pair (HasTy.int 1) (HasTy.int 2), by decide,
    fun _ h => by cases h with | pair h1 _ => cases h1⟩

end Iona
