/-!
Store primitives: values, paths, stores, and the operations on them.
Value-tree stores, paths, reads, writes and consumes (docs/iona-semantics.md).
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

/-- The path of a payload: the scrutinee's path extended by one variant step. -/
def Path.ext (p : Path) (s : Step) : Path := ⟨p.root, p.steps ++ [s]⟩

theorem set_exists (s : List Step) : ∀ (v w u : Val), v.get s = some u → ∃ v', v.set s w = some v' := by
  induction s with
  | nil =>
    intro v w u h
    cases v with
    | hole => simp [Val.get] at h
    | _ => exact ⟨w, rfl⟩
  | cons x s ih =>
    intro v w u h
    cases v with
    | hole => simp [Val.get] at h
    | int n => cases x <;> simp [Val.get] at h
    | pair a b =>
      cases x with
      | fst =>
        have h' : a.get s = some u := h
        obtain ⟨a', ha'⟩ := ih a w u h'
        exact ⟨.pair a' b, by simp [Val.set, ha']⟩
      | snd =>
        have h' : b.get s = some u := h
        obtain ⟨b', hb'⟩ := ih b w u h'
        exact ⟨.pair a b', by simp [Val.set, hb']⟩
      | inl => simp [Val.get] at h
      | inr => simp [Val.get] at h
    | inl a =>
      cases x with
      | inl =>
        have h' : a.get s = some u := h
        obtain ⟨a', ha'⟩ := ih a w u h'
        exact ⟨.inl a', by simp [Val.set, ha']⟩
      | _ => simp [Val.get] at h
    | inr b =>
      cases x with
      | inr =>
        have h' : b.get s = some u := h
        obtain ⟨b', hb'⟩ := ih b w u h'
        exact ⟨.inr b', by simp [Val.set, hb']⟩
      | _ => simp [Val.get] at h

theorem write_exists {σ : Store} {p : Path} {u : Val} (v : Val) (h : resolve σ p = some u) :
    ∃ σ', write σ p v = some σ' := by
  unfold resolve at h
  cases hR : σ p.root with
  | none => simp [hR] at h
  | some R =>
    simp only [hR] at h
    obtain ⟨R', hR'⟩ := set_exists p.steps R v u h
    exact ⟨setSlot σ p.root (some R'), by simp [write, hR, hR']⟩

theorem write_slot {σ σ' : Store} {p : Path} {v : Val} (hw : write σ p v = some σ')
    (z : Var) (hz : z ≠ p.root) : σ' z = σ z := by
  unfold write at hw
  cases h1 : σ p.root with
  | none => simp [h1] at hw
  | some R =>
    cases h2 : R.set p.steps v with
    | none => simp [h1, h2] at hw
    | some R' =>
      simp only [h1, h2, Option.some.injEq] at hw
      subst hw
      simp [setSlot, hz]

theorem prefix_of_not_strict {p q : Path} (h1 : Path.Prefix p q) (h2 : ¬ Path.StrictPrefix p q) :
    Path.Prefix q p := by
  obtain ⟨hr, t, ht⟩ := h1
  have hl : t.length = 0 := by
    cases hn : t.length with
    | zero => rfl
    | succ k =>
      exact (h2 ⟨⟨hr, t, ht⟩, by rw [ht, List.length_append]; omega⟩).elim
  have ht0 : t = [] := List.length_eq_zero_iff.mp hl
  subst ht0
  exact ⟨hr.symm, [], by simp [ht]⟩

theorem resolve_ext (σ : Store) (p : Path) (s : Step) :
    resolve σ (p.ext s) = (resolve σ p).bind (fun v => v.get [s]) := by
  have hroot : (p.ext s).root = p.root := rfl
  have hsteps : (p.ext s).steps = p.steps ++ [s] := rfl
  unfold resolve
  rw [hroot, hsteps]
  cases hσ : σ p.root with
  | none => rfl
  | some R => exact get_append p.steps [s] R

theorem resolve_ext_inl {σ : Store} {p : Path} {w : Val} {a : Ty}
    (h : resolve σ p = some (.inl w)) (hw : HasTy w a) :
    resolve σ (p.ext .inl) = some w := by
  rw [resolve_ext, h]
  exact get_nil_of_ne_hole hw.ne_hole

theorem resolve_ext_inr {σ : Store} {p : Path} {w : Val} {b : Ty}
    (h : resolve σ p = some (.inr w)) (hw : HasTy w b) :
    resolve σ (p.ext .inr) = some w := by
  rw [resolve_ext, h]
  exact get_nil_of_ne_hole hw.ne_hole

theorem hasTy_sum_cases {v : Val} {a b : Ty} (h : HasTy v (.sum a b)) :
    (∃ w, v = .inl w ∧ HasTy w a) ∨ (∃ w, v = .inr w ∧ HasTy w b) := by
  cases h with
  | inl hw => exact Or.inl ⟨_, rfl, hw⟩
  | inr hw => exact Or.inr ⟨_, rfl, hw⟩

end Iona
