import Iona.Store.Lemmas

/-!
Commutation of writes at incomparable paths, on value trees and on stores.
-/

namespace Iona

/-- Two replacements at incomparable step lists commute on a value tree: if both succeed in one
order, both succeed in the other, with the same result. -/
theorem set_set_comm : ∀ (s t : List Step) (v v1 v2 w u : Val),
    ¬ (∃ r, t = s ++ r) → ¬ (∃ r, s = t ++ r) →
    v.set s w = some v1 → v1.set t u = some v2 →
    ∃ v1', v.set t u = some v1' ∧ v1'.set s w = some v2
  | [], t, v, v1, v2, w, u, h1, _, _, _ => absurd ⟨t, by simp⟩ h1
  | x :: s, [], v, v1, v2, w, u, _, h2, _, _ => absurd ⟨x :: s, by simp⟩ h2
  | x :: s, y :: t, v, v1, v2, w, u, h1, h2, hv1, hv2 => by
    by_cases hxy : x = y
    · subst hxy
      have h1' : ¬ ∃ r, t = s ++ r := fun ⟨r, h⟩ => h1 ⟨r, by simp [h]⟩
      have h2' : ¬ ∃ r, s = t ++ r := fun ⟨r, h⟩ => h2 ⟨r, by simp [h]⟩
      cases v with
      | hole => simp [Val.set] at hv1
      | int n => simp [Val.set] at hv1
      | pair a b =>
        cases x with
        | fst =>
          obtain ⟨a1, ha1, rfl⟩ := set_pair_fst hv1
          obtain ⟨a2, ha2, rfl⟩ := set_pair_fst hv2
          obtain ⟨a3, h3, h4⟩ := set_set_comm s t a a1 a2 w u h1' h2' ha1 ha2
          exact ⟨.pair a3 b, by simp [Val.set, h3], by simp [Val.set, h4]⟩
        | snd =>
          obtain ⟨b1, hb1, rfl⟩ := set_pair_snd hv1
          obtain ⟨b2, hb2, rfl⟩ := set_pair_snd hv2
          obtain ⟨b3, h3, h4⟩ := set_set_comm s t b b1 b2 w u h1' h2' hb1 hb2
          exact ⟨.pair a b3, by simp [Val.set, h3], by simp [Val.set, h4]⟩
        | inl => simp [Val.set] at hv1
        | inr => simp [Val.set] at hv1
      | inl a =>
        cases x with
        | inl =>
          obtain ⟨a1, ha1, rfl⟩ := set_inl hv1
          obtain ⟨a2, ha2, rfl⟩ := set_inl hv2
          obtain ⟨a3, h3, h4⟩ := set_set_comm s t a a1 a2 w u h1' h2' ha1 ha2
          exact ⟨.inl a3, by simp [Val.set, h3], by simp [Val.set, h4]⟩
        | _ => simp [Val.set] at hv1
      | inr b =>
        cases x with
        | inr =>
          obtain ⟨b1, hb1, rfl⟩ := set_inr hv1
          obtain ⟨b2, hb2, rfl⟩ := set_inr hv2
          obtain ⟨b3, h3, h4⟩ := set_set_comm s t b b1 b2 w u h1' h2' hb1 hb2
          exact ⟨.inr b3, by simp [Val.set, h3], by simp [Val.set, h4]⟩
        | _ => simp [Val.set] at hv1
    · cases v with
      | hole => simp [Val.set] at hv1
      | int n => simp [Val.set] at hv1
      | pair a b =>
        cases x with
        | fst =>
          obtain ⟨a1, ha1, rfl⟩ := set_pair_fst hv1
          cases y with
          | fst => exact absurd rfl hxy
          | snd =>
            obtain ⟨b2, hb2, rfl⟩ := set_pair_snd hv2
            exact ⟨.pair a b2, by simp [Val.set, hb2], by simp [Val.set, ha1]⟩
          | inl => simp [Val.set] at hv2
          | inr => simp [Val.set] at hv2
        | snd =>
          obtain ⟨b1, hb1, rfl⟩ := set_pair_snd hv1
          cases y with
          | fst =>
            obtain ⟨a2, ha2, rfl⟩ := set_pair_fst hv2
            exact ⟨.pair a2 b, by simp [Val.set, ha2], by simp [Val.set, hb1]⟩
          | snd => exact absurd rfl hxy
          | inl => simp [Val.set] at hv2
          | inr => simp [Val.set] at hv2
        | inl => simp [Val.set] at hv1
        | inr => simp [Val.set] at hv1
      | inl a =>
        cases x with
        | inl =>
          obtain ⟨a1, ha1, rfl⟩ := set_inl hv1
          cases y <;> (try exact absurd rfl hxy) <;> simp [Val.set] at hv2
        | _ => simp [Val.set] at hv1
      | inr b =>
        cases x with
        | inr =>
          obtain ⟨b1, hb1, rfl⟩ := set_inr hv1
          cases y <;> (try exact absurd rfl hxy) <;> simp [Val.set] at hv2
        | _ => simp [Val.set] at hv1

/-- A slot update leaves every other root unchanged. -/
theorem setSlot_at (σ : Store) (x : Var) (o : Option Val) {z : Var} (h : z ≠ x) :
    setSlot σ x o z = σ z := by
  simp [setSlot, h]

/-- Two slot updates at different roots commute. -/
theorem setSlot_comm (σ : Store) {x y : Var} (hxy : x ≠ y) (o o' : Option Val) :
    setSlot (setSlot σ x o) y o' = setSlot (setSlot σ y o') x o := by
  funext z
  unfold setSlot
  by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp_all

/-- Two slot updates at the same root: the second one wins. -/
theorem setSlot_twice (σ : Store) (x : Var) (o o' : Option Val) :
    setSlot (setSlot σ x o) x o' = setSlot σ x o' := by
  funext z
  by_cases hz : z = x <;> simp [setSlot, hz]

/-- A write is a replacement of the root's tree at the path, and nothing else. -/
theorem write_iff (σ σ' : Store) (p : Path) (v : Val) :
    write σ p v = some σ' ↔
      ∃ R R', σ p.root = some R ∧ R.set p.steps v = some R' ∧ σ' = setSlot σ p.root (some R') := by
  unfold write
  constructor
  · intro h
    cases hR : σ p.root with
    | none => simp [hR] at h
    | some R =>
      cases hS : R.set p.steps v with
      | none => simp [hR, hS] at h
      | some R' =>
        simp only [hR, hS, Option.some.injEq] at h
        exact ⟨R, R', rfl, hS, h.symm⟩
  · rintro ⟨R, R', hR, hS, rfl⟩
    simp [hR, hS]

/-- A write commutes with an outer slot update at another root. -/
theorem write_setSlot_iff (σ σ' : Store) {x : Var} (o : Option Val) (p : Path) (v : Val)
    (hx : p.root ≠ x) :
    write (setSlot σ x o) p v = some σ' ↔ ∃ σ'', write σ p v = some σ'' ∧ σ' = setSlot σ'' x o := by
  constructor
  · intro h
    obtain ⟨R, R', hR, hS, rfl⟩ := (write_iff _ _ _ _).1 h
    rw [setSlot_at _ _ _ hx] at hR
    exact ⟨setSlot σ p.root (some R'), (write_iff _ _ _ _).2 ⟨R, R', hR, hS, rfl⟩,
      by rw [setSlot_comm σ hx]⟩
  · rintro ⟨σ'', h, rfl⟩
    obtain ⟨R, R', hR, hS, rfl⟩ := (write_iff _ _ _ _).1 h
    refine (write_iff _ _ _ _).2 ⟨R, R', ?_, hS, ?_⟩
    · rw [setSlot_at _ _ _ hx]; exact hR
    · rw [setSlot_comm σ hx]

/-- Two writes at incomparable paths commute: if both succeed in one order, the other order
succeeds with the same store. -/
theorem write_write_comm {σ σ1 σ2 : Store} {p q : Path} {v u : Val}
    (hc : ¬ Path.Comparable p q) (h1 : write σ p v = some σ1) (h2 : write σ1 q u = some σ2) :
    ∃ σ1', write σ q u = some σ1' ∧ write σ1' p v = some σ2 := by
  obtain ⟨R, R1, hR, hS1, rfl⟩ := (write_iff _ _ _ _).1 h1
  obtain ⟨R', R2, hR', hS2, rfl⟩ := (write_iff _ _ _ _).1 h2
  by_cases hr : p.root = q.root
  · have hc1 : ¬ ∃ r, q.steps = p.steps ++ r := fun ⟨r, h⟩ => hc (Or.inl ⟨hr, r, h⟩)
    have hc2 : ¬ ∃ r, p.steps = q.steps ++ r := fun ⟨r, h⟩ => hc (Or.inr ⟨hr.symm, r, h⟩)
    simp only [setSlot, if_pos hr.symm, Option.some.injEq] at hR'
    subst hR'
    obtain ⟨R3, h3a, h3b⟩ := set_set_comm p.steps q.steps R R1 R2 v u hc1 hc2 hS1 hS2
    refine ⟨setSlot σ q.root (some R3), (write_iff _ _ _ _).2 ⟨R, R3, ?_, h3a, rfl⟩,
      (write_iff _ _ _ _).2 ⟨R3, R2, ?_, h3b, ?_⟩⟩
    · rw [← hr]; exact hR
    · rw [← hr]; simp [setSlot]
    · rw [← hr]; simp only [setSlot_twice]
  · have hne : q.root ≠ p.root := fun h => hr h.symm
    have hσq : setSlot σ p.root (some R1) q.root = σ q.root := setSlot_at _ _ _ hne
    rw [hσq] at hR'
    refine ⟨setSlot σ q.root (some R2), (write_iff _ _ _ _).2 ⟨R', R2, hR', hS2, rfl⟩,
      (write_iff _ _ _ _).2 ⟨R, R1, ?_, hS1, ?_⟩⟩
    · rw [setSlot_at _ _ _ hr]; exact hR
    · exact (setSlot_comm σ hne _ _).symm

/-- A successful replacement reads back: the path it replaces resolves before the write. -/
theorem set_get_of_set : ∀ (s : List Step) (v v' w : Val), v.set s w = some v' →
    ∃ u, v.get s = some u
  | [], v, v', w, h => by
    cases v with
    | hole => simp [Val.set] at h
    | _ => exact ⟨_, rfl⟩
  | x :: s, v, v', w, h => by
    cases v with
    | hole => simp [Val.set] at h
    | int n => cases x <;> simp [Val.set] at h
    | pair a b =>
      cases x with
      | fst =>
        obtain ⟨a', ha', -⟩ := set_pair_fst h
        obtain ⟨u, hu⟩ := set_get_of_set s a a' w ha'
        exact ⟨u, by simpa [Val.get] using hu⟩
      | snd =>
        obtain ⟨b', hb', -⟩ := set_pair_snd h
        obtain ⟨u, hu⟩ := set_get_of_set s b b' w hb'
        exact ⟨u, by simpa [Val.get] using hu⟩
      | inl => simp [Val.set] at h
      | inr => simp [Val.set] at h
    | inl a =>
      cases x with
      | inl =>
        obtain ⟨a', ha', -⟩ := set_inl h
        obtain ⟨u, hu⟩ := set_get_of_set s a a' w ha'
        exact ⟨u, by simpa [Val.get] using hu⟩
      | _ => simp [Val.set] at h
    | inr b =>
      cases x with
      | inr =>
        obtain ⟨b', hb', -⟩ := set_inr h
        obtain ⟨u, hu⟩ := set_get_of_set s b b' w hb'
        exact ⟨u, by simpa [Val.get] using hu⟩
      | _ => simp [Val.set] at h

/-- A write succeeds exactly where the path resolves. -/
theorem write_isSome_iff_resolve (σ : Store) (p : Path) (v : Val) :
    (∃ σ', write σ p v = some σ') ↔ ∃ u, resolve σ p = some u := by
  constructor
  · rintro ⟨σ', h⟩
    obtain ⟨R, R', hR, hS, -⟩ := (write_iff _ _ _ _).1 h
    obtain ⟨u, hu⟩ := set_get_of_set _ _ _ _ hS
    exact ⟨u, by unfold resolve; rw [hR]; exact hu⟩
  · rintro ⟨u, hu⟩
    exact write_exists v hu

end Iona
