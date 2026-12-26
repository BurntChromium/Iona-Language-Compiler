import Iona.Buffer.Split

/-!
Soundness of buffer splitting: nested parts lie inside their parent, statically separate
parts have disjoint indices, and writes in separate parts commute.
-/

namespace Iona.Buffer

theorem rangeIn_cons_false (m : Nat → Nat) (lo hi : Nat) (s : Seg) (rest : Part)
    (hs : s.high = false) :
    rangeIn m (lo, hi) (s :: rest) = rangeIn m (lo, lo + min (m s.id) (hi - lo)) rest := by
  simp [rangeIn, hs]

theorem rangeIn_cons_true (m : Nat → Nat) (lo hi : Nat) (s : Seg) (rest : Part)
    (hs : s.high = true) :
    rangeIn m (lo, hi) (s :: rest) = rangeIn m (lo + min (m s.id) (hi - lo), hi) rest := by
  simp [rangeIn, hs]

/-- A range stays inside the range it was split from. -/
theorem rangeIn_nest (m : Nat → Nat) (p : Part) : ∀ lo hi : Nat, lo ≤ hi →
    lo ≤ (rangeIn m (lo, hi) p).1 ∧ (rangeIn m (lo, hi) p).2 ≤ hi ∧
      (rangeIn m (lo, hi) p).1 ≤ (rangeIn m (lo, hi) p).2 := by
  induction p with
  | nil =>
    intro lo hi h
    simp only [rangeIn]
    omega
  | cons s rest ih =>
    intro lo hi h
    have h1 : lo ≤ lo + min (m s.id) (hi - lo) := by omega
    have h2 : lo + min (m s.id) (hi - lo) ≤ hi := by omega
    cases hs : s.high
    · rw [rangeIn_cons_false m lo hi s rest hs]
      obtain ⟨a, b, c⟩ := ih lo (lo + min (m s.id) (hi - lo)) h1
      omega
    · rw [rangeIn_cons_true m lo hi s rest hs]
      obtain ⟨a, b, c⟩ := ih (lo + min (m s.id) (hi - lo)) hi h2
      omega

/-- Splitting a part is splitting its sub-parts in turn. -/
theorem rangeIn_append (m : Nat → Nat) (p q : Part) : ∀ lo hi : Nat,
    rangeIn m (lo, hi) (p ++ q) = rangeIn m (rangeIn m (lo, hi) p) q := by
  induction p with
  | nil =>
    intro lo hi
    simp [rangeIn]
  | cons s rest ih =>
    intro lo hi
    cases hs : s.high
    · rw [List.cons_append, rangeIn_cons_false m lo hi s (rest ++ q) hs,
        rangeIn_cons_false m lo hi s rest hs]
      exact ih _ _
    · rw [List.cons_append, rangeIn_cons_true m lo hi s (rest ++ q) hs,
        rangeIn_cons_true m lo hi s rest hs]
      exact ih _ _

/-- A sub-part lies inside its part. -/
theorem range_append (m : Nat → Nat) (len : Nat) (p q : Part) :
    (range m len p).1 ≤ (range m len (p ++ q)).1 ∧ (range m len (p ++ q)).2 ≤ (range m len p).2 := by
  have hR := rangeIn_nest m p 0 len (Nat.zero_le _)
  have hn := rangeIn_nest m q (range m len p).1 (range m len p).2 hR.2.2
  unfold range
  rw [rangeIn_append]
  exact ⟨hn.1, hn.2.1⟩

/-- Separate parts take opposite sides of their first divergent split, so their ranges
lie in disjoint halves of the range they share. -/
theorem apart_ranges (m : Nat → Nat) : ∀ (p q : Part), apart p q = true → ∀ lo hi : Nat,
    lo ≤ hi → (rangeIn m (lo, hi) p).2 ≤ (rangeIn m (lo, hi) q).1 ∨
      (rangeIn m (lo, hi) q).2 ≤ (rangeIn m (lo, hi) p).1 := by
  intro p
  induction p with
  | nil =>
    intro q h
    simp [apart] at h
  | cons a p ih =>
    intro q h lo hi hle
    cases q with
    | nil => simp [apart] at h
    | cons b q =>
      simp only [apart] at h
      by_cases hid : a.id = b.id
      · rw [if_pos hid] at h
        have hm1 : lo ≤ lo + min (m a.id) (hi - lo) := by omega
        have hm2 : lo + min (m a.id) (hi - lo) ≤ hi := by omega
        cases ha : a.high <;> cases hb : b.high
        · have hp : apart p q = true := by simpa [ha, hb] using h
          rw [rangeIn_cons_false m lo hi a p ha, rangeIn_cons_false m lo hi b q hb, ← hid]
          exact ih q hp lo (lo + min (m a.id) (hi - lo)) hm1
        · have h1 := (rangeIn_nest m p lo (lo + min (m a.id) (hi - lo)) hm1).2.1
          have h2 := (rangeIn_nest m q (lo + min (m a.id) (hi - lo)) hi hm2).1
          rw [rangeIn_cons_false m lo hi a p ha, rangeIn_cons_true m lo hi b q hb, ← hid]
          left
          omega
        · have h1 := (rangeIn_nest m q lo (lo + min (m a.id) (hi - lo)) hm1).2.1
          have h2 := (rangeIn_nest m p (lo + min (m a.id) (hi - lo)) hi hm2).1
          rw [rangeIn_cons_true m lo hi a p ha, rangeIn_cons_false m lo hi b q hb, ← hid]
          right
          omega
        · have hp : apart p q = true := by simpa [ha, hb] using h
          rw [rangeIn_cons_true m lo hi a p ha, rangeIn_cons_true m lo hi b q hb, ← hid]
          exact ih q hp _ hi hm2
      · simp [hid] at h

theorem index_some_spec {m : Nat → Nat} {len j i : Nat} {p : Part}
    (h : index m len p j = some i) : i = (range m len p).1 + j ∧ (range m len p).1 + j < (range m len p).2 := by
  simp only [index] at h
  split at h
  · rename_i hc
    cases h
    exact ⟨rfl, hc⟩
  · cases h

/-- Statically separate parts have disjoint indices, wherever the splits fall. -/
theorem apart_index {p q : Part} (h : apart p q = true) (m : Nat → Nat) (len j k : Nat) {i i' : Nat}
    (hp : index m len p j = some i) (hq : index m len q k = some i') : i ≠ i' := by
  obtain ⟨e1, l1⟩ := index_some_spec hp
  obtain ⟨e2, l2⟩ := index_some_spec hq
  have hd := apart_ranges m p q h 0 len (Nat.zero_le _)
  unfold range at e1 l1 e2 l2
  omega

/-- Separateness is inherited by sub-parts, so it survives recursive splitting. -/
theorem apart_append {p q : Part} (h : apart p q = true) (p' q' : Part) :
    apart (p ++ p') (q ++ q') = true := by
  induction p generalizing q with
  | nil => simp [apart] at h
  | cons a p ih =>
    cases q with
    | nil => simp [apart] at h
    | cons b q =>
      simp only [List.cons_append, apart] at h ⊢
      by_cases hid : a.id = b.id
      · simp only [hid, if_true, Bool.or_eq_true] at h ⊢
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (ih h)
      · simp [hid] at h

/-- An element write keeps the length, so every other part stays where it was. -/
theorem set_length {m b p k v b'} (h : set m b p k v = some b') : b'.length = b.length := by
  unfold set at h
  cases hi : index m b.length p k with
  | none => simp [hi] at h
  | some i =>
    simp only [hi, Option.map_some, Option.some.injEq] at h
    subst h
    exact List.length_set

/-- A write in one part is invisible in a separate one. -/
theorem get_set_apart {m b p q j k v b'} (ha : apart p q = true) (h : set m b p j v = some b') :
    get m b' q k = get m b q k := by
  have hl := set_length h
  unfold get
  rw [hl]
  cases hk : index m b.length q k with
  | none => simp
  | some i' =>
    simp only [Option.bind_some]
    unfold set at h
    cases hj : index m b.length p j with
    | none => simp [hj] at h
    | some i =>
      simp only [hj, Option.map_some, Option.some.injEq] at h
      subst h
      have hne : i ≠ i' := apart_index ha m b.length j k hj hk
      rw [List.getElem?_set_ne hne]

/-- Writes in two separate parts commute. -/
theorem set_set_comm {m : Nat → Nat} {p q : Part} (ha : apart p q = true) (b : List Int)
    (j k : Nat) (v u : Int) :
    (set m b p j v).bind (fun b1 => set m b1 q k u) =
      (set m b q k u).bind (fun b1 => set m b1 p j v) := by
  unfold set
  cases hi : index m b.length p j with
  | none =>
    cases hk : index m b.length q k <;> simp [hi]
  | some i =>
    cases hk : index m b.length q k with
    | none => simp [hk]
    | some i' =>
      have hne : i ≠ i' := apart_index ha m b.length j k hi hk
      simp only [hi, hk, Option.map_some, Option.bind_some, List.length_set]
      exact congrArg some (List.set_comm v u hne)

/-- A single write commutes past a run of writes to parts separate from its own. -/
theorem set_run_comm (m : Nat → Nat) (p : Part) (k : Nat) (v : Int)
    (vs : List (Part × Nat × Int)) (b : List Int) (hv : ∀ w ∈ vs, apart p w.1 = true) :
    (set m b p k v).bind (fun b1 => run m b1 vs) =
      (run m b vs).bind (fun b2 => set m b2 p k v) := by
  induction vs generalizing b with
  | nil =>
    simp only [run, Option.bind_some]
    generalize set m b p k v = x
    cases x <;> rfl
  | cons w vs ih =>
    rcases w with ⟨q, k', u⟩
    have hq : apart p q = true := hv (q, k', u) (by simp)
    have hrest : ∀ w ∈ vs, apart p w.1 = true := fun w hw => hv w (by simp [hw])
    have ihb : ∀ y, (run m y vs).bind (fun b2 => set m b2 p k v) =
        (set m y p k v).bind (fun b1 => run m b1 vs) := fun y => (ih y hrest).symm
    simp only [run, Option.bind_assoc]
    simp only [ihb]
    calc _ = ((set m b p k v).bind (fun b1 => set m b1 q k' u)).bind (fun b1 => run m b1 vs) :=
          (Option.bind_assoc _ _ _).symm
      _ = ((set m b q k' u).bind (fun b1 => set m b1 p k v)).bind (fun b1 => run m b1 vs) := by
          rw [set_set_comm hq b k k' v u]
      _ = _ := Option.bind_assoc _ _ _

/-- Two tasks, each writing only inside its own one of two separate parts, commute. -/
theorem run_comm_gen (m : Nat → Nat) (ws₁ ws₂ : List (Part × Nat × Int)) (b : List Int)
    (hw : ∀ w ∈ ws₁, ∀ w' ∈ ws₂, apart w.1 w'.1 = true) :
    (run m b ws₁).bind (fun b' => run m b' ws₂) = (run m b ws₂).bind (fun b' => run m b' ws₁) := by
  induction ws₁ generalizing b with
  | nil =>
    simp only [run, Option.bind_some]
    generalize run m b ws₂ = x
    cases x <;> rfl
  | cons w ws₁ ih =>
    rcases w with ⟨p, k, v⟩
    have hA := set_run_comm m p k v ws₂ b (fun w' hw' => hw (p, k, v) (by simp) w' hw')
    have hI : ∀ y, (run m y ws₁).bind (fun b' => run m b' ws₂) =
        (run m y ws₂).bind (fun b' => run m b' ws₁) :=
      fun y => ih y (fun w hw1 w' hw' => hw w (by simp [hw1]) w' hw')
    simp only [run, Option.bind_assoc]
    simp only [hI]
    calc _ = ((set m b p k v).bind (fun y => run m y ws₂)).bind (fun b' => run m b' ws₁) :=
          (Option.bind_assoc _ _ _).symm
      _ = ((run m b ws₂).bind (fun b2 => set m b2 p k v)).bind (fun b' => run m b' ws₁) := by
          rw [hA]
      _ = _ := Option.bind_assoc _ _ _

/-- Two tasks, each writing only inside its own one of two separate parts, commute. -/
theorem run_comm {m : Nat → Nat} {p q : Part} (ha : apart p q = true)
    {ws₁ ws₂ : List (Part × Nat × Int)}
    (h₁ : ∀ w ∈ ws₁, p <+: w.1) (h₂ : ∀ w ∈ ws₂, q <+: w.1) (b : List Int) :
    (run m b ws₁).bind (fun b' => run m b' ws₂) = (run m b ws₂).bind (fun b' => run m b' ws₁) := by
  apply run_comm_gen
  intro w hw w' hw'
  obtain ⟨t, ht⟩ := h₁ w hw
  obtain ⟨t', ht'⟩ := h₂ w' hw'
  rw [← ht, ← ht']
  exact apart_append ha t t'

/-- Parts of two different splits of one buffer must not count as separate: here they overlap. -/
theorem different_splits_overlap :
    ∃ (m : Nat → Nat) (len i : Nat) (p q : Part) (j k : Nat), (∀ s ∈ p, ∀ t ∈ q, s.id ≠ t.id) ∧
      index m len p j = some i ∧ index m len q k = some i := by
  exact ⟨fun _ => 1, 2, 0, [⟨0, false⟩], [⟨1, false⟩], 0, 0, by decide, by decide, by decide⟩

/-- Resizing must kill parts: an index valid before a resize can fall outside afterwards. -/
theorem resize_moves_parts :
    ∃ (m : Nat → Nat) (b b' : List Int) (p : Part) (v : Int),
      get m b p 0 = some v ∧ get m b' p 0 = none := by
  exact ⟨fun _ => 0, [5], [], [], 5, by decide, by decide⟩

end Iona.Buffer
