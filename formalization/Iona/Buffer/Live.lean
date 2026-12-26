import Iona.Buffer.SplitSound

/-!
Live parts of a buffer. Each place (a part) remembers the id of its current split. A part is
live when each of its segments comes from the current split of the place it splits, so
splitting a place again, under a fresh id, kills the parts of its earlier split, and a resize
kills every part. Under these rules, any two live parts are either nested or separate, and a
write through a part changes what another live part sees only when the two are nested: so a
kill rule that reaches a part's ancestors and descendants is sound.
-/

namespace Iona.Buffer

/-- The current split of each place, if it has one. -/
abbrev Splits := Part → Option Nat

/-- `liveFrom cur pre p`: the part `pre ++ p` is live, given that `pre` is. -/
def liveFrom (cur : Splits) : Part → Part → Bool
  | _, [] => true
  | pre, s :: rest => cur pre == some s.id && liveFrom cur (pre ++ [s]) rest

def live (cur : Splits) (p : Part) : Bool := liveFrom cur [] p

/-- Split the place `p` under the id `id`, replacing any earlier split of it. -/
def split (cur : Splits) (p : Part) (id : Nat) : Splits :=
  fun q => if q = p then some id else cur q

/-- A resize forgets every split. -/
def resize : Splits := fun _ => none

/-- Two parts are nested when one is a prefix of the other. -/
def Nested (p q : Part) : Prop := p <+: q ∨ q <+: p

theorem liveFrom_nested_or_apart (cur : Splits) : ∀ (p q pre : Part),
    liveFrom cur pre p = true → liveFrom cur pre q = true → Nested p q ∨ apart p q = true := by
  intro p
  induction p with
  | nil =>
    intro q pre _ _
    exact Or.inl (Or.inl ⟨q, by simp⟩)
  | cons a p ih =>
    intro q pre hp hq
    cases q with
    | nil => exact Or.inl (Or.inr ⟨a :: p, by simp⟩)
    | cons b q =>
      simp only [liveFrom, Bool.and_eq_true, beq_iff_eq] at hp hq
      have hid : a.id = b.id := Option.some.inj (hp.1.symm.trans hq.1)
      by_cases hh : a.high = b.high
      · have hab : a = b := by
          obtain ⟨ai, ah⟩ := a
          obtain ⟨bi, bh⟩ := b
          dsimp only at hid hh
          subst hid
          subst hh
          rfl
        subst hab
        rcases ih q (pre ++ [a]) hp.2 hq.2 with h | h
        · left
          unfold Nested at h
          rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
          · exact Or.inl ⟨t, by rw [List.cons_append, ht]⟩
          · exact Or.inr ⟨t, by rw [List.cons_append, ht]⟩
        · right
          simpa [apart] using h
      · right
        simp [apart, hid, hh]

theorem live_nested_or_apart {cur : Splits} {p q : Part}
    (hp : live cur p = true) (hq : live cur q = true) : Nested p q ∨ apart p q = true :=
  liveFrom_nested_or_apart cur p q [] hp hq

theorem liveFrom_append (cur : Splits) (r₁ r₂ : Part) : ∀ pre : Part,
    liveFrom cur pre (r₁ ++ r₂) = (liveFrom cur pre r₁ && liveFrom cur (pre ++ r₁) r₂) := by
  induction r₁ with
  | nil => intro pre; simp [liveFrom]
  | cons s rest ih =>
    intro pre
    simp only [List.cons_append, liveFrom, ih (pre ++ [s]), List.append_assoc,
      List.nil_append, Bool.and_assoc]

/-- Looking up a part only depends on the splits at the places it passes through. -/
theorem liveFrom_congr (cur₁ cur₂ : Splits) (r : Part) : ∀ pre : Part,
    (∀ t s u, r = t ++ s :: u → cur₁ (pre ++ t) = cur₂ (pre ++ t)) →
      liveFrom cur₁ pre r = liveFrom cur₂ pre r := by
  induction r with
  | nil => intro pre _; simp [liveFrom]
  | cons s rest ih =>
    intro pre H
    have h0 : cur₁ pre = cur₂ pre := by
      have := H [] s rest (by simp)
      simpa using this
    have h1 := ih (pre ++ [s]) (fun t s' u ht => by
      have := H (s :: t) s' u (by simp [ht])
      simpa [List.append_assoc] using this)
    simp only [liveFrom, h0, h1]

/-- A split kills the parts of the earlier split of the same place. -/
theorem split_kills {cur : Splits} {p : Part} {id : Nat} {s : Seg} {r : Part}
    (hs : s.id ≠ id) : live (split cur p id) (p ++ s :: r) = false := by
  have key : liveFrom (split cur p id) p (s :: r) = false := by
    simp [liveFrom, split, Ne.symm hs]
  unfold live
  rw [liveFrom_append, List.nil_append, key, Bool.and_false]

/-- A split leaves alive every live part that does not extend the place it splits. -/
theorem split_keeps {cur : Splits} {p q : Part} {id : Nat}
    (hq : live cur q = true) (hx : ∀ s r, q ≠ p ++ s :: r) : live (split cur p id) q = true := by
  have hcong : liveFrom (split cur p id) [] q = liveFrom cur [] q := by
    apply liveFrom_congr
    intro t s u ht
    have hne : t ≠ p := by
      intro htp
      rw [htp] at ht
      exact hx s u ht
    simp [split, hne]
  show liveFrom (split cur p id) [] q = true
  rw [hcong]
  exact hq

/-- The parts of a new split are live. -/
theorem split_live {cur : Splits} {p : Part} {id : Nat} (hp : live cur p = true) (high : Bool) :
    live (split cur p id) (p ++ [⟨id, high⟩]) = true := by
  have hcong : liveFrom (split cur p id) [] p = liveFrom cur [] p := by
    apply liveFrom_congr
    intro t s u ht
    have hne : t ≠ p := by
      intro htp
      rw [htp] at ht
      have hl := congrArg List.length ht
      simp only [List.length_append, List.length_cons] at hl
      omega
    simp [split, hne]
  have hp' : liveFrom (split cur p id) [] p = true := by
    rw [hcong]
    exact hp
  unfold live
  rw [liveFrom_append, hp', List.nil_append]
  simp [liveFrom, split]

/-- After a resize, only the whole buffer is live. -/
theorem resize_live {p : Part} : live resize p = true ↔ p = [] := by
  cases p with
  | nil => simp [live, liveFrom]
  | cons s rest => simp [live, liveFrom, resize]

theorem apart_of_live {cur : Splits} {p q : Part} (hp : live cur p = true)
    (hq : live cur q = true) (hn : ¬ Nested p q) : apart p q = true :=
  (live_nested_or_apart hp hq).resolve_left hn

/-- A write through a live part leaves unchanged what a live part not nested with it sees. -/
theorem write_unseen {cur : Splits} {m : Nat → Nat} {b b' : List Int} {p q : Part}
    {j k : Nat} {v : Int} (hp : live cur p = true) (hq : live cur q = true) (hn : ¬ Nested p q)
    (hw : set m b p j v = some b') : get m b' q k = get m b q k :=
  get_set_apart (apart_of_live hp hq hn) hw

/-- So a write through a part is seen only through its ancestors and descendants: the kill
rule for a write at `π⟨…⟩[*]` needs to reach exactly those. -/
theorem write_seen_nested {cur : Splits} {m : Nat → Nat} {b b' : List Int} {p q : Part}
    {j k : Nat} {v : Int} (hp : live cur p = true) (hq : live cur q = true)
    (hw : set m b p j v = some b') (hc : get m b' q k ≠ get m b q k) : Nested p q :=
  Classical.byContradiction fun hn => hc (write_unseen hp hq hn hw)

/-- Writes through live parts that are not nested commute. -/
theorem write_comm {cur : Splits} {m : Nat → Nat} {p q : Part}
    (hp : live cur p = true) (hq : live cur q = true) (hn : ¬ Nested p q)
    (b : List Int) (j k : Nat) (v w : Int) :
    ((set m b p j v).bind fun b₁ => set m b₁ q k w) =
      ((set m b q k w).bind fun b₂ => set m b₂ p j v) :=
  set_set_comm (apart_of_live hp hq hn) b j k v w

end Iona.Buffer
