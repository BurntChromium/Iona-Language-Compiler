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

/-- Live parts form a tree: two of them are nested or separate. -/
theorem live_nested_or_apart {cur : Splits} {p q : Part}
    (hp : live cur p = true) (hq : live cur q = true) : Nested p q ∨ apart p q = true := by
  sorry

/-- A split kills the parts of the earlier split of the same place. -/
theorem split_kills {cur : Splits} {p : Part} {id : Nat} {s : Seg} {r : Part}
    (hs : s.id ≠ id) : live (split cur p id) (p ++ s :: r) = false := by
  sorry

/-- A split leaves alive every live part that does not extend the place it splits. -/
theorem split_keeps {cur : Splits} {p q : Part} {id : Nat}
    (hq : live cur q = true) (hx : ∀ s r, q ≠ p ++ s :: r) : live (split cur p id) q = true := by
  sorry

/-- The parts of a new split are live. -/
theorem split_live {cur : Splits} {p : Part} {id : Nat} (hp : live cur p = true) (high : Bool) :
    live (split cur p id) (p ++ [⟨id, high⟩]) = true := by
  sorry

/-- After a resize, only the whole buffer is live. -/
theorem resize_live {p : Part} : live resize p = true ↔ p = [] := by
  sorry

/-- A write through a live part leaves unchanged what a live part not nested with it sees. -/
theorem write_unseen {cur : Splits} {m : Nat → Nat} {b b' : List Int} {p q : Part}
    {j k : Nat} {v : Int} (hp : live cur p = true) (hq : live cur q = true) (hn : ¬ Nested p q)
    (hw : set m b p j v = some b') : get m b' q k = get m b q k := by
  sorry

/-- So a write through a part is seen only through its ancestors and descendants: the kill
rule for a write at `π⟨…⟩[*]` needs to reach exactly those. -/
theorem write_seen_nested {cur : Splits} {m : Nat → Nat} {b b' : List Int} {p q : Part}
    {j k : Nat} {v : Int} (hp : live cur p = true) (hq : live cur q = true)
    (hw : set m b p j v = some b') (hc : get m b' q k ≠ get m b q k) : Nested p q := by
  sorry

/-- Writes through live parts that are not nested commute. -/
theorem write_comm {cur : Splits} {m : Nat → Nat} {p q : Part}
    (hp : live cur p = true) (hq : live cur q = true) (hn : ¬ Nested p q)
    (b : List Int) (j k : Nat) (v w : Int) :
    ((set m b p j v).bind fun b₁ => set m b₁ q k w) =
      ((set m b q k w).bind fun b₂ => set m b₂ p j v) := by
  sorry

end Iona.Buffer
