/-!
Splitting a buffer. A part of a buffer is named by the splits that led to it: which split
(`id`) and which side. The offset of each split is chosen at run time (`m id`). An element
access `[*]` adds no segment: it may touch any element of its part.
-/

namespace Iona.Buffer

structure Seg where
  id : Nat
  high : Bool
  deriving DecidableEq, Repr

abbrev Part := List Seg

/-- The index range `[lo, hi)` of a part, inside `r`. -/
def rangeIn (m : Nat → Nat) : Nat × Nat → Part → Nat × Nat
  | r, [] => r
  | (lo, hi), s :: rest =>
    let mid := lo + min (m s.id) (hi - lo)
    rangeIn m (if s.high then (mid, hi) else (lo, mid)) rest

def range (m : Nat → Nat) (len : Nat) (p : Part) : Nat × Nat := rangeIn m (0, len) p

/-- The static rule: two parts are separate only if they take different sides of one split. -/
def apart : Part → Part → Bool
  | a :: p, b :: q => if a.id = b.id then (a.high != b.high) || apart p q else false
  | _, _ => false

/-- The buffer index of element `k` of a part, if it is in bounds. -/
def index (m : Nat → Nat) (len : Nat) (p : Part) (k : Nat) : Option Nat :=
  let r := range m len p
  if r.1 + k < r.2 then some (r.1 + k) else none

def get (m : Nat → Nat) (b : List Int) (p : Part) (k : Nat) : Option Int :=
  (index m b.length p k).bind (fun i => b[i]?)

def set (m : Nat → Nat) (b : List Int) (p : Part) (k : Nat) (v : Int) : Option (List Int) :=
  (index m b.length p k).map (fun i => b.set i v)

/-- A sequence of element writes. -/
def run (m : Nat → Nat) (b : List Int) : List (Part × Nat × Int) → Option (List Int)
  | [] => some b
  | (p, k, v) :: ws => (set m b p k v).bind (fun b' => run m b' ws)

end Iona.Buffer
