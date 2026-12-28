import Iona.V2.Syntax

/-!
Unified V2 memory model — Perceus reference-counted heap, value typing, reference-counting
invariant (`HeapOk`), and computable RC / CoW primitives.

No `sorry`, no custom `axiom`s.
-/

namespace Iona.V2

/-! ## Values, heap objects, and environments -/

inductive Val where
  | int (n : Int)
  | pair (a b : Val)
  | inl (v : Val)
  | inr (v : Val)
  | bufPtr (a : Addr)
  | sliceVal (a : Addr) (lo hi : Nat)
  | resPtr (a : Addr)
  | opaqueVal (id : Nat) (rep : Val)
  | cloVal (cap : Val) (tag : Nat)
  deriving DecidableEq, Repr

inductive HObj where
  | buf (e : VTy) (xs : List Val)
  | res
  deriving DecidableEq, Repr

structure HCell where
  rc : Nat
  obj : HObj
  deriving DecidableEq, Repr

structure Heap where
  cells : Addr → Option HCell
  next : Addr

abbrev Env := Var → Option Val

def emptyHeap : Heap := ⟨fun _ => none, 0⟩
def emptyEnv : Env := fun _ => none

def Heap.setCell (H : Heap) (a : Addr) (o : Option HCell) : Heap :=
  ⟨fun b => if b = a then o else H.cells b, H.next⟩

def Env.set (env : Env) (x : Var) (o : Option Val) : Env :=
  fun y => if y = x then o else env y

@[simp] theorem Heap.setCell_self (H : Heap) (a : Addr) (o : Option HCell) :
    (H.setCell a o).cells a = o := by simp [Heap.setCell]

@[simp] theorem Heap.setCell_ne (H : Heap) {a b : Addr} (o : Option HCell) (h : b ≠ a) :
    (H.setCell a o).cells b = H.cells b := by simp [Heap.setCell, h]

@[simp] theorem Heap.setCell_next (H : Heap) (a : Addr) (o : Option HCell) :
    (H.setCell a o).next = H.next := rfl

@[simp] theorem Env.set_self (env : Env) (x : Var) (o : Option Val) :
    (env.set x o) x = o := by simp [Env.set]

@[simp] theorem Env.set_ne (env : Env) {x y : Var} (o : Option Val) (h : y ≠ x) :
    (env.set x o) y = env y := by simp [Env.set, h]

/-! ## Reference counts and invariants -/

/-- Count direct references to heap address `a` inside value `v`. -/
def refsInVal (a : Addr) : Val → Nat
  | .int _ => 0
  | .pair x y => refsInVal a x + refsInVal a y
  | .inl v | .inr v => refsInVal a v
  | .bufPtr b | .sliceVal b _ _ | .resPtr b => if b = a then 1 else 0
  | .opaqueVal _ rep => refsInVal a rep
  | .cloVal cap _ => refsInVal a cap

/-- Count direct references to heap address `a` inside a list of values. -/
def refsInList (a : Addr) : List Val → Nat
  | [] => 0
  | x :: xs => refsInVal a x + refsInList a xs

/-- Count direct references to heap address `a` inside heap object `obj`. -/
def refsInObj (a : Addr) : HObj → Nat
  | .buf _ xs => refsInList a xs
  | .res => 0

def envRefs (env : Env) (maxV : Nat) (a : Addr) : Nat :=
  (List.range maxV).foldl (fun acc x => acc + match env x with | some v => refsInVal a v | none => 0) 0

def heapRefs (H : Heap) (a : Addr) : Nat :=
  (List.range H.next).foldl (fun acc b => acc + match H.cells b with | some c => refsInObj a c.obj | none => 0) 0

/-- Total live incoming references to `a` from env slots `< maxV` and heap cells `< H.next`. -/
def liveRefs (H : Heap) (env : Env) (maxV : Nat) (a : Addr) : Nat :=
  envRefs env maxV a + heapRefs H a

/-- Value typing parameterized by closure table signatures `cloSig`. Opaque values wrap any
representation whose capability matches the declared `Cap`, never exposing interior structure. -/
inductive ValTy (H : Heap) (cloSig : Nat → VTy × VTy × Bool) : Val → VTy → Prop where
  | int (n : Int) : ValTy H cloSig (.int n) .int
  | pair {va vb : Val} {a b : VTy} :
      ValTy H cloSig va a → ValTy H cloSig vb b → ValTy H cloSig (.pair va vb) (.prod a b)
  | inl {v : Val} {a b : VTy} :
      ValTy H cloSig v a → ValTy H cloSig (.inl v) (.sum a b)
  | inr {v : Val} {a b : VTy} :
      ValTy H cloSig v b → ValTy H cloSig (.inr v) (.sum a b)
  | bufPtr {a : Addr} {rc : Nat} {e : VTy} {xs : List Val} :
      H.cells a = some ⟨rc, .buf e xs⟩ →
      ValTy H cloSig (.bufPtr a) (.buf e)
  | sliceVal {a : Addr} {rc lo hi : Nat} {e : VTy} {xs : List Val} :
      H.cells a = some ⟨rc, .buf e xs⟩ →
      capOf e ≠ .strict →
      lo ≤ hi → hi ≤ xs.length →
      ValTy H cloSig (.sliceVal a lo hi) (.slice e)
  | resPtr {a : Addr} {rc : Nat} :
      H.cells a = some ⟨rc, .res⟩ →
      ValTy H cloSig (.resPtr a) .res
  | opaqueVal {id : Nat} {rep : Val} {τrep : VTy} {c : Cap} :
      capOf τrep = c →
      ValTy H cloSig rep τrep →
      ValTy H cloSig (.opaqueVal id rep) (.opaque id c)
  | cloVal {cap : Val} {τcap arg ret : VTy} {mutArg : Bool} {tag : Nat} :
      capOf τcap ≠ .strict →
      cloSig tag = (arg, ret, mutArg) →
      ValTy H cloSig cap τcap →
      ValTy H cloSig (.cloVal cap tag) (.clo arg ret mutArg)

/-- Every element stored inside a live heap buffer is well-typed at its buffer's element type. -/
def HeapTyped (H : Heap) (cloSig : Nat → VTy × VTy × Bool) : Prop :=
  ∀ a rc e xs, H.cells a = some ⟨rc, .buf e xs⟩ → ∀ x ∈ xs, ValTy H cloSig x e

/-- Acyclicity rank on heap cells: every buffer element points strictly down in rank, so recursive
`decVal` terminates for any `fuel` exceeding all live ranks. -/
def RankOk (H : Heap) (rank : Addr → Nat) : Prop :=
  ∀ a rc e xs, H.cells a = some ⟨rc, .buf e xs⟩ → ∀ b, refsInList b xs > 0 → rank b < rank a

/-- Static uniqueness invariant: every pointer inside a `uniq` value has exact `rc = 1` and
appears at most once within the value. -/
def AllRcOne (H : Heap) (v : Val) : Prop :=
  ∀ a, refsInVal a v > 0 → refsInVal a v = 1 ∧ ∃ obj, H.cells a = some ⟨1, obj⟩

/-- A value holds no references to linear `.res` heap cells. -/
def NoStrictPtrs (H : Heap) (v : Val) : Prop :=
  ∀ a, refsInVal a v > 0 → ∀ cell, H.cells a = some cell → cell.obj ≠ .res

theorem capOf_join_ne_strict {a b : Cap} (h : Cap.join a b ≠ .strict) :
    a ≠ .strict ∧ b ≠ .strict := by
  cases a <;> cases b <;> simp [Cap.join] at h ⊢

theorem capOf_join_eq_plain {a b : Cap} (h : Cap.join a b = .plain) :
    a = .plain ∧ b = .plain := by
  cases a <;> cases b <;> simp [Cap.join] at h ⊢

/-- Non-strict typed values never reference `.res` heap cells. -/
theorem noStrictPtrs_of_valTy {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {v : Val} {τ : VTy}
    (hv : ValTy H cloSig v τ) (hns : capOf τ ≠ .strict) : NoStrictPtrs H v := by
  induction hv with
  | int _ => intro a h; simp [refsInVal] at h
  | @pair va _ _ _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := capOf_join_ne_strict hns
    intro a h cell hc
    simp only [refsInVal] at h
    by_cases ha : refsInVal a va > 0
    · exact ih1 h1 a ha cell hc
    · exact ih2 h2 a (by omega) cell hc
  | inl _ ih => exact ih (capOf_join_ne_strict hns).1
  | inr _ ih => exact ih (capOf_join_ne_strict hns).2
  | bufPtr hcell =>
    intro a h cell hc
    simp only [refsInVal] at h
    split at h
    · rename_i heq; subst heq; rw [hcell] at hc; cases hc; intro hr; cases hr
    · omega
  | sliceVal hcell _ _ _ =>
    intro a h cell hc
    simp only [refsInVal] at h
    split at h
    · rename_i heq; subst heq; rw [hcell] at hc; cases hc; intro hr; cases hr
    · omega
  | resPtr _ => exact absurd rfl hns
  | opaqueVal hcap _ ih =>
    exact ih (by rw [hcap]; exact hns)
  | cloVal hc _ _ ih =>
    exact ih hc

/-- Plain typed values hold zero heap pointers. -/
theorem plainNoPtrs_of_valTy {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {v : Val} {τ : VTy}
    (hv : ValTy H cloSig v τ) (hp : capOf τ = .plain) : ∀ a, refsInVal a v = 0 := by
  induction hv with
  | int _ => intro _; rfl
  | pair _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := capOf_join_eq_plain hp
    intro a; simp [refsInVal, ih1 h1 a, ih2 h2 a]
  | inl _ ih => exact ih (capOf_join_eq_plain hp).1
  | inr _ ih => exact ih (capOf_join_eq_plain hp).2
  | bufPtr _ => simp [capOf] at hp; split at hp <;> cases hp
  | sliceVal _ _ _ _ => cases hp
  | resPtr _ => cases hp
  | opaqueVal hcap _ ih => exact ih (by rw [hcap]; exact hp)
  | cloVal _ _ _ _ => cases hp

/-- Heap reference-counting invariant:
1. No allocated cells at or above `H.next`.
2. No live env slots at or above `maxV`.
3. Every live cell has positive `rc` equal to the exact count of incoming references.
4. Every linear resource cell (`.res`) has `rc = 1`.
5. Every buffer holding `strict` elements has `rc = 1` (never copied by `cowBuf`). -/
structure HeapOk (H : Heap) (env : Env) (maxV : Nat) : Prop where
  cells_bound : ∀ a, a ≥ H.next → H.cells a = none
  env_bound : ∀ x, x ≥ maxV → env x = none
  rc_exact : ∀ a cell, H.cells a = some cell → cell.rc > 0 ∧ cell.rc = liveRefs H env maxV a
  res_unique : ∀ a cell, H.cells a = some cell → cell.obj = .res → cell.rc = 1
  strict_buf_unique : ∀ a rc e xs, H.cells a = some ⟨rc, .buf e xs⟩ → capOf e = .strict → rc = 1

/-! ## Computable Perceus RC and CoW primitives -/

def incAddr (H : Heap) (a : Addr) : Heap :=
  match H.cells a with
  | some ⟨rc, obj⟩ => H.setCell a (some ⟨rc + 1, obj⟩)
  | none => H

/-- Increment the reference count of every heap address directly contained in `v`. -/
def incVal (H : Heap) : Val → Heap
  | .int _ => H
  | .pair a b => incVal (incVal H a) b
  | .inl v | .inr v => incVal H v
  | .bufPtr a | .sliceVal a _ _ | .resPtr a => incAddr H a
  | .opaqueVal _ rep => incVal H rep
  | .cloVal cap _ => incVal H cap

def incList (H : Heap) : List Val → Heap
  | [] => H
  | x :: xs => incList (incVal H x) xs

mutual
/-- Decrement `a`'s reference count; when it drops to 0, free the cell and recursively release
its children. -/
def decAddr : Nat → Heap → Addr → Heap
  | 0, H, _ => H
  | fuel + 1, H, a =>
    match H.cells a with
    | some ⟨rc, obj⟩ =>
      if rc ≤ 1 then
        let H' := H.setCell a none
        match obj with
        | .buf _ xs => decList fuel H' xs
        | .res => H'
      else
        H.setCell a (some ⟨rc - 1, obj⟩)
    | none => H

/-- Release every heap address directly contained in `v`. -/
def decVal : Nat → Heap → Val → Heap
  | _, H, .int _ => H
  | fuel, H, .pair a b => decVal fuel (decVal fuel H a) b
  | fuel, H, .inl v | fuel, H, .inr v => decVal fuel H v
  | fuel, H, .bufPtr a | fuel, H, .sliceVal a _ _ | fuel, H, .resPtr a => decAddr fuel H a
  | fuel, H, .opaqueVal _ rep => decVal fuel H rep
  | fuel, H, .cloVal cap _ => decVal fuel H cap

def decList : Nat → Heap → List Val → Heap
  | _, H, [] => H
  | fuel, H, x :: xs => decList fuel (decVal fuel H x) xs
end

/-- Allocate a fresh heap object at `H.next` with `rc = 1`. -/
def allocObj (H : Heap) (obj : HObj) : Addr × Heap :=
  let a := H.next
  (a, ⟨fun b => if b = a then some ⟨1, obj⟩ else H.cells b, a + 1⟩)

/-- Ensure buffer `a` is uniquely owned (`rc = 1`) before mutating it:
- When `rc = 1`: returns `(a, H)` in-place with zero copy and zero allocation!
- When `rc > 1`: decrements `a`'s `rc`, retains all element values, and allocates a fresh copy. -/
def cowBuf (H : Heap) (a : Addr) : Option (Addr × Heap) :=
  match H.cells a with
  | some ⟨rc, .buf e xs⟩ =>
    if rc == 1 then
      some (a, H)
    else
      let H1 := H.setCell a (some ⟨rc - 1, .buf e xs⟩)
      let H2 := incList H1 xs
      some (allocObj H2 (.buf e xs))
  | _ => none

/-! ## Core lemmas -/

/-- Branchless in-place fast path: a uniquely owned buffer (`rc = 1`) is never copied. -/
theorem cowBuf_of_rc_one {H : Heap} {a : Addr} {e : VTy} {xs : List Val}
    (h : H.cells a = some ⟨1, .buf e xs⟩) : cowBuf H a = some (a, H) := by
  simp [cowBuf, h]

/-- Allocation produces a fresh address with `rc = 1` and advances `H.next`. -/
theorem allocObj_fresh (H : Heap) (obj : HObj) :
    let (a, H') := allocObj H obj
    a = H.next ∧ H'.next = H.next + 1 ∧ H'.cells a = some ⟨1, obj⟩ ∧
    ∀ b, b ≠ a → H'.cells b = H.cells b := by
  refine ⟨rfl, rfl, by simp, fun b hb => by simp [hb]⟩

theorem refsInList_append (a : Addr) (xs ys : List Val) :
    refsInList a (xs ++ ys) = refsInList a xs + refsInList a ys := by
  induction xs with
  | nil => simp [refsInList]
  | cons x rest ih => simp [refsInList, ih, Nat.add_assoc]

theorem refsInList_set_eq {a : Addr} : ∀ (xs : List Val) (i : Nat) (x y : Val),
    xs[i]? = some x →
    refsInList a (xs.set i y) + refsInVal a x = refsInList a xs + refsInVal a y
  | [], _, _, _, h => by simp at h
  | z :: zs, 0, x, y, h => by
    simp at h
    subst h
    simp [refsInList]
    omega
  | z :: zs, i + 1, x, y, h => by
    simp only [List.getElem?_cons_succ] at h
    have ih := refsInList_set_eq (a := a) zs i x y h
    simp [refsInList]
    omega

theorem foldl_add_init (l : List Nat) (f : Nat → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

theorem foldl_congr_mem {l : List Nat} {f g : Nat → Nat} (init : Nat)
    (h : ∀ x ∈ l, f x = g x) :
    l.foldl (fun acc x => acc + f x) init = l.foldl (fun acc x => acc + g x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [h x List.mem_cons_self]
    exact ih _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem envRefs_set_eq (env : Env) {maxV x : Nat} (hx : x < maxV) (old new : Option Val)
    (h : env x = old) (a : Addr) :
    envRefs (env.set x new) maxV a + (match old with | some v => refsInVal a v | none => 0) =
    envRefs env maxV a + (match new with | some v => refsInVal a v | none => 0) := by
  have hsplit : ∀ (k : Nat), x < k →
      ∀ (e1 e2 : Env), (∀ y, y ≠ x → e1 y = e2 y) →
        e1 x = new → e2 x = old →
        envRefs e1 k a + (match old with | some v => refsInVal a v | none => 0) =
        envRefs e2 k a + (match new with | some v => refsInVal a v | none => 0) := by
    intro k
    induction k with
    | zero => intro hlt; omega
    | succ k ih =>
      intro hlt e1 e2 heq h1 h2
      unfold envRefs at *
      rw [List.range_succ, List.foldl_append, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      by_cases hkx : k = x
      · subst hkx
        have hsame : (List.range k).foldl (fun acc y => acc + match e1 y with | some v => refsInVal a v | none => 0) 0 =
            (List.range k).foldl (fun acc y => acc + match e2 y with | some v => refsInVal a v | none => 0) 0 :=
          foldl_congr_mem 0 (fun y hy => by
            have hne : y ≠ k := Nat.ne_of_lt (List.mem_range.1 hy)
            rw [heq y hne])
        rw [hsame, h1, h2]
        cases old <;> cases new <;> simp <;> omega
      · have hlt' : x < k := by omega
        have hi := ih hlt' e1 e2 heq h1 h2
        rw [heq k hkx]
        omega
  exact hsplit maxV hx (env.set x new) env (fun y hy => Env.set_ne env new hy)
    (Env.set_self env x new) h

theorem heapRefs_incAddr_eq (H : Heap) (a b : Addr) :
    heapRefs (incAddr H b) a = heapRefs H a := by
  unfold incAddr
  cases hb : H.cells b with
  | none => rfl
  | some c =>
    cases c with
    | mk rc obj =>
      unfold heapRefs
      simp only [Heap.setCell_next]
      exact foldl_congr_mem 0 (fun k _ => by
        by_cases hk : k = b
        · subst hk; simp [Heap.setCell_self, hb]
        · simp [Heap.setCell_ne, hk])

theorem heapRefs_incVal_eq (H : Heap) (a : Addr) (v : Val) :
    heapRefs (incVal H v) a = heapRefs H a := by
  induction v generalizing H with
  | int _ => rfl
  | pair x y ihx ihy => simp [incVal, ihy, ihx]
  | inl v ih | inr v ih | opaqueVal _ v ih | cloVal v _ ih => simp [incVal, ih]
  | bufPtr b | sliceVal b _ _ | resPtr b => exact heapRefs_incAddr_eq H a b

theorem heapRefs_incList_eq (H : Heap) (a : Addr) (xs : List Val) :
    heapRefs (incList H xs) a = heapRefs H a := by
  induction xs generalizing H with
  | nil => rfl
  | cons x rest ih => simp [incList, ih, heapRefs_incVal_eq]

theorem incAddr_next (H : Heap) (a : Addr) : (incAddr H a).next = H.next := by
  unfold incAddr
  cases H.cells a with
  | none => rfl
  | some c => cases c; rfl

theorem incVal_next (H : Heap) (v : Val) : (incVal H v).next = H.next := by
  induction v generalizing H with
  | int _ => rfl
  | pair x y ihx ihy => simp [incVal, ihy, ihx]
  | inl v ih | inr v ih | opaqueVal _ v ih | cloVal v _ ih => simp [incVal, ih]
  | bufPtr b | sliceVal b _ _ | resPtr b => exact incAddr_next H b

theorem incList_next (H : Heap) (xs : List Val) : (incList H xs).next = H.next := by
  induction xs generalizing H with
  | nil => rfl
  | cons x rest ih => simp [incList, ih, incVal_next]

theorem refsInObj_of_empty_buf (a : Addr) (e : VTy) : refsInObj a (.buf e []) = 0 := rfl

theorem heapRefs_setCell_obj_same (H : Heap) (a b : Addr) (rc1 rc2 : Nat) (obj : HObj)
    (hb : H.cells b = some ⟨rc1, obj⟩) :
    heapRefs (H.setCell b (some ⟨rc2, obj⟩)) a = heapRefs H a := by
  unfold heapRefs
  simp only [Heap.setCell_next]
  exact foldl_congr_mem 0 (fun k _ => by
    by_cases hk : k = b
    · subst hk; simp [Heap.setCell_self, hb]
    · simp [Heap.setCell_ne, hk])

end Iona.V2
