/-!
Callee aliasing for buffers (roadmap 7a): the kill rules of `docs/iona-semantics.md` ("Callee
aliasing") keep every live reference valid, over any sequence of steps and calls.

**Locations.** A memory gives each cell a value tree. A buffer node carries its allocation's id,
and a step into an element names that allocation: `elem a i`. A location is a cell and a path; a
slice reference adds its allocation and index range. So a reference whose allocation was freed or
replaced no longer resolves. The invariant `MemOk` says that values are typed and that an
allocation occurs once in all of memory; `one_path` shows that it is then reached along exactly
one path, so a (cell, path) location and an (allocation, path) pointer name the same thing.
Frozen buffers are tree copies here: their sharing and immutability are not modelled.

**Roots.** A root has a static base location, and `disjoint` roots have non-overlapping bases.
A reference holds a set of roots (more than one after a join, or when a call's result may come
from several arguments), and lies under the base of at least one.

**Kills.** A write through a reference kills, under the written root, the references that go
strictly below the written place (`Below`), and under another root not declared disjoint, the
references whose type is in `Kill τ`. `Below` is the run-time relation. A static rule on paths
with `[*]` for the index kills at least as much (`below_static`). The finer rule for split parts
relies on the split theorem (`Iona/Buffer/Live`), which is not joined to this model.

**Results.** `exec_sound`: the invariant holds after any execution, and so every live reference
resolves. `Exec` covers reference creation (root borrow, field and payload, slice, split, element,
join), writes (whole, field, payload, element, resize, pop), element writes through a slice (swap,
copy), push, and calls that return references rooted in their arguments, with the callee's writes
applied as kills at the caller. `old_rule_dangles`: the earlier kill set keeps a slice that a
resize through an aliasing parameter leaves dangling. `strict_extension_dangles`: a slice at its
buffer's own path, killed only by strict extension, dangles after a resize through its own root.

Not modelled: moves and drops of owners (`Iona/Buffer/Owned`), a callee's own local cells,
closures, recursive types, type variables, and `disjoint` between two parts of one split (bases
are cells and paths, without ranges).
-/

namespace Iona.BufAlias

/-! ## Types and the kill sets -/

inductive Ty where
  | int
  | prod (a b : Ty)
  | sum (a b : Ty)
  | buf (frozen : Bool) (e : Ty)
  | slice (e : Ty)

/-- `Sub σ τ`: σ is τ or a type inside τ. -/
inductive Sub : Ty → Ty → Prop where
  | refl (τ : Ty) : Sub τ τ
  | prodL {σ a b : Ty} : Sub σ a → Sub σ (.prod a b)
  | prodR {σ a b : Ty} : Sub σ b → Sub σ (.prod a b)
  | sumL {σ a b : Ty} : Sub σ a → Sub σ (.sum a b)
  | sumR {σ a b : Ty} : Sub σ b → Sub σ (.sum a b)
  | buf {f : Bool} {σ e : Ty} : Sub σ e → Sub σ (.buf f e)
  | slice {σ e : Ty} : Sub σ e → Sub σ (.slice e)

/-- `Kill τ σ`: writing a value of type τ kills a reference of type σ, under a root that may alias.
σ is inside a sum payload of τ, or inside the contents of a `Buf` or `Frozen` in τ. The contents
of `Buf[E]` are `Slice[E]`, `E` and every type inside `E`. -/
inductive Kill : Ty → Ty → Prop where
  | sumL {a b σ : Ty} : Sub σ a → Kill (.sum a b) σ
  | sumR {a b σ : Ty} : Sub σ b → Kill (.sum a b) σ
  | sumNestL {a b σ : Ty} : Kill a σ → Kill (.sum a b) σ
  | sumNestR {a b σ : Ty} : Kill b σ → Kill (.sum a b) σ
  | prodL {a b σ : Ty} : Kill a σ → Kill (.prod a b) σ
  | prodR {a b σ : Ty} : Kill b σ → Kill (.prod a b) σ
  | bufSlice {f : Bool} {e : Ty} : Kill (.buf f e) (.slice e)
  | bufSub {f : Bool} {e σ : Ty} : Sub σ e → Kill (.buf f e) σ
  | bufNest {f : Bool} {e σ : Ty} : Kill e σ → Kill (.buf f e) σ
  | sliceNest {e σ : Ty} : Kill e σ → Kill (.slice e) σ

/-! ## Values and paths -/

inductive Step where
  | fst
  | snd
  | lft
  | rgt
  | elem (a i : Nat)

/-- A step that a write to an enclosing place can invalidate. -/
def Step.crosses : Step → Bool
  | .fst | .snd => false
  | _ => true

inductive V where
  | leaf (n : Nat)
  | pair (a b : V)
  | left (a : V)
  | right (b : V)
  | buf (frozen : Bool) (a : Nat) (xs : List V)

inductive HasTy : V → Ty → Prop where
  | leaf (n : Nat) : HasTy (.leaf n) .int
  | pair {a b : V} {s t : Ty} : HasTy a s → HasTy b t → HasTy (.pair a b) (.prod s t)
  | left {a : V} {s t : Ty} : HasTy a s → HasTy (.left a) (.sum s t)
  | right {b : V} {s t : Ty} : HasTy b t → HasTy (.right b) (.sum s t)
  | buf {f : Bool} {a : Nat} {xs : List V} {e : Ty} :
      (∀ x ∈ xs, HasTy x e) → HasTy (.buf f a xs) (.buf f e)

def typeAt : Ty → List Step → Option Ty
  | τ, [] => some τ
  | .prod a _, .fst :: p => typeAt a p
  | .prod _ b, .snd :: p => typeAt b p
  | .sum a _, .lft :: p => typeAt a p
  | .sum _ b, .rgt :: p => typeAt b p
  | .buf _ e, .elem _ _ :: p => typeAt e p
  | _, _ => none

def get : V → List Step → Option V
  | v, [] => some v
  | .pair a _, .fst :: p => get a p
  | .pair _ b, .snd :: p => get b p
  | .left a, .lft :: p => get a p
  | .right b, .rgt :: p => get b p
  | .buf _ a xs, .elem a' i :: p =>
    if a' = a then (match xs[i]? with | some x => get x p | none => none) else none
  | _, _ => none

def upd : V → List Step → V → Option V
  | _, [], u => some u
  | .pair a b, .fst :: p, u => (upd a p u).map (.pair · b)
  | .pair a b, .snd :: p, u => (upd b p u).map (.pair a ·)
  | .left a, .lft :: p, u => (upd a p u).map .left
  | .right b, .rgt :: p, u => (upd b p u).map .right
  | .buf f a xs, .elem a' i :: p, u =>
    if a' = a then
      (match xs[i]? with | some x => (upd x p u).map (fun y => .buf f a (xs.set i y)) | none => none)
    else none
  | _, _, _ => none

mutual
/-- The allocations in a value. A frozen object is counted, so its own id is left out. -/
def allocs : V → List Nat
  | .leaf _ => []
  | .pair a b => allocs a ++ allocs b
  | .left a => allocs a
  | .right b => allocs b
  | .buf f a xs => (if f then [] else [a]) ++ allocsL xs
def allocsL : List V → List Nat
  | [] => []
  | x :: xs => allocs x ++ allocsL xs
end

/-! ## Type and path lemmas -/

theorem typeAt_append : ∀ (p q : List Step) (τ : Ty),
    typeAt τ (p ++ q) = (typeAt τ p).bind (fun σ => typeAt σ q)
  | [], q, τ => by simp [typeAt]
  | s :: p, q, τ => by
    cases τ <;> cases s <;> simp [typeAt, typeAt_append p q]

theorem typeAt_sub : ∀ (p : List Step) (τ σ : Ty), typeAt τ p = some σ → Sub σ τ
  | [], τ, σ, h => by
    simp only [typeAt, Option.some.injEq] at h
    subst h
    exact Sub.refl _
  | s :: p, τ, σ, h => by
    cases τ <;> cases s <;> simp only [typeAt, reduceCtorEq] at h
    · exact Sub.prodL (typeAt_sub p _ σ h)
    · exact Sub.prodR (typeAt_sub p _ σ h)
    · exact Sub.sumL (typeAt_sub p _ σ h)
    · exact Sub.sumR (typeAt_sub p _ σ h)
    · exact Sub.buf (typeAt_sub p _ σ h)

/-- A type reached through a sum payload or a buffer element is killed. -/
theorem kill_of_crosses : ∀ (p : List Step) (τ σ : Ty), typeAt τ p = some σ →
    p.any Step.crosses = true → Kill τ σ
  | [], _, _, _, hc => by simp at hc
  | s :: p, τ, σ, h, hc => by
    cases τ <;> cases s <;> simp only [typeAt, reduceCtorEq] at h
    · exact Kill.prodL (kill_of_crosses p _ σ h (by simpa [Step.crosses] using hc))
    · exact Kill.prodR (kill_of_crosses p _ σ h (by simpa [Step.crosses] using hc))
    · exact Kill.sumL (typeAt_sub p _ σ h)
    · exact Kill.sumR (typeAt_sub p _ σ h)
    · exact Kill.bufSub (typeAt_sub p _ σ h)

/-- A slice of a buffer anywhere inside τ is killed. -/
theorem kill_slice : ∀ (p : List Step) (τ e : Ty) (f : Bool), typeAt τ p = some (.buf f e) →
    Kill τ (.slice e)
  | [], τ, e, f, h => by
    simp only [typeAt, Option.some.injEq] at h
    subst h
    exact Kill.bufSlice
  | s :: p, τ, e, f, h => by
    cases τ <;> cases s <;> simp only [typeAt, reduceCtorEq] at h
    · exact Kill.prodL (kill_slice p _ e f h)
    · exact Kill.prodR (kill_slice p _ e f h)
    · exact Kill.sumNestL (kill_slice p _ e f h)
    · exact Kill.sumNestR (kill_slice p _ e f h)
    · exact Kill.bufNest (kill_slice p _ e f h)

theorem get_append : ∀ (p q : List Step) (v : V), get v (p ++ q) = (get v p).bind (fun x => get x q)
  | [], q, v => by simp [get]
  | s :: p, q, v => by
    cases v <;> cases s <;> simp [get, get_append p q]
    split
    · split <;> simp
    · simp

theorem get_ty : ∀ (p : List Step) (v u : V) (τ σ : Ty), HasTy v τ → get v p = some u →
    typeAt τ p = some σ → HasTy u σ
  | [], v, u, τ, σ, hv, hg, ht => by
    simp only [get, typeAt, Option.some.injEq] at hg ht
    subst hg ht
    exact hv
  | s :: p, v, u, τ, σ, hv, hg, ht => by
    cases hv <;> cases s <;> simp only [get, typeAt, reduceCtorEq] at hg ht
    · exact get_ty p _ u _ σ (by assumption) hg ht
    · exact get_ty p _ u _ σ (by assumption) hg ht
    · exact get_ty p _ u _ σ (by assumption) hg ht
    · exact get_ty p _ u _ σ (by assumption) hg ht
    · rename_i h a i
      split at hg
      · split at hg
        · rename_i x hx
          exact get_ty p x u _ σ (h x (List.mem_of_getElem? hx)) hg ht
        · cases hg
      · cases hg

/-- A path of projections resolves in every value of the type. -/
theorem get_proj : ∀ (p : List Step) (u : V) (τ σ : Ty), HasTy u τ → typeAt τ p = some σ →
    p.any Step.crosses = false → ∃ x, get u p = some x
  | [], u, _, _, _, _, _ => ⟨u, by simp [get]⟩
  | s :: p, u, τ, σ, hu, ht, hc => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hc
    obtain ⟨hs, hc⟩ := hc
    cases s <;> simp only [Step.crosses, Bool.true_eq_false] at hs
    · cases hu <;> simp only [typeAt, reduceCtorEq] at ht
      simp only [get]
      exact get_proj p _ _ σ (by assumption) ht hc
    · cases hu <;> simp only [typeAt, reduceCtorEq] at ht
      simp only [get]
      exact get_proj p _ _ σ (by assumption) ht hc

/-! ## Updates -/

theorem upd_get_same : ∀ (w : List Step) (v u v' : V), upd v w u = some v' → get v' w = some u
  | [], v, u, v', h => by
    simp only [upd, Option.some.injEq] at h
    simp [get, h]
  | s :: w, v, u, v', h => by
    cases v <;> cases s <;> simp only [upd, reduceCtorEq] at h
    iterate 4
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨y, hy, rfl⟩ := h
        simp only [get]
        exact upd_get_same w _ u y hy
    · split at h
      · rename_i ha
        split at h
        · rename_i x hx
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨y, hy, rfl⟩ := h
          have hi := (List.getElem?_eq_some_iff.1 hx).1
          simp only [get, if_pos ha, List.getElem?_set_self hi]
          exact upd_get_same w x u y hy
        · cases h
      · cases h

/-- A buffer node keeps its allocation and length. -/
def Shape (x x' : V) : Prop :=
  ∀ f a xs, x = .buf f a xs → ∃ ys, x' = .buf f a ys ∧ xs.length = ys.length

theorem Shape.refl (x : V) : Shape x x := fun _ _ xs h => ⟨xs, h, rfl⟩

/-- A place that resolved before a write at `w` is inside the written place, or still resolves. -/
theorem upd_get : ∀ (w q : List Step) (v u v' x : V), upd v w u = some v' → get v q = some x →
    (∃ t, q = w ++ t) ∨ ∃ x', get v' q = some x' ∧ Shape x x'
  | [], q, _, _, _, _, _, _ => Or.inl ⟨q, rfl⟩
  | s :: w, [], v, u, v', x, h, hg => by
    right
    refine ⟨v', by simp [get], ?_⟩
    simp only [get, Option.some.injEq] at hg
    subst hg
    intro f a xs hv
    subst hv
    cases s <;> simp only [upd, reduceCtorEq] at h
    split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨y, _, rfl⟩ := h
        exact ⟨_, rfl, by simp⟩
      · cases h
    · cases h
  | s :: w, t :: q, v, u, v', x, h, hg => by
    have ih := upd_get w q
    cases v <;> cases s <;> simp only [upd, reduceCtorEq] at h
    iterate 4
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨y, hy, rfl⟩ := h
        cases t <;> simp only [get, reduceCtorEq] at hg
        all_goals first
          | exact Or.inr ⟨x, by simpa [get] using hg, Shape.refl _⟩
          | rcases ih _ _ _ _ hy hg with ⟨r, hr⟩ | ⟨x', hx', hs⟩
            · exact Or.inl ⟨r, by simp [hr]⟩
            · exact Or.inr ⟨x', by simpa [get] using hx', hs⟩
    · rename_i f a xs a' i
      split at h
      · rename_i ha
        split at h
        · rename_i y hy
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨z, hz, rfl⟩ := h
          cases t <;> simp only [get, reduceCtorEq] at hg
          rename_i b j
          split at hg
          · rename_i hb
            by_cases hij : i = j
            · subst hij
              rw [hy] at hg
              rcases ih _ _ _ _ hz hg with ⟨r, hr⟩ | ⟨x', hx', hs⟩
              · exact Or.inl ⟨r, by simp [hr, ha, hb]⟩
              · have hi := (List.getElem?_eq_some_iff.1 hy).1
                exact Or.inr ⟨x', by simp [get, hb, List.getElem?_set_self hi, hx'], hs⟩
            · exact Or.inr ⟨x, by simpa [get, hb, List.getElem?_set_ne hij] using hg, Shape.refl _⟩
          · cases hg
        · cases h
      · cases h

theorem upd_ty : ∀ (p : List Step) (v u v' : V) (τ σ : Ty), HasTy v τ → typeAt τ p = some σ →
    HasTy u σ → upd v p u = some v' → HasTy v' τ
  | [], v, u, v', τ, σ, _, ht, hu, h => by
    simp only [upd, typeAt, Option.some.injEq] at h ht
    subst h ht
    exact hu
  | s :: p, v, u, v', τ, σ, hv, ht, hu, h => by
    have ih := upd_ty p
    cases hv <;> cases s <;> simp only [upd, typeAt, reduceCtorEq] at h ht
    · rename_i h1 h2
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact HasTy.pair (ih _ _ _ _ _ h1 ht hu hy) h2
    · rename_i h1 h2
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact HasTy.pair h1 (ih _ _ _ _ _ h2 ht hu hy)
    · rename_i h1
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact HasTy.left (ih _ _ _ _ _ h1 ht hu hy)
    · rename_i h1
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      exact HasTy.right (ih _ _ _ _ _ h1 ht hu hy)
    · rename_i hxs a' i
      split at h
      · split at h
        · rename_i x hx
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨y, hy, rfl⟩ := h
          refine HasTy.buf (fun z hz => ?_)
          rcases List.mem_or_eq_of_mem_set hz with hz | rfl
          · exact hxs z hz
          · exact ih _ _ _ _ _ (hxs x (List.mem_of_getElem? hx)) ht hu hy
        · cases h
      · cases h

/-! ## Allocations -/

theorem allocsL_append : ∀ (xs ys : List V), allocsL (xs ++ ys) = allocsL xs ++ allocsL ys
  | [], _ => by simp [allocsL]
  | x :: xs, ys => by simp [allocsL, allocsL_append xs ys]

theorem allocsL_get : ∀ (xs : List V) (i : Nat) (x : V), xs[i]? = some x →
    ∃ pre post, allocsL xs = pre ++ allocs x ++ post ∧
      ∀ y, allocsL (xs.set i y) = pre ++ allocs y ++ post
  | [], _, _, h => by simp at h
  | z :: xs, 0, x, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    exact ⟨[], allocsL xs, by simp [allocsL], fun y => by simp [allocsL]⟩
  | z :: xs, i + 1, x, h => by
    obtain ⟨pre, post, h1, h2⟩ := allocsL_get xs i x (by simpa using h)
    exact ⟨allocs z ++ pre, post, by simp [allocsL, h1], fun y => by simp [allocsL, h2 y]⟩

/-- The allocations of the value at a place are one block of the value's, and an update replaces
that block. -/
theorem allocs_upd : ∀ (p : List Step) (v o : V), get v p = some o →
    ∃ pre post, allocs v = pre ++ allocs o ++ post ∧
      ∀ u v', upd v p u = some v' → allocs v' = pre ++ allocs u ++ post
  | [], v, o, h => by
    simp only [get, Option.some.injEq] at h
    subst h
    refine ⟨[], [], by simp, fun u v' h => ?_⟩
    simp only [upd, Option.some.injEq] at h
    simp [h]
  | s :: p, v, o, h => by
    have ih := allocs_upd p
    cases v <;> cases s <;> simp only [get, reduceCtorEq] at h
    · obtain ⟨pre, post, h1, h2⟩ := ih _ _ h
      refine ⟨pre, post ++ allocs ‹V›, by simp [allocs, h1], fun u v' hu => ?_⟩
      simp only [upd, Option.map_eq_some_iff] at hu
      obtain ⟨y, hy, rfl⟩ := hu
      simp [allocs, h2 u y hy]
    · rename_i a b
      obtain ⟨pre, post, h1, h2⟩ := ih _ _ h
      refine ⟨allocs a ++ pre, post, by simp [allocs, h1], fun u v' hu => ?_⟩
      simp only [upd, Option.map_eq_some_iff] at hu
      obtain ⟨y, hy, rfl⟩ := hu
      simp [allocs, h2 u y hy]
    iterate 2
      · obtain ⟨pre, post, h1, h2⟩ := ih _ _ h
        refine ⟨pre, post, by simp [allocs, h1], fun u v' hu => ?_⟩
        simp only [upd, Option.map_eq_some_iff] at hu
        obtain ⟨y, hy, rfl⟩ := hu
        simp [allocs, h2 u y hy]
    · rename_i f a xs a' i
      split at h
      · rename_i ha
        split at h
        · rename_i x hx
          obtain ⟨pre, post, h1, h2⟩ := ih _ _ h
          obtain ⟨pre', post', h3, h4⟩ := allocsL_get xs i x hx
          refine ⟨(if f then [] else [a]) ++ pre' ++ pre, post ++ post',
            by simp [allocs, h3, h1], fun u v' hu => ?_⟩
          simp only [upd, if_pos ha, hx, Option.map_eq_some_iff] at hu
          obtain ⟨y, hy, rfl⟩ := hu
          simp [allocs, h4, h2 u y hy]
        · cases h
      · cases h

/-- In a value without repeated allocations, a mutable buffer is reached along one path. -/
theorem one_path_value : ∀ (p q : List Step) (v : V) (a : Nat) (xs ys : List V),
    (allocs v).Nodup → get v p = some (.buf false a xs) → get v q = some (.buf false a ys) → p = q := by
  -- The allocations below a proper step lie in one child.
  have child : ∀ (p : List Step) (v : V) (a : Nat) (xs : List V),
      get v p = some (.buf false a xs) → a ∈ allocs v := by
    intro p v a xs h
    obtain ⟨pre, post, h1, _⟩ := allocs_upd p v _ h
    simp [h1, allocs]
  intro p
  induction p with
  | nil =>
    intro q v a xs ys hn hp hq
    simp only [get, Option.some.injEq] at hp
    subst hp
    cases q with
    | nil => rfl
    | cons t q =>
      cases t <;> simp only [get, reduceCtorEq] at hq
      split at hq
      · split at hq
        · rename_i x hx
          obtain ⟨pre, post, h1, _⟩ := allocsL_get _ _ x hx
          have := child q x a ys hq
          simp only [allocs, Bool.false_eq_true, if_false, List.singleton_append,
            List.nodup_cons] at hn
          exact absurd (by rw [h1]; simp [this]) hn.1
        · cases hq
      · cases hq
  | cons s p ih =>
    intro q v a xs ys hn hp hq
    cases q with
    | nil =>
      simp only [get, Option.some.injEq] at hq
      subst hq
      cases s <;> simp only [get, reduceCtorEq] at hp
      split at hp
      · split at hp
        · rename_i x hx
          obtain ⟨pre, post, h1, _⟩ := allocsL_get _ _ x hx
          have := child p x a xs hp
          simp only [allocs, Bool.false_eq_true, if_false, List.singleton_append,
            List.nodup_cons] at hn
          exact absurd (by rw [h1]; simp [this]) hn.1
        · cases hp
      · cases hp
    | cons t q =>
      cases v <;> cases s <;> simp only [get, reduceCtorEq] at hp <;>
        cases t <;> simp only [get, reduceCtorEq] at hq
      all_goals simp only [allocs] at hn
      · rw [ih q _ a xs ys (List.nodup_append.1 hn).1 hp hq]
      · exact absurd rfl ((List.nodup_append.1 hn).2.2 a (child _ _ _ _ hp) a (child _ _ _ _ hq))
      · exact absurd rfl ((List.nodup_append.1 hn).2.2 a (child _ _ _ _ hq) a (child _ _ _ _ hp))
      · rw [ih q _ a xs ys (List.nodup_append.1 hn).2.1 hp hq]
      · rw [ih q _ a xs ys hn hp hq]
      · rw [ih q _ a xs ys hn hp hq]
      · rename_i f b zs c i d j
        split at hp
        · rename_i hc
          split at hq
          · rename_i hd
            split at hp
            · rename_i x hx
              split at hq
              · rename_i y hy
                have hzs := (List.nodup_append.1 hn).2.1
                by_cases hij : i = j
                · subst hij
                  rw [hx] at hy
                  cases hy
                  obtain ⟨pre, post, h1, _⟩ := allocsL_get zs i x hx
                  rw [h1] at hzs
                  rw [ih q x a xs ys (List.nodup_append.1 (List.nodup_append.1 hzs).1).2.1 hp hq,
                    hc, hd]
                · exfalso
                  have two : ∀ (l : List V) (i j : Nat) (x y : V), i ≠ j → l[i]? = some x →
                      l[j]? = some y → (allocsL l).Nodup → a ∈ allocs x → a ∈ allocs y → False := by
                    intro l
                    induction l with
                    | nil => intro i j x y _ h; simp at h
                    | cons z l ihl =>
                      intro i j x y hij hx hy hn hax hay
                      simp only [allocsL] at hn
                      obtain ⟨_, hl, hd⟩ := List.nodup_append.1 hn
                      have inl : ∀ (k : Nat) (w : V), l[k]? = some w → a ∈ allocs w → a ∈ allocsL l := by
                        intro k w hw haw
                        obtain ⟨pre, post, h1, _⟩ := allocsL_get l k w hw
                        simp [h1, haw]
                      cases i with
                      | zero =>
                        cases j with
                        | zero => exact hij rfl
                        | succ j =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
                          subst hx
                          exact hd a hax a (inl j y (by simpa using hy) hay) rfl
                      | succ i =>
                        cases j with
                        | zero =>
                          simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
                          subst hy
                          exact hd a hay a (inl i x (by simpa using hx) hax) rfl
                        | succ j =>
                          exact ihl i j x y (fun h => hij (by rw [h])) (by simpa using hx)
                            (by simpa using hy) hl hax hay
                  exact two zs i j x y hij hx hy hzs (child _ _ _ _ hp) (child _ _ _ _ hq)
              · cases hq
            · cases hp
          · cases hq
        · cases hp

/-! ## Memory, references and the invariant -/

/-- The value of each cell. -/
abbrev Mem := Nat → V

structure MemOk (cty : Nat → Ty) (M : Mem) : Prop where
  ty : ∀ c, HasTy (M c) (cty c)
  nodup : ∀ c, (allocs (M c)).Nodup
  own : ∀ c c' b, b ∈ allocs (M c) → b ∈ allocs (M c') → c = c'

/-- Each mutable allocation is reached along exactly one path, from one cell. -/
theorem one_path {cty : Nat → Ty} {M : Mem} (h : MemOk cty M) {c c' a : Nat} {p q : List Step}
    {xs ys : List V} (hp : get (M c) p = some (.buf false a xs))
    (hq : get (M c') q = some (.buf false a ys)) : c = c' ∧ p = q := by
  have mem : ∀ (c : Nat) (p : List Step) (xs : List V),
      get (M c) p = some (.buf false a xs) → a ∈ allocs (M c) := by
    intro c p xs h
    obtain ⟨pre, post, h1, _⟩ := allocs_upd p _ _ h
    simp [h1, allocs]
  have hc := h.own c c' a (mem c p xs hp) (mem c' q ys hq)
  subst hc
  exact ⟨rfl, one_path_value p q _ a xs ys (h.nodup c) hp hq⟩

/-- A reference: its roots, its cell and path, and for a slice the allocation and index range. -/
structure Ref where
  roots : List Nat
  cell : Nat
  path : List Step
  slice : Option (Nat × Nat × Nat)
  ty : Ty

/-- A root's base location. -/
abbrev Base := Nat → Option (Nat × List Step)

/-- The reference can be followed. -/
def Valid (M : Mem) (r : Ref) : Prop :=
  ∃ x, get (M r.cell) r.path = some x ∧
    ∀ a lo hi, r.slice = some (a, lo, hi) → ∃ f xs, x = .buf f a xs ∧ hi ≤ xs.length

/-- The reference's type matches its place. -/
def Typed (cty : Nat → Ty) (r : Ref) : Prop :=
  match r.slice with
  | none => typeAt (cty r.cell) r.path = some r.ty
  | some _ => ∃ f e, typeAt (cty r.cell) r.path = some (.buf f e) ∧ r.ty = .slice e

def Under (base : Base) (ρ c : Nat) (p : List Step) : Prop := ∃ q, base ρ = some (c, q) ∧ q <+: p

structure RefOk (cty : Nat → Ty) (base : Base) (M : Mem) (r : Ref) : Prop where
  typed : Typed cty r
  valid : Valid M r
  under : ∃ ρ ∈ r.roots, Under base ρ r.cell r.path

/-- `disjoint` roots have bases that do not overlap. -/
def DisjOk (base : Base) (D : Nat → Nat → Prop) : Prop :=
  ∀ ρ ρ' c p, D ρ ρ' → Under base ρ c p → Under base ρ' c p → False

/-! ## Writes and kills -/

inductive Kind where
  /-- A write of a whole place: assign, replace, resize, pop. -/
  | write
  /-- A write of the elements of a buffer, keeping its allocation and length: swap, copy. -/
  | elems
  /-- A push: an element added at the fill mark. -/
  | push

structure Ev where
  roots : List Nat
  cell : Nat
  path : List Step
  kind : Kind
  /-- The type written: the place's for `write`, the element's for `elems`. -/
  ty : Ty

/-- The memory step of an event: the place gets a new value of its type, whose allocations come
from the old value or are in no cell (the written value is owned). -/
def MemStep (cty : Nat → Ty) (M : Mem) (e : Ev) (M' : Mem) : Prop :=
  ∃ τ old new v,
    typeAt (cty e.cell) e.path = some τ ∧
    get (M e.cell) e.path = some old ∧
    upd (M e.cell) e.path new = some v ∧
    (M' = fun c => if c = e.cell then v else M c) ∧
    HasTy new τ ∧ (allocs new).Nodup ∧
    (∀ b ∈ allocs new, b ∈ allocs old ∨ ∀ c, b ∉ allocs (M c)) ∧
    match e.kind with
    | .write => e.ty = τ
    | .elems => (∃ f a xs ys, old = .buf f a xs ∧ new = .buf f a ys ∧ xs.length = ys.length ∧
        τ = .buf f e.ty)
    | .push => ∃ f a xs x, old = .buf f a xs ∧ new = .buf f a (xs ++ [x])

/-- The reference goes strictly below a written place. A slice is below its buffer's place. -/
def Below (e : Ev) (r : Ref) : Prop :=
  e.cell = r.cell ∧
  match e.kind with
  | .write => ∃ t, r.path = e.path ++ t ∧ (t ≠ [] ∨ r.slice ≠ none)
  | .elems => ∃ a i t, r.path = e.path ++ .elem a i :: t ∧ (t ≠ [] ∨ r.slice ≠ none)
  | .push => False

/-- The kill rule: by path under the written root, by type under a root that may alias it. -/
def Killed (D : Nat → Nat → Prop) (e : Ev) (r : Ref) : Prop :=
  ∃ ρw ∈ e.roots, ∃ ρ ∈ r.roots,
    (ρ = ρw ∧ Below e r) ∨
    (ρ ≠ ρw ∧ ¬ D ρ ρw ∧ Kill e.ty r.ty ∧ match e.kind with | .push => False | _ => True)

/-- The event's place lies under one of its roots. -/
def Honest (base : Base) (e : Ev) : Prop := ∃ ρ ∈ e.roots, Under base ρ e.cell e.path

/-- A static rule on paths, with the index of an element step forgotten. -/
def Step.erase : Step → Step
  | .elem _ _ => .elem 0 0
  | s => s

theorem below_static {e : Ev} {r : Ref} (h : Below e r) :
    e.path.map Step.erase <+: r.path.map Step.erase := by
  obtain ⟨_, h⟩ := h
  split at h
  · obtain ⟨t, ht, _⟩ := h
    exact ⟨t.map Step.erase, by simp [ht]⟩
  · obtain ⟨a, i, t, ht, _⟩ := h
    exact ⟨(Step.elem a i :: t).map Step.erase, by simp [ht]⟩
  · exact h.elim

theorem memStep_ok {cty : Nat → Ty} {M M' : Mem} {e : Ev} (hM : MemOk cty M)
    (h : MemStep cty M e M') : MemOk cty M' := by
  obtain ⟨τ, old, new, v, ht, hg, hu, rfl, hnew, hnd, hfresh, _⟩ := h
  obtain ⟨pre, post, hold, hupd⟩ := allocs_upd _ _ _ hg
  have hv := hupd _ _ hu
  have sub : ∀ b ∈ allocs v, b ∈ allocs (M e.cell) ∨ ∀ c, b ∉ allocs (M c) := by
    intro b hb
    rw [hv] at hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact Or.inl (by simp [hold, hb])
    · rcases hfresh b hb with h | h
      · exact Or.inl (by simp [hold, h])
      · exact Or.inr h
    · exact Or.inl (by simp [hold, hb])
  refine ⟨fun c => ?_, fun c => ?_, fun c c' b h1 h2 => ?_⟩
  · split
    · rename_i hc
      subst hc
      exact upd_ty _ _ _ _ _ _ (hM.ty _) ht hnew hu
    · exact hM.ty c
  · split
    · have hn := hM.nodup e.cell
      rw [hold] at hn
      rw [hv]
      obtain ⟨h12, h3, d⟩ := List.nodup_append.1 hn
      obtain ⟨h1, _, d12⟩ := List.nodup_append.1 h12
      have out : ∀ b ∈ allocs new, b ∈ pre ∨ b ∈ post → False := by
        intro b hb hp
        rcases hfresh b hb with ho | hf
        · rcases hp with hp | hp
          · exact d12 b hp b ho rfl
          · exact d b (by simp [ho]) b hp rfl
        · refine hf e.cell ?_
          rw [hold]
          rcases hp with hp | hp <;> simp [hp]
      refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨h1, hnd, ?_⟩, h3, ?_⟩
      · rintro x hx y hy rfl
        exact out x hy (Or.inl hx)
      · rintro x hx y hy rfl
        rcases List.mem_append.1 hx with hx | hx
        · exact d x (by simp [hx]) x hy rfl
        · exact out x hx (Or.inr hy)
    · exact hM.nodup c
  · split at h1 <;> split at h2
    · rename_i a1 a2
      rw [a1, a2]
    · rename_i a1 a2
      rcases sub b h1 with h | h
      · exact a1.trans (hM.own _ _ _ h h2)
      · exact absurd h2 (h c')
    · rename_i a1 a2
      rcases sub b h2 with h | h
      · exact (a2.trans (hM.own _ _ _ h h1)).symm
      · exact absurd h1 (h c)
    · exact hM.own _ _ _ h1 h2

/-- A reference that a write invalidates goes below the written place, and the written type kills
its type. So fields below a write stay valid. -/
theorem valid_or_danger {cty : Nat → Ty} {M M' : Mem} {e : Ev} {r : Ref}
    (h : MemStep cty M e M') (hT : Typed cty r) (hV : Valid M r) :
    Valid M' r ∨ (Below e r ∧ Kill e.ty r.ty ∧ match e.kind with | .push => False | _ => True) := by
  obtain ⟨τ, old, new, v, ht, hg, hu, rfl, hnew, _, _, hk⟩ := h
  by_cases hc : r.cell = e.cell
  case neg =>
    refine Or.inl ?_
    simpa [Valid, hc] using hV
  obtain ⟨x, hx, hs⟩ := hV
  have done : (∃ x', get v r.path = some x' ∧ Shape x x') →
      Valid (fun c => if c = e.cell then v else M c) r := by
    rintro ⟨x', hx', hsh⟩
    refine ⟨x', by simpa [hc] using hx', fun a lo hi h => ?_⟩
    obtain ⟨f, xs, h1, h2⟩ := hs a lo hi h
    obtain ⟨ys, h3, h4⟩ := hsh _ _ _ h1
    exact ⟨f, ys, h3, h4 ▸ h2⟩
  rw [hc] at hx
  rcases upd_get _ _ _ _ _ _ hu hx with ⟨t, hpath⟩ | h
  case inr => exact Or.inl (done h)
  have hx' : get old t = some x := by
    rw [hpath, get_append, hg] at hx
    exact hx
  have hv' : get v r.path = get new t := by
    rw [hpath, get_append, upd_get_same _ _ _ _ hu]
    rfl
  have hτt : typeAt (cty r.cell) r.path = typeAt τ t := by
    rw [hc, hpath, typeAt_append, ht]
    rfl
  -- The type facts: a path that crosses a sum or a buffer, and a slice, are killed.
  have killed : ∀ (t : List Step) (τ : Ty), typeAt (cty r.cell) r.path = typeAt τ t →
      t.any Step.crosses = true ∨ r.slice ≠ none → Kill τ r.ty := by
    intro t τ htt hcase
    unfold Typed at hT
    split at hT
    · rename_i hsl
      rcases hcase with h | h
      · exact kill_of_crosses t τ _ (htt ▸ hT) h
      · exact absurd hsl h
    · obtain ⟨f, el, h1, h2⟩ := hT
      rw [h2]
      exact kill_slice t τ el f (htt ▸ h1)
  cases hkind : e.kind with
  | write =>
    rw [hkind] at hk
    dsimp only at hk
    by_cases hd : t.any Step.crosses = true ∨ r.slice ≠ none
    · refine Or.inr ⟨⟨hc.symm, ?_⟩, hk ▸ killed t τ hτt hd, trivial⟩
      rw [hkind]
      refine ⟨t, hpath, ?_⟩
      rcases hd with h | h
      · left
        rintro rfl
        simp at h
      · exact Or.inr h
    · have hcr : t.any Step.crosses = false := by
        cases hb : t.any Step.crosses
        · rfl
        · exact absurd (Or.inl hb) hd
      have hsl : r.slice = none := Decidable.byContradiction (fun h => hd (Or.inr h))
      unfold Typed at hT
      rw [hsl] at hT
      obtain ⟨y, hy⟩ := get_proj t new τ _ hnew (hτt ▸ hT) hcr
      exact Or.inl ⟨y, by simpa [hc, hv'] using hy, fun a lo hi h => by simp [hsl] at h⟩
  | elems =>
    rw [hkind] at hk
    dsimp only at hk
    obtain ⟨f, a, xs, ys, rfl, rfl, hlen, hτ⟩ := hk
    cases t with
    | nil =>
      refine Or.inl (done ⟨_, by simpa [get] using hv', ?_⟩)
      intro f' a' xs' h
      simp only [get, Option.some.injEq] at hx'
      rw [← hx'] at h
      cases h
      exact ⟨ys, rfl, hlen⟩
    | cons s t =>
      cases s <;> simp only [get, reduceCtorEq] at hx'
      rename_i a' i
      split at hx'
      case isFalse => cases hx'
      rename_i ha
      split at hx'
      case h_2 => cases hx'
      rename_i y hy
      by_cases hd : t ≠ [] ∨ r.slice ≠ none
      · have htt : typeAt (cty r.cell) r.path = typeAt e.ty t := by
          rw [hτt, hτ]
          rfl
        by_cases hd' : t.any Step.crosses = true ∨ r.slice ≠ none
        · refine Or.inr ⟨⟨hc.symm, ?_⟩, killed t e.ty htt hd', trivial⟩
          rw [hkind]
          exact ⟨a', i, t, hpath, hd⟩
        · have hcr : t.any Step.crosses = false := by
            cases hb : t.any Step.crosses
            · rfl
            · exact absurd (Or.inl hb) hd'
          have hsl : r.slice = none := Decidable.byContradiction (fun h => hd' (Or.inr h))
          unfold Typed at hT
          rw [hsl] at hT
          -- The new element has the type, so the fields resolve.
          have hi : i < ys.length := hlen ▸ (List.getElem?_eq_some_iff.1 hy).1
          have hysty : HasTy ys[i] e.ty := by
            rw [hτ] at hnew
            cases hnew with
            | buf h => exact h _ (List.getElem_mem hi)
          obtain ⟨z, hz⟩ := get_proj t _ e.ty _ hysty (htt ▸ hT) hcr
          refine Or.inl ⟨z, ?_, fun a lo hi h => by simp [hsl] at h⟩
          simp [hc, hv', get, ha, List.getElem?_eq_getElem hi, hz]
      · have ht0 : t = [] := Decidable.byContradiction (fun h => hd (Or.inl h))
        have hsl : r.slice = none := Decidable.byContradiction (fun h => hd (Or.inr h))
        have hi : i < ys.length := hlen ▸ (List.getElem?_eq_some_iff.1 hy).1
        refine Or.inl ⟨ys[i], ?_, fun a lo hi h => by simp [hsl] at h⟩
        simp [hc, hv', get, ha, ht0, List.getElem?_eq_getElem hi]
  | push =>
    rw [hkind] at hk
    dsimp only at hk
    obtain ⟨f, a, xs, z, rfl, rfl⟩ := hk
    refine Or.inl ?_
    cases t with
    | nil =>
      refine ⟨.buf f a (xs ++ [z]), by simpa [hc, get] using hv', fun a' lo hi h => ?_⟩
      obtain ⟨f', xs', h1, h2⟩ := hs a' lo hi h
      simp only [get, Option.some.injEq] at hx'
      rw [← hx'] at h1
      cases h1
      exact ⟨_, _, rfl, by simp; omega⟩
    | cons s t =>
      cases s <;> simp only [get, reduceCtorEq] at hx'
      rename_i a' i
      split at hx'
      case isFalse => cases hx'
      rename_i ha
      split at hx'
      case h_2 => cases hx'
      rename_i y hy
      refine ⟨x, ?_, hs⟩
      have hi := (List.getElem?_eq_some_iff.1 hy).1
      simp [hc, hv', get, ha, List.getElem?_append_left hi, hy, hx']

/-- One write keeps every reference it does not kill. -/
theorem memStep_refOk {cty : Nat → Ty} {base : Base} {D : Nat → Nat → Prop} {M M' : Mem}
    {e : Ev} {r : Ref} (hD : DisjOk base D) (he : Honest base e)
    (h : MemStep cty M e M') (hr : RefOk cty base M r) (hk : ¬ Killed D e r) :
    RefOk cty base M' r := by
  refine ⟨hr.typed, ?_, hr.under⟩
  rcases valid_or_danger h hr.typed hr.valid with hv | ⟨hb, hkill, hpush⟩
  · exact hv
  exfalso
  obtain ⟨ρw, hw, qw, hwc, hwp⟩ := he
  obtain ⟨ρ, hρ, q, hrc, hrp⟩ := hr.under
  apply hk
  refine ⟨ρw, hw, ρ, hρ, ?_⟩
  by_cases heq : ρ = ρw
  · exact Or.inl ⟨heq, hb⟩
  refine Or.inr ⟨heq, fun hd => ?_, hkill, hpush⟩
  have hpre : e.path <+: r.path := by
    obtain ⟨_, hb⟩ := hb
    split at hb
    · obtain ⟨t, ht, _⟩ := hb
      exact ⟨t, ht.symm⟩
    · obtain ⟨a, i, t, ht, _⟩ := hb
      exact ⟨_, ht.symm⟩
    · exact hb.elim
  exact hD ρ ρw r.cell r.path hd ⟨q, hrc, hrp⟩ ⟨qw, hb.1 ▸ hwc, hwp.trans hpre⟩

/-! ## Sequences of writes -/

inductive Run (cty : Nat → Ty) : Mem → List Ev → Mem → Prop where
  | nil (M : Mem) : Run cty M [] M
  | cons {M M1 M2 : Mem} {e : Ev} {es : List Ev} :
      MemStep cty M e M1 → Run cty M1 es M2 → Run cty M (e :: es) M2

theorem run_append {cty : Nat → Ty} {M M1 M2 : Mem} {es fs : List Ev} (h : Run cty M es M1)
    (h' : Run cty M1 fs M2) : Run cty M (es ++ fs) M2 := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact Run.cons hs (ih h')

/-- The memory steps do not depend on the roots' names. -/
theorem run_rebase {cty : Nat → Ty} {M M' : Mem} {es : List Ev} (f : List Nat → List Nat)
    (h : Run cty M es M') : Run cty M (es.map fun e => { e with roots := f e.roots }) M' := by
  induction h with
  | nil => exact Run.nil _
  | cons hs _ ih => exact Run.cons hs ih

theorem run_refOk {cty : Nat → Ty} {base : Base} {D : Nat → Nat → Prop} {M M' : Mem}
    {es : List Ev} {r : Ref} (h : Run cty M es M') (hD : DisjOk base D)
    (hes : ∀ e ∈ es, Honest base e) (hM : MemOk cty M) (hr : RefOk cty base M r)
    (hk : ∀ e ∈ es, ¬ Killed D e r) : MemOk cty M' ∧ RefOk cty base M' r := by
  induction h with
  | nil => exact ⟨hM, hr⟩
  | cons hs _ ih =>
    refine ih (fun e he => hes e (List.mem_cons_of_mem _ he)) (memStep_ok hM hs) ?_
      (fun e he => hk e (List.mem_cons_of_mem _ he))
    exact memStep_refOk hD (hes _ List.mem_cons_self) hs hr (hk _ List.mem_cons_self)

/-! ## Executions -/

/-- A new reference made from the live ones. -/
inductive Derive (cty : Nat → Ty) (base : Base) (M : Mem) (refs : List Ref) : Ref → Prop where
  /-- Borrow a root's base place. -/
  | root (ρ c : Nat) (q : List Step) (σ : Ty) (x : V) : base ρ = some (c, q) →
      typeAt (cty c) q = some σ → get (M c) q = some x →
      Derive cty base M refs ⟨[ρ], c, q, none, σ⟩
  /-- A field, or the payload of the variant a match found. -/
  | step (r : Ref) (s : Step) (σ : Ty) (x : V) : r ∈ refs → r.slice = none →
      typeAt (cty r.cell) (r.path ++ [s]) = some σ → get (M r.cell) (r.path ++ [s]) = some x →
      Derive cty base M refs ⟨r.roots, r.cell, r.path ++ [s], none, σ⟩
  /-- The slice of a whole buffer. -/
  | slice (r : Ref) (f : Bool) (a : Nat) (xs : List V) (e : Ty) : r ∈ refs → r.slice = none →
      r.ty = .buf f e → get (M r.cell) r.path = some (.buf f a xs) →
      Derive cty base M refs ⟨r.roots, r.cell, r.path, some (a, 0, xs.length), .slice e⟩
  /-- A part of a slice: each side of a split. -/
  | part (r : Ref) (a lo hi lo' hi' : Nat) : r ∈ refs → r.slice = some (a, lo, hi) →
      lo ≤ lo' → hi' ≤ hi →
      Derive cty base M refs ⟨r.roots, r.cell, r.path, some (a, lo', hi'), r.ty⟩
  /-- An element of a slice. -/
  | elem (r : Ref) (a lo hi i : Nat) (σ : Ty) : r ∈ refs → r.slice = some (a, lo, hi) →
      lo ≤ i → i < hi → r.ty = .slice σ →
      Derive cty base M refs ⟨r.roots, r.cell, r.path ++ [.elem a i], none, σ⟩
  /-- A join: the reference may come from more roots. -/
  | join (r : Ref) (R : List Nat) : r ∈ refs → r.roots ⊆ R →
      Derive cty base M refs { r with roots := R }

theorem derive_refOk {cty : Nat → Ty} {base : Base} {M : Mem} {refs : List Ref} {r' : Ref}
    (h : Derive cty base M refs r') (hr : ∀ r ∈ refs, RefOk cty base M r) :
    RefOk cty base M r' := by
  cases h with
  | root ρ c q σ x hb ht hg =>
    exact ⟨ht, ⟨x, hg, fun _ _ _ h => by cases h⟩, ρ, List.mem_singleton_self _, q, hb,
      List.prefix_refl _⟩
  | step r s σ x hm _ ht hg =>
    obtain ⟨ρ, hρ, q, hc, hp⟩ := (hr r hm).under
    exact ⟨ht, ⟨x, hg, fun _ _ _ h => by cases h⟩, ρ, hρ, q, hc,
      hp.trans (List.prefix_append _ _)⟩
  | slice r f a xs e hm hs hty hg =>
    have ht := (hr r hm).typed
    unfold Typed at ht
    rw [hs] at ht
    refine ⟨⟨f, e, hty ▸ ht, rfl⟩, ⟨_, hg, fun a' lo hi h => ?_⟩, (hr r hm).under⟩
    cases h
    exact ⟨f, xs, rfl, Nat.le_refl _⟩
  | part r a lo hi lo' hi' hm hs _ hhi =>
    have ok := hr r hm
    obtain ⟨x, hx, hv⟩ := ok.valid
    have ht := ok.typed
    unfold Typed at ht
    rw [hs] at ht
    refine ⟨ht, ⟨x, hx, fun a' l h heq => ?_⟩, ok.under⟩
    cases heq
    obtain ⟨f, xs, h1, h2⟩ := hv a lo hi hs
    exact ⟨f, xs, h1, Nat.le_trans hhi h2⟩
  | elem r a lo hi i σ hm hs _ hi' hty =>
    have ok := hr r hm
    obtain ⟨x, hx, hv⟩ := ok.valid
    obtain ⟨f, xs, rfl, hlen⟩ := hv a lo hi hs
    have ht := ok.typed
    unfold Typed at ht
    rw [hs] at ht
    obtain ⟨f', e, h1, h2⟩ := ht
    rw [hty] at h2
    cases h2
    have hil : i < xs.length := Nat.lt_of_lt_of_le hi' hlen
    obtain ⟨ρ, hρ, q, hc, hp⟩ := ok.under
    refine ⟨?_, ⟨xs[i], ?_, fun _ _ _ h => by cases h⟩, ρ, hρ, q, hc,
      hp.trans (List.prefix_append _ _)⟩
    · show typeAt _ (r.path ++ [.elem a i]) = some σ
      rw [typeAt_append, h1]
      simp [typeAt]
    · show get _ (r.path ++ [.elem a i]) = _
      rw [get_append, hx]
      simp [get, List.getElem?_eq_getElem hil]
  | join r R hm hsub =>
    have ok := hr r hm
    obtain ⟨ρ, hρ, hu⟩ := ok.under
    exact ⟨ok.typed, ok.valid, ρ, hsub hρ, hu⟩

structure State where
  M : Mem
  refs : List Ref

/-- The caller's roots of the arguments that a callee's roots name. -/
def rebase (args : List Ref) (R : List Nat) : List Nat :=
  R.flatMap fun i => match args[i]? with | some a => a.roots | none => []

/-- The callee's base for root `i` is the place of argument `i`. -/
def argBase (args : List Ref) : Base :=
  fun i => args[i]?.map fun a => (a.cell, a.path)

/-- An execution under the roots `base` with the `disjoint` declarations `D`, and the writes it
made. The live references of a state may be dropped at any step. -/
inductive Exec (cty : Nat → Ty) : Base → (Nat → Nat → Prop) → State → List Ev → State → Prop where
  | done (base : Base) (D : Nat → Nat → Prop) (s : State) : Exec cty base D s [] s
  | derive {base D M refs r es s'} : Derive cty base M refs r →
      Exec cty base D ⟨M, r :: refs⟩ es s' → Exec cty base D ⟨M, refs⟩ es s'
  /-- A write through a live reference. Only references the rule does not kill stay. -/
  | write {base D M M' refs refs' es s'} (r : Ref) (e : Ev) : r ∈ refs →
      e.roots = r.roots → e.cell = r.cell → e.path = r.path → MemStep cty M e M' →
      (∀ x ∈ refs', x ∈ refs ∧ ¬ Killed D e x) →
      Exec cty base D ⟨M', refs'⟩ es s' → Exec cty base D ⟨M, refs⟩ (e :: es) s'
  /-- A call. The callee runs under its own roots, one per argument, with its own `disjoint`
  declarations, which the arguments satisfy. The caller keeps the references that no write of the
  callee kills, rebased onto its roots, and gets the returned references `rets`. -/
  | call {base D M refs ces M' crefs refs' es s'} (args : List Ref)
      (D' : Nat → Nat → Prop) (callee rets : List Ref) :
      (∀ a ∈ args, a ∈ refs) →
      DisjOk (argBase args) D' →
      (∀ p ∈ callee, ∃ (i : Nat) (a : Ref), args[i]? = some a ∧ p = { a with roots := [i] }) →
      Exec cty (argBase args) D' ⟨M, callee⟩ ces ⟨M', crefs⟩ →
      (∀ y ∈ rets, y ∈ crefs) →
      (∀ x ∈ refs', (x ∈ refs ∧ ∀ e ∈ ces, ¬ Killed D { e with roots := rebase args e.roots } x) ∨
        ∃ y ∈ rets, x = { y with roots := rebase args y.roots }) →
      Exec cty base D ⟨M', refs'⟩ es s' →
      Exec cty base D ⟨M, refs⟩ ((ces.map fun e => { e with roots := rebase args e.roots }) ++ es) s'

def Inv (cty : Nat → Ty) (base : Base) (s : State) : Prop :=
  MemOk cty s.M ∧ ∀ r ∈ s.refs, RefOk cty base s.M r

/-- A root of a callee place is, rebased, a root of the caller over that place. -/
theorem rebase_under {cty : Nat → Ty} {base : Base} {M : Mem} {args : List Ref} {R : List Nat}
    {c : Nat} {p : List Step} (hargs : ∀ a ∈ args, RefOk cty base M a)
    (h : ∃ i ∈ R, Under (argBase args) i c p) : ∃ ρ ∈ rebase args R, Under base ρ c p := by
  obtain ⟨i, hi, q, hb, hp⟩ := h
  unfold argBase at hb
  obtain ⟨a, ha, heq⟩ := Option.map_eq_some_iff.1 hb
  cases heq
  obtain ⟨ρ, hρ, q, hac, hap⟩ := (hargs a (List.mem_of_getElem? ha)).under
  exact ⟨ρ, List.mem_flatMap.2 ⟨i, hi, by simp [ha, hρ]⟩, q, hac, hap.trans hp⟩

/-- Soundness: any execution from a good state ends in a good state. -/
theorem exec_sound {cty : Nat → Ty} {base : Base} {D : Nat → Nat → Prop} {s s' : State}
    {es : List Ev} (h : Exec cty base D s es s') (hD : DisjOk base D) (hI : Inv cty base s) :
    Inv cty base s' ∧ Run cty s.M es s'.M ∧ ∀ e ∈ es, Honest base e := by
  induction h with
  | done => exact ⟨hI, Run.nil _, by simp⟩
  | derive hd _ ih =>
    refine ih hD ⟨hI.1, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact derive_refOk hd hI.2
    · exact hI.2 x hx
  | @write base D M M' refs refs' es s' r e hm hr hc hp hs hk _ ih =>
    have he : Honest base e := by
      obtain ⟨ρ, hρ, hu⟩ := (hI.2 r hm).under
      exact ⟨ρ, hr ▸ hρ, by rw [hc, hp]; exact hu⟩
    obtain ⟨h1, h2, h3⟩ := ih hD ⟨memStep_ok hI.1 hs, fun x hx =>
      memStep_refOk hD he hs (hI.2 x (hk x hx).1) (hk x hx).2⟩
    refine ⟨h1, Run.cons hs h2, fun e' he' => ?_⟩
    rcases List.mem_cons.1 he' with rfl | he'
    · exact he
    · exact h3 e' he'
  | @call base D M refs ces M' crefs refs' es s' args D' callee rets hargs hD' hcallee _ hrets hrefs _
      ihc ih =>
    have hargsOk := fun a ha => hI.2 a (hargs a ha)
    have hcalleeOk : Inv cty (argBase args) ⟨M, callee⟩ := ⟨hI.1, fun p hp => by
      obtain ⟨i, a, ha, rfl⟩ := hcallee p hp
      have ok := hargsOk a (List.mem_of_getElem? ha)
      exact ⟨ok.typed, ok.valid, i, List.mem_singleton_self _, a.path, by simp [argBase, ha],
        List.prefix_refl _⟩⟩
    obtain ⟨hci, hrun, hhon⟩ := ihc hD' hcalleeOk
    have hrun' := run_rebase (rebase args) hrun
    have hhon' : ∀ e ∈ ces.map (fun e => { e with roots := rebase args e.roots }),
        Honest base e := by
      intro e he
      obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
      exact rebase_under hargsOk (hhon e0 he0)
    obtain ⟨h1, h2, h3⟩ := ih hD ⟨hci.1, fun x hx => by
      rcases hrefs x hx with ⟨hx, hk⟩ | ⟨y, hy, rfl⟩
      · refine (run_refOk hrun' hD hhon' hI.1 (hI.2 x hx) (fun e he => ?_)).2
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.1 he
        exact hk e0 he0
      · have ok := hci.2 y (hrets y hy)
        exact ⟨ok.typed, ok.valid, rebase_under hargsOk ok.under⟩⟩
    refine ⟨h1, run_append hrun' h2, fun e he => ?_⟩
    rcases List.mem_append.1 he with he | he
    · exact hhon' e he
    · exact h3 e he

/-! ## The earlier rule dangles

Two roots name cell 0, which holds a buffer of one integer. A slice is taken through root 0. A
resize through root 1 moves the buffer to allocation 2. The earlier kill set, types inside sum
payloads, keeps the slice, which then no longer resolves. The amended rule kills it. -/

/-- The earlier rule: only types inside sum payloads. -/
inductive KillOld : Ty → Ty → Prop where
  | sumL {a b σ : Ty} : Sub σ a → KillOld (.sum a b) σ
  | sumR {a b σ : Ty} : Sub σ b → KillOld (.sum a b) σ
  | sumNestL {a b σ : Ty} : KillOld a σ → KillOld (.sum a b) σ
  | sumNestR {a b σ : Ty} : KillOld b σ → KillOld (.sum a b) σ
  | prodL {a b σ : Ty} : KillOld a σ → KillOld (.prod a b) σ
  | prodR {a b σ : Ty} : KillOld b σ → KillOld (.prod a b) σ
  | bufNest {f : Bool} {e σ : Ty} : KillOld e σ → KillOld (.buf f e) σ
  | sliceNest {e σ : Ty} : KillOld e σ → KillOld (.slice e) σ

def exM : Mem := fun c => if c = 0 then .buf false 1 [.leaf 7] else .leaf 0
def exM' : Mem := fun c => if c = 0 then .buf false 2 [] else .leaf 0
def exTy : Nat → Ty := fun c => if c = 0 then .buf false .int else .int
def exBase : Base := fun _ => some (0, [])
/-- The slice of the buffer, taken through root 0. -/
def exRef : Ref := ⟨[0], 0, [], some (1, 0, 1), .slice .int⟩
/-- The resize through root 1. -/
def exEv : Ev := ⟨[1], 0, [], .write, .buf false .int⟩

theorem old_rule_dangles :
    MemOk exTy exM ∧ RefOk exTy exBase exM exRef ∧ MemStep exTy exM exEv exM' ∧
    ¬ KillOld exEv.ty exRef.ty ∧ ¬ Valid exM' exRef ∧ Killed (fun _ _ => False) exEv exRef := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun c => ?_, fun c => ?_, fun c c' b h h' => ?_⟩
    · by_cases hc : c = 0
      · simp only [exM, exTy, if_pos hc]
        refine HasTy.buf (fun x hx => ?_)
        simp at hx
        subst hx
        exact HasTy.leaf 7
      · simp only [exM, exTy, if_neg hc]
        exact HasTy.leaf 0
    · by_cases hc : c = 0 <;> simp [exM, hc, allocs, allocsL]
    · by_cases hc : c = 0
      · by_cases hc' : c' = 0
        · rw [hc, hc']
        · simp [exM, hc', allocs] at h'
      · simp [exM, hc, allocs] at h
  · refine ⟨⟨false, .int, rfl, rfl⟩, ⟨_, rfl, fun a lo hi h => ?_⟩, 0, by simp [exRef], [], rfl,
      List.prefix_refl _⟩
    cases h
    exact ⟨false, _, rfl, by simp⟩
  · refine ⟨.buf false .int, .buf false 1 [.leaf 7], .buf false 2 [], .buf false 2 [], rfl, rfl,
      rfl, ?_, HasTy.buf (fun x hx => by simp at hx), by simp [allocs, allocsL], ?_, rfl⟩
    · funext c
      by_cases hc : c = 0 <;> simp [exM, exM', exEv, hc]
    · intro b hb
      simp [allocs, allocsL] at hb
      subst hb
      refine Or.inr (fun c => ?_)
      by_cases hc : c = 0 <;> simp [exM, hc, allocs, allocsL]
  · intro h
    cases h with
    | bufNest h' => cases h'
  · rintro ⟨x, hx, h⟩
    obtain ⟨f, xs, h1, -⟩ := h 1 0 1 rfl
    simp [exM', exRef, get] at hx
    subst hx
    cases h1
  · exact ⟨1, by simp [exEv], 0, by simp [exRef],
      Or.inr ⟨by omega, fun h => h, Kill.bufSlice, trivial⟩⟩

/-! ## A slice is below its buffer

`docs/iona-semantics.md` kills, under the written root, the references that *strictly* extend the
written path, and `docs/iona-implementation.md` borrows `buf_slice` at the buffer's own path π. A
resize is `Write(π)`, so under that reading the slice survives a resize through its own root and
dangles. `Below` counts a slice as below its buffer's path. -/

theorem strict_extension_dangles :
    let r : Ref := { exRef with roots := [1] }
    RefOk exTy exBase exM r ∧ MemStep exTy exM exEv exM' ∧
    ¬ (exEv.path <+: r.path ∧ exEv.path ≠ r.path) ∧ ¬ Valid exM' r ∧ Below exEv r := by
  obtain ⟨_, hr, hs, _, hv, _⟩ := old_rule_dangles
  refine ⟨⟨hr.typed, hr.valid, 1, by simp, [], rfl, List.prefix_refl _⟩, hs, fun h => h.2 rfl,
    hv, rfl, [], rfl, Or.inr (by simp [exRef])⟩

end Iona.BufAlias
