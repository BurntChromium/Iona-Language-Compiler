import Iona.Core.Syntax

/-!
Callee aliasing for buffers (roadmap 7a, item 2).

A callee may receive two reference parameters that name one place, unless the signature declares
them `disjoint`. A write through one parameter then changes what the other sees. This file models
the alias kill of `docs/iona-semantics.md` ("Callee aliasing") and proves that the amended rule
kills every reference that a write can invalidate, and that the earlier rule does not.

Model. Types are integers, products, sums, buffers and slices. A value is a leaf, a pair, a sum
variant, or a pointer to a buffer's allocation; an allocation's elements are kept in a heap. A
parameter names a cell of memory; two parameters alias when they name the same cell. A reference
records its root parameter, its type and where it points: a path inside the cell, a slice of a
buffer allocation, or an element of one. A reference is valid when its pointer still reaches a
live allocation and its path still resolves to a value of its type.

A write here replaces the whole value of a cell with a value of the cell's type. It frees the
allocations the old value reached (an assignment drops the old value) and leaves the other cells
alone. This is the case where aliasing matters; paths inside a cell and moves are left to the
owned-element model of `Iona/Buffer/Owned`.

Result. `kill_sound`: under the amended rule, every reference that survives a write, and is not
killed, is still valid. The rule kills a reference under a root that is not declared disjoint from
the written one when its type is in `Kill τ`, the amended set. `old_rule_dangles`: the earlier set
`KillOld` keeps a slice reference that a resize through an aliasing parameter leaves dangling.

Not modelled: joins, sums returned from calls, and writes of a path inside a cell (only whole-cell
writes are covered). The invariant is assumed, not shown preserved by writes, in `kill_sound`
(its hypotheses are the invariant before the write).
-/

namespace Iona.BufAlias

/-! ## Types and the kill sets -/

inductive Ty where
  | int
  | prod (a b : Ty)
  | sum (a b : Ty)
  | buf (e : Ty)
  | slice (e : Ty)

/-- `Sub σ τ`: σ is τ or a type inside τ. -/
inductive Sub : Ty → Ty → Prop where
  | refl (τ : Ty) : Sub τ τ
  | prodL {σ a b : Ty} : Sub σ a → Sub σ (.prod a b)
  | prodR {σ a b : Ty} : Sub σ b → Sub σ (.prod a b)
  | sumL {σ a b : Ty} : Sub σ a → Sub σ (.sum a b)
  | sumR {σ a b : Ty} : Sub σ b → Sub σ (.sum a b)
  | buf {σ e : Ty} : Sub σ e → Sub σ (.buf e)
  | slice {σ e : Ty} : Sub σ e → Sub σ (.slice e)

/-- `Kill τ σ`: writing a value of type τ kills a reference of type σ, under a root that may alias.
The amended rule: σ inside a sum payload of τ, or inside the contents of a buffer in τ. The
contents of `Buf[E]` are `Slice[E]`, `E` and every type inside `E`. -/
inductive Kill : Ty → Ty → Prop where
  | sumL {a b σ : Ty} : Sub σ a → Kill (.sum a b) σ
  | sumR {a b σ : Ty} : Sub σ b → Kill (.sum a b) σ
  | sumNestL {a b σ : Ty} : Kill a σ → Kill (.sum a b) σ
  | sumNestR {a b σ : Ty} : Kill b σ → Kill (.sum a b) σ
  | prodL {a b σ : Ty} : Kill a σ → Kill (.prod a b) σ
  | prodR {a b σ : Ty} : Kill b σ → Kill (.prod a b) σ
  | bufSlice {e : Ty} : Kill (.buf e) (.slice e)
  | bufSub {e σ : Ty} : Sub σ e → Kill (.buf e) σ
  | bufNest {e σ : Ty} : Kill e σ → Kill (.buf e) σ
  | sliceNest {e σ : Ty} : Kill e σ → Kill (.slice e) σ

/-- The earlier rule: only types inside sum payloads. -/
inductive KillOld : Ty → Ty → Prop where
  | sumL {a b σ : Ty} : Sub σ a → KillOld (.sum a b) σ
  | sumR {a b σ : Ty} : Sub σ b → KillOld (.sum a b) σ
  | sumNestL {a b σ : Ty} : KillOld a σ → KillOld (.sum a b) σ
  | sumNestR {a b σ : Ty} : KillOld b σ → KillOld (.sum a b) σ
  | prodL {a b σ : Ty} : KillOld a σ → KillOld (.prod a b) σ
  | prodR {a b σ : Ty} : KillOld b σ → KillOld (.prod a b) σ
  | bufNest {e σ : Ty} : KillOld e σ → KillOld (.buf e) σ
  | sliceNest {e σ : Ty} : KillOld e σ → KillOld (.slice e) σ

theorem kill_slice_of_sub {σ τ : Ty} (h : Sub σ τ) : ∀ e, σ = .buf e → Kill τ (.slice e) := by
  induction h with
  | refl =>
    intro e he
    subst he
    exact Kill.bufSlice
  | prodL _ ih => intro e he; exact Kill.prodL (ih e he)
  | prodR _ ih => intro e he; exact Kill.prodR (ih e he)
  | sumL _ ih => intro e he; exact Kill.sumNestL (ih e he)
  | sumR _ ih => intro e he; exact Kill.sumNestR (ih e he)
  | buf _ ih => intro e he; exact Kill.bufNest (ih e he)
  | slice _ ih => intro e he; exact Kill.sliceNest (ih e he)

theorem kill_of_sub_elem {σ τ : Ty} (h : Sub σ τ) : ∀ e x, σ = .buf e → Sub x e → Kill τ x := by
  induction h with
  | refl =>
    intro e x he hx
    subst he
    exact Kill.bufSub hx
  | prodL _ ih => intro e x he hx; exact Kill.prodL (ih e x he hx)
  | prodR _ ih => intro e x he hx; exact Kill.prodR (ih e x he hx)
  | sumL _ ih => intro e x he hx; exact Kill.sumNestL (ih e x he hx)
  | sumR _ ih => intro e x he hx; exact Kill.sumNestR (ih e x he hx)
  | buf _ ih => intro e x he hx; exact Kill.bufNest (ih e x he hx)
  | slice _ ih => intro e x he hx; exact Kill.sliceNest (ih e x he hx)

theorem not_killOld_buf_slice : ¬ KillOld (.buf .int) (.slice .int) := by
  intro h
  cases h with
  | bufNest h' => cases h'

/-! ## Paths and values -/

/-- One step into a cell: a product component or a sum payload. -/
inductive Step where
  | fst
  | snd
  | lft
  | rgt

def typeAt : Ty → List Step → Option Ty
  | τ, [] => some τ
  | .prod a _, .fst :: p => typeAt a p
  | .prod _ b, .snd :: p => typeAt b p
  | .sum a _, .lft :: p => typeAt a p
  | .sum _ b, .rgt :: p => typeAt b p
  | _, _ => none

theorem typeAt_sub : ∀ (p : List Step) (τ σ : Ty), typeAt τ p = some σ → Sub σ τ
  | [], τ, σ, h => by
    simp only [typeAt, Option.some.injEq] at h
    subst h
    exact Sub.refl _
  | s :: p, τ, σ, h => by
    cases τ with
    | int => simp [typeAt] at h
    | prod a b =>
      cases s with
      | fst => exact Sub.prodL (typeAt_sub p a σ h)
      | snd => exact Sub.prodR (typeAt_sub p b σ h)
      | lft => simp [typeAt] at h
      | rgt => simp [typeAt] at h
    | sum a b =>
      cases s with
      | fst => simp [typeAt] at h
      | snd => simp [typeAt] at h
      | lft => exact Sub.sumL (typeAt_sub p a σ h)
      | rgt => exact Sub.sumR (typeAt_sub p b σ h)
    | buf e => simp [typeAt] at h
    | slice e => simp [typeAt] at h

inductive V where
  | leaf (n : Nat)
  | pair (a b : V)
  | left (a : V)
  | right (b : V)
  | ptr (a : Nat)

def resolve : V → List Step → Option V
  | v, [] => some v
  | .pair a _, .fst :: p => resolve a p
  | .pair _ b, .snd :: p => resolve b p
  | .left a, .lft :: p => resolve a p
  | .right b, .rgt :: p => resolve b p
  | _, _ => none

/-- A value has a type. A pointer to an allocation has the buffer type of its elements. -/
inductive HasTy (ety : Nat → Ty) : V → Ty → Prop where
  | leaf (n : Nat) : HasTy ety (.leaf n) .int
  | pair {a b : V} {s t : Ty} : HasTy ety a s → HasTy ety b t → HasTy ety (.pair a b) (.prod s t)
  | left {a : V} {s t : Ty} : HasTy ety a s → HasTy ety (.left a) (.sum s t)
  | right {b : V} {s t : Ty} : HasTy ety b t → HasTy ety (.right b) (.sum s t)
  | ptr (a : Nat) : HasTy ety (.ptr a) (.buf (ety a))

theorem resolve_of_type : ∀ (p : List Step) (ety : Nat → Ty) (τ ty : Ty) (v : V),
    HasTy ety v τ → typeAt τ p = some ty → ¬ Kill τ ty → ∃ u, resolve v p = some u ∧ HasTy ety u ty
  | [], _, τ, ty, v, hv, ht, _ => by
    simp only [typeAt, Option.some.injEq] at ht
    subst ht
    exact ⟨v, by simp [resolve], hv⟩
  | s :: p, ety, τ, ty, v, hv, ht, hk => by
    cases τ with
    | int => simp [typeAt] at ht
    | prod a b =>
      cases s with
      | fst =>
        cases hv with
        | pair hx hy =>
          obtain ⟨u, hu, hut⟩ := resolve_of_type p ety a ty _ hx ht (fun h => hk (Kill.prodL h))
          exact ⟨u, by simp [resolve, hu], hut⟩
      | snd =>
        cases hv with
        | pair hx hy =>
          obtain ⟨u, hu, hut⟩ := resolve_of_type p ety b ty _ hy ht (fun h => hk (Kill.prodR h))
          exact ⟨u, by simp [resolve, hu], hut⟩
      | lft => simp [typeAt] at ht
      | rgt => simp [typeAt] at ht
    | sum a b =>
      cases s with
      | fst => simp [typeAt] at ht
      | snd => simp [typeAt] at ht
      | lft => exact absurd (Kill.sumL (typeAt_sub p a ty ht)) hk
      | rgt => exact absurd (Kill.sumR (typeAt_sub p b ty ht)) hk
    | buf e => simp [typeAt] at ht
    | slice e => simp [typeAt] at ht

/-! ## Memory and reachability -/

structure World where
  /-- The element type of each allocation. -/
  ety : Nat → Ty
  /-- The elements of each live allocation. -/
  heap : Nat → Option (List V)
  /-- The value of each cell. -/
  cells : Nat → V
  /-- The type of each cell. -/
  cty : Nat → Ty
  /-- The cell that each parameter names. -/
  env : Nat → Nat

/-- Allocations reached from a value of type τ. -/
inductive Reach (W : World) : V → Ty → Nat → Prop where
  | here {a : Nat} {xs : List V} : W.heap a = some xs → Reach W (.ptr a) (.buf (W.ety a)) a
  | inside {a : Nat} {xs : List V} {x : V} {b : Nat} :
      W.heap a = some xs → x ∈ xs → Reach W x (W.ety a) b →
      Reach W (.ptr a) (.buf (W.ety a)) b
  | pairL {x y : V} {s t : Ty} {b : Nat} : Reach W x s b → Reach W (.pair x y) (.prod s t) b
  | pairR {x y : V} {s t : Ty} {b : Nat} : Reach W y t b → Reach W (.pair x y) (.prod s t) b
  | left {a : V} {s t : Ty} {b : Nat} : Reach W a s b → Reach W (.left a) (.sum s t) b
  | right {a : V} {s t : Ty} {b : Nat} : Reach W a t b → Reach W (.right a) (.sum s t) b

/-- What a reachable allocation holds lies inside the type the walk started from. -/
theorem reach_sub {W : World} {v : V} {τ : Ty} {b : Nat} (h : Reach W v τ b) :
    ∃ e, Sub (.buf e) τ ∧ W.ety b = e := by
  induction h with
  | here _ => exact ⟨_, Sub.refl _, rfl⟩
  | inside _ _ _ ih =>
    obtain ⟨e, hs, hb⟩ := ih
    exact ⟨e, Sub.buf hs, hb⟩
  | pairL _ ih =>
    obtain ⟨e, hs, hb⟩ := ih
    exact ⟨e, Sub.prodL hs, hb⟩
  | pairR _ ih =>
    obtain ⟨e, hs, hb⟩ := ih
    exact ⟨e, Sub.prodR hs, hb⟩
  | left _ ih =>
    obtain ⟨e, hs, hb⟩ := ih
    exact ⟨e, Sub.sumL hs, hb⟩
  | right _ ih =>
    obtain ⟨e, hs, hb⟩ := ih
    exact ⟨e, Sub.sumR hs, hb⟩

/-! ## References and their validity -/

inductive Loc where
  /-- A place inside the cell, by a path of steps. -/
  | cellAt (p : List Step)
  /-- A slice of the allocation of a buffer. -/
  | slice (a : Nat)
  /-- An element of the allocation, then a path inside the element. -/
  | elemAt (a i : Nat) (p : List Step)

structure Ref where
  root : Nat
  ty : Ty
  loc : Loc

def Valid (W : World) (r : Ref) : Prop :=
  match r.loc with
  | .cellAt p => ∃ u, resolve (W.cells (W.env r.root)) p = some u ∧ HasTy W.ety u r.ty
  | .slice a => ∃ xs, W.heap a = some xs
  | .elemAt a i p =>
    ∃ xs x u, W.heap a = some xs ∧ xs[i]? = some x ∧ resolve x p = some u ∧ HasTy W.ety u r.ty

/-- The reference's type matches where it points. -/
def TyOk (W : World) (r : Ref) : Prop :=
  match r.loc with
  | .cellAt p => typeAt (W.cty (W.env r.root)) p = some r.ty
  | .slice a => r.ty = .slice (W.ety a)
  | .elemAt a _ p => typeAt (W.ety a) p = some r.ty

/-- The allocation a reference points into is reachable from the cell of its root. -/
def RootReach (W : World) (r : Ref) : Prop :=
  match r.loc with
  | .cellAt _ => True
  | .slice a => Reach W (W.cells (W.env r.root)) (W.cty (W.env r.root)) a
  | .elemAt a _ _ => Reach W (W.cells (W.env r.root)) (W.cty (W.env r.root)) a

structure RefOk (W : World) (r : Ref) : Prop where
  ty : TyOk W r
  root : RootReach W r
  valid : Valid W r

/-- The invariant on memory: elements and cells are typed, and an allocation is reached from at
most one cell. -/
structure WFW (W : World) : Prop where
  heapTy : ∀ a xs, W.heap a = some xs → ∀ x ∈ xs, HasTy W.ety x (W.ety a)
  cellTy : ∀ c, HasTy W.ety (W.cells c) (W.cty c)
  own : ∀ c c' b, c ≠ c' → Reach W (W.cells c) (W.cty c) b → ¬ Reach W (W.cells c') (W.cty c') b

/-- A reference is killed by a write through the parameter `ρ` of a value of type `T`: a
reference under the written root that goes past the written place, or a reference under another
root that may alias it, whose type the kill set `K` contains. -/
def KillRef (K : Ty → Ty → Prop) (T : Ty) (ρ : Nat) (D : Nat → Nat → Prop) (r : Ref) : Prop :=
  (r.root = ρ ∧ r.loc ≠ .cellAt []) ∨ (r.root ≠ ρ ∧ ¬ D r.root ρ ∧ K T r.ty)

/-- A whole-cell write of the cell of `ρ`: the old value's allocations are freed, the others are
kept, and the cells and types stay. -/
structure WriteStep (W W' : World) (ρ : Nat) (vnew : V) : Prop where
  ety : W'.ety = W.ety
  cty : W'.cty = W.cty
  env : W'.env = W.env
  cells : W'.cells = fun c => if c = W.env ρ then vnew else W.cells c
  freed : ∀ b, Reach W (W.cells (W.env ρ)) (W.cty (W.env ρ)) b → W'.heap b = none
  kept : ∀ b, ¬ Reach W (W.cells (W.env ρ)) (W.cty (W.env ρ)) b → W'.heap b = W.heap b

/-! ## Soundness of the amended rule -/

theorem kill_sound {W W' : World} {ρ : Nat} {vnew : V} {D : Nat → Nat → Prop}
    (hW : WFW W) (hD : ∀ x y, D x y → W.env x ≠ W.env y)
    (hnew : HasTy W.ety vnew (W.cty (W.env ρ)))
    (hstep : WriteStep W W' ρ vnew) (r : Ref) (hr : RefOk W r)
    (hnk : ¬ KillRef Kill (W.cty (W.env ρ)) ρ D r) : Valid W' r := by
  obtain ⟨hety, hcty, henv, hcells, hfree, hkeep⟩ := hstep
  obtain ⟨hTy, hRoot, hV⟩ := hr
  have hcellW : ∀ c, c ≠ W.env ρ → W'.cells c = W.cells c := fun c hc => by
    rw [hcells]
    simp [hc]
  have hcellNew : W'.cells (W.env ρ) = vnew := by
    rw [hcells]
    simp
  obtain ⟨root, ty, loc⟩ := r
  simp only [TyOk] at hTy
  simp only [RootReach] at hRoot
  simp only [Valid] at hV
  by_cases hsame : W.env root = W.env ρ
  · by_cases hroot : root = ρ
    · subst hroot
      cases loc with
      | cellAt p =>
        cases p with
        | nil =>
          simp only [typeAt, Option.some.injEq] at hTy
          subst hTy
          simp only [Valid]
          refine ⟨vnew, ?_, ?_⟩
          · rw [henv, hcellNew]
            simp [resolve]
          · rw [hety]
            exact hnew
        | cons s p => exact absurd (Or.inl ⟨rfl, fun h => by cases h⟩) hnk
      | slice a => exact absurd (Or.inl ⟨rfl, fun h => by cases h⟩) hnk
      | elemAt a i p => exact absurd (Or.inl ⟨rfl, fun h => by cases h⟩) hnk
    · have hnkk : ¬ Kill (W.cty (W.env ρ)) ty := fun hk =>
        hnk (Or.inr ⟨hroot, fun hd => hD _ _ hd hsame, hk⟩)
      cases loc with
      | cellAt p =>
        simp only [Valid]
        have hT : typeAt (W.cty (W.env ρ)) p = some ty := by rw [← hsame]; exact hTy
        obtain ⟨u, hu, hut⟩ := resolve_of_type p W.ety _ ty vnew hnew hT hnkk
        refine ⟨u, ?_, by rw [hety]; exact hut⟩
        rw [henv, hsame, hcellNew]
        exact hu
      | slice a =>
        by_cases hR : Reach W (W.cells (W.env ρ)) (W.cty (W.env ρ)) a
        · exfalso
          obtain ⟨e, hsub, hae⟩ := reach_sub hR
          apply hnkk
          rw [hTy, hae]
          exact kill_slice_of_sub hsub e rfl
        · simp only [Valid]
          obtain ⟨xs, hxs⟩ := hV
          exact ⟨xs, by rw [hkeep a hR]; exact hxs⟩
      | elemAt a i p =>
        by_cases hR : Reach W (W.cells (W.env ρ)) (W.cty (W.env ρ)) a
        · exfalso
          obtain ⟨e, hsub, hae⟩ := reach_sub hR
          apply hnkk
          have hx : Sub ty e := by
            rw [← hae]
            exact typeAt_sub p _ ty hTy
          exact kill_of_sub_elem hsub e ty rfl hx
        · simp only [Valid]
          obtain ⟨xs, x, u, h1, h2, h3, h4⟩ := hV
          exact ⟨xs, x, u, by rw [hkeep a hR]; exact h1, h2, h3, by rw [hety]; exact h4⟩
  · -- a different cell: the write does not touch the reference's cell
    have hcell' : W'.cells (W.env root) = W.cells (W.env root) := hcellW _ hsame
    have hkeepA : ∀ a, Reach W (W.cells (W.env root)) (W.cty (W.env root)) a →
        W'.heap a = W.heap a := fun a hRa =>
      hkeep a (fun hc => hW.own (W.env root) (W.env ρ) a hsame hRa hc)
    cases loc with
    | cellAt p =>
      simp only [Valid] at hV ⊢
      obtain ⟨u, hu, hut⟩ := hV
      refine ⟨u, ?_, by rw [hety]; exact hut⟩
      rw [henv, hcell']
      exact hu
    | slice a =>
      simp only [Valid] at hV ⊢
      obtain ⟨xs, hxs⟩ := hV
      exact ⟨xs, by rw [hkeepA a hRoot]; exact hxs⟩
    | elemAt a i p =>
      simp only [Valid] at hV ⊢
      obtain ⟨xs, x, u, h1, h2, h3, h4⟩ := hV
      exact ⟨xs, x, u, by rw [hkeepA a hRoot]; exact h1, h2, h3, by rw [hety]; exact h4⟩

/-! ## The earlier rule dangles

Two parameters name one cell holding a buffer of integers (cell 0 holds the pointer to allocation
1, which holds the element 7). A slice of the buffer is taken through parameter 0. A resize through
parameter 1 moves the buffer to allocation 2, freeing allocation 1. The earlier kill set keeps the
slice, since `Slice[Int]` is not inside a sum payload of `Buf[Int]`; the slice then points at a
freed allocation. The amended rule kills it. -/

def exW : World where
  ety := fun _ => .int
  heap := fun a => if a = 1 then some [V.leaf 7] else if a = 2 then some [] else none
  cells := fun c => if c = 0 then V.ptr 1 else V.leaf 0
  cty := fun c => if c = 0 then .buf .int else .int
  env := fun _ => 0

def exW' : World where
  ety := fun _ => .int
  heap := fun a => if a = 2 then some [] else none
  cells := fun c => if c = 0 then V.ptr 2 else V.leaf 0
  cty := fun c => if c = 0 then .buf .int else .int
  env := fun _ => 0

/-- The slice of the buffer, taken through parameter 0. -/
def exRef : Ref := ⟨0, .slice .int, .slice 1⟩

theorem reach_ex_cell0 {b : Nat} (h : Reach exW (.ptr 1) (.buf (exW.ety 1)) b) : b = 1 := by
  cases h with
  | here _ => rfl
  | inside h1 hx hr =>
    simp [exW] at h1
    subst h1
    simp at hx
    subst hx
    cases hr

theorem reach_ex_cells {c b : Nat} (h : Reach exW (exW.cells c) (exW.cty c) b) :
    c = 0 ∧ b = 1 := by
  by_cases hc : c = 0
  · subst hc
    exact ⟨rfl, reach_ex_cell0 (by simpa [exW] using h)⟩
  · exfalso
    simp only [exW, if_neg hc] at h
    cases h

theorem reach_ex_one : Reach exW (exW.cells (exW.env 1)) (exW.cty (exW.env 1)) 1 :=
  Reach.here (xs := [V.leaf 7]) (by simp [exW])

theorem not_killOld_ex : ¬ KillOld (exW.cty (exW.env 1)) (exRef.ty) :=
  not_killOld_buf_slice

theorem wfw_exW : WFW exW where
  heapTy := by
    intro a xs h x hx
    simp only [exW] at h
    by_cases h1 : a = 1
    · rw [if_pos h1] at h
      cases h
      simp at hx
      subst hx
      exact HasTy.leaf 7
    · by_cases h2 : a = 2
      · rw [if_neg h1, if_pos h2] at h
        cases h
        simp at hx
      · rw [if_neg h1, if_neg h2] at h
        cases h
  cellTy := by
    intro c
    by_cases hc : c = 0
    · subst hc
      exact HasTy.ptr 1
    · simp only [exW, if_neg hc]
      exact HasTy.leaf 0
  own := by
    intro c c' b hne h1 h2
    exact hne ((reach_ex_cells h1).1.trans (reach_ex_cells h2).1.symm)

theorem old_rule_dangles :
    -- the invariant and the reference hold before the write
    WFW exW ∧ RefOk exW exRef ∧
    -- the write of a new buffer through parameter 1 (aliasing parameter 0)
    WriteStep exW exW' 1 (V.ptr 2) ∧
    -- the earlier rule keeps the reference
    ¬ KillRef KillOld (exW.cty (exW.env 1)) 1 (fun _ _ => False) exRef ∧
    -- and the reference dangles
    ¬ Valid exW' exRef ∧
    -- the amended rule kills it
    KillRef Kill (exW.cty (exW.env 1)) 1 (fun _ _ => False) exRef := by
  have hvalid : Valid exW exRef := by
    show ∃ xs, exW.heap 1 = some xs
    exact ⟨[V.leaf 7], by simp [exW]⟩
  refine ⟨wfw_exW, ⟨rfl, reach_ex_one, hvalid⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
    · funext c
      by_cases hc : c = 0 <;> simp [exW, exW', hc]
    · intro b hb
      obtain ⟨-, rfl⟩ := reach_ex_cells hb
      simp [exW']
    · intro b hb
      by_cases h1 : b = 1
      · exact absurd (h1 ▸ reach_ex_one) hb
      · simp [exW, exW', h1]
  · rintro (⟨h1, -⟩ | ⟨-, -, hk⟩)
    · simp [exRef] at h1
    · exact not_killOld_ex hk
  · rintro ⟨xs, h⟩
    simp [exW'] at h
  · exact Or.inr ⟨by simp [exRef], fun h => h, Kill.bufSlice⟩

end Iona.BufAlias
