import Iona.Buffer.Alias

/-!
Historical audit failures recorded in `docs/iona-review.md` and
`crates/iona/tests/{reference_rules.rs,element_kills.rs}`, mechanized directly in
`Iona.BufAlias`:

1. **Nested buffer inside a buffer element** (`reference_rules.rs`, `iona-review.md` L146):
   a shallow buffer-kill rule that omits `bufNest` leaves a `view Int` pointing into an inner
   `Buf[Int]` of an outer `Buf[E]` element alive across an outer pop/resize, dangling at runtime.
2. **Slice parameter surviving an aliasing overwrite/resize** (`iona-review.md` L158):
   a kill rule that omits `bufSlice` leaves a `view Slice[Int]` alive across a resize through an
   aliasing root, dangling at runtime.
3. **Whole-element write under an inner element reference** (`iona-review.md` L106,
   `element_kills.rs`):
   overwriting element `0` of a `Buf[Sum Int Int]` with `inr 0` leaves a reference to
   `elem a 0; lft` dangling at runtime, showing why strict-extension kill must apply beneath
   element paths as well.

No `sorry`, no custom `axiom`s.
-/

namespace Iona.Audit

open Iona.BufAlias

/-! ## 1. Nested buffer inside a buffer element -/

/-- A buffer-kill rule that forgets to recurse via `bufNest` into buffers nested inside elements. -/
inductive ShallowBufKill : Ty → Ty → Prop where
  | sumL {a b σ : Ty} : Sub σ a → ShallowBufKill (.sum a b) σ
  | sumR {a b σ : Ty} : Sub σ b → ShallowBufKill (.sum a b) σ
  | sumNestL {a b σ : Ty} : ShallowBufKill a σ → ShallowBufKill (.sum a b) σ
  | sumNestR {a b σ : Ty} : ShallowBufKill b σ → ShallowBufKill (.sum a b) σ
  | prodL {a b σ : Ty} : ShallowBufKill a σ → ShallowBufKill (.prod a b) σ
  | prodR {a b σ : Ty} : ShallowBufKill b σ → ShallowBufKill (.prod a b) σ
  | bufSlice {f : Bool} {e : Ty} : ShallowBufKill (.buf f e) (.slice e)
  | bufSub {f : Bool} {e σ : Ty} : Sub σ e → ShallowBufKill (.buf f e) σ
  | sliceNest {e σ : Ty} : ShallowBufKill e σ → ShallowBufKill (.slice e) σ

/-- `E = (Int, Buf[Int])`. -/
def nestedElemTy : Ty := .prod .int (.buf false .int)

def nestedM : Mem :=
  fun c => if c = 0 then .buf false 1 [.pair (.leaf 1) (.buf false 2 [.leaf 42])] else .leaf 0

/-- Popping/resizing the outer `Buf[E]` replaces allocation 1 with an empty buffer (alloc 3). -/
def nestedM' : Mem :=
  fun c => if c = 0 then .buf false 3 [] else .leaf 0

def nestedTy : Nat → Ty :=
  fun c => if c = 0 then .buf false nestedElemTy else .int

def nestedBase : Base := fun _ => some (0, [])

/-- Reference `p : view Int` pointing into the inner buffer of element 0 of the outer buffer. -/
def nestedRef : Ref := ⟨[0], 0, [.elem 1 0, .snd, .elem 2 0], none, .int⟩

/-- Resize/pop through an aliasing root 1. -/
def nestedEv : Ev := ⟨[1], 0, [], .write, .buf false nestedElemTy⟩

/-- `Slice[Int]` is not a `Sub` of `(Int, Buf[Int])`, so `ShallowBufKill` (missing `bufNest`)
cannot kill a slice of a nested buffer inside a buffer element. -/
private theorem not_sub_slice_int_nested : ¬ Sub (.slice .int) nestedElemTy := by
  intro h
  cases h with
  | prodL h1 => cases h1
  | prodR h2 =>
    cases h2 with
    | buf h3 => cases h3

/-- Reference `s : view Slice[Int]` pointing at the inner buffer of element 0 of `Buf[(Int, Buf[Int])]`. -/
def nestedSliceRef : Ref := ⟨[0], 0, [.elem 1 0, .snd], some (2, 0, 1), .slice .int⟩

/-- Without `bufNest`, `ShallowBufKill` fails to kill `Slice[Int]` inside a nested buffer of an
element of `Buf[(Int, Buf[Int])]`; resizing the outer buffer leaves the slice dangling, while
`BufAlias.Kill` (via `bufNest`) kills it. -/
theorem nested_buffer_shallow_kill_dangles :
    MemOk nestedTy nestedM ∧
    RefOk nestedTy nestedBase nestedM nestedSliceRef ∧
    MemStep nestedTy nestedM nestedEv nestedM' ∧
    ¬ ShallowBufKill nestedEv.ty nestedSliceRef.ty ∧
    ¬ Valid nestedM' nestedSliceRef ∧
    Kill nestedEv.ty nestedSliceRef.ty ∧
    Killed (fun _ _ => False) nestedEv nestedSliceRef := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun c => ?_, fun c => ?_, fun c c' b h h' => ?_⟩
    · by_cases hc : c = 0
      · simp only [nestedM, nestedTy, if_pos hc, nestedElemTy]
        refine HasTy.buf (fun x hx => ?_)
        simp at hx
        subst hx
        exact HasTy.pair (HasTy.leaf 1) (HasTy.buf (fun y hy => by
          simp at hy; subst hy; exact HasTy.leaf 42))
      · simp only [nestedM, nestedTy, if_neg hc]
        exact HasTy.leaf 0
    · by_cases hc : c = 0 <;> simp [nestedM, hc, allocs, allocsL]
    · by_cases hc : c = 0
      · by_cases hc' : c' = 0
        · rw [hc, hc']
        · simp [nestedM, hc', allocs] at h'
      · simp [nestedM, hc, allocs] at h
  · refine ⟨⟨false, .int, rfl, rfl⟩, ⟨_, rfl, fun a lo hi h => ?_⟩,
      0, by simp [nestedSliceRef], [], rfl, List.nil_prefix⟩
    cases h
    exact ⟨false, _, rfl, by simp⟩
  · refine ⟨.buf false nestedElemTy,
      .buf false 1 [.pair (.leaf 1) (.buf false 2 [.leaf 42])],
      .buf false 3 [], .buf false 3 [],
      rfl, rfl, rfl, ?_, HasTy.buf (fun x hx => by simp at hx),
      by simp [allocs, allocsL], ?_, rfl⟩
    · funext c
      by_cases hc : c = 0 <;> simp [nestedM, nestedM', nestedEv, hc]
    · intro b hb
      simp [allocs, allocsL] at hb
      subst hb
      refine Or.inr (fun c => ?_)
      by_cases hc : c = 0 <;> simp [nestedM, hc, allocs, allocsL]
  · intro h
    cases h with
    | bufSub hsub => exact not_sub_slice_int_nested hsub
  · rintro ⟨x, hx, -⟩
    simp [nestedM', nestedSliceRef, BufAlias.get] at hx
  · exact Kill.bufNest (Kill.prodR Kill.bufSlice)
  · exact ⟨1, by simp [nestedEv], 0, by simp [nestedSliceRef],
      Or.inr ⟨by omega, fun h => h, Kill.bufNest (Kill.prodR Kill.bufSlice), trivial⟩⟩

/-- Variant matching `reference_rules.rs` directly: a buggy `Kill` whose `bufSub` rule only kills
the element type `E` itself (not `Sub` inside nested buffers of `E`) fails to kill `p : view Int`
pointing into `elem 1 0; snd; elem 2 0` — leaving `p` dangling when the outer buffer is popped. -/
inductive ShallowElemKill : Ty → Ty → Prop where
  | sumL {a b σ : Ty} : Sub σ a → ShallowElemKill (.sum a b) σ
  | sumR {a b σ : Ty} : Sub σ b → ShallowElemKill (.sum a b) σ
  | sumNestL {a b σ : Ty} : ShallowElemKill a σ → ShallowElemKill (.sum a b) σ
  | sumNestR {a b σ : Ty} : ShallowElemKill b σ → ShallowElemKill (.sum a b) σ
  | prodL {a b σ : Ty} : ShallowElemKill a σ → ShallowElemKill (.prod a b) σ
  | prodR {a b σ : Ty} : ShallowElemKill b σ → ShallowElemKill (.prod a b) σ
  | bufSlice {f : Bool} {e : Ty} : ShallowElemKill (.buf f e) (.slice e)
  | bufElem {f : Bool} {e : Ty} : ShallowElemKill (.buf f e) e

theorem nested_buffer_elem_kill_dangles :
    MemOk nestedTy nestedM ∧
    RefOk nestedTy nestedBase nestedM nestedRef ∧
    MemStep nestedTy nestedM nestedEv nestedM' ∧
    ¬ ShallowElemKill nestedEv.ty nestedRef.ty ∧
    ¬ Valid nestedM' nestedRef ∧
    Kill nestedEv.ty nestedRef.ty ∧
    Killed (fun _ _ => False) nestedEv nestedRef := by
  refine ⟨nested_buffer_shallow_kill_dangles.1, ?_, nested_buffer_shallow_kill_dangles.2.2.1,
    ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, ⟨.leaf 42, rfl, fun _ _ _ h => by cases h⟩,
      0, by simp [nestedRef], [], rfl, List.nil_prefix⟩
  · intro h
    cases h
  · rintro ⟨x, hx, -⟩
    simp [nestedM', nestedRef, BufAlias.get] at hx
  · exact Kill.bufSub (Sub.prodR (Sub.buf (Sub.refl .int)))
  · exact ⟨1, by simp [nestedEv], 0, by simp [nestedRef],
      Or.inr ⟨by omega, fun h => h, Kill.bufSub (Sub.prodR (Sub.buf (Sub.refl .int))), trivial⟩⟩

/-! ## 2. Slice parameter surviving an aliasing overwrite/resize -/

/-- `BufAlias.Kill` minus the `bufSlice` constructor (the bug reported in `iona-review.md` L158). -/
inductive KillNoSlice : Ty → Ty → Prop where
  | sumL {a b σ : Ty} : Sub σ a → KillNoSlice (.sum a b) σ
  | sumR {a b σ : Ty} : Sub σ b → KillNoSlice (.sum a b) σ
  | sumNestL {a b σ : Ty} : KillNoSlice a σ → KillNoSlice (.sum a b) σ
  | sumNestR {a b σ : Ty} : KillNoSlice b σ → KillNoSlice (.sum a b) σ
  | prodL {a b σ : Ty} : KillNoSlice a σ → KillNoSlice (.prod a b) σ
  | prodR {a b σ : Ty} : KillNoSlice b σ → KillNoSlice (.prod a b) σ
  | bufSub {f : Bool} {e σ : Ty} : Sub σ e → KillNoSlice (.buf f e) σ
  | bufNest {f : Bool} {e σ : Ty} : KillNoSlice e σ → KillNoSlice (.buf f e) σ
  | sliceNest {e σ : Ty} : KillNoSlice e σ → KillNoSlice (.slice e) σ

theorem slice_no_slice_kill_dangles :
    MemOk exTy exM ∧
    RefOk exTy exBase exM exRef ∧
    MemStep exTy exM exEv exM' ∧
    ¬ KillNoSlice exEv.ty exRef.ty ∧
    ¬ Valid exM' exRef ∧
    Kill exEv.ty exRef.ty ∧
    Killed (fun _ _ => False) exEv exRef := by
  obtain ⟨hM, hR, hS, -, hV, hK⟩ := old_rule_dangles
  refine ⟨hM, hR, hS, ?_, hV, Kill.bufSlice, hK⟩
  intro h
  cases h with
  | bufSub hsub => cases hsub
  | bufNest hn => cases hn

/-! ## 3. Whole-element write under an inner element reference -/

def elemSumTy : Nat → Ty := fun c => if c = 0 then .buf false (.sum .int .int) else .int
def elemSumM : Mem := fun c => if c = 0 then .buf false 1 [.left (.leaf 5)] else .leaf 0
def elemSumM' : Mem := fun c => if c = 0 then .buf false 1 [.right (.leaf 0)] else .leaf 0
def elemSumRef : Ref := ⟨[0], 0, [.elem 1 0, .lft], none, .int⟩
def elemSumEv : Ev := ⟨[0], 0, [.elem 1 0], .write, .sum .int .int⟩

/-- Overwriting element `0` of a `Buf[Sum Int Int]` with `inr 0` leaves the inner payload
reference `elem 1 0; lft` dangling; `Below` and `Killed` both flag it because `elem 1 0` is a
strict prefix of `elem 1 0; lft`. -/
theorem whole_elem_write_kills_inner_ref :
    MemOk elemSumTy elemSumM ∧
    RefOk elemSumTy exBase elemSumM elemSumRef ∧
    MemStep elemSumTy elemSumM elemSumEv elemSumM' ∧
    ¬ Valid elemSumM' elemSumRef ∧
    Below elemSumEv elemSumRef ∧
    Killed (fun _ _ => False) elemSumEv elemSumRef := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun c => ?_, fun c => ?_, fun c c' b h h' => ?_⟩
    · by_cases hc : c = 0
      · simp only [elemSumM, elemSumTy, if_pos hc]
        refine HasTy.buf (fun x hx => ?_)
        simp at hx; subst hx
        exact HasTy.left (HasTy.leaf 5)
      · simp only [elemSumM, elemSumTy, if_neg hc]
        exact HasTy.leaf 0
    · by_cases hc : c = 0 <;> simp [elemSumM, hc, allocs, allocsL]
    · by_cases hc : c = 0
      · by_cases hc' : c' = 0
        · rw [hc, hc']
        · simp [elemSumM, hc', allocs] at h'
      · simp [elemSumM, hc, allocs] at h
  · exact ⟨rfl, ⟨.leaf 5, rfl, fun _ _ _ h => by cases h⟩,
      0, by simp [elemSumRef], [], rfl, List.nil_prefix⟩
  · refine ⟨.sum .int .int, .left (.leaf 5), .right (.leaf 0), .buf false 1 [.right (.leaf 0)],
      rfl, rfl, rfl, ?_, HasTy.right (HasTy.leaf 0), by simp [allocs], by simp [allocs], rfl⟩
    funext c
    by_cases hc : c = 0 <;> simp [elemSumM, elemSumM', elemSumEv, hc]
  · rintro ⟨x, hx, -⟩
    simp [elemSumM', elemSumRef, BufAlias.get] at hx
  · exact ⟨rfl, [.lft], rfl, Or.inl (by simp)⟩
  · exact ⟨0, by simp [elemSumEv], 0, by simp [elemSumRef],
      Or.inl ⟨rfl, rfl, [.lft], rfl, Or.inl (by simp)⟩⟩

end Iona.Audit
