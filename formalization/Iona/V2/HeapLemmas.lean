import Iona.V2.Heap
import Iona.V2.Eval

/-!
Unified V2 memory model — foundational Perceus RC and CoW heap lemmas:

1. `plain_incVal_eq` / `plain_decVal_eq`: plain values incur zero RC traffic.
2. `incVal_preserves` / `incList_preserves`: retaining preserves `H.next`, all cell objects,
   `ValTy`, `HeapTyped`, and `RankOk`, and adds `refsInVal a v` / `refsInList a xs` to each cell's `rc`.
3. `rc_one_unique_holder` & `no_slice_at_unique_bufPtr`: when `H.cells a = some ⟨1, .buf e xs⟩`
   and `env root = some rv` holds the sole reference to `a`, no other env slot or heap cell points
   to `a`, and mutating buffer `a`'s contents preserves `ValTy` of `rv`.
4. `cowBuf_preserves`: `cowBuf` preserves `HeapOk`, `HeapTyped`, `RankOk`, and existing `sliceVal`s,
   and returns `rc = 1` (in-place with zero copy when already `rc = 1`).
5. `decVal_drop_ok` / `decList_clear_ok`: releasing non-strict values preserves `HeapOk`,
   `HeapTyped`, `RankOk`, remaining env typings, and all `.res` cells.
6. `exists_bounded_rank`, `rank_bump_source`, `no_strict_cells_of_nonStrict_env`, and
   `no_cells_of_empty_env`: acyclicity bounds and leak-freedom lemmas for `Soundness`.

No `sorry`, no custom `axiom`s.
-/

namespace Iona.V2

/-- `omega` that unfolds `Addr`/`Var` abbreviations in Lean 4.33. -/
macro "aomega" : tactic => `(tactic| ((try dsimp only [Addr, Var] at *); omega))

/-! ## Generic foldl / list / bound helpers -/

theorem foldl_add_mono_mem {l : List Nat} {f : Nat → Nat} {init x : Nat} (hx : x ∈ l) :
    init + f x ≤ l.foldl (fun acc y => acc + f y) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hxs
    · rw [foldl_add_init ys f (init + f x)]; aomega
    · have := ih (init := init + f y) hxs; aomega

theorem foldl_add_pair_le {l : List Nat} {f : Nat → Nat} {init x y : Nat}
    (hx : x ∈ l) (hy : y ∈ l) (hne : x ≠ y) :
    init + f x + f y ≤ l.foldl (fun acc z => acc + f z) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hxs
    · rcases List.mem_cons.1 hy with rfl | hys
      · exact absurd rfl hne
      · have := foldl_add_mono_mem (l := zs) (f := f) (init := init + f x) hys; aomega
    · rcases List.mem_cons.1 hy with rfl | hys
      · have := foldl_add_mono_mem (l := zs) (f := f) (init := init + f y) hxs; aomega
      · have := ih (init := init + f z) hxs hys; aomega

theorem foldl_add_eq_zero_iff {l : List Nat} {f : Nat → Nat} {init : Nat} :
    l.foldl (fun acc z => acc + f z) init = 0 ↔ init = 0 ∧ ∀ z ∈ l, f z = 0 := by
  induction l generalizing init with
  | nil => simp
  | cons z zs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    constructor
    · rintro ⟨hiz, hrest⟩
      refine ⟨by aomega, fun w hw => ?_⟩
      rcases hw with rfl | hws
      · aomega
      · exact hrest w hws
    · rintro ⟨hi, hall⟩
      refine ⟨by rw [hi, hall z (Or.inl rfl)], fun w hw => hall w (Or.inr hw)⟩

theorem foldl_add_pos_exists {l : List Nat} {f : Nat → Nat} {init : Nat}
    (hinit : init = 0) (hpos : l.foldl (fun acc z => acc + f z) init > 0) :
    ∃ z ∈ l, f z > 0 := by
  induction l generalizing init with
  | nil => simp [hinit] at hpos
  | cons x xs ih =>
    simp only [List.foldl_cons] at hpos
    match Nat.eq_zero_or_pos (f x) with
    | .inl hx0 =>
      rw [hinit, hx0] at hpos
      obtain ⟨z, hz, hfz⟩ := ih rfl hpos
      exact ⟨z, List.mem_cons_of_mem _ hz, hfz⟩
    | .inr hxpos =>
      exact ⟨x, List.mem_cons_self, hxpos⟩

theorem foldl_range_update_eq (f g : Nat → Nat) {k a : Nat} (ha : a < k)
    (heq : ∀ y, y ≠ a → f y = g y) :
    (List.range k).foldl (fun acc y => acc + f y) 0 + g a =
    (List.range k).foldl (fun acc y => acc + g y) 0 + f a := by
  induction k with
  | zero => aomega
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hka : k = a
    · subst k
      have hsame : (List.range a).foldl (fun acc y => acc + f y) 0 =
          (List.range a).foldl (fun acc y => acc + g y) 0 :=
        foldl_congr_mem 0 (fun y hy => heq y (Nat.ne_of_lt (List.mem_range.1 hy)))
      rw [hsame]; aomega
    · have := ih (by aomega)
      rw [heq k hka]; aomega

theorem HeapOk.env_lt {H : Heap} {env : Env} {maxV x : Nat} {v : Val}
    (hOk : HeapOk H env maxV) (hx : env x = some v) : x < maxV := by
  rcases Nat.lt_or_ge x maxV with h | h
  · exact h
  · have := hOk.env_bound x h; rw [hx] at this; cases this

theorem HeapOk.cell_lt {H : Heap} {env : Env} {maxV : Nat} {a : Addr} {c : HCell}
    (hOk : HeapOk H env maxV) (ha : H.cells a = some c) : a < H.next := by
  rcases Nat.lt_or_ge a H.next with h | h
  · exact h
  · have := hOk.cells_bound a h; rw [ha] at this; cases this

theorem refsInList_dropLast_getLast {xs : List Val} {last : Val} (h : xs.getLast? = some last) :
    (∀ k, refsInList k xs = refsInList k xs.dropLast + refsInVal k last) ∧ last ∈ xs := by
  obtain ⟨init, rfl⟩ := List.getLast?_eq_some_iff.1 h
  refine ⟨fun k => ?_, by simp⟩
  rw [List.dropLast_concat, refsInList_append]
  simp [refsInList]

theorem refsInVal_le_refsInList {a : Addr} {x : Val} {xs : List Val} (hx : x ∈ xs) :
    refsInVal a x ≤ refsInList a xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.1 hx with rfl | hys
    · simp [refsInList]
    · have := ih hys; simp [refsInList]; aomega

/-! ## Live pointers and value typing transport -/

/-- Every heap address directly referenced by `v` is allocated in `H`. -/
def LivePtrs (H : Heap) (v : Val) : Prop :=
  ∀ a, refsInVal a v > 0 → ∃ c, H.cells a = some c

def LiveList (H : Heap) (xs : List Val) : Prop :=
  ∀ a, refsInList a xs > 0 → ∃ c, H.cells a = some c

theorem livePtrs_of_valTy {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {v : Val} {τ : VTy}
    (hv : ValTy H cloSig v τ) : LivePtrs H v := by
  induction hv with
  | int _ => intro a h; simp [refsInVal] at h
  | @pair va _ _ _ _ _ ih1 ih2 =>
    intro a h; simp only [refsInVal] at h
    by_cases ha : refsInVal a va > 0
    · exact ih1 a ha
    · exact ih2 a (by aomega)
  | inl _ ih => exact ih
  | inr _ ih => exact ih
  | bufPtr hcell =>
    intro a h; simp only [refsInVal] at h
    split at h
    · rename_i heq; subst a; exact ⟨_, hcell⟩
    · aomega
  | sliceVal hcell _ _ _ =>
    intro a h; simp only [refsInVal] at h
    split at h
    · rename_i heq; subst a; exact ⟨_, hcell⟩
    · aomega
  | resPtr hcell =>
    intro a h; simp only [refsInVal] at h
    split at h
    · rename_i heq; subst a; exact ⟨_, hcell⟩
    · aomega
  | opaqueVal _ _ ih => exact ih
  | cloVal _ _ _ ih => exact ih

theorem liveList_of_forall {H : Heap} {xs : List Val} (h : ∀ x ∈ xs, LivePtrs H x) :
    LiveList H xs := by
  induction xs with
  | nil => intro a ha; simp [refsInList] at ha
  | cons x rest ih =>
    intro a ha; simp only [refsInList] at ha
    by_cases hx : refsInVal a x > 0
    · exact h x List.mem_cons_self a hx
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) a (by aomega)

theorem liveList_of_heapTyped {H : Heap} {cloSig : Nat → VTy × VTy × Bool}
    (hTy : HeapTyped H cloSig) {a rc e xs} (hcell : H.cells a = some ⟨rc, .buf e xs⟩) :
    LiveList H xs :=
  liveList_of_forall (fun x hx => livePtrs_of_valTy (hTy a rc e xs hcell x hx))

theorem refsInObj_le_heapRefs {H : Heap} {b : Addr} {c : HCell} {a : Addr}
    (hbm : b < H.next) (hb : H.cells b = some c) :
    refsInObj a c.obj ≤ heapRefs H a := by
  have h := foldl_add_mono_mem (l := List.range H.next)
    (f := fun k => match H.cells k with | some ck => refsInObj a ck.obj | none => 0)
    (init := 0) (List.mem_range.2 hbm)
  simp only [hb, Nat.zero_add] at h
  exact h

theorem refsInVal_le_envRefs {env : Env} {maxV : Nat} {x : Var} {v : Val} {a : Addr}
    (hxm : x < maxV) (hx : env x = some v) :
    refsInVal a v ≤ envRefs env maxV a := by
  have h := foldl_add_mono_mem (l := List.range maxV)
    (f := fun k => match env k with | some vk => refsInVal a vk | none => 0)
    (init := 0) (List.mem_range.2 hxm)
  simp only [hx, Nat.zero_add] at h
  exact h

theorem heapRefs_setCell_none {H : Heap} {a : Addr} {rc : Nat} {obj : HObj}
    (ha_lt : a < H.next) (ha : H.cells a = some ⟨rc, obj⟩) (b : Addr) :
    heapRefs (H.setCell a none) b + refsInObj b obj = heapRefs H b := by
  have h := foldl_range_update_eq
    (fun k => match (H.setCell a none).cells k with | some c => refsInObj b c.obj | none => 0)
    (fun k => match H.cells k with | some c => refsInObj b c.obj | none => 0)
    ha_lt (fun y hy => by simp [Heap.setCell_ne _ _ hy])
  unfold heapRefs
  simp only [Heap.setCell_next, Heap.setCell_self, ha] at h ⊢
  exact h

theorem heapRefs_setCell_buf {H : Heap} {a : Addr} {rc1 rc2 : Nat} {e1 e2 : VTy}
    {xs1 xs2 : List Val} (ha_lt : a < H.next) (ha : H.cells a = some ⟨rc1, .buf e1 xs1⟩) (b : Addr) :
    heapRefs (H.setCell a (some ⟨rc2, .buf e2 xs2⟩)) b + refsInList b xs1 =
    heapRefs H b + refsInList b xs2 := by
  have h := foldl_range_update_eq
    (fun k => match (H.setCell a (some ⟨rc2, .buf e2 xs2⟩)).cells k with
      | some c => refsInObj b c.obj | none => 0)
    (fun k => match H.cells k with | some c => refsInObj b c.obj | none => 0)
    ha_lt (fun y hy => by simp [Heap.setCell_ne _ _ hy])
  unfold heapRefs
  simp only [Heap.setCell_next, Heap.setCell_self, ha, refsInObj] at h ⊢
  exact h

/-- `ValTy` depends only on cell existence and `obj` (never on `rc`). -/
theorem valTy_mono_obj {H H' : Heap} {cloSig : Nat → VTy × VTy × Bool} {v : Val} {τ : VTy}
    (hv : ValTy H cloSig v τ)
    (hobj : ∀ a rc obj, H.cells a = some ⟨rc, obj⟩ → ∃ rc', H'.cells a = some ⟨rc', obj⟩) :
    ValTy H' cloSig v τ := by
  induction hv with
  | int n => exact ValTy.int n
  | pair _ _ ih1 ih2 => exact ValTy.pair ih1 ih2
  | inl _ ih => exact ValTy.inl ih
  | inr _ ih => exact ValTy.inr ih
  | bufPtr hcell =>
    obtain ⟨rc', h'⟩ := hobj _ _ _ hcell
    exact ValTy.bufPtr h'
  | sliceVal hcell hns hlo hhi =>
    obtain ⟨rc', h'⟩ := hobj _ _ _ hcell
    exact ValTy.sliceVal h' hns hlo hhi
  | resPtr hcell =>
    obtain ⟨rc', h'⟩ := hobj _ _ _ hcell
    exact ValTy.resPtr h'
  | opaqueVal hc _ ih => exact ValTy.opaqueVal hc ih
  | cloVal hc hs _ ih => exact ValTy.cloVal hc hs ih

/-- Variant of `valTy_mono_obj` restricted to addresses actually referenced by `v`. -/
theorem valTy_mono_refs {H H' : Heap} {cloSig : Nat → VTy × VTy × Bool} {v : Val} {τ : VTy}
    (hv : ValTy H cloSig v τ)
    (hobj : ∀ a rc obj, refsInVal a v > 0 → H.cells a = some ⟨rc, obj⟩ →
      ∃ rc', H'.cells a = some ⟨rc', obj⟩) :
    ValTy H' cloSig v τ := by
  induction hv with
  | int n => exact ValTy.int n
  | @pair va vb _ _ _ _ ih1 ih2 =>
    exact ValTy.pair
      (ih1 (fun a rc obj ha => hobj a rc obj (by simp [refsInVal]; aomega)))
      (ih2 (fun a rc obj hb => hobj a rc obj (by simp [refsInVal]; aomega)))
  | inl _ ih => exact ValTy.inl (ih (fun a rc obj ha => hobj a rc obj (by simpa [refsInVal] using ha)))
  | inr _ ih => exact ValTy.inr (ih (fun a rc obj ha => hobj a rc obj (by simpa [refsInVal] using ha)))
  | bufPtr hcell =>
    obtain ⟨rc', h'⟩ := hobj _ _ _ (by simp [refsInVal]) hcell
    exact ValTy.bufPtr h'
  | sliceVal hcell hns hlo hhi =>
    obtain ⟨rc', h'⟩ := hobj _ _ _ (by simp [refsInVal]) hcell
    exact ValTy.sliceVal h' hns hlo hhi
  | resPtr hcell =>
    obtain ⟨rc', h'⟩ := hobj _ _ _ (by simp [refsInVal]) hcell
    exact ValTy.resPtr h'
  | opaqueVal hc _ ih =>
    exact ValTy.opaqueVal hc (ih (fun a rc obj ha => hobj a rc obj (by simpa [refsInVal] using ha)))
  | cloVal hc hs _ ih =>
    exact ValTy.cloVal hc hs (ih (fun a rc obj ha => hobj a rc obj (by simpa [refsInVal] using ha)))

/-! ## 1. Plain values incur zero RC traffic -/

theorem plain_incVal_eq {H : Heap} {v : Val} (hp : ∀ a, refsInVal a v = 0) : incVal H v = H := by
  induction v generalizing H with
  | int _ => rfl
  | pair x y ihx ihy =>
    simp only [incVal]
    rw [ihx (fun a => by have := hp a; simp [refsInVal] at this; aomega),
        ihy (fun a => by have := hp a; simp [refsInVal] at this; aomega)]
  | inl v ih | inr v ih | opaqueVal _ v ih | cloVal v _ ih =>
    simp only [incVal]
    exact ih (fun a => by simpa [refsInVal] using hp a)
  | bufPtr b | sliceVal b _ _ | resPtr b =>
    have := hp b; simp [refsInVal] at this

theorem plain_decVal_eq {fuel : Nat} {H : Heap} {v : Val} (hp : ∀ a, refsInVal a v = 0) :
    decVal fuel H v = H := by
  induction v generalizing H with
  | int _ => simp [decVal]
  | pair x y ihx ihy =>
    simp only [decVal]
    rw [ihx (fun a => by have := hp a; simp [refsInVal] at this; aomega),
        ihy (fun a => by have := hp a; simp [refsInVal] at this; aomega)]
  | inl v ih | inr v ih | opaqueVal _ v ih | cloVal v _ ih =>
    simp only [decVal]
    exact ih (fun a => by simpa [refsInVal] using hp a)
  | bufPtr b | sliceVal b _ _ | resPtr b =>
    have := hp b; simp [refsInVal] at this

/-! ## 2. Retaining (`incVal` / `incList`) -/

theorem incAddr_spec (H : Heap) (a b : Addr) :
    (incAddr H b).cells a =
      match H.cells a with
      | some ⟨rc, obj⟩ => some ⟨rc + (if b = a then 1 else 0), obj⟩
      | none => none := by
  unfold incAddr
  by_cases hba : b = a
  · subst b
    cases hc : H.cells a with
    | none => exact hc
    | some c => cases c; simp [Heap.setCell_self]
  · cases hc : H.cells b with
    | none =>
      cases ha : H.cells a with
      | none => simp
      | some c => cases c; simp [hba]
    | some c =>
      cases c
      have hne : a ≠ b := Ne.symm hba
      cases ha : H.cells a with
      | none => simp [Heap.setCell_ne, hne, ha]
      | some c' => cases c'; simp [Heap.setCell_ne, hne, ha, hba]

theorem incVal_spec (H : Heap) (v : Val) (a : Addr) :
    (incVal H v).cells a =
      match H.cells a with
      | some ⟨rc, obj⟩ => some ⟨rc + refsInVal a v, obj⟩
      | none => none := by
  induction v generalizing H with
  | int _ =>
    cases hc : H.cells a with
    | none => simp [incVal, hc]
    | some c => cases c; simp [incVal, refsInVal, hc]
  | pair x y ihx ihy =>
    simp only [incVal, ihy, ihx, refsInVal]
    cases H.cells a with
    | none => rfl
    | some c => cases c; simp [Nat.add_assoc]
  | inl v ih | inr v ih | opaqueVal _ v ih | cloVal v _ ih =>
    simpa [incVal, refsInVal] using ih H
  | bufPtr b | sliceVal b _ _ | resPtr b =>
    simpa [incVal, refsInVal] using incAddr_spec H a b

theorem incList_spec (H : Heap) (xs : List Val) (a : Addr) :
    (incList H xs).cells a =
      match H.cells a with
      | some ⟨rc, obj⟩ => some ⟨rc + refsInList a xs, obj⟩
      | none => none := by
  induction xs generalizing H with
  | nil =>
    cases hc : H.cells a with
    | none => simp [incList, hc]
    | some c => cases c; simp [incList, refsInList, hc]
  | cons x rest ih =>
    simp only [incList, ih, incVal_spec, refsInList]
    cases H.cells a with
    | none => rfl
    | some c => cases c; simp [Nat.add_assoc]

theorem incVal_preserves {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat} {v : Val}
    (ht : HeapTyped H cloSig) (hr : RankOk H rank) :
    let H' := incVal H v
    H'.next = H.next ∧
    HeapTyped H' cloSig ∧
    RankOk H' rank ∧
    (∀ a, heapRefs H' a = heapRefs H a) ∧
    (∀ w τ, ValTy H cloSig w τ → ValTy H' cloSig w τ) ∧
    (∀ a rc obj, H.cells a = some ⟨rc, obj⟩ → H'.cells a = some ⟨rc + refsInVal a v, obj⟩) ∧
    (∀ a, H.cells a = none → H'.cells a = none) := by
  have hobj : ∀ a rc obj, H.cells a = some ⟨rc, obj⟩ →
      ∃ rc', (incVal H v).cells a = some ⟨rc', obj⟩ := fun a rc obj h =>
    ⟨rc + refsInVal a v, by rw [incVal_spec, h]⟩
  refine ⟨incVal_next H v, ?_, ?_, fun a => heapRefs_incVal_eq H a v,
    fun w τ hw => valTy_mono_obj hw hobj,
    fun a rc obj h => by rw [incVal_spec, h],
    fun a h => by rw [incVal_spec, h]⟩
  · intro a rc e xs hcell x hx
    rw [incVal_spec] at hcell
    cases hc : H.cells a with
    | none => rw [hc] at hcell; cases hcell
    | some c =>
      cases c with
      | mk rc0 obj0 =>
        rw [hc] at hcell; cases hcell
        exact valTy_mono_obj (ht a rc0 e xs hc x hx) hobj
  · intro a rc e xs hcell b hb
    rw [incVal_spec] at hcell
    cases hc : H.cells a with
    | none => rw [hc] at hcell; cases hcell
    | some c =>
      cases c with
      | mk rc0 obj0 =>
        rw [hc] at hcell; cases hcell
        exact hr a rc0 e xs hc b hb

theorem incList_preserves {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {xs : List Val} (ht : HeapTyped H cloSig) (hr : RankOk H rank) :
    let H' := incList H xs
    H'.next = H.next ∧
    HeapTyped H' cloSig ∧
    RankOk H' rank ∧
    (∀ a, heapRefs H' a = heapRefs H a) ∧
    (∀ w τ, ValTy H cloSig w τ → ValTy H' cloSig w τ) ∧
    (∀ a rc obj, H.cells a = some ⟨rc, obj⟩ → H'.cells a = some ⟨rc + refsInList a xs, obj⟩) ∧
    (∀ a, H.cells a = none → H'.cells a = none) := by
  have hobj : ∀ a rc obj, H.cells a = some ⟨rc, obj⟩ →
      ∃ rc', (incList H xs).cells a = some ⟨rc', obj⟩ := fun a rc obj h =>
    ⟨rc + refsInList a xs, by rw [incList_spec, h]⟩
  refine ⟨incList_next H xs, ?_, ?_, fun a => heapRefs_incList_eq H a xs,
    fun w τ hw => valTy_mono_obj hw hobj,
    fun a rc obj h => by rw [incList_spec, h],
    fun a h => by rw [incList_spec, h]⟩
  · intro a rc e ys hcell y hy
    rw [incList_spec] at hcell
    cases hc : H.cells a with
    | none => rw [hc] at hcell; cases hcell
    | some c =>
      cases c with
      | mk rc0 obj0 =>
        rw [hc] at hcell; cases hcell
        exact valTy_mono_obj (ht a rc0 e ys hc y hy) hobj
  · intro a rc e ys hcell b hb
    rw [incList_spec] at hcell
    cases hc : H.cells a with
    | none => rw [hc] at hcell; cases hcell
    | some c =>
      cases c with
      | mk rc0 obj0 =>
        rw [hc] at hcell; cases hcell
        exact hr a rc0 e ys hc b hb

/-! ## 3. Unique-owner (`rc = 1`) exclusivity and safe in-place buffer update -/

theorem rc_one_unique_holder {H : Heap} {env : Env} {maxV : Nat} {a : Addr} {obj : HObj}
    {root : Var} {rv : Val}
    (hOk : HeapOk H env maxV)
    (hcell : H.cells a = some ⟨1, obj⟩)
    (hroot : env root = some rv)
    (hcnt : refsInVal a rv = 1) :
    (∀ x v, x ≠ root → env x = some v → refsInVal a v = 0) ∧
    (∀ b c, H.cells b = some c → refsInObj a c.obj = 0) := by
  have hrc : 1 = liveRefs H env maxV a := (hOk.rc_exact a ⟨1, obj⟩ hcell).2
  unfold liveRefs at hrc
  have hrm : root < maxV := hOk.env_lt hroot
  have hroot_le : refsInVal a rv ≤ envRefs env maxV a := refsInVal_le_envRefs hrm hroot
  have hheap0 : heapRefs H a = 0 := by aomega
  constructor
  · intro x v hne hx
    have hxm : x < maxV := hOk.env_lt hx
    have hpair := foldl_add_pair_le (l := List.range maxV)
      (f := fun z => match env z with | some w => refsInVal a w | none => 0)
      (init := 0) (List.mem_range.2 hrm) (List.mem_range.2 hxm) (Ne.symm hne)
    change 0 + (match env root with | some w => refsInVal a w | none => 0) +
      (match env x with | some w => refsInVal a w | none => 0) ≤ envRefs env maxV a at hpair
    simp only [hroot, hx, Nat.zero_add] at hpair
    aomega
  · intro b c hb
    have hbm : b < H.next := hOk.cell_lt hb
    have hzero := (foldl_add_eq_zero_iff.1 hheap0).2 b (List.mem_range.2 hbm)
    simpa [hb] using hzero

theorem getSteps_refsInVal_le : ∀ (rv : Val) (steps : List VStep) (sub : Val) (a : Addr),
    getSteps rv steps = some sub → refsInVal a sub ≤ refsInVal a rv
  | rv, [], sub, a, h => by simp [getSteps] at h; subst h; exact Nat.le_refl _
  | .pair x _, .fst :: s, sub, a, h => by
    have := getSteps_refsInVal_le x s sub a h; simp [refsInVal]; aomega
  | .pair _ y, .snd :: s, sub, a, h => by
    have := getSteps_refsInVal_le y s sub a h; simp [refsInVal]; aomega
  | .int _, .fst :: _, _, _, h | .int _, .snd :: _, _, _, h
  | .inl _, .fst :: _, _, _, h | .inl _, .snd :: _, _, _, h
  | .inr _, .fst :: _, _, _, h | .inr _, .snd :: _, _, _, h
  | .bufPtr _, .fst :: _, _, _, h | .bufPtr _, .snd :: _, _, _, h
  | .sliceVal _ _ _, .fst :: _, _, _, h | .sliceVal _ _ _, .snd :: _, _, _, h
  | .resPtr _, .fst :: _, _, _, h | .resPtr _, .snd :: _, _, _, h
  | .opaqueVal _ _, .fst :: _, _, _, h | .opaqueVal _ _, .snd :: _, _, _, h
  | .cloVal _ _, .fst :: _, _, _, h | .cloVal _ _, .snd :: _, _, _, h
  | _, .splitL _ :: _, _, _, h | _, .splitR _ :: _, _, _, h => by simp [getSteps] at h

theorem setSteps_getSteps_self : ∀ (rv : Val) (steps : List VStep) (sub : Val),
    getSteps rv steps = some sub → setSteps rv steps sub = some rv
  | rv, [], sub, h => by simp [getSteps] at h; subst h; simp [setSteps]
  | .pair x y, .fst :: s, sub, h => by
    simp [setSteps, setSteps_getSteps_self x s sub h]
  | .pair x y, .snd :: s, sub, h => by
    simp [setSteps, setSteps_getSteps_self y s sub h]
  | .int _, .fst :: _, _, h | .int _, .snd :: _, _, h
  | .inl _, .fst :: _, _, h | .inl _, .snd :: _, _, h
  | .inr _, .fst :: _, _, h | .inr _, .snd :: _, _, h
  | .bufPtr _, .fst :: _, _, h | .bufPtr _, .snd :: _, _, h
  | .sliceVal _ _ _, .fst :: _, _, h | .sliceVal _ _ _, .snd :: _, _, h
  | .resPtr _, .fst :: _, _, h | .resPtr _, .snd :: _, _, h
  | .opaqueVal _ _, .fst :: _, _, h | .opaqueVal _ _, .snd :: _, _, h
  | .cloVal _ _, .fst :: _, _, h | .cloVal _ _, .snd :: _, _, h
  | _, .splitL _ :: _, _, h | _, .splitR _ :: _, _, h => by simp [getSteps] at h

theorem setSteps_refsInVal_eq : ∀ (rv : Val) (steps : List VStep) (old new rv' : Val) (b : Addr),
    getSteps rv steps = some old → setSteps rv steps new = some rv' →
    refsInVal b rv' + refsInVal b old = refsInVal b rv + refsInVal b new
  | rv, [], old, new, rv', b, hg, hs => by
    simp [getSteps] at hg; simp [setSteps] at hs; subst hg hs; aomega
  | .pair x y, .fst :: s, old, new, rv', b, hg, hs => by
    simp only [setSteps, Option.map_eq_some_iff] at hs
    obtain ⟨x', hx', rfl⟩ := hs
    have ih := setSteps_refsInVal_eq x s old new x' b hg hx'
    simp [refsInVal]; aomega
  | .pair x y, .snd :: s, old, new, rv', b, hg, hs => by
    simp only [setSteps, Option.map_eq_some_iff] at hs
    obtain ⟨y', hy', rfl⟩ := hs
    have ih := setSteps_refsInVal_eq y s old new y' b hg hy'
    simp [refsInVal]; aomega
  | .int _, .fst :: _, _, _, _, _, hg, _ | .int _, .snd :: _, _, _, _, _, hg, _
  | .inl _, .fst :: _, _, _, _, _, hg, _ | .inl _, .snd :: _, _, _, _, _, hg, _
  | .inr _, .fst :: _, _, _, _, _, hg, _ | .inr _, .snd :: _, _, _, _, _, hg, _
  | .bufPtr _, .fst :: _, _, _, _, _, hg, _ | .bufPtr _, .snd :: _, _, _, _, _, hg, _
  | .sliceVal _ _ _, .fst :: _, _, _, _, _, hg, _ | .sliceVal _ _ _, .snd :: _, _, _, _, _, hg, _
  | .resPtr _, .fst :: _, _, _, _, _, hg, _ | .resPtr _, .snd :: _, _, _, _, _, hg, _
  | .opaqueVal _ _, .fst :: _, _, _, _, _, hg, _ | .opaqueVal _ _, .snd :: _, _, _, _, _, hg, _
  | .cloVal _ _, .fst :: _, _, _, _, _, hg, _ | .cloVal _ _, .snd :: _, _, _, _, _, hg, _
  | _, .splitL _ :: _, _, _, _, _, hg, _ | _, .splitR _ :: _, _, _, _, _, hg, _ => by
    simp [getSteps] at hg

/-- Replacing a uniquely referenced buffer's contents leaves `ValTy` intact for the owner value
(no `sliceVal` can alias `a`). -/
theorem no_slice_at_unique_bufPtr {H : Heap} {cloSig : Nat → VTy × VTy × Bool}
    {a : Addr} {rc : Nat} {e : VTy} {xs xs' : List Val} :
    ∀ {rv : Val} {steps : List VStep} {τ : VTy},
      H.cells a = some ⟨rc, .buf e xs⟩ →
      getSteps rv steps = some (.bufPtr a) →
      refsInVal a rv = 1 →
      ValTy H cloSig rv τ →
      ValTy (H.setCell a (some ⟨rc, .buf e xs'⟩)) cloSig rv τ
  | rv, [], τ, hcell, hg, _, hvt => by
    simp [getSteps] at hg; subst hg
    cases hvt with
    | bufPtr hb =>
      rw [hcell] at hb; cases hb
      have hset : (H.setCell a (some ⟨rc, .buf e xs'⟩)).cells a = some ⟨rc, .buf e xs'⟩ := by simp
      exact ValTy.bufPtr hset
  | .pair x y, .fst :: s, τ, hcell, hg, hcnt, hvt => by
    cases hvt with
    | pair hx hy =>
      have hle : 1 ≤ refsInVal a x := by
        simpa [refsInVal] using getSteps_refsInVal_le x s (.bufPtr a) a hg
      simp only [refsInVal] at hcnt
      refine ValTy.pair
        (no_slice_at_unique_bufPtr hcell hg (by aomega) hx)
        (valTy_mono_refs hy (fun k rck objk hk hck => by
          have hka : k ≠ a := by intro heq; subst k; aomega
          exact ⟨rck, by simp [hka, hck]⟩))
  | .pair x y, .snd :: s, τ, hcell, hg, hcnt, hvt => by
    cases hvt with
    | pair hx hy =>
      have hle : 1 ≤ refsInVal a y := by
        simpa [refsInVal] using getSteps_refsInVal_le y s (.bufPtr a) a hg
      simp only [refsInVal] at hcnt
      refine ValTy.pair
        (valTy_mono_refs hx (fun k rck objk hk hck => by
          have hka : k ≠ a := by intro heq; subst k; aomega
          exact ⟨rck, by simp [hka, hck]⟩))
        (no_slice_at_unique_bufPtr hcell hg (by aomega) hy)
  | .int _, .fst :: _, _, _, hg, _, _ | .int _, .snd :: _, _, _, hg, _, _
  | .inl _, .fst :: _, _, _, hg, _, _ | .inl _, .snd :: _, _, _, hg, _, _
  | .inr _, .fst :: _, _, _, hg, _, _ | .inr _, .snd :: _, _, _, hg, _, _
  | .bufPtr _, .fst :: _, _, _, hg, _, _ | .bufPtr _, .snd :: _, _, _, hg, _, _
  | .sliceVal _ _ _, .fst :: _, _, _, hg, _, _ | .sliceVal _ _ _, .snd :: _, _, _, hg, _, _
  | .resPtr _, .fst :: _, _, _, hg, _, _ | .resPtr _, .snd :: _, _, _, hg, _, _
  | .opaqueVal _ _, .fst :: _, _, _, hg, _, _ | .opaqueVal _ _, .snd :: _, _, _, hg, _, _
  | .cloVal _ _, .fst :: _, _, _, hg, _, _ | .cloVal _ _, .snd :: _, _, _, hg, _, _
  | _, .splitL _ :: _, _, _, hg, _, _ | _, .splitR _ :: _, _, _, hg, _, _ => by
    simp [getSteps] at hg

/-! ## 4. Non-strict cells, allocation, and `cowBuf` preservation -/

/-- Cell `a` is non-strict: it is not `.res`, and if it is `.buf e xs` then `capOf e ≠ .strict`. -/
def NonStrictAt (H : Heap) (a : Addr) : Prop :=
  ∀ c, H.cells a = some c →
    match c.obj with
    | .res => False
    | .buf e _ => capOf e ≠ .strict

theorem nonStrictAt_of_valTy {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {v : Val} {τ : VTy}
    (hv : ValTy H cloSig v τ) (hns : capOf τ ≠ .strict) :
    ∀ a, refsInVal a v > 0 → NonStrictAt H a := by
  induction hv with
  | int _ => intro a h; simp [refsInVal] at h
  | @pair va _ _ _ _ _ ih1 ih2 =>
    obtain ⟨h1, h2⟩ := capOf_join_ne_strict hns
    intro a h; simp only [refsInVal] at h
    by_cases ha : refsInVal a va > 0
    · exact ih1 h1 a ha
    · exact ih2 h2 a (by aomega)
  | inl _ ih => exact ih (capOf_join_ne_strict hns).1
  | inr _ ih => exact ih (capOf_join_ne_strict hns).2
  | bufPtr hcell =>
    intro a h c hc
    simp only [refsInVal] at h
    split at h
    · rename_i heq; subst a; rw [hcell] at hc; cases hc
      simp [capOf] at hns
      intro hs; rw [hs] at hns; simp at hns
    · aomega
  | sliceVal hcell hns_e _ _ =>
    intro a h c hc
    simp only [refsInVal] at h
    split at h
    · rename_i heq; subst a; rw [hcell] at hc; cases hc; exact hns_e
    · aomega
  | resPtr _ => exact absurd rfl hns
  | opaqueVal hcap _ ih => exact ih (by rw [hcap]; exact hns)
  | cloVal hc _ _ ih => exact ih hc

theorem nonStrictList_of_forall {H : Heap} {xs : List Val}
    (h : ∀ x ∈ xs, ∀ a, refsInVal a x > 0 → NonStrictAt H a) :
    ∀ a, refsInList a xs > 0 → NonStrictAt H a := by
  induction xs with
  | nil => intro a ha; simp [refsInList] at ha
  | cons x rest ih =>
    intro a ha; simp only [refsInList] at ha
    by_cases hx : refsInVal a x > 0
    · exact h x List.mem_cons_self a hx
    · exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) a (by aomega)

theorem not_in_fresh_env {H : Heap} {env : Env} {maxV : Nat}
    (hOk : HeapOk H env maxV) (henvLive : ∀ x v, env x = some v → LivePtrs H v) :
    envRefs env maxV H.next = 0 := by
  apply foldl_add_eq_zero_iff.2
  refine ⟨rfl, fun x _ => ?_⟩
  cases hex : env x with
  | none => rfl
  | some v =>
    match Nat.eq_zero_or_pos (refsInVal H.next v) with
    | .inl h0 => exact h0
    | .inr hpos =>
      obtain ⟨cv, hcv⟩ := henvLive x v hex H.next hpos
      have := hOk.cells_bound H.next (Nat.le_refl _)
      rw [hcv] at this; cases this

theorem not_in_fresh_heap {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {env : Env} {maxV : Nat}
    (hOk : HeapOk H env maxV) (hTy : HeapTyped H cloSig) :
    heapRefs H H.next = 0 := by
  apply foldl_add_eq_zero_iff.2
  refine ⟨rfl, fun b _ => ?_⟩
  cases hb : H.cells b with
  | none => rfl
  | some cb =>
    cases cb with
    | mk rcb objb =>
      cases objb with
      | res => simp [refsInObj]
      | buf eb xsb =>
        match Nat.eq_zero_or_pos (refsInList H.next xsb) with
        | .inl h0 => simpa [refsInObj] using h0
        | .inr hpos =>
          obtain ⟨cf, hcf⟩ := liveList_of_heapTyped hTy hb H.next hpos
          have := hOk.cells_bound H.next (Nat.le_refl _)
          rw [hcf] at this; cases this

theorem cowBuf_preserves {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {env : Env} {maxV root : Nat} {rv rv' : Val} {steps : List VStep}
    {a a' : Addr} {H' : Heap} {rc0 : Nat} {e : VTy} {xs : List Val}
    (hOk : HeapOk H env maxV)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank)
    (henvLive : ∀ x v, env x = some v → LivePtrs H v)
    (hcell : H.cells a = some ⟨rc0, .buf e xs⟩)
    (hroot : env root = some rv)
    (hget : getSteps rv steps = some (.bufPtr a))
    (hcow : cowBuf H a = some (a', H'))
    (hset : setSteps rv steps (.bufPtr a') = some rv') :
    H'.cells a' = some ⟨1, .buf e xs⟩ ∧
    HeapOk H' (env.set root (some rv')) maxV ∧
    HeapTyped H' cloSig ∧
    (∃ rank', RankOk H' rank') ∧
    (∀ b rc obj, H.cells b = some ⟨rc, obj⟩ → ∃ rc2, H'.cells b = some ⟨rc2, obj⟩) := by
  by_cases hrc1 : rc0 = 1
  · subst rc0
    simp only [cowBuf, hcell, beq_self_eq_true, ite_true, Option.some.injEq,
      Prod.mk.injEq] at hcow
    obtain ⟨rfl, rfl⟩ := hcow
    have hrv : rv' = rv := by
      rw [setSteps_getSteps_self rv steps (.bufPtr a) hget] at hset
      exact (Option.some.inj hset).symm
    rw [hrv]
    have henv : env.set root (some rv) = env := by
      funext z; by_cases hz : z = root <;> simp [Env.set, hz, hroot]
    rw [henv]
    exact ⟨hcell, hOk, hTy, ⟨rank, hRank⟩, fun b rcb objb hb => ⟨rcb, hb⟩⟩
  · have hrc_pos : rc0 > 0 := (hOk.rc_exact a ⟨rc0, .buf e xs⟩ hcell).1
    have hrc_ge2 : rc0 ≥ 2 := by aomega
    have hbeqf : (rc0 == 1) = false := by
      cases hb : (rc0 == 1)
      · rfl
      · have := eq_of_beq hb; aomega
    have hns_e : capOf e ≠ .strict := fun hs =>
      hrc1 (hOk.strict_buf_unique a rc0 e xs hcell hs)
    simp only [cowBuf, hcell, hbeqf, Bool.false_eq_true, ite_false, Option.some.injEq] at hcow
    let H1 := H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)
    let H2 := incList H1 xs
    have hcow_eq : (H2.next, ⟨fun b => if b = H2.next then some ⟨1, .buf e xs⟩ else H2.cells b,
        H2.next + 1⟩) = (a', H') := by
      simpa [H1, H2, allocObj] using hcow
    have hH2_next : H2.next = H.next := by rw [incList_next]; rfl
    have ha' : a' = H.next := by
      have := congrArg Prod.fst hcow_eq; rw [hH2_next] at this; exact this.symm
    have hH'_def : H' = ⟨fun b => if b = H.next then some ⟨1, .buf e xs⟩ else H2.cells b,
        H.next + 1⟩ := by
      have := congrArg Prod.snd hcow_eq; rw [hH2_next] at this; exact this.symm
    have hobj1 : ∀ k rck objk, H.cells k = some ⟨rck, objk⟩ →
        ∃ rck', H1.cells k = some ⟨rck', objk⟩ := by
      intro k rck objk hk
      by_cases hka : k = a
      · subst k; rw [hcell] at hk; cases hk; exact ⟨rc0 - 1, by simp [H1]⟩
      · exact ⟨rck, by simp [H1, hka, hk]⟩
    have hH1_ty : HeapTyped H1 cloSig := by
      intro b rcb eb xsb hb x hx
      by_cases hba : b = a
      · subst b
        simp only [H1, Heap.setCell_self, Option.some.injEq, HCell.mk.injEq,
          HObj.buf.injEq] at hb
        obtain ⟨-, rfl, rfl⟩ := hb
        exact valTy_mono_obj (hTy a rc0 e xs hcell x hx) hobj1
      · simp only [H1, Heap.setCell_ne _ _ hba] at hb
        exact valTy_mono_obj (hTy b rcb eb xsb hb x hx) hobj1
    have hH1_rank : RankOk H1 rank := by
      intro b rcb eb xsb hb k hk
      by_cases hba : b = a
      · subst b
        simp only [H1, Heap.setCell_self, Option.some.injEq, HCell.mk.injEq,
          HObj.buf.injEq] at hb
        obtain ⟨-, rfl, rfl⟩ := hb
        exact hRank a rc0 e xs hcell k hk
      · simp only [H1, Heap.setCell_ne _ _ hba] at hb
        exact hRank b rcb eb xsb hb k hk
    have hinc := incList_preserves (H := H1) (xs := xs) hH1_ty hH1_rank
    have hobj_all : ∀ b rcb objb, H.cells b = some ⟨rcb, objb⟩ →
        ∃ rc2, H'.cells b = some ⟨rc2, objb⟩ := by
      intro b rcb objb hb
      have hbm : b < H.next := hOk.cell_lt hb
      obtain ⟨rc1, h1'⟩ := hobj1 b rcb objb hb
      refine ⟨rc1 + refsInList b xs, ?_⟩
      rw [hH'_def]; dsimp only
      simp [show b ≠ H.next by aomega, H2, hinc.2.2.2.2.2.1 b rc1 objb h1']
    have hrm : root < maxV := hOk.env_lt hroot
    have ham : a < H.next := hOk.cell_lt hcell
    have hxs_live : LiveList H xs := liveList_of_heapTyped hTy hcell
    have hxs_lt : ∀ k, refsInList k xs > 0 → k < H.next := fun k hk => by
      obtain ⟨ck, hck⟩ := hxs_live k hk
      exact hOk.cell_lt hck
    have hxs_ns : ∀ k, refsInList k xs > 0 → NonStrictAt H k :=
      nonStrictList_of_forall (fun x hx => nonStrictAt_of_valTy (hTy a rc0 e xs hcell x hx) hns_e)
    have hnot_in_xs : refsInList a xs = 0 := by
      match Nat.eq_zero_or_pos (refsInList a xs) with
      | .inl h0 => exact h0
      | .inr hpos => have := hRank a rc0 e xs hcell a hpos; aomega
    have hnot_fresh_env := not_in_fresh_env hOk henvLive
    have hnot_fresh_heap := not_in_fresh_heap hOk hTy
    have hheapRefs_H' : ∀ b, heapRefs H' b = heapRefs H b + refsInList b xs := by
      intro b
      have h1 : heapRefs H2 b = heapRefs H b := by
        rw [hinc.2.2.2.1 b]
        exact heapRefs_setCell_obj_same H b a rc0 (rc0 - 1) (.buf e xs) hcell
      unfold heapRefs
      rw [hH'_def]; dsimp only
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      have hpre : (List.range H.next).foldl
          (fun acc k => acc + match (if k = H.next then some ⟨1, .buf e xs⟩ else H2.cells k) with
            | some c => refsInObj b c.obj | none => 0) 0 =
          (List.range H.next).foldl
            (fun acc k => acc + match H2.cells k with | some c => refsInObj b c.obj | none => 0) 0 :=
        foldl_congr_mem 0 (fun k hk => by simp [Nat.ne_of_lt (List.mem_range.1 hk)])
      change (List.range H.next).foldl
          (fun acc k => acc + match (if k = H.next then some ⟨1, .buf e xs⟩ else H2.cells k) with
            | some c => refsInObj b c.obj | none => 0) 0 + _ = _
      rw [hpre]
      have h2eq : (List.range H.next).foldl
          (fun acc k => acc + match H2.cells k with | some c => refsInObj b c.obj | none => 0) 0 =
          heapRefs H2 b := by
        exact congrArg (fun n => (List.range n).foldl
          (fun acc k => acc + match H2.cells k with | some c => refsInObj b c.obj | none => 0) 0) hH2_next.symm
      rw [h2eq, h1]; simp [refsInObj]; rfl
    have hrv_eq : ∀ b, refsInVal b rv' + (if a = b then 1 else 0) =
        refsInVal b rv + (if H.next = b then 1 else 0) := fun b => by
      have := setSteps_refsInVal_eq rv steps (.bufPtr a) (.bufPtr a') rv' b hget hset
      simpa [refsInVal, ha'] using this
    have henv_eq : ∀ b, envRefs (env.set root (some rv')) maxV b + (if a = b then 1 else 0) =
        envRefs env maxV b + (if H.next = b then 1 else 0) := fun b => by
      have h1 := envRefs_set_eq env hrm (some rv) (some rv') hroot b
      have h2 := hrv_eq b
      simp only at h1; aomega
    refine ⟨by rw [hH'_def, ha']; simp, ?_, ?_, ?_, hobj_all⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro b hb
        rw [hH'_def] at hb ⊢
        dsimp only at hb ⊢
        have hbne : b ≠ H.next := by aomega
        have hnone1 : H1.cells b = none := by
          have hba : b ≠ a := by aomega
          simp [H1, hba, hOk.cells_bound b (by aomega)]
        have hnone2 : H2.cells b = none := hinc.2.2.2.2.2.2 b hnone1
        simp [hbne, hnone2]
      · intro x hx
        have hxne : x ≠ root := by aomega
        rw [Env.set_ne _ _ hxne]
        exact hOk.env_bound x hx
      · intro b cell hb
        rw [hH'_def] at hb; dsimp only at hb
        by_cases hbn : b = H.next
        · subst b; simp at hb; subst hb
          have hlive := henv_eq H.next
          have hnot_a : a ≠ H.next := by aomega
          have hfresh_xs : refsInList H.next xs = 0 := by
            match Nat.eq_zero_or_pos (refsInList H.next xs) with
            | .inl h0 => exact h0
            | .inr hpos => have := hxs_lt H.next hpos; aomega
          refine ⟨by aomega, ?_⟩
          unfold liveRefs
          rw [hheapRefs_H' H.next, hnot_fresh_heap, hfresh_xs]
          simp [hnot_a, hnot_fresh_env] at hlive ⊢
          aomega
        · simp [hbn] at hb
          cases hH1c : H1.cells b with
          | none =>
            have := hinc.2.2.2.2.2.2 b hH1c
            rw [this] at hb; cases hb
          | some c1 =>
            cases c1 with
            | mk rc1 obj1 =>
              have h2 := hinc.2.2.2.2.2.1 b rc1 obj1 hH1c
              rw [h2] at hb; cases hb
              by_cases hba : b = a
              · subst b
                simp only [H1, Heap.setCell_self, Option.some.injEq, HCell.mk.injEq] at hH1c
                obtain ⟨rfl, rfl⟩ := hH1c
                have hok_a := (hOk.rc_exact a ⟨rc0, .buf e xs⟩ hcell).2
                unfold liveRefs at hok_a ⊢
                have heq_a := henv_eq a
                have hr_a := hheapRefs_H' a
                have hne_na : H.next ≠ a := by aomega
                simp [hne_na] at heq_a
                rw [hnot_in_xs] at hr_a ⊢
                aomega
              · simp only [H1, Heap.setCell_ne _ _ hba] at hH1c
                have hok_b := hOk.rc_exact b ⟨rc1, obj1⟩ hH1c
                unfold liveRefs at hok_b ⊢
                have heq_b := henv_eq b
                have hr_b := hheapRefs_H' b
                have hne_ab : a ≠ b := Ne.symm hba
                have hne_nb : H.next ≠ b := Ne.symm hbn
                simp [hne_ab, hne_nb] at heq_b
                aomega
      · intro b cell hb hres
        rw [hH'_def] at hb; dsimp only at hb
        by_cases hbn : b = H.next
        · subst b; simp at hb; subst hb; cases hres
        · simp [hbn] at hb
          cases hH1c : H1.cells b with
          | none =>
            have := hinc.2.2.2.2.2.2 b hH1c
            rw [this] at hb; cases hb
          | some c1 =>
            cases c1 with
            | mk rc1 obj1 =>
              have h2 := hinc.2.2.2.2.2.1 b rc1 obj1 hH1c
              rw [h2] at hb; cases hb
              by_cases hba : b = a
              · subst b
                simp only [H1, Heap.setCell_self, Option.some.injEq, HCell.mk.injEq] at hH1c
                obtain ⟨_, rfl⟩ := hH1c; cases hres
              · simp only [H1, Heap.setCell_ne _ _ hba] at hH1c
                have hrc1_eq : rc1 = 1 := hOk.res_unique b ⟨rc1, obj1⟩ hH1c hres
                have hzero_xs : refsInList b xs = 0 := by
                  match Nat.eq_zero_or_pos (refsInList b xs) with
                  | .inl h0 => exact h0
                  | .inr hpos =>
                    have hnot := hxs_ns b hpos ⟨rc1, obj1⟩ hH1c
                    cases hres
                    exact False.elim hnot
                simp [hrc1_eq, hzero_xs]
      · intro b rcb eb xsb hb hse
        rw [hH'_def] at hb; dsimp only at hb
        by_cases hbn : b = H.next
        · subst b; simp at hb; obtain ⟨rfl, rfl, rfl⟩ := hb; rfl
        · simp [hbn] at hb
          cases hH1c : H1.cells b with
          | none =>
            have := hinc.2.2.2.2.2.2 b hH1c
            rw [this] at hb; cases hb
          | some c1 =>
            cases c1 with
            | mk rc1 obj1 =>
              have h2 := hinc.2.2.2.2.2.1 b rc1 obj1 hH1c
              rw [h2] at hb; cases hb
              by_cases hba : b = a
              · subst b
                simp only [H1, Heap.setCell_self, Option.some.injEq, HCell.mk.injEq] at hH1c
                obtain ⟨-, hobj⟩ := hH1c
                cases hobj
                exact absurd hse hns_e
              · simp only [H1, Heap.setCell_ne _ _ hba] at hH1c
                have hrc1_eq := hOk.strict_buf_unique b rc1 eb xsb hH1c hse
                have hzero_xs : refsInList b xs = 0 := by
                  match Nat.eq_zero_or_pos (refsInList b xs) with
                  | .inl h0 => exact h0
                  | .inr hpos =>
                    have := hxs_ns b hpos ⟨rc1, .buf eb xsb⟩ hH1c
                    exact absurd hse this
                simp [hrc1_eq, hzero_xs]
    · intro b rcb eb xsb hb x hx
      rw [hH'_def] at hb; dsimp only at hb
      by_cases hbn : b = H.next
      · subst b; simp at hb
        obtain ⟨-, rfl, rfl⟩ := hb
        exact valTy_mono_obj (hTy a rc0 e xs hcell x hx) hobj_all
      · simp [hbn] at hb
        exact valTy_mono_obj (hinc.2.1 b rcb eb xsb hb x hx) (fun k rck objk hk => by
          have hkm : k < H.next := by
            rcases Nat.lt_or_ge k H.next with h | h
            · exact h
            · have := hinc.2.2.2.2.2.2 k (by
                have hka : k ≠ a := by aomega
                simp [H1, hka, hOk.cells_bound k h])
              rw [hk] at this; cases this
          exact ⟨rck, by rw [hH'_def]; dsimp only; simp [show k ≠ H.next by aomega]; exact hk⟩)
    · refine ⟨fun b => if b = H.next then rank a else rank b, ?_⟩
      intro b rcb eb xsb hb k hk
      rw [hH'_def] at hb; dsimp only at hb
      by_cases hbn : b = H.next
      · subst b; simp at hb
        obtain ⟨-, rfl, rfl⟩ := hb
        have hlt := hRank a rc0 e xs hcell k hk
        have hk_lt := hxs_lt k hk
        simp [show k ≠ H.next by aomega, hlt]
      · simp [hbn] at hb
        have hlt := hinc.2.2.1 b rcb eb xsb hb k hk
        have hk_lt : k < H.next := by
          cases hH1b : H1.cells b with
          | none =>
            have := hinc.2.2.2.2.2.2 b hH1b; rw [this] at hb; cases hb
          | some c1 =>
            cases c1 with
            | mk rc1 obj1 =>
              have h2 := hinc.2.2.2.2.2.1 b rc1 obj1 hH1b
              rw [h2] at hb; cases hb
              obtain ⟨ck, hck⟩ := liveList_of_heapTyped hH1_ty hH1b k hk
              rcases Nat.lt_or_ge k H.next with h | h
              · exact h
              · have hka : k ≠ a := by aomega
                simp [H1, hka, hOk.cells_bound k h] at hck
        simp [hbn, show k ≠ H.next by aomega, hlt]

theorem allocObj_preserves {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {env : Env} {maxV x : Nat} {obj : HObj} {v : Val}
    (hOk : HeapOk H env maxV)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank)
    (henvLive : ∀ y vy, env y = some vy → LivePtrs H vy)
    (hx_none : env x = none)
    (hxm : x < maxV)
    (hobj_empty : ∀ a, refsInObj a obj = 0)
    (hv_eq : ∀ a, refsInVal a v = if a = H.next then 1 else 0)
    (hobj_ty : match obj with | .buf _ xs => xs = [] | .res => True) :
    let (a, H') := allocObj H obj
    a = H.next ∧
    H'.next = H.next + 1 ∧
    H'.cells a = some ⟨1, obj⟩ ∧
    HeapOk H' (env.set x (some v)) maxV ∧
    HeapTyped H' cloSig ∧
    RankOk H' rank ∧
    (∀ b rc objb, H.cells b = some ⟨rc, objb⟩ → H'.cells b = some ⟨rc, objb⟩) := by
  let a := H.next
  let H' : Heap := ⟨fun b => if b = a then some ⟨1, obj⟩ else H.cells b, a + 1⟩
  have hkeep : ∀ b rc objb, H.cells b = some ⟨rc, objb⟩ → H'.cells b = some ⟨rc, objb⟩ := by
    intro b rc objb hb
    have hbm : b < H.next := hOk.cell_lt hb
    show (if b = H.next then some ⟨1, obj⟩ else H.cells b) = some ⟨rc, objb⟩
    simp [Nat.ne_of_lt hbm, hb]
  have hkeep_ex : ∀ b rc objb, H.cells b = some ⟨rc, objb⟩ → ∃ rc', H'.cells b = some ⟨rc', objb⟩ :=
    fun b rc objb hb => ⟨rc, hkeep b rc objb hb⟩
  have hhr : ∀ b, heapRefs H' b = heapRefs H b := by
    intro b
    unfold heapRefs
    have hstep : (List.range (H.next + 1)).foldl
        (fun acc k => acc + match H'.cells k with | some c => refsInObj b c.obj | none => 0) 0 =
        (List.range H.next).foldl
          (fun acc k => acc + match H'.cells k with | some c => refsInObj b c.obj | none => 0) 0 +
        (match H'.cells H.next with | some c => refsInObj b c.obj | none => 0) := by
      rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]
    change (List.range (H.next + 1)).foldl
        (fun acc k => acc + match H'.cells k with | some c => refsInObj b c.obj | none => 0) 0 = _
    rw [hstep]
    have hpre : (List.range H.next).foldl
        (fun acc k => acc + match H'.cells k with | some c => refsInObj b c.obj | none => 0) 0 =
        (List.range H.next).foldl
          (fun acc k => acc + match H.cells k with | some c => refsInObj b c.obj | none => 0) 0 :=
      foldl_congr_mem 0 (fun k hk => by
        show (match (if k = H.next then some ⟨1, obj⟩ else H.cells k) with | some c => refsInObj b c.obj | none => 0) = _
        simp [Nat.ne_of_lt (List.mem_range.1 hk)])
    change (List.range H.next).foldl
        (fun acc k => acc + match H'.cells k with | some c => refsInObj b c.obj | none => 0) 0 + _ = _
    rw [hpre]
    have hlast : H'.cells H.next = some ⟨1, obj⟩ := by simp [H', a]
    rw [hlast]; simp [hobj_empty b]; rfl
  have hnf_env := not_in_fresh_env hOk henvLive
  have hnf_heap := not_in_fresh_heap hOk hTy
  refine ⟨rfl, rfl, by simp, ?_, ?_, ?_, hkeep⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      show (if b = H.next then some ⟨1, obj⟩ else H.cells b) = none
      have hne : b ≠ H.next := by aomega
      simp [hne, hOk.cells_bound b (by aomega)]
    · intro y hy
      rw [Env.set_ne _ _ (by aomega)]; exact hOk.env_bound y hy
    · intro b cell hb
      have henv_eq := envRefs_set_eq env hxm none (some v) hx_none b
      simp only [hv_eq b] at henv_eq
      by_cases hba : b = H.next
      · subst b; simp at hb; subst hb
        refine ⟨by aomega, ?_⟩
        unfold liveRefs; rw [hhr, hnf_heap]; simp at henv_eq; aomega
      · show _ ∧ _; simp [hba] at hb
        have hok := hOk.rc_exact b cell hb
        refine ⟨hok.1, ?_⟩
        unfold liveRefs at hok ⊢; rw [hhr]; simp [hba] at henv_eq; aomega
    · intro b cell hb hres
      by_cases hba : b = H.next
      · subst b; simp at hb; subst hb; rfl
      · simp [hba] at hb; exact hOk.res_unique b cell hb hres
    · intro b rc e xs hb hse
      by_cases hba : b = H.next
      · subst b; simp at hb; exact hb.1.symm
      · simp [hba] at hb; exact hOk.strict_buf_unique b rc e xs hb hse
  · intro b rc e xs hb y hy
    by_cases hba : b = H.next
    · subst b; simp at hb; obtain ⟨-, hobj_eq⟩ := hb
      cases obj with
      | res => cases hobj_eq
      | buf e0 xs0 => cases hobj_eq; simp at hobj_ty; subst hobj_ty; cases hy
    · simp [hba] at hb; exact valTy_mono_obj (hTy b rc e xs hb y hy) hkeep_ex
  · intro b rc e xs hb k hk
    by_cases hba : b = H.next
    · subst b; simp at hb; obtain ⟨-, hobj_eq⟩ := hb
      cases obj with
      | res => cases hobj_eq
      | buf e0 xs0 => cases hobj_eq; simp at hobj_ty; subst hobj_ty; simp [refsInList] at hk
    · simp [hba] at hb; exact hRank b rc e xs hb k hk

/-! ## 5. Releasing (`decAddr` / `decVal` / `decList`) -/

/-- Reference-counting invariant with an explicit pool `extra` of pointers pending release. -/
structure HeapExcess (H : Heap) (env : Env) (maxV : Nat) (extra : Addr → Nat) : Prop where
  cells_bound : ∀ a, a ≥ H.next → H.cells a = none
  env_bound : ∀ x, x ≥ maxV → env x = none
  rc_exact : ∀ a cell, H.cells a = some cell → cell.rc > 0 ∧ cell.rc = liveRefs H env maxV a + extra a
  res_unique : ∀ a cell, H.cells a = some cell → cell.obj = .res → cell.rc = 1
  strict_buf_unique : ∀ a rc e xs, H.cells a = some ⟨rc, .buf e xs⟩ → capOf e = .strict → rc = 1

theorem HeapExcess.env_lt {H : Heap} {env : Env} {maxV : Nat} {extra : Addr → Nat}
    {x : Var} {v : Val} (hEx : HeapExcess H env maxV extra) (hx : env x = some v) : x < maxV := by
  rcases Nat.lt_or_ge x maxV with h | h
  · exact h
  · have := hEx.env_bound x h; rw [hx] at this; cases this

theorem HeapExcess.cell_lt {H : Heap} {env : Env} {maxV : Nat} {extra : Addr → Nat}
    {a : Addr} {c : HCell} (hEx : HeapExcess H env maxV extra) (ha : H.cells a = some c) :
    a < H.next := by
  rcases Nat.lt_or_ge a H.next with h | h
  · exact h
  · have := hEx.cells_bound a h; rw [ha] at this; cases this

theorem heapOk_of_heapExcess_zero {H : Heap} {env : Env} {maxV : Nat}
    (h : HeapExcess H env maxV (fun _ => 0)) : HeapOk H env maxV :=
  ⟨h.cells_bound, h.env_bound, fun a c hc => by
    have := h.rc_exact a c hc; aomega, h.res_unique, h.strict_buf_unique⟩

/-- Postcondition of `decAddr` / `decVal` / `decList`: every freed cell has `liveRefs = 0`,
every cell with `extra k > 0` survives with the same object, and every `.res` cell is untouched. -/
structure DPost (H H' : Heap) (cloSig : Nat → VTy × VTy × Bool) (rank : Addr → Nat)
    (env : Env) (maxV : Nat) (extra : Addr → Nat) : Prop where
  next_eq : H'.next = H.next
  excess : HeapExcess H' env maxV extra
  typed : HeapTyped H' cloSig
  rank_ok : RankOk H' rank
  none_mono : ∀ k, H.cells k = none → H'.cells k = none
  obj_sub : ∀ k rc obj, H'.cells k = some ⟨rc, obj⟩ → ∃ rc0, H.cells k = some ⟨rc0, obj⟩
  freed_zero : ∀ k, H'.cells k = none → liveRefs H' env maxV k = 0
  extra_keep : ∀ k rc obj, H.cells k = some ⟨rc, obj⟩ → extra k > 0 → ∃ rc', H'.cells k = some ⟨rc', obj⟩
  res_keep : ∀ k rc, H.cells k = some ⟨rc, .res⟩ → H'.cells k = some ⟨rc, .res⟩

theorem dpost_trans {H H₁ H₂ : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {env : Env} {maxV : Nat} {e₁ e₂ : Addr → Nat}
    (h1 : DPost H H₁ cloSig rank env maxV e₁)
    (h2 : DPost H₁ H₂ cloSig rank env maxV e₂)
    (hle : ∀ k, e₂ k ≤ e₁ k) :
    DPost H H₂ cloSig rank env maxV e₂ :=
  { next_eq := h2.next_eq.trans h1.next_eq
    excess := h2.excess
    typed := h2.typed
    rank_ok := h2.rank_ok
    none_mono := fun k hk => h2.none_mono k (h1.none_mono k hk)
    obj_sub := fun k rc obj hk => by
      obtain ⟨rc1, h1k⟩ := h2.obj_sub k rc obj hk
      exact h1.obj_sub k rc1 obj h1k
    freed_zero := h2.freed_zero
    extra_keep := fun k rc obj hk hpos => by
      have h1pos : e₁ k > 0 := Nat.lt_of_lt_of_le hpos (hle k)
      obtain ⟨rc1, h1k⟩ := h1.extra_keep k rc obj hk h1pos
      exact h2.extra_keep k rc1 obj h1k hpos
    res_keep := fun k rc hk => h2.res_keep k rc (h1.res_keep k rc hk) }

theorem dpost_nonStrict_mono {H H' : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {env : Env} {maxV : Nat} {extra : Addr → Nat}
    (hp : DPost H H' cloSig rank env maxV extra) {k : Addr}
    (hns : NonStrictAt H k) : NonStrictAt H' k := by
  intro c hc
  cases c with
  | mk rc obj =>
    obtain ⟨rc0, h0⟩ := hp.obj_sub k rc obj hc
    exact hns ⟨rc0, obj⟩ h0

theorem dpost_valTy_of_env {H H' : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {env : Env} {maxV : Nat} {extra : Addr → Nat}
    (hp : DPost H H' cloSig rank env maxV extra)
    {x : Var} {v : Val} {τ : VTy} (hx : env x = some v) (hv : ValTy H cloSig v τ) :
    ValTy H' cloSig v τ := by
  refine valTy_mono_refs hv (fun k rck objk hk hck => ?_)
  cases hk' : H'.cells k with
  | none =>
    have hzero := hp.freed_zero k hk'
    have hxm : x < maxV := hp.excess.env_lt hx
    have hle := refsInVal_le_envRefs hxm hx (a := k)
    unfold liveRefs at hzero; aomega
  | some ck' =>
    cases ck' with
    | mk rck' objk' =>
      obtain ⟨rc0, h0⟩ := hp.obj_sub k rck' objk' hk'
      rw [hck] at h0
      simp only [Option.some.injEq, HCell.mk.injEq] at h0
      exact ⟨rck', by rw [h0.2]⟩

/-- Target-only fuel sufficiency makes freeing a buffer of rank `r` call `decList` at `r - 1`. -/
private theorem dec_all (fuel : Nat) :
    (∀ {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
        {env : Env} {maxV : Nat} {extra : Addr → Nat} {a : Addr},
        rank a < fuel →
        (∀ b, H.cells b = none → liveRefs H env maxV b = 0) →
        HeapExcess H env maxV (fun k => extra k + (if a = k then 1 else 0)) →
        HeapTyped H cloSig →
        RankOk H rank →
        NonStrictAt H a →
        (∃ c, H.cells a = some c) →
        DPost H (decAddr fuel H a) cloSig rank env maxV extra) ∧
    (∀ {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
        {env : Env} {maxV : Nat} {extra : Addr → Nat} {v : Val},
        (∀ b, refsInVal b v > 0 → rank b < fuel) →
        (∀ b, H.cells b = none → liveRefs H env maxV b = 0) →
        HeapExcess H env maxV (fun k => extra k + refsInVal k v) →
        HeapTyped H cloSig →
        RankOk H rank →
        (∀ b, refsInVal b v > 0 → NonStrictAt H b) →
        LivePtrs H v →
        DPost H (decVal fuel H v) cloSig rank env maxV extra) ∧
    (∀ {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
        {env : Env} {maxV : Nat} {extra : Addr → Nat} {xs : List Val},
        (∀ b, refsInList b xs > 0 → rank b < fuel) →
        (∀ b, H.cells b = none → liveRefs H env maxV b = 0) →
        HeapExcess H env maxV (fun k => extra k + refsInList k xs) →
        HeapTyped H cloSig →
        RankOk H rank →
        (∀ b, refsInList b xs > 0 → NonStrictAt H b) →
        LiveList H xs →
        DPost H (decList fuel H xs) cloSig rank env maxV extra) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ hfuel; aomega
    · intro H _ _ env maxV extra v hfuel hnl hEx hTy hRank _ _
      have hv0 : ∀ a, refsInVal a v = 0 := fun a => by
        match Nat.eq_zero_or_pos (refsInVal a v) with
        | .inl h0 => exact h0
        | .inr hpos => have := hfuel a hpos; aomega
      rw [plain_decVal_eq hv0]
      exact
        { next_eq := rfl
          excess := ⟨hEx.cells_bound, hEx.env_bound, fun a c hc => by
            have := hEx.rc_exact a c hc; simp [hv0] at this; exact this,
            hEx.res_unique, hEx.strict_buf_unique⟩
          typed := hTy
          rank_ok := hRank
          none_mono := fun _ h => h
          obj_sub := fun _ rc obj h => ⟨rc, h⟩
          freed_zero := hnl
          extra_keep := fun _ rc _ h _ => ⟨rc, h⟩
          res_keep := fun _ _ h => h }
    · intro H _ _ env maxV extra xs hfuel hnl hEx hTy hRank _ _
      have hxs0 : ∀ a, refsInList a xs = 0 := fun a => by
        match Nat.eq_zero_or_pos (refsInList a xs) with
        | .inl h0 => exact h0
        | .inr hpos => have := hfuel a hpos; aomega
      have hdec_eq : ∀ ys, (∀ a, refsInList a ys = 0) → decList 0 H ys = H := by
        intro ys
        induction ys with
        | nil => intro _; simp [decList]
        | cons x rest ihys =>
          intro hys0
          simp only [decList]
          have hx0 : ∀ a, refsInVal a x = 0 := fun a => by
            have := hys0 a; simp [refsInList] at this; aomega
          rw [plain_decVal_eq hx0]
          exact ihys (fun a => by have := hys0 a; simp [refsInList] at this; aomega)
      rw [hdec_eq xs hxs0]
      exact
        { next_eq := rfl
          excess := ⟨hEx.cells_bound, hEx.env_bound, fun a c hc => by
            have := hEx.rc_exact a c hc; simp [hxs0] at this; exact this,
            hEx.res_unique, hEx.strict_buf_unique⟩
          typed := hTy
          rank_ok := hRank
          none_mono := fun _ h => h
          obj_sub := fun _ rc obj h => ⟨rc, h⟩
          freed_zero := hnl
          extra_keep := fun _ rc _ h _ => ⟨rc, h⟩
          res_keep := fun _ _ h => h }
  | succ fuel ih =>
    have hAddr : ∀ {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
        {env : Env} {maxV : Nat} {extra : Addr → Nat} {a : Addr},
        rank a < fuel + 1 →
        (∀ b, H.cells b = none → liveRefs H env maxV b = 0) →
        HeapExcess H env maxV (fun k => extra k + (if a = k then 1 else 0)) →
        HeapTyped H cloSig →
        RankOk H rank →
        NonStrictAt H a →
        (∃ c, H.cells a = some c) →
        DPost H (decAddr (fuel + 1) H a) cloSig rank env maxV extra := by
      intro H cloSig rank env maxV extra a hfuel hnl hEx hTy hRank hns ⟨⟨rc, obj⟩, hca⟩
      have ham : a < H.next := hEx.cell_lt hca
      have hrc_eq : rc = liveRefs H env maxV a + (extra a + 1) := by
        simpa using (hEx.rc_exact a ⟨rc, obj⟩ hca).2
      have hnr : obj ≠ .res := by
        have := hns ⟨rc, obj⟩ hca
        cases obj <;> simp at this ⊢
      have hns_buf : ∀ e xs, obj = .buf e xs → capOf e ≠ .strict := fun e xs heq => by
        have := hns ⟨rc, obj⟩ hca; rw [heq] at this; exact this
      by_cases hrc_gt : rc > 1
      · have hnl' : ¬ rc ≤ 1 := by aomega
        simp only [decAddr, hca, hnl', ite_false]
        have hobj_same : ∀ k rck objk, H.cells k = some ⟨rck, objk⟩ →
            ∃ rck', (H.setCell a (some ⟨rc - 1, obj⟩)).cells k = some ⟨rck', objk⟩ := by
          intro k rck objk hk
          by_cases hka : k = a
          · subst k; rw [hca] at hk; cases hk; exact ⟨rc - 1, by simp⟩
          · exact ⟨rck, by simp [hka, hk]⟩
        have hhr : ∀ k, heapRefs (H.setCell a (some ⟨rc - 1, obj⟩)) k = heapRefs H k :=
          fun k => heapRefs_setCell_obj_same H k a rc (rc - 1) obj hca
        refine
          { next_eq := rfl
            excess := ⟨fun k hk => by
                have hka : k ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ham hk)
                simp [hka, hEx.cells_bound k hk],
              hEx.env_bound,
              fun k ck hk => by
                by_cases hka : k = a
                · subst k; simp at hk; subst hk; refine ⟨by aomega, ?_⟩
                  change rc - 1 = liveRefs (H.setCell a (some ⟨rc - 1, obj⟩)) env maxV a + extra a
                  unfold liveRefs at hrc_eq ⊢; rw [hhr a]; aomega
                · simp [hka] at hk
                  have := hEx.rc_exact k ck hk
                  refine ⟨this.1, ?_⟩
                  unfold liveRefs at this ⊢; rw [hhr k]; simp [Ne.symm hka] at this; aomega,
              fun k ck hk hres => by
                by_cases hka : k = a
                · subst k; simp at hk; subst hk; exact absurd hres hnr
                · simp [hka] at hk; exact hEx.res_unique k ck hk hres,
              fun k rck ek xsk hk hse => by
                by_cases hka : k = a
                · subst k; simp at hk; obtain ⟨-, hobj⟩ := hk
                  exact absurd hse (hns_buf ek xsk hobj)
                · simp [hka] at hk; exact hEx.strict_buf_unique k rck ek xsk hk hse⟩
            typed := fun k rck ek xsk hk x hx => by
              by_cases hka : k = a
              · subst k; simp at hk; obtain ⟨-, rfl, rfl⟩ := hk
                exact valTy_mono_obj (hTy a rc ek xsk hca x hx) hobj_same
              · simp [hka] at hk
                exact valTy_mono_obj (hTy k rck ek xsk hk x hx) hobj_same
            rank_ok := fun k rck ek xsk hk b hb => by
              by_cases hka : k = a
              · subst k; simp at hk; obtain ⟨-, rfl, rfl⟩ := hk
                exact hRank a rc ek xsk hca b hb
              · simp [hka] at hk
                exact hRank k rck ek xsk hk b hb
            none_mono := fun k hk => by
              have hka : k ≠ a := by intro heq; subst k; rw [hca] at hk; cases hk
              simp [hka, hk]
            obj_sub := fun k rck objk hk => by
              by_cases hka : k = a
              · subst k; simp at hk; obtain ⟨-, rfl⟩ := hk; exact ⟨rc, hca⟩
              · simp [hka] at hk; exact ⟨rck, hk⟩
            freed_zero := fun k hk => by
              have hka : k ≠ a := by intro heq; subst k; simp at hk
              simp [hka] at hk
              have := hnl k hk
              unfold liveRefs at this ⊢; rw [hhr k]; exact this
            extra_keep := fun k rck objk hk _ => hobj_same k rck objk hk
            res_keep := fun k rck hk => by
              have hka : k ≠ a := by intro heq; subst k; rw [hca] at hk; cases hk; exact hnr rfl
              simp [hka, hk] }
      · have hrc_pos : rc > 0 := (hEx.rc_exact a ⟨rc, obj⟩ hca).1
        have hrc1 : rc = 1 := by aomega
        rw [hrc1] at hca hrc_eq hrc_pos
        have hle : (1 : Nat) ≤ 1 := Nat.le_refl 1
        have hlive0 : liveRefs H env maxV a = 0 := by aomega
        have hextra_a0 : extra a = 0 := by aomega
        cases obj with
        | res => exact absurd rfl hnr
        | buf e xs =>
          have hns_e : capOf e ≠ .strict := hns ⟨1, .buf e xs⟩ hca
          simp only [decAddr, hca, hle, ite_true]
          let H1 := H.setCell a none
          have hhr1 : ∀ k, heapRefs H1 k + refsInList k xs = heapRefs H k :=
            fun k => heapRefs_setCell_none ham hca k
          have hno_self : refsInList a xs = 0 := by
            match Nat.eq_zero_or_pos (refsInList a xs) with
            | .inl h0 => exact h0
            | .inr hpos => have := hRank a 1 e xs hca a hpos; aomega
          have hnl1 : ∀ b, H1.cells b = none → liveRefs H1 env maxV b = 0 := by
            intro b hb
            by_cases hba : b = a
            · subst b; have hh := hhr1 a; unfold liveRefs at hlive0 ⊢; aomega
            · simp [H1, hba] at hb
              have h0 := hnl b hb; have hh := hhr1 b
              unfold liveRefs at h0 ⊢; aomega
          have hEx1 : HeapExcess H1 env maxV (fun k => extra k + refsInList k xs) := by
            refine ⟨fun k hk => by
              have hka : k ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ham hk)
              simp [H1, hka, hEx.cells_bound k hk], hEx.env_bound, ?_, ?_, ?_⟩
            · intro k ck hk
              have hka : k ≠ a := by intro heq; subst k; simp [H1] at hk
              simp [H1, hka] at hk
              have := hEx.rc_exact k ck hk
              simp [Ne.symm hka] at this
              have hh := hhr1 k
              refine ⟨this.1, ?_⟩
              unfold liveRefs at this ⊢; aomega
            · intro k ck hk hres
              have hka : k ≠ a := by intro heq; subst k; simp [H1] at hk
              simp [H1, hka] at hk
              exact hEx.res_unique k ck hk hres
            · intro k rck ek xsk hk hse
              have hka : k ≠ a := by intro heq; subst k; simp [H1] at hk
              simp [H1, hka] at hk
              exact hEx.strict_buf_unique k rck ek xsk hk hse
          have hTy1 : HeapTyped H1 cloSig := by
            intro k rck ek xsk hk x hx
            have hka : k ≠ a := by intro heq; subst k; simp [H1] at hk
            simp [H1, hka] at hk
            refine valTy_mono_refs (hTy k rck ek xsk hk x hx) (fun m rcm objm hm hcm => ?_)
            have hma : m ≠ a := by
              intro heq; subst m
              have hkm : k < H.next := hEx.cell_lt hk
              have hpos := refsInObj_le_heapRefs hkm hk (a := a)
              have hle_xs := refsInVal_le_refsInList (a := a) hx
              unfold liveRefs at hlive0
              simp [refsInObj] at hpos; aomega
            exact ⟨rcm, by simp [H1, hma, hcm]⟩
          have hRank1 : RankOk H1 rank := by
            intro k rck ek xsk hk b hb
            have hka : k ≠ a := by intro heq; subst k; simp [H1] at hk
            simp [H1, hka] at hk
            exact hRank k rck ek xsk hk b hb
          have hfuel1 : ∀ b, refsInList b xs > 0 → rank b < fuel := fun b hb => by
            have := hRank a 1 e xs hca b hb; aomega
          have hxs_live1 : LiveList H1 xs := by
            intro k hk
            obtain ⟨ck, hck⟩ := liveList_of_heapTyped hTy hca k hk
            have hka : k ≠ a := by intro heq; subst k; aomega
            exact ⟨ck, by simp [H1, hka, hck]⟩
          have hxs_ns1 : ∀ k, refsInList k xs > 0 → NonStrictAt H1 k := by
            intro k hk c hc
            have hka : k ≠ a := by intro heq; subst k; aomega
            simp [H1, hka] at hc
            exact nonStrictList_of_forall
              (fun x hx => nonStrictAt_of_valTy (hTy a 1 e xs hca x hx) hns_e) k hk c hc
          have h1 : DPost H H1 cloSig rank env maxV (fun k => extra k + refsInList k xs) :=
            { next_eq := rfl
              excess := hEx1
              typed := hTy1
              rank_ok := hRank1
              none_mono := fun k hk => by by_cases hka : k = a <;> simp [H1, hka, hk]
              obj_sub := fun k rck objk hk => by
                have hka : k ≠ a := by intro heq; subst k; simp [H1] at hk
                simp [H1, hka] at hk; exact ⟨rck, hk⟩
              freed_zero := hnl1
              extra_keep := fun k rck _ hk hpos => by
                have hka : k ≠ a := by intro heq; subst k; simp [hextra_a0, hno_self] at hpos
                exact ⟨rck, by simp [H1, hka, hk]⟩
              res_keep := fun k rck hk => by
                have hka : k ≠ a := by intro heq; subst k; rw [hca] at hk; cases hk
                simp [H1, hka, hk] }
          exact dpost_trans h1 (ih.2.2 hfuel1 hnl1 hEx1 hTy1 hRank1 hxs_ns1 hxs_live1)
            (fun k => Nat.le_add_right _ _)
    have hVal : ∀ {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
        {env : Env} {maxV : Nat} {extra : Addr → Nat} {v : Val},
        (∀ b, refsInVal b v > 0 → rank b < fuel + 1) →
        (∀ b, H.cells b = none → liveRefs H env maxV b = 0) →
        HeapExcess H env maxV (fun k => extra k + refsInVal k v) →
        HeapTyped H cloSig →
        RankOk H rank →
        (∀ b, refsInVal b v > 0 → NonStrictAt H b) →
        LivePtrs H v →
        DPost H (decVal (fuel + 1) H v) cloSig rank env maxV extra := by
      intro H cloSig rank env maxV extra v hfuel hnl hEx hTy hRank hns hlv
      induction v generalizing H extra with
      | int _ =>
        simp only [decVal]
        exact
          { next_eq := rfl
            excess := ⟨hEx.cells_bound, hEx.env_bound, fun a c hc => by
              have := hEx.rc_exact a c hc; simp [refsInVal] at this; exact this,
              hEx.res_unique, hEx.strict_buf_unique⟩
            typed := hTy
            rank_ok := hRank
            none_mono := fun _ h => h
            obj_sub := fun _ rc obj h => ⟨rc, h⟩
            freed_zero := hnl
            extra_keep := fun _ rc _ h _ => ⟨rc, h⟩
            res_keep := fun _ _ h => h }
      | pair x y ihx ihy =>
        simp only [decVal]
        have hEx' : HeapExcess H env maxV (fun k => (extra k + refsInVal k y) + refsInVal k x) :=
          ⟨hEx.cells_bound, hEx.env_bound, fun a c hc => by
            have := hEx.rc_exact a c hc; simp [refsInVal] at this; aomega,
            hEx.res_unique, hEx.strict_buf_unique⟩
        have h1 := ihx
          (fun b hb => hfuel b (by simp [refsInVal]; aomega))
          hnl hEx' hTy hRank
          (fun b hb => hns b (by simp [refsInVal]; aomega))
          (fun b hb => hlv b (by simp [refsInVal]; aomega))
        have hylive : LivePtrs (decVal (fuel + 1) H x) y := by
          intro b hb
          obtain ⟨⟨rcb, objb⟩, hcb⟩ := hlv b (by simp [refsInVal]; aomega)
          obtain ⟨rc', hcb'⟩ := h1.extra_keep b rcb objb hcb (by aomega)
          exact ⟨⟨rc', objb⟩, hcb'⟩
        have h2 := ihy
          (fun b hb => hfuel b (by simp [refsInVal]; aomega))
          h1.freed_zero h1.excess h1.typed h1.rank_ok
          (fun b hb => dpost_nonStrict_mono h1 (hns b (by simp [refsInVal]; aomega)))
          hylive
        exact dpost_trans h1 h2 (fun k => Nat.le_add_right _ _)
      | inl v ihv | inr v ihv | opaqueVal _ v ihv | cloVal v _ ihv =>
        simp only [decVal]
        exact ihv hfuel hnl hEx hTy hRank hns hlv
      | bufPtr b | sliceVal b _ _ | resPtr b =>
        simp only [decVal]
        exact hAddr (hfuel b (by simp [refsInVal])) hnl hEx hTy hRank
          (hns b (by simp [refsInVal])) (hlv b (by simp [refsInVal]))
    have hList : ∀ {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
        {env : Env} {maxV : Nat} {extra : Addr → Nat} {xs : List Val},
        (∀ b, refsInList b xs > 0 → rank b < fuel + 1) →
        (∀ b, H.cells b = none → liveRefs H env maxV b = 0) →
        HeapExcess H env maxV (fun k => extra k + refsInList k xs) →
        HeapTyped H cloSig →
        RankOk H rank →
        (∀ b, refsInList b xs > 0 → NonStrictAt H b) →
        LiveList H xs →
        DPost H (decList (fuel + 1) H xs) cloSig rank env maxV extra := by
      intro H cloSig rank env maxV extra xs hfuel hnl hEx hTy hRank hns hlv
      induction xs generalizing H extra with
      | nil =>
        simp only [decList]
        exact
          { next_eq := rfl
            excess := ⟨hEx.cells_bound, hEx.env_bound, fun a c hc => by
              have := hEx.rc_exact a c hc; simp [refsInList] at this; exact this,
              hEx.res_unique, hEx.strict_buf_unique⟩
            typed := hTy
            rank_ok := hRank
            none_mono := fun _ h => h
            obj_sub := fun _ rc obj h => ⟨rc, h⟩
            freed_zero := hnl
            extra_keep := fun _ rc _ h _ => ⟨rc, h⟩
            res_keep := fun _ _ h => h }
      | cons x rest ihr =>
        simp only [decList]
        have hEx' : HeapExcess H env maxV (fun k => (extra k + refsInList k rest) + refsInVal k x) :=
          ⟨hEx.cells_bound, hEx.env_bound, fun a c hc => by
            have := hEx.rc_exact a c hc; simp [refsInList] at this; aomega,
            hEx.res_unique, hEx.strict_buf_unique⟩
        have h1 := hVal
          (fun b hb => hfuel b (by simp [refsInList]; aomega))
          hnl hEx' hTy hRank
          (fun b hb => hns b (by simp [refsInList]; aomega))
          (fun b hb => hlv b (by simp [refsInList]; aomega))
        have hrlive : LiveList (decVal (fuel + 1) H x) rest := by
          intro b hb
          obtain ⟨⟨rcb, objb⟩, hcb⟩ := hlv b (by simp [refsInList]; aomega)
          obtain ⟨rc', hcb'⟩ := h1.extra_keep b rcb objb hcb (by aomega)
          exact ⟨⟨rc', objb⟩, hcb'⟩
        have h2 := ihr
          (fun b hb => hfuel b (by simp [refsInList]; aomega))
          h1.freed_zero h1.excess h1.typed h1.rank_ok
          (fun b hb => dpost_nonStrict_mono h1 (hns b (by simp [refsInList]; aomega)))
          hrlive
        exact dpost_trans h1 h2 (fun k => Nat.le_add_right _ _)
    exact ⟨hAddr, hVal, hList⟩

/-- Dropping a non-strict variable `x` from `env` and calling `decVal` preserves `HeapOk`,
`HeapTyped`, `RankOk`, all remaining `env` value typings, and all `.res` cells. -/
theorem decVal_drop_ok {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {env : Env} {maxV fuel : Nat} {x : Var} {v : Val} {τ : VTy}
    (hOk : HeapOk H env maxV)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank)
    (henvLive : ∀ y vy, env y = some vy → LivePtrs H vy)
    (hx : env x = some v)
    (hvt : ValTy H cloSig v τ)
    (hns : capOf τ ≠ .strict)
    (hfuel : ∀ b, refsInVal b v > 0 → rank b < fuel) :
    let H' := decVal fuel H v
    let env' := env.set x none
    HeapOk H' env' maxV ∧
    HeapTyped H' cloSig ∧
    RankOk H' rank ∧
    H'.next = H.next ∧
    (∀ y vy τy, env' y = some vy → ValTy H cloSig vy τy → ValTy H' cloSig vy τy) ∧
    (∀ k rc, H.cells k = some ⟨rc, .res⟩ → H'.cells k = some ⟨rc, .res⟩) ∧
    (∀ k rc obj, H'.cells k = some ⟨rc, obj⟩ → ∃ rc0, H.cells k = some ⟨rc0, obj⟩) ∧
    (∀ k, H'.cells k = none → liveRefs H' env' maxV k = 0) := by
  have hxm : x < maxV := hOk.env_lt hx
  have henv_eq : ∀ k, envRefs (env.set x none) maxV k + refsInVal k v = envRefs env maxV k := by
    intro k
    have := envRefs_set_eq env hxm (some v) none hx k
    simp only at this; aomega
  have hEx : HeapExcess H (env.set x none) maxV (fun k => 0 + refsInVal k v) :=
    ⟨hOk.cells_bound,
      fun y hy => by
        rw [Env.set_ne _ _ (by aomega)]; exact hOk.env_bound y hy,
      fun k ck hk => by
        have hok := hOk.rc_exact k ck hk; have he := henv_eq k
        refine ⟨hok.1, ?_⟩; unfold liveRefs at hok ⊢; aomega,
      hOk.res_unique, hOk.strict_buf_unique⟩
  have hnl : ∀ b, H.cells b = none → liveRefs H (env.set x none) maxV b = 0 := by
    intro b hb
    have hne_env : envRefs (env.set x none) maxV b = 0 := by
      apply foldl_add_eq_zero_iff.2
      refine ⟨rfl, fun y _ => ?_⟩
      cases hy : (env.set x none) y with
      | none => rfl
      | some vy =>
        by_cases hyx : y = x
        · subst y; simp at hy
        · simp [hyx] at hy
          match Nat.eq_zero_or_pos (refsInVal b vy) with
          | .inl h0 => exact h0
          | .inr hpos =>
            obtain ⟨cb, hcb⟩ := henvLive y vy hy b hpos
            rw [hb] at hcb; cases hcb
    have hne_heap : heapRefs H b = 0 := by
      apply foldl_add_eq_zero_iff.2
      refine ⟨rfl, fun a _ => ?_⟩
      cases ha : H.cells a with
      | none => rfl
      | some ca =>
        cases ca with
        | mk rca obja =>
          cases obja with
          | res => simp [refsInObj]
          | buf ea xsa =>
            match Nat.eq_zero_or_pos (refsInList b xsa) with
            | .inl h0 => simpa [refsInObj] using h0
            | .inr hpos =>
              obtain ⟨cb, hcb⟩ := liveList_of_heapTyped hTy ha b hpos
              rw [hb] at hcb; cases hcb
    unfold liveRefs; aomega
  have hp := (dec_all fuel).2.1 hfuel hnl hEx hTy hRank
    (nonStrictAt_of_valTy hvt hns) (livePtrs_of_valTy hvt)
  exact ⟨heapOk_of_heapExcess_zero hp.excess, hp.typed, hp.rank_ok, hp.next_eq,
    fun _ _ _ hy hvy => dpost_valTy_of_env hp hy hvy, hp.res_keep, hp.obj_sub, hp.freed_zero⟩

/-- Dropping a non-strict overwritten subtree `old` inside `env root` and replacing it with `vy`
(consuming `env y = some vy`) preserves `HeapOk`, `HeapTyped`, `RankOk`, remaining env typings,
and `.res` cells. -/
theorem decVal_overwrite_ok {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {env : Env} {maxV fuel : Nat} {root y : Var} {rv rv' old vy : Val} {τold : VTy}
    (hOk : HeapOk H env maxV)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank)
    (henvLive : ∀ z vz, env z = some vz → LivePtrs H vz)
    (hne : y ≠ root)
    (hroot : env root = some rv)
    (hy : env y = some vy)
    (hvt_old : ValTy H cloSig old τold)
    (hns : capOf τold ≠ .strict)
    (hrefs : ∀ k, refsInVal k rv' + refsInVal k old = refsInVal k rv + refsInVal k vy)
    (hfuel : ∀ b, refsInVal b old > 0 → rank b < fuel) :
    let H' := decVal fuel H old
    let env' := (env.set y none).set root (some rv')
    HeapOk H' env' maxV ∧
    HeapTyped H' cloSig ∧
    RankOk H' rank ∧
    H'.next = H.next ∧
    (∀ z vz τz, env' z = some vz → ValTy H cloSig vz τz → ValTy H' cloSig vz τz) ∧
    (∀ k rc, H.cells k = some ⟨rc, .res⟩ → H'.cells k = some ⟨rc, .res⟩) ∧
    (∀ k rc obj, H'.cells k = some ⟨rc, obj⟩ → ∃ rc0, H.cells k = some ⟨rc0, obj⟩) ∧
    (∀ k, H'.cells k = none → liveRefs H' env' maxV k = 0) := by
  let env' := (env.set y none).set root (some rv')
  have hrm : root < maxV := hOk.env_lt hroot
  have hym : y < maxV := hOk.env_lt hy
  have henv_eq : ∀ k, envRefs env' maxV k + refsInVal k old = envRefs env maxV k := by
    intro k
    have h1 := envRefs_set_eq (env.set y none) hrm (some rv) (some rv')
      (by simp [Ne.symm hne, hroot]) k
    have h2 := envRefs_set_eq env hym (some vy) none hy k
    have h3 := hrefs k
    dsimp only at h1 h2
    change envRefs env' maxV k + refsInVal k rv = envRefs (env.set y none) maxV k + refsInVal k rv' at h1
    aomega
  have hEx : HeapExcess H env' maxV (fun k => 0 + refsInVal k old) :=
    ⟨hOk.cells_bound,
      fun z hz => by
        have hzr : z ≠ root := by aomega
        have hzy : z ≠ y := by aomega
        simp [env', hzr, hzy, hOk.env_bound z hz],
      fun k ck hk => by
        have hok := hOk.rc_exact k ck hk; have he := henv_eq k
        refine ⟨hok.1, ?_⟩; unfold liveRefs at hok ⊢; aomega,
      hOk.res_unique, hOk.strict_buf_unique⟩
  have hnl : ∀ b, H.cells b = none → liveRefs H env' maxV b = 0 := by
    intro b hb
    have hne_env : envRefs env' maxV b = 0 := by
      apply foldl_add_eq_zero_iff.2
      refine ⟨rfl, fun z _ => ?_⟩
      cases hz : env' z with
      | none => rfl
      | some vz =>
        match Nat.eq_zero_or_pos (refsInVal b vz) with
        | .inl h0 => exact h0
        | .inr hpos =>
          by_cases hzr : z = root
          · subst z; simp [env'] at hz; subst hz
            have h3 := hrefs b
            have hr0 : refsInVal b rv = 0 := by
              match Nat.eq_zero_or_pos (refsInVal b rv) with
              | .inl h0 => exact h0
              | .inr hp => obtain ⟨cb, hcb⟩ := henvLive root rv hroot b hp; rw [hb] at hcb; cases hcb
            have hy0 : refsInVal b vy = 0 := by
              match Nat.eq_zero_or_pos (refsInVal b vy) with
              | .inl h0 => exact h0
              | .inr hp => obtain ⟨cb, hcb⟩ := henvLive y vy hy b hp; rw [hb] at hcb; cases hcb
            aomega
          · simp [env', hzr] at hz
            by_cases hzy : z = y
            · subst z; simp at hz
            · simp [hzy] at hz
              obtain ⟨cb, hcb⟩ := henvLive z vz hz b hpos
              rw [hb] at hcb; cases hcb
    have hne_heap : heapRefs H b = 0 := by
      apply foldl_add_eq_zero_iff.2
      refine ⟨rfl, fun a _ => ?_⟩
      cases ha : H.cells a with
      | none => rfl
      | some ca =>
        cases ca with
        | mk rca obja =>
          cases obja with
          | res => simp [refsInObj]
          | buf ea xsa =>
            match Nat.eq_zero_or_pos (refsInList b xsa) with
            | .inl h0 => simpa [refsInObj] using h0
            | .inr hpos =>
              obtain ⟨cb, hcb⟩ := liveList_of_heapTyped hTy ha b hpos
              rw [hb] at hcb; cases hcb
    unfold liveRefs; aomega
  have hp := (dec_all fuel).2.1 hfuel hnl hEx hTy hRank
    (nonStrictAt_of_valTy hvt_old hns) (livePtrs_of_valTy hvt_old)
  exact ⟨heapOk_of_heapExcess_zero hp.excess, hp.typed, hp.rank_ok, hp.next_eq,
    fun _ _ _ hz hvz => dpost_valTy_of_env hp hz hvz, hp.res_keep, hp.obj_sub, hp.freed_zero⟩

/-- Clearing a uniquely owned (`rc = 1`) non-strict buffer cell `a` to `[]` and releasing its
old elements `xs` via `decList` preserves `HeapOk`, `HeapTyped`, `RankOk`, all env typings, and
all `.res` cells. -/
theorem decList_clear_ok {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {env : Env} {maxV fuel root : Nat} {rv : Val} {steps : List VStep}
    {a : Addr} {e : VTy} {xs : List Val}
    (hOk : HeapOk H env maxV)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank)
    (henvLive : ∀ y vy, env y = some vy → LivePtrs H vy)
    (hcell : H.cells a = some ⟨1, .buf e xs⟩)
    (hroot : env root = some rv)
    (hget : getSteps rv steps = some (.bufPtr a))
    (hns : capOf e ≠ .strict)
    (hfuel : ∀ b, refsInList b xs > 0 → rank b < fuel) :
    let H1 := H.setCell a (some ⟨1, .buf e []⟩)
    let H' := decList fuel H1 xs
    HeapOk H' env maxV ∧
    HeapTyped H' cloSig ∧
    RankOk H' rank ∧
    H'.next = H.next ∧
    (∀ y vy τy, env y = some vy → ValTy H cloSig vy τy → ValTy H' cloSig vy τy) ∧
    (∀ k rck, H.cells k = some ⟨rck, .res⟩ → H'.cells k = some ⟨rck, .res⟩) ∧
    (∀ k rc obj, H'.cells k = some ⟨rc, obj⟩ → (k = a ∧ obj = .buf e []) ∨ (k ≠ a ∧ ∃ rc0, H.cells k = some ⟨rc0, obj⟩)) ∧
    (∀ k, H'.cells k = none → liveRefs H' env maxV k = 0) := by
  let H1 := H.setCell a (some ⟨1, .buf e []⟩)
  have ham : a < H.next := hOk.cell_lt hcell
  have hrm : root < maxV := hOk.env_lt hroot
  have hrc1_live : liveRefs H env maxV a = 1 := (hOk.rc_exact a ⟨1, .buf e xs⟩ hcell).2.symm
  have hge1 : 1 ≤ refsInVal a rv := by
    simpa [refsInVal] using getSteps_refsInVal_le rv steps (.bufPtr a) a hget
  have hle_env : refsInVal a rv ≤ envRefs env maxV a := refsInVal_le_envRefs hrm hroot
  have hcnt : refsInVal a rv = 1 := by unfold liveRefs at hrc1_live; aomega
  obtain ⟨huniq_env, huniq_heap⟩ := rc_one_unique_holder hOk hcell hroot hcnt
  have hhr1 : ∀ k, heapRefs H1 k + refsInList k xs = heapRefs H k := fun k => by
    have := heapRefs_setCell_buf (rc2 := 1) (e2 := e) (xs2 := []) ham hcell k
    simpa [refsInList] using this
  have hval_H1_other : ∀ {v τ}, refsInVal a v = 0 → ValTy H cloSig v τ → ValTy H1 cloSig v τ := by
    intro v τ h0 hv
    exact valTy_mono_refs hv (fun k rck objk hk hck => by
      have hka : k ≠ a := by intro heq; subst k; aomega
      exact ⟨rck, by simp [H1, hka, hck]⟩)
  have hTy1 : HeapTyped H1 cloSig := by
    intro k rck ek xsk hk x hx
    by_cases hka : k = a
    · subst k; simp [H1] at hk; obtain ⟨-, -, rfl⟩ := hk; cases hx
    · simp [H1, hka] at hk
      have h0 : refsInList a xsk = 0 := by simpa [refsInObj] using huniq_heap k ⟨rck, .buf ek xsk⟩ hk
      have hx0 : refsInVal a x = 0 := by have := refsInVal_le_refsInList (a := a) hx; aomega
      exact hval_H1_other hx0 (hTy k rck ek xsk hk x hx)
  have hRank1 : RankOk H1 rank := by
    intro k rck ek xsk hk b hb
    by_cases hka : k = a
    · subst k; simp [H1] at hk; obtain ⟨-, -, rfl⟩ := hk; simp [refsInList] at hb
    · simp [H1, hka] at hk; exact hRank k rck ek xsk hk b hb
  have hEx1 : HeapExcess H1 env maxV (fun k => 0 + refsInList k xs) :=
    ⟨fun k hk => by
        have hka : k ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ham hk)
        simp [H1, hka, hOk.cells_bound k hk],
      hOk.env_bound,
      fun k ck hk => by
        by_cases hka : k = a
        · subst k; simp [H1] at hk; subst hk
          have hok : 1 = liveRefs H env maxV a := (hOk.rc_exact a ⟨1, .buf e xs⟩ hcell).2
          have hh := hhr1 a
          refine ⟨Nat.one_pos, ?_⟩
          change 1 = liveRefs H1 env maxV a + (0 + refsInList a xs)
          unfold liveRefs at hok ⊢; aomega
        · simp [H1, hka] at hk
          have hok := hOk.rc_exact k ck hk
          have hh := hhr1 k
          refine ⟨hok.1, ?_⟩; unfold liveRefs at hok ⊢; aomega,
      fun k ck hk hres => by
        have hka : k ≠ a := by intro heq; subst k; simp [H1] at hk; subst hk; cases hres
        simp [H1, hka] at hk; exact hOk.res_unique k ck hk hres,
      fun k rck ek xsk hk hse => by
        by_cases hka : k = a
        · subst k; simp [H1] at hk; exact hk.1.symm
        · simp [H1, hka] at hk; exact hOk.strict_buf_unique k rck ek xsk hk hse⟩
  have hnl1 : ∀ b, H1.cells b = none → liveRefs H1 env maxV b = 0 := by
    intro b hb
    have hba : b ≠ a := by intro heq; subst b; simp [H1] at hb
    simp [H1, hba] at hb
    have hne_env : envRefs env maxV b = 0 := by
      apply foldl_add_eq_zero_iff.2
      refine ⟨rfl, fun y _ => ?_⟩
      cases hy : env y with
      | none => rfl
      | some vy =>
        match Nat.eq_zero_or_pos (refsInVal b vy) with
        | .inl h0 => exact h0
        | .inr hpos =>
          obtain ⟨cb, hcb⟩ := henvLive y vy hy b hpos
          rw [hb] at hcb; cases hcb
    have hne_heap : heapRefs H b = 0 := by
      apply foldl_add_eq_zero_iff.2
      refine ⟨rfl, fun k _ => ?_⟩
      cases hk : H.cells k with
      | none => rfl
      | some ck =>
        cases ck with
        | mk rck objk =>
          cases objk with
          | res => simp [refsInObj]
          | buf ek xsk =>
            match Nat.eq_zero_or_pos (refsInList b xsk) with
            | .inl h0 => simpa [refsInObj] using h0
            | .inr hpos =>
              obtain ⟨cb, hcb⟩ := liveList_of_heapTyped hTy hk b hpos
              rw [hb] at hcb; cases hcb
    have hh := hhr1 b
    unfold liveRefs; aomega
  have hxs_live1 : LiveList H1 xs := by
    intro k hk
    obtain ⟨⟨rck, objk⟩, hck⟩ := liveList_of_heapTyped hTy hcell k hk
    by_cases hka : k = a
    · subst k; exact ⟨⟨1, .buf e []⟩, by simp [H1]⟩
    · exact ⟨⟨rck, objk⟩, by simp [H1, hka, hck]⟩
  have hxs_ns1 : ∀ k, refsInList k xs > 0 → NonStrictAt H1 k := by
    intro k hk c hc
    by_cases hka : k = a
    · subst k; simp [H1] at hc; subst hc; exact hns
    · simp [H1, hka] at hc
      exact nonStrictList_of_forall
        (fun x hx => nonStrictAt_of_valTy (hTy a 1 e xs hcell x hx) hns) k hk c hc
  have hp := (dec_all fuel).2.2 hfuel hnl1 hEx1 hTy1 hRank1 hxs_ns1 hxs_live1
  refine ⟨heapOk_of_heapExcess_zero hp.excess, hp.typed, hp.rank_ok, hp.next_eq, ?_, ?_, ?_, hp.freed_zero⟩
  · intro y vy τy hy hvy
    by_cases hyr : y = root
    · subst y; rw [hroot] at hy; cases hy
      exact dpost_valTy_of_env hp hroot (no_slice_at_unique_bufPtr hcell hget hcnt hvy)
    · exact dpost_valTy_of_env hp hy (hval_H1_other (huniq_env y vy hyr hy) hvy)
  · intro k rck hk
    have hka : k ≠ a := by intro heq; subst k; rw [hcell] at hk; cases hk
    exact hp.res_keep k rck (by simp [H1, hka, hk])
  · intro k rc obj hk
    obtain ⟨rc0, h0⟩ := hp.obj_sub k rc obj hk
    by_cases hka : k = a
    · subst k; simp [H1] at h0; exact Or.inl ⟨rfl, h0.2.symm⟩
    · exact Or.inr ⟨hka, rc0, by simpa [H1, hka] using h0⟩

/-! ## 6. Rank bounding, source bumping, and leak freedom -/

private theorem filter_length_le_of_imp {α : Type} {l : List α} {p q : α → Bool}
    (himp : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have iht := ih (fun y hy => himp y (List.mem_cons_of_mem _ hy))
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases q x <;> simp <;> aomega
    | true =>
      have hq : q x = true := himp x List.mem_cons_self hp
      simp [hq]; aomega

private theorem filter_length_lt_of_imp_strict {α : Type} {l : List α} {p q : α → Bool} {b : α}
    (himp : ∀ x ∈ l, p x = true → q x = true)
    (hb : b ∈ l) (hpb : p b = false) (hqb : q b = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases hb
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.1 hb with rfl | hxs
    · have hle := filter_length_le_of_imp (fun y hy => himp y (List.mem_cons_of_mem _ hy))
      simp [hpb, hqb]; aomega
    · have hlt := ih (fun y hy => himp y (List.mem_cons_of_mem _ hy)) hxs
      cases hp : p x with
      | false => cases q x <;> simp <;> aomega
      | true =>
        have hq : q x = true := himp x List.mem_cons_of_mem_self_or hp
        simp [hq]; aomega
where
  List.mem_cons_of_mem_self_or {α : Type} {x : α} {xs : List α} : x ∈ x :: xs :=
    List.mem_cons_self

private theorem filter_length_lt_of_false {α : Type} {l : List α} {p : α → Bool} {a : α}
    (ha : a ∈ l) (hpa : p a = false) :
    (l.filter p).length < l.length := by
  have h := filter_length_lt_of_imp_strict (l := l) (p := p) (q := fun _ => true) (b := a)
    (fun _ _ _ => rfl) ha hpa rfl
  have hlen : (l.filter (fun _ => true)).length = l.length := by simp
  aomega

/-- Every live acyclic heap admits a rank bounded strictly by `H.next` on all live cells. -/
theorem exists_bounded_rank {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    (hbound : ∀ a, a ≥ H.next → H.cells a = none)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank) :
    ∃ rank' : Addr → Nat, RankOk H rank' ∧ ∀ a, H.cells a ≠ none → rank' a < H.next := by
  let rank' : Addr → Nat := fun a =>
    ((List.range H.next).filter (fun k => (H.cells k).isSome && decide (rank k < rank a))).length
  refine ⟨rank', ?_, ?_⟩
  · intro a rc e xs hcell b hb
    obtain ⟨cb, hcb⟩ := liveList_of_heapTyped hTy hcell b hb
    have hbm : b < H.next := by
      rcases Nat.lt_or_ge b H.next with h | h
      · exact h
      · have := hbound b h; rw [hcb] at this; cases this
    have hlt := hRank a rc e xs hcell b hb
    exact filter_length_lt_of_imp_strict
      (fun k _ hk => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk ⊢
        exact ⟨hk.1, by aomega⟩)
      (List.mem_range.2 hbm)
      (by simp)
      (by simp [hcb, hlt])
  · intro a ha
    have ham : a < H.next := by
      rcases Nat.lt_or_ge a H.next with h | h
      · exact h
      · exact absurd (hbound a h) ha
    have hlt := filter_length_lt_of_false
      (l := List.range H.next)
      (p := fun k => (H.cells k).isSome && decide (rank k < rank a))
      (List.mem_range.2 ham)
      (by simp)
    simpa using hlt

/-- Maximum rank across all live cells below `H.next`. -/
def maxRank (H : Heap) (rank : Addr → Nat) : Nat :=
  (List.range H.next).foldl (fun acc k => max acc (if (H.cells k).isSome then rank k else 0)) 0

private theorem le_maxRank_aux {l : List Nat} {H : Heap} {rank : Addr → Nat} {init : Nat} :
    init ≤ l.foldl (fun acc k => max acc (if (H.cells k).isSome then rank k else 0)) init ∧
    ∀ a ∈ l, (H.cells a).isSome = true →
      rank a ≤ l.foldl (fun acc k => max acc (if (H.cells k).isSome then rank k else 0)) init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hstep := ih (init := max init (if (H.cells x).isSome then rank x else 0))
    refine ⟨by aomega, fun a ha hsome => ?_⟩
    rcases List.mem_cons.1 ha with rfl | hxs
    · have h := hstep.1
      simp only [hsome, ite_true] at h ⊢
      exact Nat.le_trans (Nat.le_max_right _ _) h
    · exact hstep.2 a hxs hsome

theorem rank_le_maxRank {H : Heap} {rank : Addr → Nat} {a : Addr} {c : HCell}
    (hbound : ∀ k, k ≥ H.next → H.cells k = none)
    (ha : H.cells a = some c) : rank a ≤ maxRank H rank := by
  have ham : a < H.next := by
    rcases Nat.lt_or_ge a H.next with h | h
    · exact h
    · have := hbound a h; rw [ha] at this; cases this
  exact le_maxRank_aux.2 a (List.mem_range.2 ham) (by simp [ha])

/-- Appending `vy` to a unique unaliased buffer `a` preserves acyclicity by bumping `a`'s rank
above every currently live cell. -/
theorem rank_bump_source {H : Heap} {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {a : Addr} {rc : Nat} {e : VTy} {xs : List Val} {vy : Val}
    (hbound : ∀ k, k ≥ H.next → H.cells k = none)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank)
    (hcell : H.cells a = some ⟨rc, .buf e xs⟩)
    (hheap0 : heapRefs H a = 0)
    (hvy_no_a : refsInVal a vy = 0)
    (hvy_live : LivePtrs H vy) :
    ∃ rank' : Addr → Nat, RankOk (H.setCell a (some ⟨rc, .buf e (xs ++ [vy])⟩)) rank' := by
  let M := maxRank H rank
  let rank' : Addr → Nat := fun k => if k = a then M + 1 else rank k
  refine ⟨rank', ?_⟩
  intro k rck ek xsk hk b hb
  by_cases hka : k = a
  · subst k
    simp only [Heap.setCell_self, Option.some.injEq, HCell.mk.injEq, HObj.buf.injEq] at hk
    obtain ⟨-, rfl, rfl⟩ := hk
    rw [refsInList_append] at hb
    simp only [refsInList, Nat.add_zero] at hb
    have hba : b ≠ a := by
      intro heq; subst b
      have hxs0 : refsInList a xs = 0 := by
        match Nat.eq_zero_or_pos (refsInList a xs) with
        | .inl h0 => exact h0
        | .inr hpos => have := hRank a rc e xs hcell a hpos; aomega
      aomega
    have hlive_b : ∃ cb, H.cells b = some cb := by
      by_cases hx : refsInList b xs > 0
      · exact liveList_of_heapTyped hTy hcell b hx
      · exact hvy_live b (by aomega)
    obtain ⟨cb, hcb⟩ := hlive_b
    have hle := rank_le_maxRank (rank := rank) hbound hcb
    simp [rank', hba]; aomega
  · simp only [Heap.setCell_ne _ _ hka] at hk
    have hkm : k < H.next := by
      rcases Nat.lt_or_ge k H.next with h | h
      · exact h
      · have := hbound k h; rw [hk] at this; cases this
    have hno_a : refsInList a xsk = 0 := by
      have hle := refsInObj_le_heapRefs hkm hk (a := a)
      simp [refsInObj] at hle; aomega
    have hba : b ≠ a := by intro heq; subst b; aomega
    have hlt := hRank k rck ek xsk hk b hb
    simp [rank', hka, hba, hlt]

/-- If no value in `env` reaches a `.res` cell or strict buffer, then no live heap cell is a
`.res` cell or strict buffer either (no leaked linear resources anywhere). -/
theorem no_strict_cells_of_nonStrict_env {H : Heap} {cloSig : Nat → VTy × VTy × Bool}
    {env : Env} {maxV : Nat} {rank : Addr → Nat}
    (hOk : HeapOk H env maxV)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank)
    (henvNS : ∀ x v, env x = some v → ∀ a, refsInVal a v > 0 → NonStrictAt H a) :
    ∀ a, H.cells a ≠ none → NonStrictAt H a := by
  obtain ⟨rank', hRank', hbd⟩ := exists_bounded_rank hOk.cells_bound hTy hRank
  have haux : ∀ (d : Nat) (a : Addr), H.cells a ≠ none → H.next - rank' a ≤ d →
      NonStrictAt H a := by
    intro d
    induction d with
    | zero =>
      intro a ha hd
      have := hbd a ha; aomega
    | succ d ih =>
      intro a ha hd c hc
      have hrc := hOk.rc_exact a c hc
      have hpos : envRefs env maxV a + heapRefs H a > 0 := by unfold liveRefs at hrc; aomega
      by_cases he : envRefs env maxV a > 0
      · obtain ⟨x, _, hfx⟩ := foldl_add_pos_exists rfl he
        cases hx : env x with
        | none => simp [hx] at hfx
        | some v =>
          simp [hx] at hfx
          exact henvNS x v hx a hfx c hc
      · have hh : heapRefs H a > 0 := by aomega
        obtain ⟨b, _, hfb⟩ := foldl_add_pos_exists rfl hh
        cases hb : H.cells b with
        | none => simp [hb] at hfb
        | some cb =>
          cases cb with
          | mk rcb objb =>
            cases objb with
            | res => simp [hb, refsInObj] at hfb
            | buf eb xsb =>
              simp [hb, refsInObj] at hfb
              have hlt := hRank' b rcb eb xsb hb a hfb
              have hbb := hbd b (by rw [hb]; simp)
              have hns_b : capOf eb ≠ .strict :=
                ih b (by rw [hb]; simp) (by aomega) ⟨rcb, .buf eb xsb⟩ hb
              exact nonStrictList_of_forall
                (fun y hy => nonStrictAt_of_valTy (hTy b rcb eb xsb hb y hy) hns_b)
                a hfb c hc
  intro a ha
  exact haux H.next a ha (by aomega)

/-- If `env` is everywhere `none`, then an acyclic reference-counted heap has zero live cells. -/
theorem no_cells_of_empty_env {H : Heap} {cloSig : Nat → VTy × VTy × Bool}
    {env : Env} {maxV : Nat} {rank : Addr → Nat}
    (hOk : HeapOk H env maxV)
    (hTy : HeapTyped H cloSig)
    (hRank : RankOk H rank)
    (henvEmpty : ∀ x, env x = none) :
    ∀ a, H.cells a = none := by
  obtain ⟨rank', hRank', hbd⟩ := exists_bounded_rank hOk.cells_bound hTy hRank
  have haux : ∀ (d : Nat) (a : Addr), H.next - rank' a ≤ d → H.cells a = none := by
    intro d
    induction d with
    | zero =>
      intro a hd
      cases ha : H.cells a with
      | none => rfl
      | some c => have := hbd a (by rw [ha]; simp); aomega
    | succ d ih =>
      intro a hd
      cases ha : H.cells a with
      | none => rfl
      | some c =>
        have hrc := hOk.rc_exact a c ha
        have he0 : envRefs env maxV a = 0 :=
          foldl_add_eq_zero_iff.2 ⟨rfl, fun x _ => by simp [henvEmpty x]⟩
        have hh : heapRefs H a > 0 := by unfold liveRefs at hrc; aomega
        obtain ⟨b, _, hfb⟩ := foldl_add_pos_exists rfl hh
        cases hb : H.cells b with
        | none => simp [hb] at hfb
        | some cb =>
          cases cb with
          | mk rcb objb =>
            cases objb with
            | res => simp [hb, refsInObj] at hfb
            | buf eb xsb =>
              simp [hb, refsInObj] at hfb
              have hlt := hRank' b rcb eb xsb hb a hfb
              have hbb := hbd b (by rw [hb]; simp)
              have hnone := ih b (by aomega)
              rw [hb] at hnone; cases hnone
  intro a
  exact haux H.next a (by aomega)

end Iona.V2
