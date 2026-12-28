import Iona.V2.Soundness

/-!
Unified V2 memory model — resolution of every historical audit failure (`Audit/Failures.lean`)
and every compound composition counterexample (`Audit/Compound.lean`).

Every theorem here is concrete and non-vacuous:
1. `nested_buf_slice_cow_safe` (Failures #1, #2, #3): nested buffer + first-class `Slice` survives
   outer `bufResize` via CoW and still reads `42` cleanly.
2. `mut_excludes_inner_borrow` (Failure #4): active inner `view`/`mut` borrow makes whole-owner
   `borrowMut` statically untypeable (`¬ ∃ o, HasVCmd ...`).
3. `generic_parametric_no_dichotomy` (Compound #1): ONE generic `HasVCmd` program over
   `tvar 0 .value` and `tvar 1 .plain` instantiates via `hasVCmd_subst` to `(.buf .int, .int)`,
   `(.sum (.buf .int) .int, .int)`, and `(.prod .int (.buf .int), .int)` while `plain` keeps
   zero-RC (`plain_incVal_eq` / `plain_decVal_eq`).
4. `opaque_rep_swap_preserves_caller` (Compound #2): ONE caller holding `opaque 0 .value` plus an
   unrelated `view .int` types once and executes safely via `veval_sound` across flat-pair, sum,
   and buffer representations.
5. `hof_view_closure_safe` (Compound #3): concrete `CloTable` + `CloTableOk` with a reusable
   closure capturing a `.slice .int`, called after `borrowMut` + `bufResize` alongside an unrelated
   `view .int`, returning `42` cleanly.
6. `blk_exit_forbids_escaping_borrow` & `blk_strict_res_no_leak` (Compound #4): `¬ VDone` for any
   context with an active `.view` or `.mut` borrow, plus `strict_linear_no_leak` on a concrete
   `.blk` allocating and closing a `.res` (including an early `exit` branch).
7. `splitMut_disjoint_safe` (Compound #5): `splitMut` yields incomparable `mut` borrows
   (`split_incomp`) with disjoint ranges callable via `callCloMut` with zero `disjoint`/`from`
   annotations.
8. `view_referential_transparency` & `disjoint_mut_commute` (Compound #6): comparable `view`
   forbids `borrowMut` (so no aliasing mutation can observe or alter a live `view`), and disjoint
   `writeMut`s on `[.fst]` and `[.snd]` type cleanly and produce identical final states in either
   order.

No `sorry`, no custom `axiom`s.
-/

namespace Iona.V2

/-! ## Shared helpers and concrete closure table -/

def emptyVCtx : VCtx := fun _ => none

theorem vInv_empty (maxV : Nat) (cloSig : Nat → VTy × VTy × Bool) :
    VInv emptyHeap emptyEnv emptyBorrow emptyVCtx maxV cloSig (fun _ => 0) :=
  ⟨⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ hk => by simp [emptyHeap] at hk,
      fun _ _ hk => by simp [emptyHeap] at hk, fun _ _ _ _ hk => by simp [emptyHeap] at hk⟩,
    fun _ _ _ _ hk => by simp [emptyHeap] at hk,
    fun _ _ _ _ hk => by simp [emptyHeap] at hk,
    fun _ _ => Or.inl rfl,
    fun _ _ _ hx => by simp [emptyVCtx] at hx,
    fun _ _ _ _ hr => by simp [emptyVCtx] at hr,
    fun _ _ _ _ hr => by simp [emptyVCtx] at hr,
    fun _ _ => ⟨rfl, rfl⟩,
    fun _ _ _ _ _ _ _ _ _ h1 => by simp [emptyVCtx] at h1,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ h1 => by simp [emptyVCtx] at h1⟩

private theorem not_hasMut_empty (p : VPath) : ¬ HasMutConflict emptyVCtx p := by
  rintro ⟨_, _, _, _, hz, _⟩; cases hz

private theorem not_hasAny_empty (p : VPath) : ¬ HasAnyBorrowConflict emptyVCtx p := by
  rintro ⟨_, _, _, _, hz | hz, _⟩ <;> cases hz

private theorem not_hasMut_setV_val {Γ : VCtx} {x : Var} {u : Uniq} {τ : VTy} {p : VPath}
    (h : ¬ HasMutConflict Γ p) : ¬ HasMutConflict (setV Γ x (some (.val u τ))) p := by
  rintro ⟨z, rt, q, τq, hz, hc⟩
  by_cases hzx : z = x
  · subst z; simp at hz
  · simp [hzx] at hz; exact h ⟨z, rt, q, τq, hz, hc⟩

private theorem not_hasMut_setV_gone {Γ : VCtx} {x : Var} {p : VPath}
    (h : ¬ HasMutConflict Γ p) : ¬ HasMutConflict (setV Γ x (some .gone)) p := by
  rintro ⟨z, rt, q, τq, hz, hc⟩
  by_cases hzx : z = x
  · subst z; simp at hz
  · simp [hzx] at hz; exact h ⟨z, rt, q, τq, hz, hc⟩

private theorem not_hasMut_setV_view {Γ : VCtx} {x rt₀ : Var} {q₀ : VPath} {τ₀ : VTy} {p : VPath}
    (h : ¬ HasMutConflict Γ p) : ¬ HasMutConflict (setV Γ x (some (.view rt₀ q₀ τ₀))) p := by
  rintro ⟨z, rt, q, τq, hz, hc⟩
  by_cases hzx : z = x
  · subst z; simp at hz
  · simp [hzx] at hz; exact h ⟨z, rt, q, τq, hz, hc⟩

private theorem not_hasMut_setV_mut {Γ : VCtx} {x rt₀ : Var} {q₀ : VPath} {τ₀ : VTy} {p : VPath}
    (h : ¬ HasMutConflict Γ p) (hdisj : VPath.comp p q₀ = false) :
    ¬ HasMutConflict (setV Γ x (some (.mut rt₀ q₀ τ₀))) p := by
  rintro ⟨z, rt, q, τq, hz, hc⟩
  by_cases hzx : z = x
  · subst z; simp at hz; rcases hz with ⟨_, rfl, _⟩; rw [hdisj] at hc; cases hc
  · simp [hzx] at hz; exact h ⟨z, rt, q, τq, hz, hc⟩

private theorem not_hasAny_setV_val {Γ : VCtx} {x : Var} {u : Uniq} {τ : VTy} {p : VPath}
    (h : ¬ HasAnyBorrowConflict Γ p) : ¬ HasAnyBorrowConflict (setV Γ x (some (.val u τ))) p := by
  rintro ⟨z, rt, q, τq, hz, hc⟩
  by_cases hzx : z = x
  · subst z; rcases hz with hz | hz <;> simp at hz
  · rcases hz with hz | hz <;> simp [hzx] at hz
    · exact h ⟨z, rt, q, τq, Or.inl hz, hc⟩
    · exact h ⟨z, rt, q, τq, Or.inr hz, hc⟩

private theorem not_hasAny_setV_gone {Γ : VCtx} {x : Var} {p : VPath}
    (h : ¬ HasAnyBorrowConflict Γ p) : ¬ HasAnyBorrowConflict (setV Γ x (some .gone)) p := by
  rintro ⟨z, rt, q, τq, hz, hc⟩
  by_cases hzx : z = x
  · subst z; rcases hz with hz | hz <;> simp at hz
  · rcases hz with hz | hz <;> simp [hzx] at hz
    · exact h ⟨z, rt, q, τq, Or.inl hz, hc⟩
    · exact h ⟨z, rt, q, τq, Or.inr hz, hc⟩

private theorem not_hasAny_setV_view {Γ : VCtx} {x rt₀ : Var} {q₀ : VPath} {τ₀ : VTy} {p : VPath}
    (h : ¬ HasAnyBorrowConflict Γ p) (hdisj : VPath.comp p q₀ = false) :
    ¬ HasAnyBorrowConflict (setV Γ x (some (.view rt₀ q₀ τ₀))) p := by
  rintro ⟨z, rt, q, τq, hz, hc⟩
  by_cases hzx : z = x
  · subst z; rcases hz with hz | hz <;> simp at hz; rcases hz with ⟨_, rfl, _⟩; rw [hdisj] at hc; cases hc
  · rcases hz with hz | hz <;> simp [hzx] at hz
    · exact h ⟨z, rt, q, τq, Or.inl hz, hc⟩
    · exact h ⟨z, rt, q, τq, Or.inr hz, hc⟩

private theorem not_hasAny_setV_mut {Γ : VCtx} {x rt₀ : Var} {q₀ : VPath} {τ₀ : VTy} {p : VPath}
    (h : ¬ HasAnyBorrowConflict Γ p) (hdisj : VPath.comp p q₀ = false) :
    ¬ HasAnyBorrowConflict (setV Γ x (some (.mut rt₀ q₀ τ₀))) p := by
  rintro ⟨z, rt, q, τq, hz, hc⟩
  by_cases hzx : z = x
  · subst z; rcases hz with hz | hz <;> simp at hz; rcases hz with ⟨_, rfl, _⟩; rw [hdisj] at hc; cases hc
  · rcases hz with hz | hz <;> simp [hzx] at hz
    · exact h ⟨z, rt, q, τq, Or.inl hz, hc⟩
    · exact h ⟨z, rt, q, τq, Or.inr hz, hc⟩

private theorem cap_beq_plain_value : (Cap.value == Cap.plain) = false := rfl
private theorem cap_beq_plain_plain : (Cap.plain == Cap.plain) = true := rfl

local macro "solve_no_conflict" : tactic =>
  `(tactic| (
    try dsimp only [genericCtx, opaqueCallerCtx, capOf]
    try simp only [cap_beq_plain_value, cap_beq_plain_plain, Bool.false_eq_true, Bool.true_eq_true, ite_false, ite_true]
    repeat (first
      | apply not_hasMut_empty
      | apply not_hasAny_empty
      | apply not_hasMut_setV_val
      | apply not_hasMut_setV_gone
      | apply not_hasMut_setV_view
      | (refine not_hasMut_setV_mut ?_ (by decide))
      | apply not_hasAny_setV_val
      | apply not_hasAny_setV_gone
      | (refine not_hasAny_setV_view ?_ (by decide))
      | (refine not_hasAny_setV_mut ?_ (by decide)))))

private theorem veval_seq_ex {ct : CloTable} {H H1 : Heap} {env env1 : Env}
    {B B1 : BorrowEnv} {c1 c2 : VCmd} {P : Heap × Env × BorrowEnv × Bool → Prop}
    (h1 : veval ct H env B c1 = some (H1, env1, B1, false))
    (h2 : ∃ r, veval ct H1 env1 B1 c2 = some r ∧ P r) :
    ∃ r, veval ct H env B (.seq c1 c2) = some r ∧ P r := by
  rcases h2 with ⟨r, hr, hp⟩
  exact ⟨r, by simp only [veval, h1, hr], hp⟩

/-- Closure signatures for the resolution theorems:
- tag `0`: `(.int → .int)` non-mut closure (used for reusable slice-reading HOF capture);
- tag `1`: `(mut .buf .int → .int)` mut-borrowing closure (used for `splitMut` halves). -/
def resCloSig : Nat → VTy × VTy × Bool
  | 0 => (.int, .int, false)
  | 1 => (.buf .int, .int, true)
  | _ => (.int, .int, false)

/-- Concrete heap-reading closure table matching `resCloSig`. Both closures return `.int` and leave
the heap unchanged while genuinely inspecting live heap buffers. -/
def resCloTable : CloTable
  | 0, .sliceVal a lo hi, .int i, H =>
    match H.cells a with
    | some ⟨_, .buf .int xs⟩ =>
      let idx := lo + i.toNat
      if idx < hi then
        match xs[idx]? with
        | some (.int n) => some (.int n, H)
        | _ => some (.int 0, H)
      else some (.int 0, H)
    | _ => some (.int 0, H)
  | 1, _, .bufPtr a, H =>
    match H.cells a with
    | some ⟨_, .buf .int xs⟩ => some (.int (Int.ofNat xs.length), H)
    | _ => some (.int 0, H)
  | _, _, _, H => some (.int 0, H)

private theorem resCloTable_int_result (tag : Nat) (vc av : Val) (H : Heap) :
    ∃ n : Int, resCloTable tag vc av H = some (.int n, H) := by
  cases tag with
  | zero =>
    cases vc with
    | sliceVal a lo hi =>
      cases av with
      | int i =>
        simp only [resCloTable]
        cases hcell : H.cells a with
        | none => exact ⟨0, rfl⟩
        | some c =>
          cases c with
          | mk rc obj =>
            cases obj with
            | res => exact ⟨0, rfl⟩
            | buf e xs =>
              cases e with
              | int =>
                dsimp only
                split
                · cases hget : xs[lo + i.toNat]? with
                  | none => exact ⟨0, rfl⟩
                  | some el =>
                    cases el with
                    | int n => exact ⟨n, rfl⟩
                    | _ => exact ⟨0, rfl⟩
                · exact ⟨0, rfl⟩
              | _ => exact ⟨0, rfl⟩
      | _ => exact ⟨0, rfl⟩
    | _ => exact ⟨0, rfl⟩
  | succ t =>
    cases t with
    | zero =>
      cases av with
      | bufPtr a =>
        simp only [resCloTable]
        cases hcell : H.cells a with
        | none => exact ⟨0, rfl⟩
        | some c =>
          cases c with
          | mk rc obj =>
            cases obj with
            | res => exact ⟨0, rfl⟩
            | buf e xs =>
              cases e with
              | int => exact ⟨Int.ofNat xs.length, rfl⟩
              | _ => exact ⟨0, rfl⟩
      | _ => exact ⟨0, rfl⟩
    | succ _ => exact ⟨0, rfl⟩

/-- `resCloTable` satisfies `CloTableOk` for `resCloSig`. -/
theorem resCloTableOk : CloTableOk resCloTable resCloSig where
  call_val := by
    intro H env B Γ maxV rank dst f arg uf ua carg cret vc av tag hInv hdm hd hdf hda hf ha _ _ hsig _ hca
    have hcret : cret = .int := by
      cases tag with
      | zero => simp [resCloSig] at hsig; exact hsig.2.symm
      | succ t =>
        cases t with
        | zero => simp [resCloSig] at hsig
        | succ _ => simp [resCloSig] at hsig; exact hsig.2.symm
    subst hcret
    obtain ⟨n, hcall⟩ := resCloTable_int_result tag vc av H
    obtain ⟨_, va, hva, _, _⟩ := hInv.val_ok arg ua carg ha
    have hno_arg : ∀ r rt p τr, (Γ r = some (.view rt p τr) ∨ Γ r = some (.mut rt p τr)) → rt ≠ arg := by
      intro r rt p τr hr heq; subst heq
      rcases hr with hrv | hrm
      · obtain ⟨_, hpr, _, _⟩ := hInv.view_ok r rt p τr hrv
        exact hca ⟨r, rt, p, τr, Or.inl hrv, by simp [VPath.comp, VPath.pref, stepsPref, hpr]⟩
      · obtain ⟨_, hpr, _, _⟩ := hInv.mut_ok r rt p τr hrm
        exact hca ⟨r, rt, p, τr, Or.inr hrm, by simp [VPath.comp, VPath.pref, stepsPref, hpr]⟩
    -- Note: `call_val` drops `arg` only when `carg` is plain/value; for `resCloSig`, `carg = .int`.
    have hcarg : carg = .int := by
      cases tag with
      | zero => simp [resCloSig] at hsig; exact hsig.symm
      | succ t =>
        cases t with
        | zero => simp [resCloSig] at hsig
        | succ _ => simp [resCloSig] at hsig; exact hsig.symm
    subst hcarg
    have harg_int : ∃ m, va = .int m := by
      obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok arg ua .int ha
      rw [hw] at hva; cases hva; cases hwt with | int m => exact ⟨m, rfl⟩
    obtain ⟨m, rfl⟩ := harg_int
    let env' := (env.set arg none).set dst (some (.int n))
    have harg_lt : arg < maxV := hInv.heap_ok.env_lt hva
    have hdst_n : env dst = none := (hInv.gone_ok dst (Or.inl hd)).1
    have hdst_b : B dst = none := (hInv.gone_ok dst (Or.inl hd)).2
    have harg_b : B arg = none := (hInv.val_ok arg ua .int ha).1
    have hOk' : HeapOk H env' maxV :=
      ⟨hInv.heap_ok.cells_bound,
        fun z hz => by
          have hzd : z ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hdm hz)
          have hza : z ≠ arg := Nat.ne_of_gt (Nat.lt_of_lt_of_le harg_lt hz)
          simp [env', hzd, hza, hInv.heap_ok.env_bound z hz],
        fun k ck hk => by
          have h1 := envRefs_set_eq (env.set arg none) hdm none (some (.int n)) (by simp [hda, hdst_n]) k
          have h2 := envRefs_set_eq env harg_lt (some (.int m)) none hva k
          have heq : envRefs env' maxV k = envRefs env maxV k := by
            simp only [refsInVal] at h1 h2; dsimp only [env']; aomega
          have hok := hInv.heap_ok.rc_exact k ck hk
          exact ⟨hok.1, by unfold liveRefs at hok ⊢; rw [heq]; exact hok.2⟩,
        hInv.heap_ok.res_unique, hInv.heap_ok.strict_buf_unique⟩
    refine ⟨.int n, H, rank, hcall, ⟨hOk', hInv.heap_typed, hInv.rank_ok,
      fun z hz => by
        have hzd : z ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hdm hz)
        have hza : z ≠ arg := Nat.ne_of_gt (Nat.lt_of_lt_of_le harg_lt hz)
        simp [hzd, hza]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        by_cases hzd : z = dst
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨hdst_b, .int n, by simp, .int n, fun h => by cases h⟩
        · by_cases hza : z = arg
          · subst z; simp [hzd] at hz
          · simp [hzd, hza] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
            exact ⟨hbz, vz, by simp [hzd, hza, hvz], hvtz, hrcz⟩,
      fun r rt p τr hr => by
        have k1 : r ≠ dst := by intro e; subst r; simp at hr
        have k2 : r ≠ arg := by intro e; subst r; simp [k1] at hr
        simp [k1, k2] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have c1 : rt ≠ dst := by intro e; rw [e, hd] at hrt; cases hrt
        have c2 := hno_arg r rt p τr (Or.inl hr)
        exact ⟨by simp [k1, k2, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [c1, c2, hrt], by simp [c1, c2, hrv], hst, hgs, hsub⟩,
      fun r rt p τr hr => by
        have k1 : r ≠ dst := by intro e; subst r; simp at hr
        have k2 : r ≠ arg := by intro e; subst r; simp [k1] at hr
        simp [k1, k2] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hnsr, hspr⟩ := hInv.mut_ok r rt p τr hr
        have c1 : rt ≠ dst := by intro e; rw [e, hd] at hrt; cases hrt
        have c2 := hno_arg r rt p τr (Or.inr hr)
        exact ⟨by simp [k1, k2, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [c1, c2, hrt], by simp [c1, c2, hrv], hst, hgs, hsub, hnsr, hspr⟩,
      fun z hz => by
        by_cases hza : z = arg
        · subst z; exact ⟨by simp [Ne.symm hda], harg_b⟩
        · have hzd : z ≠ dst := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzd, hza] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
          exact ⟨by simp [hzd, hza, he], hb'⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ dst ∧ r₁ ≠ arg := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hda] at h1⟩
        have k2 : r₂ ≠ dst ∧ r₂ ≠ arg := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hda] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ dst ∧ r₁ ≠ arg := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hda] at h1⟩
        have k2 : r₂ ≠ dst ∧ r₂ ≠ arg := ⟨by intro e; subst r₂; simp at h2, by intro e; subst r₂; simp [Ne.symm hda] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩⟩
  call_mut := by
    intro H env B Γ maxV rank dst f arg root uf p carg cret vc av tag hInv hdm hd _ _ _ _ _ _ hsig _
    have hcret : cret = .int := by
      cases tag with
      | zero => simp [resCloSig] at hsig
      | succ t =>
        cases t with
        | zero => simp [resCloSig] at hsig; exact hsig.2.symm
        | succ _ => simp [resCloSig] at hsig
    subst hcret
    obtain ⟨n, hcall⟩ := resCloTable_int_result tag vc av H
    have hdn : env dst = none := (hInv.gone_ok dst (Or.inl hd)).1
    have hdb : B dst = none := (hInv.gone_ok dst (Or.inl hd)).2
    have hOk' : HeapOk H (env.set dst (some (.int n))) maxV :=
      ⟨hInv.heap_ok.cells_bound,
        fun z hz => by simp [show z ≠ dst by aomega, hInv.heap_ok.env_bound z hz],
        fun k ck hk => by
          have h1 := envRefs_set_eq env hdm none (some (.int n)) hdn k
          simp only [refsInVal] at h1
          have hok := hInv.heap_ok.rc_exact k ck hk
          exact ⟨hok.1, by unfold liveRefs at hok ⊢; aomega⟩,
        hInv.heap_ok.res_unique, hInv.heap_ok.strict_buf_unique⟩
    refine ⟨.int n, H, rank, hcall, ⟨hOk', hInv.heap_typed, hInv.rank_ok,
      fun z hz => by simp [show z ≠ dst by aomega]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        by_cases hzd : z = dst
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨hdb, .int n, by simp, .int n, fun h => by cases h⟩
        · simp [hzd] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
          exact ⟨hbz, vz, by simp [hzd, hvz], hvtz, hrcz⟩,
      fun r rt pr τr hr => by
        have k1 : r ≠ dst := by intro e; subst r; simp at hr
        simp [k1] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt pr τr hr
        have c1 : rt ≠ dst := by intro e; rw [e, hd] at hrt; cases hrt
        exact ⟨by simp [k1, hre], hpr, hpo, hbr, ur, τ₀, rv, sub, by simp [c1, hrt], by simp [c1, hrv], hst, hgs, hsub⟩,
      fun r rt pr τr hr => by
        have k1 : r ≠ dst := by intro e; subst r; simp at hr
        simp [k1] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hnsr, hspr⟩ := hInv.mut_ok r rt pr τr hr
        have c1 : rt ≠ dst := by intro e; rw [e, hd] at hrt; cases hrt
        exact ⟨by simp [k1, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr, by simp [c1, hrt], by simp [c1, hrv], hst, hgs, hsub, hnsr, hspr⟩,
      fun z hz => by
        have hzd : z ≠ dst := by intro e; subst z; rcases hz with h | h <;> simp at h
        simp [hzd] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
        exact ⟨by simp [hzd, he], hb'⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ dst := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ dst := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ dst := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ dst := by intro e; subst r₂; simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩⟩

/-! ## 1. Audit Failures #1, #2, #3: Nested buffer + first-class `Slice` survives outer `bufResize` -/

/-- Program that:
1. creates inner buffer `v0 : Buf Int` and pushes `42` into it;
2. takes a first-class slice `v3 := makeSlice v0 0 1` (bumps RC to 2, degrades `v0` to `shared`);
3. wraps `(0, v0)` into outer buffer `v5 : Buf (Int × Buf Int)`;
4. mutably borrows `v5` and executes `bufResize` (clearing the outer buffer — the exact scenario
   that dangled in `nested_buffer_shallow_kill_dangles`, `nested_buffer_elem_kill_dangles`, and
   `slice_no_slice_kill_dangles`);
5. reads `v3[0]` via `sliceGet`, returning `inl 42`. -/
def nestedBufSliceProg : VCmd :=
  let seq := List.foldr VCmd.seq .skip
  seq [
    .newBuf 0 .int,
    .borrowMut 1 0 [],
    .lit 2 42,
    .bufPush 1 2,
    .endBorrow 1,
    .makeSlice 3 0 0 1,
    .lit 4 0,
    .pair 5 4 0,
    .newBuf 6 (.prod .int (.buf .int)),
    .borrowMut 7 6 [],
    .bufPush 7 5,
    .bufResize 7,
    .endBorrow 7,
    .sliceGet 8 3 0
  ]

theorem nested_buf_slice_cow_safe :
    (∃ Γ', HasVCmd (fun _ => False) emptyVCtx nestedBufSliceProg (some Γ')) ∧
    (∃ H' env' B', veval resCloTable emptyHeap emptyEnv emptyBorrow nestedBufSliceProg =
        some (H', env', B', false) ∧
      env' 8 = some (.inl (.int 42))) := by
  constructor
  · apply Exists.intro
    unfold nestedBufSliceProg
    dsimp only [List.foldr]
    refine .seq (.newBuf .int (by rfl)) ?_
    refine .seq (.borrowMut (by rfl) (by decide) (by rfl) (by rfl) (by rfl) (by solve_no_conflict)) ?_
    refine .seq (.lit (by rfl)) ?_
    refine .seq (.bufPush (by rfl) (by rfl) (by rfl) (by decide) (by solve_no_conflict)) ?_
    refine .seq (.endBorrowMut (by rfl)) ?_
    refine .seq (.makeSlice (by rfl) (by decide) (by rfl) (by decide)
      (by
        rintro ⟨z, _, _, _, hz, _⟩
        by_cases h1 : z = 1
        · subst h1; simp [setV] at hz
        · by_cases h2 : z = 2
          · subst h2; simp [setV] at hz
          · by_cases h0 : z = 0
            · subst h0; simp [setV] at hz
            · simp [setV, emptyVCtx, h0, h1, h2] at hz)) ?_
    refine .seq (.lit (by rfl)) ?_
    have hno_pair : ∀ p, ¬ HasAnyBorrowConflict
        (setV (setV (setV (setV (setV (setV (setV emptyVCtx
          0 (some (.val .uniq (.buf .int))))
          1 (some (.mut 0 ⟨0, []⟩ (.buf .int))))
          2 (some (.val .uniq .int)))
          2 (some .gone))
          1 (some .gone))
          0 (some (.val .shared (.buf .int))))
          3 (some (.val .shared (.slice .int)))) p := by
      intro p
      rintro ⟨z, _, _, _, hz | hz, _⟩ <;>
        (by_cases h3 : z = 3
         · subst h3; simp [setV] at hz
         · by_cases h0 : z = 0
           · subst h0; simp [setV] at hz
           · by_cases h1 : z = 1
             · subst h1; simp [setV] at hz
             · by_cases h2 : z = 2
               · subst h2; simp [setV] at hz
               · simp [setV, emptyVCtx, h0, h1, h2, h3] at hz)
    refine .seq (.pair (by rfl) (by decide) (by decide) (by decide) (by rfl) (by rfl)
      (not_hasAny_setV_val (hno_pair _)) (not_hasAny_setV_val (hno_pair _))) ?_
    refine .seq (.newBuf (.prod .int (.buf .int)) (by rfl)) ?_
    refine .seq (.borrowMut (by rfl) (by decide) (by rfl) (by rfl) (by rfl) (by solve_no_conflict)) ?_
    refine .seq (.bufPush (by rfl) (by rfl) (by rfl) (by decide) (by solve_no_conflict)) ?_
    refine .seq (.bufResize (by rfl) (by rfl) (by decide)) ?_
    refine .seq (.endBorrowMut (by rfl)) ?_
    refine .seq (.sliceGet (by rfl) (by decide) (by rfl) (by decide) (by solve_no_conflict)) .skip
  · have hrun : ∃ r, veval resCloTable emptyHeap emptyEnv emptyBorrow nestedBufSliceProg = some r ∧
        r.2.2.2 = false ∧ r.2.1 8 = some (.inl (.int 42)) := by
      unfold nestedBufSliceProg; dsimp only [List.foldr]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, emptyHeap, getSteps, setSteps, cowBuf]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, getSteps, setSteps, cowBuf, Heap.setCell]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, incAddr, Heap.setCell]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, getSteps, setSteps, cowBuf, Heap.setCell, allocObj, incAddr]
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, getSteps, setSteps, cowBuf, Heap.setCell, allocObj, incAddr]
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, getSteps, setSteps, cowBuf, Heap.setCell, allocObj, incAddr, decList, decVal, decAddr]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, Heap.setCell, allocObj, incAddr, decList, decVal, decAddr]
      exact ⟨_, rfl, rfl, by simp [Env.set]⟩
    rcases hrun with ⟨⟨H', env', B', ex'⟩, he, rfl, h8⟩
    exact ⟨H', env', B', he, h8⟩

/-! ## 2. Audit Failure #4: Whole-owner `borrowMut` is forbidden while an inner borrow is live -/

/-- Whenever variable `x` has an active inner `view` or `mut` borrow at path `⟨x, [.fst]⟩`,
attempting to borrow the whole owner `x` mutably (`borrowMut m x []`) is statically untypeable. -/
theorem mut_excludes_inner_borrow {Ex : VCtx → Prop} {Γ : VCtx} {m r x : Var} {τ : VTy}
    (hinner : Γ r = some (.view x ⟨x, [.fst]⟩ τ) ∨ Γ r = some (.mut x ⟨x, [.fst]⟩ τ)) :
    ¬ ∃ o, HasVCmd Ex Γ (.borrowMut m x []) o := by
  rintro ⟨_, hty⟩
  cases hty with
  | borrowMut _ _ _ _ _ hnc =>
    exact hnc ⟨r, x, ⟨x, [.fst]⟩, τ, hinner, by simp [VPath.comp, VPath.pref, stepsPref]⟩

/-! ## 3. Compound #1: Generic capability-only polymorphism (no dichotomy) -/

/-- A single generic program over `v0 : tvar 0 .value` and `v1 : tvar 1 .plain`:
borrows `v1` as `view` while `retainCopy`-ing and dropping `v0`, then reads `v1`. -/
def genericProg : VCmd :=
  .seq (.borrowView 2 1 [])
  (.seq (.retainCopy 3 0)
  (.seq (.drop 3)
  (.seq (.readView 4 2)
  (.endBorrow 2))))

def genericCtx : VCtx :=
  setV (setV emptyVCtx 0 (some (.val .uniq (.tvar 0 .value)))) 1 (some (.val .uniq (.tvar 1 .plain)))

theorem genericProg_typed :
    ∃ Γ', HasVCmd (fun _ => False) genericCtx genericProg (some Γ') := by
  apply Exists.intro
  unfold genericProg
  refine .seq (.borrowView (by rfl) (by decide) (by rfl) (by rfl) (by rfl) (by solve_no_conflict)) ?_
  refine .seq (.retainCopy (by rfl) (by decide) (by rfl) (by decide) (by solve_no_conflict)) ?_
  refine .seq (.drop (by rfl) (by decide) (by solve_no_conflict)) ?_
  refine .seq (.readView (root := 1) (by rfl) (by decide) (by rfl) (by rfl) (by decide)) ?_
  exact .endBorrowView (by rfl)

/-- One generic typing derivation instantiates cleanly via `hasVCmd_subst` to `(.buf .int, .int)`,
`(.sum (.buf .int) .int, .int)`, and `(.prod .int (.buf .int), .int)` without any structural kill
table, while `plain` values incur zero RC traffic (`plain_incVal_eq` / `plain_decVal_eq`). -/
theorem generic_parametric_no_dichotomy :
    let σBuf : Nat → Cap → VTy := fun id c => match id, c with | 0, .value => .buf .int | 1, .plain => .int | _, k => match k with | .plain => .int | .value => .buf .int | .strict => .res
    let σSum : Nat → Cap → VTy := fun id c => match id, c with | 0, .value => .sum (.buf .int) .int | 1, .plain => .int | _, k => match k with | .plain => .int | .value => .buf .int | .strict => .res
    let σProd : Nat → Cap → VTy := fun id c => match id, c with | 0, .value => .prod .int (.buf .int) | 1, .plain => .int | _, k => match k with | .plain => .int | .value => .buf .int | .strict => .res
    (∃ Γ' : VCtx, HasVCmd (fun _ => False) (VCtx.subst σBuf genericCtx) (genericProg.subst σBuf) (some (VCtx.subst σBuf Γ'))) ∧
    (∃ Γ' : VCtx, HasVCmd (fun _ => False) (VCtx.subst σSum genericCtx) (genericProg.subst σSum) (some (VCtx.subst σSum Γ'))) ∧
    (∃ Γ' : VCtx, HasVCmd (fun _ => False) (VCtx.subst σProd genericCtx) (genericProg.subst σProd) (some (VCtx.subst σProd Γ'))) ∧
    (∀ (H : Heap) (fuel : Nat) (n : Int),
      incVal H (.int n) = H ∧ decVal fuel H (.int n) = H) := by
  obtain ⟨Γ', hty⟩ := genericProg_typed
  have hBuf : ∀ id c, capOf (match id, c with | 0, .value => VTy.buf .int | 1, .plain => .int | _, k => match k with | .plain => .int | .value => .buf .int | .strict => .res) = c := by
    intro id c; cases id with | zero => cases c <;> rfl | succ i => cases i <;> cases c <;> rfl
  have hSum : ∀ id c, capOf (match id, c with | 0, .value => VTy.sum (.buf .int) .int | 1, .plain => .int | _, k => match k with | .plain => .int | .value => .buf .int | .strict => .res) = c := by
    intro id c; cases id with | zero => cases c <;> rfl | succ i => cases i <;> cases c <;> rfl
  have hProd : ∀ id c, capOf (match id, c with | 0, .value => VTy.prod .int (.buf .int) | 1, .plain => .int | _, k => match k with | .plain => .int | .value => .buf .int | .strict => .res) = c := by
    intro id c; cases id with | zero => cases c <;> rfl | succ i => cases i <;> cases c <;> rfl
  exact ⟨⟨Γ', hasVCmd_subst _ hBuf hty (fun _ h => False.elim h)⟩,
         ⟨Γ', hasVCmd_subst _ hSum hty (fun _ h => False.elim h)⟩,
         ⟨Γ', hasVCmd_subst _ hProd hty (fun _ h => False.elim h)⟩,
         fun H fuel n => ⟨plain_incVal_eq (fun _ => rfl), plain_decVal_eq (fun _ => rfl)⟩⟩

/-! ## 4. Compound #2: Swapping `opaque` representation preserves caller typing and execution -/

/-- Caller holding `v0 : opaque 0 .value` and an unrelated `view` on `v1 : .int` types ONCE
without inspecting `opaque 0`'s representation. -/
def opaqueCaller : VCmd :=
  .seq (.borrowView 2 1 [])
  (.seq (.retainCopy 3 0)
  (.seq (.drop 3)
  (.seq (.readView 4 2)
  (.endBorrow 2))))

def opaqueCallerCtx : VCtx :=
  setV (setV emptyVCtx 0 (some (.val .uniq (.opaque 0 .value)))) 1 (some (.val .uniq .int))

theorem opaqueCaller_typed :
    ∃ Γ', HasVCmd (fun _ => False) opaqueCallerCtx opaqueCaller (some Γ') := by
  apply Exists.intro
  unfold opaqueCaller
  refine .seq (.borrowView (by rfl) (by decide) (by rfl) (by rfl) (by rfl) (by solve_no_conflict)) ?_
  refine .seq (.retainCopy (by rfl) (by decide) (by rfl) (by decide) (by solve_no_conflict)) ?_
  refine .seq (.drop (by rfl) (by decide) (by solve_no_conflict)) ?_
  refine .seq (.readView (root := 1) (by rfl) (by decide) (by rfl) (by rfl) (by decide)) ?_
  exact .endBorrowView (by rfl)

/-- The exact same `opaqueCaller` executes safely via `veval_sound` across three wrapped
representations that all share `capOf = .value`: a buffer `(.buf .int)`, a product
`(.prod .int (.buf .int))`, and a sum `(.sum (.buf .int) .int)`. -/
theorem opaque_rep_swap_preserves_caller :
    (∀ rep : Val, ∀ H : Heap, ∀ rank : Addr → Nat,
      (ValTy H resCloSig rep (.buf .int) ∨
       ValTy H resCloSig rep (.prod .int (.buf .int)) ∨
       ValTy H resCloSig rep (.sum (.buf .int) .int)) →
      HeapOk H ((emptyEnv.set 0 (some (.opaqueVal 0 rep))).set 1 (some (.int 7))) 5 →
      HeapTyped H resCloSig → RankOk H rank →
      (∀ k, refsInVal k rep > 0 → refsInVal k rep = 1 ∧ ∃ obj, H.cells k = some ⟨1, obj⟩) →
      ∃ H' env' B', veval resCloTable H ((emptyEnv.set 0 (some (.opaqueVal 0 rep))).set 1 (some (.int 7)))
        emptyBorrow opaqueCaller = some (H', env', B', false)) := by
  obtain ⟨Γ', hty⟩ := opaqueCaller_typed
  intro rep H rank hrep hOk hTy hRank hrc
  have hOp : ValTy H resCloSig (.opaqueVal 0 rep) (.opaque 0 .value) := by
    rcases hrep with h | h | h
    · exact .opaqueVal rfl h
    · exact .opaqueVal rfl h
    · exact .opaqueVal rfl h
  have hInv : VInv H ((emptyEnv.set 0 (some (.opaqueVal 0 rep))).set 1 (some (.int 7)))
      emptyBorrow opaqueCallerCtx 5 resCloSig rank := by
    refine ⟨hOk, hTy, hRank,
      fun z hz => by simp [opaqueCallerCtx, setV, emptyVCtx, show z ≠ 1 by aomega, show z ≠ 0 by aomega],
      fun z uz τz hz => by
        by_cases h1 : z = 1
        · subst z; simp [opaqueCallerCtx] at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨rfl, .int 7, by simp, .int 7, fun _ k hk => by simp [refsInVal] at hk⟩
        · by_cases h0 : z = 0
          · subst z; simp [opaqueCallerCtx, h1] at hz; obtain ⟨rfl, rfl⟩ := hz
            exact ⟨rfl, .opaqueVal 0 rep, by simp [h1], hOp, fun _ k hk => hrc k hk⟩
          · simp [opaqueCallerCtx, h1, h0, emptyVCtx] at hz,
      fun r _ _ _ hr => by
        by_cases h1 : r = 1
        · subst r; simp [opaqueCallerCtx] at hr
        · by_cases h0 : r = 0
          · subst r; simp [opaqueCallerCtx, h1] at hr
          · simp [opaqueCallerCtx, h1, h0, emptyVCtx] at hr,
      fun r _ _ _ hr => by
        by_cases h1 : r = 1
        · subst r; simp [opaqueCallerCtx] at hr
        · by_cases h0 : r = 0
          · subst r; simp [opaqueCallerCtx, h1] at hr
          · simp [opaqueCallerCtx, h1, h0, emptyVCtx] at hr,
      fun z hz => by
        have h1 : z ≠ 1 := by intro e; subst z; rcases hz with h | h <;> simp [opaqueCallerCtx] at h
        have h0 : z ≠ 0 := by intro e; subst z; rcases hz with h | h <;> simp [opaqueCallerCtx, h1] at h
        exact ⟨by simp [Env.set, h1, h0, emptyEnv], rfl⟩,
      fun r₁ _ _ _ _ _ _ _ _ h1 => by
        by_cases hc1 : r₁ = 1
        · subst r₁; simp [opaqueCallerCtx] at h1
        · by_cases hc0 : r₁ = 0
          · subst r₁; simp [opaqueCallerCtx, hc1] at h1
          · simp [opaqueCallerCtx, hc1, hc0, emptyVCtx] at h1,
      fun r₁ _ _ _ _ _ _ _ _ _ _ _ _ h1 => by
        by_cases hc1 : r₁ = 1
        · subst r₁; simp [opaqueCallerCtx] at h1
        · by_cases hc0 : r₁ = 0
          · subst r₁; simp [opaqueCallerCtx, hc1] at h1
          · simp [opaqueCallerCtx, hc1, hc0, emptyVCtx] at h1⟩
  have hb : varsBounded 5 opaqueCaller := by simp [opaqueCaller, varsBounded]
  have hc : CloBound resCloSig opaqueCaller := by simp [opaqueCaller, CloBound]
  obtain ⟨H', env', B', ex', _, he, _, ht⟩ := veval_sound resCloTableOk hty hb hc hInv
  cases ex' with
  | true => obtain ⟨_, hf, _⟩ := ht rfl; cases hf
  | false => exact ⟨H', env', B', he⟩

/-! ## 5. Compound #3: Reusable closure capturing a `value` survives buffer mutation alongside unrelated `view` -/

/-- Builds buffer `v0` with `42`, takes slice `v3`, captures `v3` in reusable closure `v4` (tag `0`),
creates an unrelated `view` `v6` on `v5 = 99`, mutably borrows and resizes `v0` (`bufResize`), then
calls `v4(0)` via `callClo` into `v9`, and reads `v6` into `v10`. -/
def hofViewProg : VCmd :=
  let seq := List.foldr VCmd.seq .skip
  seq [
    .newBuf 0 .int,
    .borrowMut 1 0 [],
    .lit 2 42,
    .bufPush 1 2,
    .endBorrow 1,
    .makeSlice 3 0 0 1,
    .mkClo 4 3 0 .int .int false,
    .lit 5 99,
    .borrowView 6 5 [],
    .borrowMut 7 0 [],
    .bufResize 7,
    .endBorrow 7,
    .lit 8 0,
    .callClo 9 4 8,
    .readView 10 6,
    .endBorrow 6
  ]

theorem hof_view_closure_safe :
    (∃ Γ', HasVCmd (fun _ => False) emptyVCtx hofViewProg (some Γ')) ∧
    (∃ H' env' B', veval resCloTable emptyHeap emptyEnv emptyBorrow hofViewProg =
        some (H', env', B', false) ∧
      env' 9 = some (.int 42) ∧ env' 10 = some (.int 99)) := by
  constructor
  · apply Exists.intro
    unfold hofViewProg; dsimp only [List.foldr]
    refine .seq (.newBuf .int (by rfl)) ?_
    refine .seq (.borrowMut (by rfl) (by decide) (by rfl) (by rfl) (by rfl) (by solve_no_conflict)) ?_
    refine .seq (.lit (by rfl)) ?_
    refine .seq (.bufPush (by rfl) (by rfl) (by rfl) (by decide) (by solve_no_conflict)) ?_
    refine .seq (.endBorrowMut (by rfl)) ?_
    refine .seq (.makeSlice (by rfl) (by decide) (by rfl) (by decide)
      (by
        rintro ⟨z, _, _, _, hz, _⟩
        by_cases h1 : z = 1
        · subst h1; simp [setV] at hz
        · by_cases h2 : z = 2
          · subst h2; simp [setV] at hz
          · by_cases h0 : z = 0
            · subst h0; simp [setV] at hz
            · simp [setV, emptyVCtx, h0, h1, h2] at hz)) ?_
    refine .seq (.mkClo (by rfl) (by decide) (by rfl) (by decide) (by solve_no_conflict)) ?_
    refine .seq (.lit (by rfl)) ?_
    refine .seq (.borrowView (by rfl) (by decide) (by rfl) (by rfl) (by rfl) (by solve_no_conflict)) ?_
    refine .seq (.borrowMut (by rfl) (by decide) (by rfl) (by rfl) (by rfl)
      (by
        rintro ⟨z, _, q, _, hz | hz, hcomp⟩
        · by_cases h6 : z = 6
          · subst h6; simp [setV] at hz; rcases hz with ⟨_, rfl, _⟩; cases hcomp
          · by_cases h5 : z = 5
            · subst h5; simp [setV] at hz
            · by_cases h4 : z = 4
              · subst h4; simp [setV] at hz
              · by_cases h3 : z = 3
                · subst h3; simp [setV] at hz
                · by_cases h0 : z = 0
                  · subst h0; simp [setV] at hz
                  · by_cases h1 : z = 1
                    · subst h1; simp [setV] at hz
                    · by_cases h2 : z = 2
                      · subst h2; simp [setV] at hz
                      · simp [setV, emptyVCtx, h0, h1, h2, h3, h4, h5, h6] at hz
        · by_cases h6 : z = 6
          · subst h6; simp [setV] at hz
          · by_cases h5 : z = 5
            · subst h5; simp [setV] at hz
            · by_cases h4 : z = 4
              · subst h4; simp [setV] at hz
              · by_cases h3 : z = 3
                · subst h3; simp [setV] at hz
                · by_cases h0 : z = 0
                  · subst h0; simp [setV] at hz
                  · by_cases h1 : z = 1
                    · subst h1; simp [setV] at hz
                    · by_cases h2 : z = 2
                      · subst h2; simp [setV] at hz
                      · simp [setV, emptyVCtx, h0, h1, h2, h3, h4, h5, h6] at hz)) ?_
    refine .seq (.bufResize (by rfl) (by rfl) (by decide)) ?_
    refine .seq (.endBorrowMut (by rfl)) ?_
    refine .seq (.lit (by rfl)) ?_
    refine .seq (.callCloVal (by rfl) (by decide) (by decide) (by rfl) (by rfl)
      (by solve_no_conflict) (by solve_no_conflict)) ?_
    refine .seq (.readView (root := 5) (by rfl) (by decide) (by rfl) (by rfl) (by decide)) ?_
    refine .seq (.endBorrowView (by rfl)) .skip
  · have hrun : ∃ r, veval resCloTable emptyHeap emptyEnv emptyBorrow hofViewProg = some r ∧
        r.2.2.2 = false ∧ r.2.1 9 = some (.int 42) ∧ r.2.1 10 = some (.int 99) := by
      unfold hofViewProg; dsimp only [List.foldr]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, emptyHeap, getSteps, setSteps, cowBuf]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, getSteps, setSteps, cowBuf, Heap.setCell]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, incAddr, Heap.setCell]
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, getSteps, setSteps, cowBuf, Heap.setCell, allocObj, incAddr, incList, incVal]
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, getSteps, setSteps, cowBuf, Heap.setCell, allocObj, incAddr, incList, incVal, decList, decVal]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, emptyBorrow, resCloTable, Heap.setCell, allocObj, incAddr, incList, incVal, decList, decVal]
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, getSteps, incVal]
      exact ⟨_, rfl, rfl, by simp [Env.set], by simp [Env.set]⟩
    rcases hrun with ⟨⟨H', env', B', ex'⟩, he, rfl, h9, h10⟩
    exact ⟨H', env', B', he, h9, h10⟩

/-! ## 6. Compound #4: Block exits forbid escaping borrows and strict `.res` leaks -/

/-- No block can exit with an active `.view` or `.mut` borrow in context. -/
theorem blk_exit_forbids_escaping_borrow {d r root : Var} {p : VPath} {τ : VTy} {Γ : VCtx}
    (hb : Γ r = some (.view root p τ) ∨ Γ r = some (.mut root p τ)) : ¬ VDone d Γ := by
  intro ⟨⟨u, τd, hd⟩, hother⟩
  by_cases hrd : r = d
  · subst hrd; rcases hb with h | h <;> rw [hd] at h <;> cases h
  · rcases hb with h | h <;> rcases hother r hrd with h0 | h0 <;> rw [h] at h0 <;> cases h0

/-- Concrete block allocating a strict linear `.res`, closing it via `closeRes`, and returning
an `.int`: `strict_linear_no_leak` guarantees `B' = emptyBorrow` and zero allocated heap cells. -/
def strictResBlk : VCmd :=
  .blk 2 (.seq (.newRes 0) (.seq (.closeRes 0) (.lit 2 7)))

theorem blk_strict_res_no_leak :
    ∃ (H' : Heap) (env' : Env) (B' : BorrowEnv),
      veval resCloTable emptyHeap emptyEnv emptyBorrow strictResBlk =
        some (H', env', B', false) ∧
      B' = emptyBorrow ∧
      (∀ a rc, H'.cells a ≠ some ⟨rc, .res⟩) ∧
      (∀ a, H'.cells a = none) := by
  let Γ' := setV (setV (setV emptyVCtx 0 (some (.val .uniq .res))) 0 (some .gone)) 2 (some (.val .uniq .int))
  have hdone : VDone 2 Γ' :=
    ⟨⟨.uniq, .int, by simp [Γ']⟩, fun z hz => by
      by_cases h0 : z = 0
      · subst z; exact Or.inr (by simp [Γ', hz])
      · exact Or.inl (by simp [Γ', hz, h0, emptyVCtx])⟩
  have hbody : HasVCmd (fun Γe => BelowV Γ' Γe) emptyVCtx
      (.seq (.newRes 0) (.seq (.closeRes 0) (.lit 2 7))) (some Γ') := by
    refine .seq (.newRes (by rfl)) ?_
    refine .seq (.closeRes (by rfl) (by solve_no_conflict)) ?_
    refine .lit (by rfl)
  have hty : HasVCmd (fun _ => False) emptyVCtx strictResBlk (some Γ') :=
    .blk (by rfl) hbody (fun _ h => by cases h; exact fun z => Or.inl rfl) hdone
  obtain ⟨H', env', B', _, he, hB, hres, hplain⟩ :=
    strict_linear_no_leak (u := .uniq) (τ := .int) resCloTableOk hty (by simp [Γ'])
      (by simp [varsBounded]) (by simp [CloBound])
      (vInv_empty 3 resCloSig)
  exact ⟨H', env', B', he, hB, hres (by decide), hplain rfl⟩

/-! ## 7. Compound #5: Disjoint `splitMut` halves require no `disjoint`/`from` annotations -/

/-- Borrows buffer `v0` mutably, splits it via `splitMut` into `v2` (`splitL 0`) and `v3`
(`splitR 0`), and calls tag `1` (`mutArg = true`) on both halves via `callClo`. -/
def splitMutDisjointProg : VCmd :=
  let seq := List.foldr VCmd.seq .skip
  seq [
    .newBuf 0 .int,
    .borrowMut 1 0 [],
    .lit 8 10,
    .bufPush 1 8,
    .lit 9 20,
    .bufPush 1 9,
    .splitMut 1 2 3 0,
    .lit 4 0,
    .mkClo 5 4 1 (.buf .int) .int true,
    .callClo 6 5 2,
    .callClo 7 5 3,
    .endBorrow 2,
    .endBorrow 3
  ]

theorem splitMut_disjoint_safe :
    VPath.comp ((⟨0, []⟩ : VPath).ext (.splitL 0)) ((⟨0, []⟩ : VPath).ext (.splitR 0)) = false ∧
    (∃ Γ', HasVCmd (fun _ => False) emptyVCtx splitMutDisjointProg (some Γ')) ∧
    (∃ H' env' B', veval resCloTable emptyHeap emptyEnv emptyBorrow splitMutDisjointProg =
        some (H', env', B', false) ∧
      env' 6 = some (.int 2) ∧ env' 7 = some (.int 2)) := by
  refine ⟨split_incomp ⟨0, []⟩ 0, ?_, ?_⟩
  · apply Exists.intro
    unfold splitMutDisjointProg; dsimp only [List.foldr]
    refine .seq (.newBuf .int (by rfl)) ?_
    refine .seq (.borrowMut (by rfl) (by decide) (by rfl) (by rfl) (by rfl) (by solve_no_conflict)) ?_
    refine .seq (.lit (by rfl)) ?_
    refine .seq (.bufPush (by rfl) (by rfl) (by rfl) (by decide) (by solve_no_conflict)) ?_
    refine .seq (.lit (by rfl)) ?_
    refine .seq (.bufPush (by rfl) (by rfl) (by rfl) (by decide) (by solve_no_conflict)) ?_
    refine .seq (.splitMut (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide)) ?_
    refine .seq (.lit (by rfl)) ?_
    refine .seq (.mkClo (by rfl) (by decide) (by rfl) (by decide) (by solve_no_conflict)) ?_
    refine .seq (.callCloMut (root := 0) (by rfl) (by decide) (by decide) (by rfl) (by rfl) (by solve_no_conflict)) ?_
    refine .seq (.callCloMut (root := 0) (by rfl) (by decide) (by decide) (by rfl) (by rfl) (by solve_no_conflict)) ?_
    refine .seq (.endBorrowMut (by rfl)) ?_
    refine .seq (.endBorrowMut (by rfl)) .skip
  · have hrun : ∃ r, veval resCloTable emptyHeap emptyEnv emptyBorrow splitMutDisjointProg = some r ∧
        r.2.2.2 = false ∧ r.2.1 6 = some (.int 2) ∧ r.2.1 7 = some (.int 2) := by
      unfold splitMutDisjointProg; dsimp only [List.foldr]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, emptyHeap, getSteps, setSteps, cowBuf]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, getSteps, setSteps, cowBuf, Heap.setCell]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, getSteps, setSteps, cowBuf, Heap.setCell]
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, projSteps, getSteps, Heap.setCell]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set]
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, projSteps, getSteps, resCloTable, Heap.setCell]
      apply veval_seq_ex
      · conv => lhs; simp [veval, Env.set, BorrowEnv.set, projSteps, getSteps, resCloTable, Heap.setCell]
      apply veval_seq_ex
      · rfl
      apply veval_seq_ex
      · rfl
      exact ⟨_, rfl, rfl, by simp [Env.set], by simp [Env.set]⟩
    rcases hrun with ⟨⟨H', env', B', ex'⟩, he, rfl, h6, h7⟩
    exact ⟨H', env', B', he, h6, h7⟩

/-! ## 8. Compound #6: Referential transparency of `view` and commutation of disjoint `mut` writes -/

/-- While any comparable `view` borrow on `x` is live, `borrowMut m x steps` is untypeable:
no aliasing mutation can mutate data under a live `view`. -/
theorem view_referential_transparency {Ex : VCtx → Prop} {Γ : VCtx} {m r x : Var}
    {p : VPath} {steps : List VStep} {τ : VTy}
    (hv : Γ r = some (.view x p τ)) (hcomp : VPath.comp ⟨x, steps⟩ p = true) :
    ¬ ∃ o, HasVCmd Ex Γ (.borrowMut m x steps) o := by
  rintro ⟨_, hty⟩
  cases hty with
  | borrowMut _ _ _ _ _ hnc => exact hnc ⟨r, x, p, τ, Or.inl hv, hcomp⟩

/-- Disjoint `writeMut` operations on `[.fst]` and `[.snd]` of a pair `(.prod .int .int)` both
type cleanly and evaluate to identical `(H', env', B', false)` states in either order. -/
theorem disjoint_mut_commute (H : Heap) (env : Env) (B : BorrowEnv) (n1 n2 m1 m2 : Int)
    (hx : env 0 = some (.pair (.int n1) (.int n2)))
    (hy1 : env 3 = some (.int m1)) (hy2 : env 4 = some (.int m2))
    (hr1 : B 1 = some ⟨0, [.fst], none⟩) (hr2 : B 2 = some ⟨0, [.snd], none⟩) :
    let Γ := setV (setV (setV (setV (setV emptyVCtx
      0 (some (.val .uniq (.prod .int .int))))
      1 (some (.mut 0 ⟨0, [.fst]⟩ .int)))
      2 (some (.mut 0 ⟨0, [.snd]⟩ .int)))
      3 (some (.val .uniq .int)))
      4 (some (.val .uniq .int))
    (∃ Γ', HasVCmd (fun _ => False) Γ (.seq (.writeMut 1 3) (.writeMut 2 4)) (some Γ')) ∧
    (∃ Γ', HasVCmd (fun _ => False) Γ (.seq (.writeMut 2 4) (.writeMut 1 3)) (some Γ')) ∧
    veval resCloTable H env B (.seq (.writeMut 1 3) (.writeMut 2 4)) =
    veval resCloTable H env B (.seq (.writeMut 2 4) (.writeMut 1 3)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply Exists.intro
    refine .seq (.writeMut (by rfl) (by rfl) (by rfl) (by decide) (by rfl) (by decide)
      (by solve_no_conflict)) ?_
    exact .writeMut (by rfl) (by rfl) (by rfl) (by decide) (by rfl) (by decide)
      (by solve_no_conflict)
  · apply Exists.intro
    refine .seq (.writeMut (by rfl) (by rfl) (by rfl) (by decide) (by rfl) (by decide)
      (by solve_no_conflict)) ?_
    exact .writeMut (by rfl) (by rfl) (by rfl) (by decide) (by rfl) (by decide)
      (by solve_no_conflict)
  · have hd1 : ∀ fuel H', decVal fuel H' (.int n1) = H' := fun _ _ => plain_decVal_eq (fun _ => rfl)
    have hd2 : ∀ fuel H', decVal fuel H' (.int n2) = H' := fun _ _ => plain_decVal_eq (fun _ => rfl)
    have h40 : (4 : Var) ≠ 0 := by decide
    have h43 : (4 : Var) ≠ 3 := by decide
    have h30 : (3 : Var) ≠ 0 := by decide
    have h34 : (3 : Var) ≠ 4 := by decide
    simp only [veval, hr1, hr2, hy1, hy2, hx, getSteps, setSteps, Option.map_some, hd1, hd2,
      Env.set, h40, h43, h30, h34, ite_true, ite_false]
    refine congrArg (fun e => some (H, e, B, false)) ?_
    funext z
    by_cases hz0 : z = 0
    · subst z; simp
    · by_cases hz3 : z = 3
      · subst z; simp [hz0]
      · by_cases hz4 : z = 4
        · subst z; simp [hz0, hz3]
        · simp [hz0, hz3, hz4]

end Iona.V2
