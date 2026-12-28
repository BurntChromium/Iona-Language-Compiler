import Iona.V2.Typing
import Iona.V2.HeapLemmas

/-!
Unified V2 memory model — full progress, preservation, borrow exclusivity, zero-copy fast path,
and strict-resource leak-freedom theorems (`veval_sound`, `strict_linear_no_leak`,
`mut_cow_zero_copy_when_uniq`).

No `sorry`, no custom `axiom`s.
-/

namespace Iona.V2

/-! ## 1. Path and step helpers -/

def splitOnly : List VStep → Bool
  | [] => true
  | .splitL _ :: s | .splitR _ :: s => splitOnly s
  | _ :: _ => false

def validSteps : List VStep → Bool
  | [] => true
  | .fst :: s | .snd :: s => validSteps s
  | .splitL _ :: s | .splitR _ :: s => splitOnly s

theorem prodOnly_projSteps_eq : ∀ s : List VStep, prodOnly s = true → projSteps s = s
  | [], _ => rfl
  | .fst :: s, h => by simp [projSteps, prodOnly_projSteps_eq s h]
  | .snd :: s, h => by simp [projSteps, prodOnly_projSteps_eq s h]
  | .splitL _ :: _, h | .splitR _ :: _, h => by simp [prodOnly] at h

theorem prodOnly_projSteps (s : List VStep) : prodOnly (projSteps s) = true := by
  induction s with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [projSteps, prodOnly, ih]

theorem prodOnly_validSteps : ∀ s : List VStep, prodOnly s = true → validSteps s = true
  | [], _ => rfl
  | .fst :: s, h => prodOnly_validSteps s h
  | .snd :: s, h => prodOnly_validSteps s h
  | .splitL _ :: _, h | .splitR _ :: _, h => by simp [prodOnly] at h

theorem prodOnly_hasSplit_false : ∀ s : List VStep, prodOnly s = true → hasSplit s = false
  | [], _ => rfl
  | .fst :: s, h => prodOnly_hasSplit_false s h
  | .snd :: s, h => prodOnly_hasSplit_false s h
  | .splitL _ :: _, h | .splitR _ :: _, h => by simp [prodOnly] at h

theorem splitOnly_projSteps_nil : ∀ s : List VStep, splitOnly s = true → projSteps s = []
  | [], _ => rfl
  | .splitL _ :: s, h | .splitR _ :: s, h => by simp [projSteps, splitOnly_projSteps_nil s h]
  | .fst :: _, h | .snd :: _, h => by simp [splitOnly] at h

theorem validSteps_no_split_prodOnly :
    ∀ s : List VStep, validSteps s = true → hasSplit s = false → prodOnly s = true
  | [], _, _ => rfl
  | .fst :: s, hv, hs => validSteps_no_split_prodOnly s hv hs
  | .snd :: s, hv, hs => validSteps_no_split_prodOnly s hv hs
  | .splitL _ :: _, _, hs | .splitR _ :: _, _, hs => by simp [hasSplit] at hs

theorem projSteps_append (s₁ s₂ : List VStep) :
    projSteps (s₁ ++ s₂) = projSteps s₁ ++ projSteps s₂ := by
  induction s₁ with
  | nil => rfl
  | cons x rest ih => cases x <;> simp [projSteps, ih]

theorem splitOnly_append_split : ∀ (t : List VStep) (id : Nat) (x : VStep),
    splitOnly t = true → (x = .splitL id ∨ x = .splitR id) → splitOnly (t ++ [x]) = true
  | [], _, x, _, hx => by rcases hx with rfl | rfl <;> rfl
  | .splitL _ :: t, id, x, ht, hx | .splitR _ :: t, id, x, ht, hx =>
    splitOnly_append_split t id x ht hx
  | .fst :: _, _, _, ht, _ | .snd :: _, _, _, ht, _ => by simp [splitOnly] at ht

theorem validSteps_append_split : ∀ (s : List VStep) (id : Nat) (x : VStep),
    validSteps s = true → (x = .splitL id ∨ x = .splitR id) → validSteps (s ++ [x]) = true
  | [], _, x, _, hx => by rcases hx with rfl | rfl <;> rfl
  | .fst :: s, id, x, hv, hx => validSteps_append_split s id x hv hx
  | .snd :: s, id, x, hv, hx => validSteps_append_split s id x hv hx
  | .splitL _ :: s, id, x, hv, hx | .splitR _ :: s, id, x, hv, hx =>
    splitOnly_append_split s id x hv hx

theorem hasSplit_append_split (s : List VStep) (id : Nat) (x : VStep)
    (hx : x = .splitL id ∨ x = .splitR id) : hasSplit (s ++ [x]) = true := by
  induction s with
  | nil => rcases hx with rfl | rfl <;> rfl
  | cons y ys ih => cases y <;> simp [hasSplit, ih]

theorem stepsPref_of_append_left (p q : List VStep) :
    stepsPref p q = true → ∃ t, q = p ++ t := by
  induction p generalizing q with
  | nil => intro _; exact ⟨q, rfl⟩
  | cons x xs ih =>
    cases q with
    | nil => intro h; simp [stepsPref] at h
    | cons y ys =>
      intro h; simp [stepsPref] at h
      obtain ⟨rfl, hrest⟩ := h
      obtain ⟨t, rfl⟩ := ih ys hrest
      exact ⟨t, rfl⟩

theorem stepsPref_mono_append_right (p q t : List VStep) :
    stepsPref p q = true → stepsPref p (q ++ t) = true := by
  induction p generalizing q with
  | nil => intro _; rfl
  | cons x xs ih =>
    cases q with
    | nil => intro h; simp [stepsPref] at h
    | cons y ys =>
      intro h; simp [stepsPref] at h ⊢
      exact ⟨h.1, ih ys h.2⟩

theorem comp_ext_false_of_comp_false {p q : VPath} {s : VStep} (h : VPath.comp p q = false) :
    VPath.comp (p.ext s) q = false := by
  simp only [VPath.comp, VPath.pref, VPath.ext, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  constructor
  · rcases h1 with hr | hp
    · exact Or.inl hr
    · right
      cases hpf : stepsPref (p.steps ++ [s]) q.steps with
      | false => rfl
      | true =>
        obtain ⟨t, ht⟩ := stepsPref_of_append_left (p.steps ++ [s]) q.steps hpf
        have : stepsPref p.steps q.steps = true := by
          rw [ht, List.append_assoc]; exact stepsPref_append_left p.steps ([s] ++ t)
        rw [this] at hp; cases hp
  · rcases h1 with hr | hnp
    · left; exact decide_eq_false (fun h => by simp at hr; exact hr h.symm)
    · rcases h2 with hr | hp
      · exact Or.inl hr
      · right
        cases hpf : stepsPref q.steps (p.steps ++ [s]) with
        | false => rfl
        | true =>
          obtain ⟨t, ht⟩ := stepsPref_of_append_left q.steps (p.steps ++ [s]) hpf
          cases t with
          | nil =>
            simp only [List.append_nil] at ht
            have hpa := stepsPref_append_left p.steps [s]
            rw [ht] at hpa; rw [hpa] at hnp; cases hnp
          | cons u us =>
            have hlen : q.steps.length ≤ p.steps.length := by
              have := congrArg List.length ht; simp at this; aomega
            have hgen : ∀ (a b : List VStep) (c : VStep),
                stepsPref a (b ++ [c]) = true → a.length ≤ b.length → stepsPref a b = true := by
              intro a b c
              induction a generalizing b with
              | nil => intro _ _; rfl
              | cons x xs ih =>
                cases b with
                | nil => intro _ hle; simp at hle
                | cons y ys =>
                  intro hpref hle
                  simp [stepsPref] at hpref ⊢
                  exact ⟨hpref.1, ih ys hpref.2 (by simp at hle; aomega)⟩
            have hpref_qp := hgen q.steps p.steps s hpf hlen
            rw [hpref_qp] at hp; cases hp

theorem setSteps_exists_of_getSteps {rv sub nw : Val} {steps : List VStep}
    (hg : getSteps rv steps = some sub) :
    ∃ rv', setSteps rv steps nw = some rv' ∧ getSteps rv' steps = some nw := by
  induction steps generalizing rv with
  | nil => exact ⟨nw, by simp [setSteps], by simp [getSteps]⟩
  | cons st s ih =>
    cases st with
    | fst =>
      cases rv with
      | pair a b =>
        simp [getSteps] at hg
        obtain ⟨a', ha', hga'⟩ := ih hg
        exact ⟨.pair a' b, by simp [setSteps, ha'], by simp [getSteps, hga']⟩
      | _ => simp [getSteps] at hg
    | snd =>
      cases rv with
      | pair a b =>
        simp [getSteps] at hg
        obtain ⟨b', hb', hgb'⟩ := ih hg
        exact ⟨.pair a b', by simp [setSteps, hb'], by simp [getSteps, hgb']⟩
      | _ => simp [getSteps] at hg
    | splitL _ | splitR _ => simp [getSteps] at hg

theorem stepTy_getSteps {H : Heap} {cloSig : Nat → VTy × VTy × Bool}
    {rv : Val} {τ₀ τ : VTy} {steps : List VStep}
    (hv : ValTy H cloSig rv τ₀) (hs : stepTy τ₀ steps = some τ) :
    ∃ sub, getSteps rv steps = some sub ∧ ValTy H cloSig sub τ := by
  induction steps generalizing rv τ₀ with
  | nil => simp [stepTy] at hs; subst hs; exact ⟨rv, by simp [getSteps], hv⟩
  | cons st s ih =>
    cases st with
    | fst =>
      cases τ₀ <;> simp [stepTy] at hs
      cases hv with | pair ha _ =>
        obtain ⟨sub, hgs, hsub⟩ := ih ha hs
        exact ⟨sub, by simp [getSteps, hgs], hsub⟩
    | snd =>
      cases τ₀ <;> simp [stepTy] at hs
      cases hv with | pair _ hb =>
        obtain ⟨sub, hgs, hsub⟩ := ih hb hs
        exact ⟨sub, by simp [getSteps, hgs], hsub⟩
    | splitL _ | splitR _ => simp [stepTy] at hs

theorem stepTy_setSteps_ty {H : Heap} {cloSig : Nat → VTy × VTy × Bool}
    {rv newVal rv' : Val} {τ₀ τ : VTy} {steps : List VStep}
    (hv : ValTy H cloSig rv τ₀) (hs : stepTy τ₀ steps = some τ) (hn : ValTy H cloSig newVal τ)
    (hset : setSteps rv steps newVal = some rv') : ValTy H cloSig rv' τ₀ := by
  induction steps generalizing rv rv' τ₀ with
  | nil =>
    simp [stepTy] at hs; subst hs; simp [setSteps] at hset; subst hset; exact hn
  | cons st s ih =>
    cases st with
    | fst =>
      cases τ₀ <;> simp [stepTy] at hs
      cases hv with
      | pair ha hb =>
        simp [setSteps, Option.map_eq_some_iff] at hset
        obtain ⟨a', ha', rfl⟩ := hset
        exact .pair (ih ha hs ha') hb
    | snd =>
      cases τ₀ <;> simp [stepTy] at hs
      cases hv with
      | pair ha hb =>
        simp [setSteps, Option.map_eq_some_iff] at hset
        obtain ⟨b', hb', rfl⟩ := hset
        exact .pair ha (ih hb hs hb')
    | splitL _ | splitR _ => simp [stepTy] at hs

theorem stepTy_buf_no_ext {e τ τ₀ : VTy} {s₁ s₂ : List VStep}
    (h1 : stepTy τ₀ s₁ = some (.buf e)) (h2 : stepTy τ₀ (s₁ ++ s₂) = some τ) : s₂ = [] := by
  induction s₁ generalizing τ₀ with
  | nil =>
    simp [stepTy] at h1; subst h1
    cases s₂ with
    | nil => rfl
    | cons x _ => cases x <;> simp [stepTy] at h2
  | cons st s₁ ih =>
    cases st with
    | fst => cases τ₀ <;> simp [stepTy] at h1 h2; exact ih h1 h2
    | snd => cases τ₀ <;> simp [stepTy] at h1 h2; exact ih h1 h2
    | splitL _ | splitR _ => simp [stepTy] at h1

theorem stepsPref_split_proj : ∀ {s₁ s₂ : List VStep},
    prodOnly s₁ = true → validSteps s₂ = true →
    stepsPref s₁ (projSteps s₂) = true → stepsPref s₁ s₂ = true
  | [], _, _, _, _ => rfl
  | .fst :: _, [], _, _, h | .snd :: _, [], _, _, h => by simp [projSteps, stepsPref] at h
  | .fst :: s₁, .fst :: s₂, hp, hv, h => by
    simp [projSteps, stepsPref] at h ⊢; exact stepsPref_split_proj hp hv h
  | .snd :: s₁, .snd :: s₂, hp, hv, h => by
    simp [projSteps, stepsPref] at h ⊢; exact stepsPref_split_proj hp hv h
  | .fst :: _, .snd :: _, _, _, h | .snd :: _, .fst :: _, _, _, h => by
    simp [projSteps, stepsPref] at h
  | .fst :: _, .splitL _ :: s₂, _, hv, h | .fst :: _, .splitR _ :: s₂, _, hv, h
  | .snd :: _, .splitL _ :: s₂, _, hv, h | .snd :: _, .splitR _ :: s₂, _, hv, h => by
    simp [splitOnly_projSteps_nil s₂ hv, projSteps, stepsPref] at h
  | .splitL _ :: _, _, hp, _, _ | .splitR _ :: _, _, hp, _, _ => by simp [prodOnly] at hp

theorem proj_incomp_of_comp_false {root : Var} {s₁ s₂ : List VStep} {τ₀ τ₁ τ₂ : VTy}
    (hs₁ : prodOnly s₁ = true) (hs₂ : validSteps s₂ = true)
    (hcomp : VPath.comp ⟨root, s₁⟩ ⟨root, s₂⟩ = false)
    (hst₁ : stepTy τ₀ s₁ = some τ₁)
    (hst₂ : stepTy τ₀ (projSteps s₂) = some τ₂)
    (hbuf : hasSplit s₂ = true → ∃ e, τ₂ = .buf e) :
    stepsPref s₁ (projSteps s₂) = false ∧ stepsPref (projSteps s₂) s₁ = false := by
  simp [VPath.comp, VPath.pref] at hcomp
  obtain ⟨hn1, hn2⟩ := hcomp
  constructor
  · cases hp : stepsPref s₁ (projSteps s₂) with
    | false => rfl
    | true =>
      have := stepsPref_split_proj hs₁ hs₂ hp
      rw [this] at hn1; cases hn1
  · cases hp : stepsPref (projSteps s₂) s₁ with
    | false => rfl
    | true =>
      cases hsp : hasSplit s₂ with
      | false =>
        have hp2 := validSteps_no_split_prodOnly s₂ hs₂ hsp
        rw [prodOnly_projSteps_eq s₂ hp2] at hp; rw [hp] at hn2; cases hn2
      | true =>
        obtain ⟨e, rfl⟩ := hbuf hsp
        obtain ⟨tail, heq⟩ := stepsPref_of_append_left (projSteps s₂) s₁ hp
        rw [heq] at hst₁
        have htnil := stepTy_buf_no_ext hst₂ hst₁
        subst htnil; simp at heq; subst heq
        have := stepsPref_split_proj (prodOnly_projSteps s₂) hs₂ (stepsPref_refl _)
        rw [this] at hn1; cases hn1

theorem getSteps_setSteps_incomp {rv newVal rv' : Val} {s₁ s₂ : List VStep}
    (hp₁ : prodOnly s₁ = true) (hp₂ : prodOnly s₂ = true)
    (h1 : stepsPref s₁ s₂ = false) (h2 : stepsPref s₂ s₁ = false)
    (hset : setSteps rv s₁ newVal = some rv') : getSteps rv' s₂ = getSteps rv s₂ := by
  induction s₁ generalizing rv rv' s₂ with
  | nil => simp [stepsPref] at h1
  | cons st₁ s₁ ih =>
    cases s₂ with
    | nil => simp [stepsPref] at h2
    | cons st₂ s₂ =>
      cases st₁ with
      | splitL _ | splitR _ => simp [prodOnly] at hp₁
      | fst =>
        cases st₂ with
        | splitL _ | splitR _ => simp [prodOnly] at hp₂
        | fst =>
          cases rv <;> simp [setSteps] at hset
          obtain ⟨a', ha', rfl⟩ := hset; simp [stepsPref] at h1 h2
          simp [getSteps]; exact ih hp₁ hp₂ h1 h2 ha'
        | snd =>
          cases rv <;> simp [setSteps] at hset
          obtain ⟨a', ha', rfl⟩ := hset; rfl
      | snd =>
        cases st₂ with
        | splitL _ | splitR _ => simp [prodOnly] at hp₂
        | snd =>
          cases rv <;> simp [setSteps] at hset
          obtain ⟨b', hb', rfl⟩ := hset; simp [stepsPref] at h1 h2
          simp [getSteps]; exact ih hp₁ hp₂ h1 h2 hb'
        | fst =>
          cases rv <;> simp [setSteps] at hset
          obtain ⟨b', hb', rfl⟩ := hset; rfl

theorem getSteps_incomp_refs_sum_le {a : Addr} :
    ∀ {rv v₁ v₂ : Val} {s₁ s₂ : List VStep},
      stepsPref s₁ s₂ = false → stepsPref s₂ s₁ = false →
      getSteps rv s₁ = some v₁ → getSteps rv s₂ = some v₂ →
      refsInVal a v₁ + refsInVal a v₂ ≤ refsInVal a rv
  | _, _, _, [], _, h1, _, _, _ => by simp [stepsPref] at h1
  | _, _, _, _, [], _, h2, _, _ => by simp [stepsPref] at h2
  | .pair x y, v₁, v₂, .fst :: s₁, .fst :: s₂, h1, h2, g1, g2 => by
    simp [stepsPref] at h1 h2
    have := getSteps_incomp_refs_sum_le (a := a) h1 h2 g1 g2
    simp [refsInVal]; aomega
  | .pair x y, v₁, v₂, .snd :: s₁, .snd :: s₂, h1, h2, g1, g2 => by
    simp [stepsPref] at h1 h2
    have := getSteps_incomp_refs_sum_le (a := a) h1 h2 g1 g2
    simp [refsInVal]; aomega
  | .pair x y, v₁, v₂, .fst :: s₁, .snd :: s₂, _, _, g1, g2 => by
    have l1 := getSteps_refsInVal_le x s₁ v₁ a g1
    have l2 := getSteps_refsInVal_le y s₂ v₂ a g2
    simp [refsInVal]; aomega
  | .pair x y, v₁, v₂, .snd :: s₁, .fst :: s₂, _, _, g1, g2 => by
    have l1 := getSteps_refsInVal_le y s₁ v₁ a g1
    have l2 := getSteps_refsInVal_le x s₂ v₂ a g2
    simp [refsInVal]; aomega
  | .int _, _, _, .fst :: _, _, _, _, g1, _ | .int _, _, _, .snd :: _, _, _, _, g1, _
  | .inl _, _, _, .fst :: _, _, _, _, g1, _ | .inl _, _, _, .snd :: _, _, _, _, g1, _
  | .inr _, _, _, .fst :: _, _, _, _, g1, _ | .inr _, _, _, .snd :: _, _, _, _, g1, _
  | .bufPtr _, _, _, .fst :: _, _, _, _, g1, _ | .bufPtr _, _, _, .snd :: _, _, _, _, g1, _
  | .sliceVal _ _ _, _, _, .fst :: _, _, _, _, g1, _ | .sliceVal _ _ _, _, _, .snd :: _, _, _, _, g1, _
  | .resPtr _, _, _, .fst :: _, _, _, _, g1, _ | .resPtr _, _, _, .snd :: _, _, _, _, g1, _
  | .opaqueVal _ _, _, _, .fst :: _, _, _, _, g1, _ | .opaqueVal _ _, _, _, .snd :: _, _, _, _, g1, _
  | .cloVal _ _, _, _, .fst :: _, _, _, _, g1, _ | .cloVal _ _, _, _, .snd :: _, _, _, _, g1, _
  | _, _, _, .splitL _ :: _, _, _, _, g1, _ | _, _, _, .splitR _ :: _, _, _, _, g1, _ => by
    simp [getSteps] at g1
  | .pair _ _, _, _, .fst :: _, .splitL _ :: _, _, _, _, g2
  | .pair _ _, _, _, .fst :: _, .splitR _ :: _, _, _, _, g2
  | .pair _ _, _, _, .snd :: _, .splitL _ :: _, _, _, _, g2
  | .pair _ _, _, _, .snd :: _, .splitR _ :: _, _, _, _, g2 => by
    simp [getSteps] at g2

/-! ## 2. Variable bounds and closure-table signature bounds -/

def varsBounded (maxV : Nat) : VCmd → Prop
  | .skip | .exit => True
  | .seq c₁ c₂ => varsBounded maxV c₁ ∧ varsBounded maxV c₂
  | .lit x _ | .drop x | .newBuf x _ | .bufResize x | .newRes x | .closeRes x | .endBorrow x =>
    x < maxV
  | .pair x a b | .splitMut x a b _ | .callClo x a b =>
    x < maxV ∧ a < maxV ∧ b < maxV
  | .unpair a b x =>
    a < maxV ∧ b < maxV ∧ x < maxV
  | .inl x a _ | .inr x a _ | .move x a | .retainCopy x a | .bufPush x a | .bufPop x a
  | .makeSlice x a _ _ | .sliceGet x a _ | .wrapOpaque x a _ _ | .borrowView x a _
  | .borrowMut x a _ | .readView x a | .writeMut x a | .mkClo x a _ _ _ _ =>
    x < maxV ∧ a < maxV
  | .case x y c₁ c₂ => x < maxV ∧ y < maxV ∧ varsBounded maxV c₁ ∧ varsBounded maxV c₂
  | .blk d c => d < maxV ∧ varsBounded maxV c

def CloBound (cloSig : Nat → VTy × VTy × Bool) : VCmd → Prop
  | .mkClo _ _ tag arg ret mutArg => cloSig tag = (arg, ret, mutArg)
  | .seq c₁ c₂ | .case _ _ c₁ c₂ => CloBound cloSig c₁ ∧ CloBound cloSig c₂
  | .blk _ c => CloBound cloSig c
  | _ => True

/-! ## 3. Unified runtime invariant `VInv` -/

structure VInv (H : Heap) (env : Env) (B : BorrowEnv) (Γ : VCtx) (maxV : Nat)
    (cloSig : Nat → VTy × VTy × Bool) (rank : Addr → Nat) : Prop where
  heap_ok : HeapOk H env maxV
  heap_typed : HeapTyped H cloSig
  rank_ok : RankOk H rank
  ctx_bound : ∀ x, x ≥ maxV → Γ x = none ∨ Γ x = some .gone
  val_ok : ∀ x u τ, Γ x = some (.val u τ) →
    B x = none ∧ ∃ v, env x = some v ∧ ValTy H cloSig v τ ∧ (u = .uniq → AllRcOne H v)
  view_ok : ∀ r root p τ, Γ r = some (.view root p τ) →
    env r = none ∧ p.root = root ∧ prodOnly p.steps = true ∧
    B r = some ⟨root, p.steps, none⟩ ∧
    ∃ u τ₀ rv sub, Γ root = some (.val u τ₀) ∧ env root = some rv ∧
      stepTy τ₀ p.steps = some τ ∧ getSteps rv p.steps = some sub ∧ ValTy H cloSig sub τ
  mut_ok : ∀ r root p τ, Γ r = some (.mut root p τ) →
    env r = none ∧ p.root = root ∧ validSteps p.steps = true ∧
    ∃ u τ₀ rv sub rng, B r = some ⟨root, p.steps, rng⟩ ∧
      Γ root = some (.val u τ₀) ∧ env root = some rv ∧
      stepTy τ₀ (projSteps p.steps) = some τ ∧
      getSteps rv (projSteps p.steps) = some sub ∧ ValTy H cloSig sub τ ∧
      (hasSplit p.steps = false → rng = none) ∧
      (hasSplit p.steps = true →
        ∃ lo hi a rc e xs, rng = some (lo, hi) ∧ lo ≤ hi ∧ τ = .buf e ∧
          sub = .bufPtr a ∧ H.cells a = some ⟨rc, .buf e xs⟩ ∧ hi ≤ xs.length)
  gone_ok : ∀ x, (Γ x = none ∨ Γ x = some .gone) → env x = none ∧ B x = none
  mut_excl : ∀ r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂, r₁ ≠ r₂ →
    Γ r₁ = some (.mut rt₁ p₁ τ₁) →
    (Γ r₂ = some (.view rt₂ p₂ τ₂) ∨ Γ r₂ = some (.mut rt₂ p₂ τ₂)) →
    VPath.comp p₁ p₂ = false
  split_disj : ∀ r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂, r₁ ≠ r₂ →
    Γ r₁ = some (.mut rt₁ p₁ τ₁) → Γ r₂ = some (.mut rt₂ p₂ τ₂) →
    rt₁ = rt₂ → projSteps p₁.steps = projSteps p₂.steps →
    B r₁ = some ⟨rt₁, p₁.steps, some (lo₁, hi₁)⟩ →
    B r₂ = some ⟨rt₂, p₂.steps, some (lo₂, hi₂)⟩ →
    hi₁ ≤ lo₂ ∨ hi₂ ≤ lo₁

theorem VInv.env_live {H env B Γ maxV cloSig rank}
    (h : VInv H env B Γ maxV cloSig rank) : ∀ x v, env x = some v → LivePtrs H v := by
  intro x v hx
  cases hg : Γ x with
  | none => exact absurd hx (by rw [(h.gone_ok x (Or.inl hg)).1]; simp)
  | some e =>
    cases e with
    | gone => exact absurd hx (by rw [(h.gone_ok x (Or.inr hg)).1]; simp)
    | view root p τ => exact absurd hx (by rw [(h.view_ok x root p τ hg).1]; simp)
    | «mut» root p τ => exact absurd hx (by rw [(h.mut_ok x root p τ hg).1]; simp)
    | val u τ =>
      obtain ⟨_, w, hw, hwt, _⟩ := h.val_ok x u τ hg
      rw [hw] at hx; cases hx; exact livePtrs_of_valTy hwt

theorem VInv.weaken {H env B Γ Γ' maxV cloSig rank}
    (h : VInv H env B Γ maxV cloSig rank) (hsub : BelowV Γ' Γ) :
    VInv H env B Γ' maxV cloSig rank := by
  have hval_back : ∀ x u τ, Γ' x = some (.val u τ) →
      ∃ u₀, Γ x = some (.val u₀ τ) ∧ (u = .uniq → u₀ = .uniq) := by
    intro x u τ hx
    rcases hsub x with heq | ⟨hg, _⟩ | ⟨_, hs, hu, _⟩
    · exact ⟨u, by rw [← heq, hx], id⟩
    · rw [hg] at hx; cases hx
    · rw [hs] at hx; cases hx; exact ⟨.uniq, hu, fun h => by cases h⟩
  have hview_back : ∀ r root p τ, Γ' r = some (.view root p τ) → Γ r = some (.view root p τ) := by
    intro r root p τ hr
    rcases hsub r with heq | ⟨hg, _⟩ | ⟨_, hs, _, _⟩
    · rw [← heq, hr]
    · rw [hg] at hr; cases hr
    · rw [hs] at hr; cases hr
  have hmut_back : ∀ r root p τ, Γ' r = some (.mut root p τ) → Γ r = some (.mut root p τ) := by
    intro r root p τ hr
    rcases hsub r with heq | ⟨hg, _⟩ | ⟨_, hs, _, _⟩
    · rw [← heq, hr]
    · rw [hg] at hr; cases hr
    · rw [hs] at hr; cases hr
  have hgone_back : ∀ x, (Γ' x = none ∨ Γ' x = some .gone) → (Γ x = none ∨ Γ x = some .gone) := by
    intro x hx
    rcases hsub x with heq | ⟨_, h0⟩ | ⟨_, hs, _, _⟩
    · rwa [← heq]
    · exact h0
    · rw [hs] at hx; rcases hx with h1 | h1 <;> cases h1
  refine ⟨h.heap_ok, h.heap_typed, h.rank_ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rcases h.ctx_bound x hx with h0 | h1
    · rcases hsub x with heq | ⟨hg, _⟩ | ⟨_, _, hu, _⟩
      · exact Or.inl (by rw [heq, h0])
      · exact Or.inr hg
      · rw [h0] at hu; cases hu
    · rcases hsub x with heq | ⟨hg, _⟩ | ⟨_, _, hu, _⟩
      · exact Or.inr (by rw [heq, h1])
      · exact Or.inr hg
      · rw [h1] at hu; cases hu
  · intro x u τ hx
    obtain ⟨u₀, h0, hu⟩ := hval_back x u τ hx
    obtain ⟨hb, v, hv, hvt, hrc⟩ := h.val_ok x u₀ τ h0
    exact ⟨hb, v, hv, hvt, fun heq => hrc (hu heq)⟩
  · intro r root p τ hr
    obtain ⟨hre, hpr, hpo, hbr, u, τ₀, rv, sub, hrt, hrv, hst, hgs, hsubt⟩ :=
      h.view_ok r root p τ (hview_back r root p τ hr)
    rcases hsub root with heq | ⟨_, h0⟩ | ⟨_, hs, hu, _⟩
    · exact ⟨hre, hpr, hpo, hbr, u, τ₀, rv, sub, by rw [heq, hrt], hrv, hst, hgs, hsubt⟩
    · rw [hrt] at h0; rcases h0 with h0 | h0 <;> cases h0
    · rw [hrt] at hu; cases hu
      exact ⟨hre, hpr, hpo, hbr, .shared, τ₀, rv, sub, hs, hrv, hst, hgs, hsubt⟩
  · intro r root p τ hr
    obtain ⟨hre, hpr, hvs, u, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsubt, hns, hsp⟩ :=
      h.mut_ok r root p τ (hmut_back r root p τ hr)
    rcases hsub root with heq | ⟨_, h0⟩ | ⟨_, hs, hu, _⟩
    · exact ⟨hre, hpr, hvs, u, τ₀, rv, sub, rng, hbr, by rw [heq, hrt], hrv, hst, hgs, hsubt, hns, hsp⟩
    · rw [hrt] at h0; rcases h0 with h0 | h0 <;> cases h0
    · rw [hrt] at hu; cases hu
      exact ⟨hre, hpr, hvs, .shared, τ₀, rv, sub, rng, hbr, hs, hrv, hst, hgs, hsubt, hns, hsp⟩
  · intro x hx; exact h.gone_ok x (hgone_back x hx)
  · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
    exact h.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne (hmut_back _ _ _ _ h1)
      (h2.imp (hview_back _ _ _ _) (hmut_back _ _ _ _))
  · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂
    exact h.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne
      (hmut_back _ _ _ _ h1) (hmut_back _ _ _ _ h2) hrt hps hb₁ hb₂

theorem VInv.no_borrows_of_vdone {H env B Γ maxV cloSig rank d}
    (h : VInv H env B Γ maxV cloSig rank) (hd : VDone d Γ) : B = emptyBorrow := by
  funext z
  by_cases hzd : z = d
  · subst z; obtain ⟨⟨u, τ, hd'⟩, _⟩ := hd; exact (h.val_ok d u τ hd').1
  · exact (h.gone_ok z (hd.2 z hzd)).2

private theorem no_borrow_at_root {H env B Γ maxV cloSig rank x}
    (hInv : VInv H env B Γ maxV cloSig rank) (hc : ¬ HasAnyBorrowConflict Γ ⟨x, []⟩) :
    ∀ r rt p τr, (Γ r = some (.view rt p τr) ∨ Γ r = some (.mut rt p τr)) → rt ≠ x := by
  intro r rt p τr hr heq; subst heq
  rcases hr with hrv | hrm
  · obtain ⟨_, hpr, _, _⟩ := hInv.view_ok r rt p τr hrv
    exact hc ⟨r, rt, p, τr, Or.inl hrv, by simp [VPath.comp, VPath.pref, stepsPref, hpr]⟩
  · obtain ⟨_, hpr, _, _⟩ := hInv.mut_ok r rt p τr hrm
    exact hc ⟨r, rt, p, τr, Or.inr hrm, by simp [VPath.comp, VPath.pref, stepsPref, hpr]⟩

private theorem no_mut_at_root {H env B Γ maxV cloSig rank x}
    (hInv : VInv H env B Γ maxV cloSig rank) (hc : ¬ HasMutConflict Γ ⟨x, []⟩) :
    ∀ r rt p τr, Γ r = some (.mut rt p τr) → rt ≠ x := by
  intro r rt p τr hrm heq; subst heq
  obtain ⟨_, hpr, _, _⟩ := hInv.mut_ok r rt p τr hrm
  exact hc ⟨r, rt, p, τr, hrm, by simp [VPath.comp, VPath.pref, stepsPref, hpr]⟩

private theorem VInv.set_fresh_val {H env B Γ maxV cloSig rank x u τ v}
    (hInv : VInv H env B Γ maxV cloSig rank)
    (hxm : x < maxV) (hx : Γ x = none)
    (hvt : ValTy H cloSig v τ) (hrc : u = .uniq → AllRcOne H v)
    (hOk' : HeapOk H (env.set x (some v)) maxV) :
    VInv H (env.set x (some v)) B (setV Γ x (some (.val u τ))) maxV cloSig rank := by
  have hxb := (hInv.gone_ok x (Or.inl hx)).2
  refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
    fun y hy => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound y hy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z uz τz hz
    by_cases hzx : z = x
    · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz; exact ⟨hxb, v, by simp, hvt, hrc⟩
    · simp [hzx] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
      exact ⟨hb, vz, by simp [hzx, hvz], hvtz, hrcz⟩
  · intro r rt p τr hr
    have hrx : r ≠ x := by intro e; subst r; simp at hr
    simp [hrx] at hr
    obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
    have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
    exact ⟨by simp [hrx, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
      by simp [hrtx, hrt], by simp [hrtx, hrv], hst, hgs, hsub⟩
  · intro r rt p τr hr
    have hrx : r ≠ x := by intro e; subst r; simp at hr
    simp [hrx] at hr
    obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ :=
      hInv.mut_ok r rt p τr hr
    have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
    exact ⟨by simp [hrx, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
      by simp [hrtx, hrt], by simp [hrtx, hrv], hst, hgs, hsub, hns, hsp⟩
  · intro z hz
    have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
    simp [hzx] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz
    exact ⟨by simp [hzx, he], hb⟩
  · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
    have h1x : r₁ ≠ x := by intro e; subst r₁; simp at h1
    have h2x : r₂ ≠ x := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
    simp [h1x] at h1; simp [h2x] at h2
    exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
  · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂
    have h1x : r₁ ≠ x := by intro e; subst r₁; simp at h1
    have h2x : r₂ ≠ x := by intro e; subst r₂; simp at h2
    simp [h1x] at h1; simp [h2x] at h2
    exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂

private theorem VInv.set_gone_var {H env B Γ maxV cloSig rank a u τ}
    (hInv : VInv H env B Γ maxV cloSig rank)
    (ham : a < maxV) (ha : Γ a = some (.val u τ))
    (hc : ¬ HasAnyBorrowConflict Γ ⟨a, []⟩)
    (hOk' : HeapOk H (env.set a none) maxV) :
    VInv H (env.set a none) B (setV Γ a (some .gone)) maxV cloSig rank := by
  have hba := (hInv.val_ok a u τ ha).1
  have hno := no_borrow_at_root hInv hc
  refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
    fun y hy => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound y hy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z uz τz hz
    have hza : z ≠ a := by intro e; subst z; simp at hz
    simp [hza] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
    exact ⟨hb, vz, by simp [hza, hvz], hvtz, hrcz⟩
  · intro r rt p τr hr
    have hra : r ≠ a := by intro e; subst r; simp at hr
    simp [hra] at hr
    obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
    have hrta := hno r rt p τr (Or.inl hr)
    exact ⟨by simp [hra, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
      by simp [hrta, hrt], by simp [hrta, hrv], hst, hgs, hsub⟩
  · intro r rt p τr hr
    have hra : r ≠ a := by intro e; subst r; simp at hr
    simp [hra] at hr
    obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ :=
      hInv.mut_ok r rt p τr hr
    have hrta := hno r rt p τr (Or.inr hr)
    exact ⟨by simp [hra, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
      by simp [hrta, hrt], by simp [hrta, hrv], hst, hgs, hsub, hns, hsp⟩
  · intro z hz
    by_cases hza : z = a
    · subst z; exact ⟨by simp, hba⟩
    · simp [hza] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz; exact ⟨by simp [hza, he], hb⟩
  · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
    have h1a : r₁ ≠ a := by intro e; subst r₁; simp at h1
    have h2a : r₂ ≠ a := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
    simp [h1a] at h1; simp [h2a] at h2
    exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
  · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂
    have h1a : r₁ ≠ a := by intro e; subst r₁; simp at h1
    have h2a : r₂ ≠ a := by intro e; subst r₂; simp at h2
    simp [h1a] at h1; simp [h2a] at h2
    exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂

private theorem VInv.degrade_shared {H env B Γ maxV cloSig rank y u τ}
    (hInv : VInv H env B Γ maxV cloSig rank)
    (hy : Γ y = some (.val u τ)) (hym : y < maxV) :
    VInv H env B (setV Γ y (some (.val .shared τ))) maxV cloSig rank := by
  refine ⟨hInv.heap_ok, hInv.heap_typed, hInv.rank_ok,
    fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z uz τz hz
    by_cases hzy : z = y
    · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
      obtain ⟨hb, v, hv, hvt, _⟩ := hInv.val_ok y u τ hy
      exact ⟨hb, v, hv, hvt, fun h => by cases h⟩
    · simp [hzy] at hz; exact hInv.val_ok z uz τz hz
  · intro r rt p τr hr
    have hry : r ≠ y := by intro e; subst r; simp at hr
    simp [hry] at hr
    obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
    by_cases hrty : rt = y
    · rw [hrty] at hrt; rw [hy] at hrt; cases hrt
      exact ⟨hre, hpr, hpo, hbr, .shared, τ, rv, sub, by simp [hrty], hrv, hst, hgs, hsub⟩
    · exact ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, by simp [hrty, hrt], hrv, hst, hgs, hsub⟩
  · intro r rt p τr hr
    have hry : r ≠ y := by intro e; subst r; simp at hr
    simp [hry] at hr
    obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ :=
      hInv.mut_ok r rt p τr hr
    by_cases hrty : rt = y
    · rw [hrty] at hrt; rw [hy] at hrt; cases hrt
      exact ⟨hre, hpr, hvs, .shared, τ, rv, sub, rng, hbr, by simp [hrty], hrv, hst, hgs, hsub, hns, hsp⟩
    · exact ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, by simp [hrty, hrt], hrv, hst, hgs, hsub, hns, hsp⟩
  · intro z hz
    have hzy : z ≠ y := by intro e; subst z; rcases hz with h | h <;> simp at h
    simp [hzy] at hz; exact hInv.gone_ok z hz
  · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
    have h1y : r₁ ≠ y := by intro e; subst r₁; simp at h1
    have h2y : r₂ ≠ y := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
    simp [h1y] at h1; simp [h2y] at h2
    exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
  · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂
    have h1y : r₁ ≠ y := by intro e; subst r₁; simp at h1
    have h2y : r₂ ≠ y := by intro e; subst r₂; simp at h2
    simp [h1y] at h1; simp [h2y] at h2
    exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂

private theorem heapOk_same_refs {H env env' maxV}
    (hOk : HeapOk H env maxV)
    (hbd : ∀ y, y ≥ maxV → env' y = none)
    (heq : ∀ k, envRefs env' maxV k = envRefs env maxV k) : HeapOk H env' maxV :=
  ⟨hOk.cells_bound, hbd,
    fun k ck hk => by
      have := hOk.rc_exact k ck hk
      refine ⟨this.1, ?_⟩; unfold liveRefs at this ⊢; rw [heq k]; exact this.2,
    hOk.res_unique, hOk.strict_buf_unique⟩

private theorem heapOk_incVal {H env maxV cloSig rank v τ}
    (hOk : HeapOk H env maxV) (hTy : HeapTyped H cloSig) (hRank : RankOk H rank)
    (hvt : ValTy H cloSig v τ) (hns : capOf τ ≠ .strict)
    {x : Var} (hxm : x < maxV) (hx : env x = none) :
    let H' := incVal H v
    HeapOk H' (env.set x (some v)) maxV ∧ HeapTyped H' cloSig ∧ RankOk H' rank ∧
    (∀ w τw, ValTy H cloSig w τw → ValTy H' cloSig w τw) := by
  have hinc := incVal_preserves (H := H) (v := v) hTy hRank
  have hns_v := nonStrictAt_of_valTy hvt hns
  refine ⟨⟨fun b hb => hinc.2.2.2.2.2.2 b (hOk.cells_bound b (by simpa [hinc.1] using hb)),
    fun y hy => by rw [Env.set_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hOk.env_bound y hy,
    fun k ck hk => by
      cases hk0 : H.cells k with
      | none => rw [hinc.2.2.2.2.2.2 k hk0] at hk; cases hk
      | some c0 =>
        cases c0 with
        | mk rc0 obj0 =>
          rw [hinc.2.2.2.2.2.1 k rc0 obj0 hk0] at hk; cases hk
          have hok := hOk.rc_exact k ⟨rc0, obj0⟩ hk0
          have he := envRefs_set_eq env hxm none (some v) hx k
          have hhr := hinc.2.2.2.1 k
          simp only at he
          refine ⟨by aomega, ?_⟩; unfold liveRefs at hok ⊢; aomega,
    fun k ck hk hres => by
      cases hk0 : H.cells k with
      | none => rw [hinc.2.2.2.2.2.2 k hk0] at hk; cases hk
      | some c0 =>
        cases c0 with
        | mk rc0 obj0 =>
          rw [hinc.2.2.2.2.2.1 k rc0 obj0 hk0] at hk; cases hk
          have hrc0 : rc0 = 1 := hOk.res_unique k ⟨rc0, obj0⟩ hk0 hres
          have hv0 : refsInVal k v = 0 := by
            match Nat.eq_zero_or_pos (refsInVal k v) with
            | .inl h0 => exact h0
            | .inr hp => have := hns_v k hp ⟨rc0, obj0⟩ hk0; cases hres; exact False.elim this
          simp [hrc0, hv0],
    fun k rck ek xsk hk hse => by
      cases hk0 : H.cells k with
      | none => rw [hinc.2.2.2.2.2.2 k hk0] at hk; cases hk
      | some c0 =>
        cases c0 with
        | mk rc0 obj0 =>
          rw [hinc.2.2.2.2.2.1 k rc0 obj0 hk0] at hk; cases hk
          have hrc0 : rc0 = 1 := hOk.strict_buf_unique k rc0 ek xsk hk0 hse
          have hv0 : refsInVal k v = 0 := by
            match Nat.eq_zero_or_pos (refsInVal k v) with
            | .inl h0 => exact h0
            | .inr hp => exact absurd hse (hns_v k hp ⟨rc0, .buf ek xsk⟩ hk0)
          simp [hrc0, hv0]⟩,
    hinc.2.1, hinc.2.2.1, hinc.2.2.2.2.1⟩

/-! ## 4. Closure-table soundness contract -/

structure CloTableOk (ct : CloTable) (cloSig : Nat → VTy × VTy × Bool) : Prop where
  call_val : ∀ {H : Heap} {env : Env} {B : BorrowEnv} {Γ : VCtx} {maxV : Nat} {rank : Addr → Nat}
      {dst f arg : Var} {uf ua : Uniq} {carg cret : VTy} {vc av : Val} {tag : Nat},
      VInv H env B Γ maxV cloSig rank →
      dst < maxV → Γ dst = none → dst ≠ f → dst ≠ arg →
      Γ f = some (.val uf (.clo carg cret false)) →
      Γ arg = some (.val ua carg) →
      env f = some (.cloVal vc tag) → env arg = some av →
      cloSig tag = (carg, cret, false) →
      ¬ HasMutConflict Γ ⟨f, []⟩ → ¬ HasAnyBorrowConflict Γ ⟨arg, []⟩ →
      ∃ res H' rank', ct tag vc av H = some (res, H') ∧
        VInv H' ((env.set arg none).set dst (some res)) B
          (setV (setV Γ arg (some .gone)) dst (some (.val .shared cret))) maxV cloSig rank'
  call_mut : ∀ {H : Heap} {env : Env} {B : BorrowEnv} {Γ : VCtx} {maxV : Nat} {rank : Addr → Nat}
      {dst f arg root : Var} {uf : Uniq} {p : VPath} {carg cret : VTy}
      {vc av : Val} {tag : Nat},
      VInv H env B Γ maxV cloSig rank →
      dst < maxV → Γ dst = none → dst ≠ f → dst ≠ root →
      Γ f = some (.val uf (.clo carg cret true)) →
      Γ arg = some (.mut root p carg) →
      env f = some (.cloVal vc tag) →
      (∃ rv, env root = some rv ∧ getSteps rv (projSteps p.steps) = some av) →
      cloSig tag = (carg, cret, true) →
      ¬ HasMutConflict Γ ⟨f, []⟩ →
      ∃ res H' rank', ct tag vc av H = some (res, H') ∧
        VInv H' (env.set dst (some res)) B
          (setV Γ dst (some (.val .shared cret))) maxV cloSig rank'

/-! ## 5. Copy-on-write and unique-owner helpers -/

private theorem buf_mut_cow_ok {H : Heap} {env : Env} {B : BorrowEnv} {Γ : VCtx} {maxV : Nat}
    {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {root : Var} {u : Uniq} {τ₀ : VTy} {rv : Val} {steps : List VStep} {e : VTy} {a : Addr}
    {rc0 : Nat} {xs : List Val}
    (hInv : VInv H env B Γ maxV cloSig rank)
    (hΓroot : Γ root = some (.val u τ₀))
    (hroot : env root = some rv)
    (hpo : prodOnly steps = true)
    (hst : stepTy τ₀ steps = some (.buf e))
    (hget : getSteps rv steps = some (.bufPtr a))
    (hcell : H.cells a = some ⟨rc0, .buf e xs⟩)
    (hno_conflict : ∀ r rt p τ, (Γ r = some (.view rt p τ) ∨ Γ r = some (.mut rt p τ)) →
      rt = root → stepsPref steps (projSteps p.steps) = false ∧ stepsPref (projSteps p.steps) steps = false) :
    ∃ a' H1 rv' rank',
      cowBuf H a = some (a', H1) ∧
      setSteps rv steps (.bufPtr a') = some rv' ∧
      H1.cells a' = some ⟨1, .buf e xs⟩ ∧
      getSteps rv' steps = some (.bufPtr a') ∧
      VInv H1 (env.set root (some rv')) B Γ maxV cloSig rank' ∧
      (rc0 = 1 → a' = a ∧ H1 = H ∧ rv' = rv) := by
  by_cases hrc1 : rc0 = 1
  · subst rc0
    have hcow : cowBuf H a = some (a, H) := cowBuf_of_rc_one hcell
    have hset : setSteps rv steps (.bufPtr a) = some rv := setSteps_getSteps_self rv steps (.bufPtr a) hget
    have henv : env.set root (some rv) = env := by
      funext z; by_cases hz : z = root <;> simp [Env.set, hz, hroot]
    exact ⟨a, H, rv, rank, hcow, hset, hcell, hget, by rwa [henv], fun _ => ⟨rfl, rfl, rfl⟩⟩
  · have hbf : (rc0 == 1) = false := by
      cases hb : (rc0 == 1); rfl; have := eq_of_beq hb; aomega
    have hcow_some : ∃ a' H1, cowBuf H a = some (a', H1) := by
      unfold cowBuf; rw [hcell]; simp [hbf]; exact ⟨_, _, rfl⟩
    obtain ⟨a', H1, hcow⟩ := hcow_some
    obtain ⟨rv', hset, hget'⟩ := setSteps_exists_of_getSteps (nw := .bufPtr a') hget
    obtain ⟨hc1, hOk1, hTy1, ⟨rank1, hRank1⟩, hobj_all⟩ :=
      cowBuf_preserves hInv.heap_ok hInv.heap_typed hInv.rank_ok hInv.env_live
        hcell hroot hget hcow hset
    have hrv_ty : ValTy H cloSig rv τ₀ := by
      obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok root u τ₀ hΓroot
      rw [hw] at hroot; cases hroot; exact hwt
    have hrv'_ty : ValTy H1 cloSig rv' τ₀ :=
      stepTy_setSteps_ty (valTy_mono_obj hrv_ty hobj_all) hst (ValTy.bufPtr hc1) hset
    have hu_ne_uniq : u ≠ .uniq := by
      intro hu; subst u
      obtain ⟨_, w, hw, _, hall⟩ := hInv.val_ok root .uniq τ₀ hΓroot
      rw [hw] at hroot; cases hroot
      have hpos : refsInVal a rv > 0 := by
        have := getSteps_refsInVal_le rv steps (.bufPtr a) a hget
        simp [refsInVal] at this; aomega
      obtain ⟨_, obj, h1⟩ := hall rfl a hpos
      rw [hcell] at h1; cases h1; exact hrc1 rfl
    have hcow_def : a' = H.next ∧
        H1 = ⟨fun b => if b = H.next then some ⟨1, .buf e xs⟩ else (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).cells b, H.next + 1⟩ := by
      unfold cowBuf at hcow; rw [hcell] at hcow; simp [hbf, allocObj] at hcow
      have hnxt : (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).next = H.next := by
        rw [incList_next]; rfl
      obtain ⟨hfst, hsnd⟩ := hcow
      rw [hnxt] at hfst hsnd
      exact ⟨hfst.symm, hsnd.symm⟩
    have hInv1 : VInv H1 (env.set root (some rv')) B Γ maxV cloSig rank1 := by
      refine ⟨hOk1, hTy1, hRank1, hInv.ctx_bound, ?_, ?_, ?_,
        fun z hz => by
          have hzr : z ≠ root := by intro e; rw [e] at hz; rcases hz with hz | hz <;> rw [hΓroot] at hz <;> cases hz
          obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [hzr, he], hb'⟩,
        hInv.mut_excl, hInv.split_disj⟩
      · intro x ux τx hx
        obtain ⟨hb, vx, hvx, hvtx, hrcx⟩ := hInv.val_ok x ux τx hx
        by_cases hxr : x = root
        · subst x; rw [hΓroot] at hx; cases hx
          exact ⟨hb, rv', by simp, hrv'_ty, fun hu => absurd hu hu_ne_uniq⟩
        · exact ⟨hb, vx, by simp [hxr, hvx], valTy_mono_obj hvtx hobj_all, fun hu k hk => by
            obtain ⟨h1, objk, hck⟩ := hrcx hu k hk
            obtain ⟨rc2, hck'⟩ := hobj_all k 1 objk hck
            have hrc2_pos := (hOk1.rc_exact k ⟨rc2, objk⟩ hck').1
            have hrc1_live : 1 = liveRefs H env maxV k := (hInv.heap_ok.rc_exact k ⟨1, objk⟩ hck).2
            have hok1 : rc2 = liveRefs H1 (env.set root (some rv')) maxV k := (hOk1.rc_exact k ⟨rc2, objk⟩ hck').2
            have hrm := hInv.heap_ok.env_lt hroot
            have he := envRefs_set_eq env hrm (some rv) (some rv') hroot k
            have h0 := (rc_one_unique_holder hInv.heap_ok hck hvx h1).1 root rv (Ne.symm hxr) hroot
            have hset_eq := setSteps_refsInVal_eq rv steps (.bufPtr a) (.bufPtr a') rv' k hget hset
            have hka : k ≠ a := by intro e; subst k; rw [hcell] at hck; cases hck; exact hrc1 rfl
            have hka' : a' ≠ k := by
              have := hInv.heap_ok.cell_lt hck; rw [hcow_def.1]; aomega
            simp [refsInVal, Ne.symm hka, hka'] at hset_eq; simp only at he
            have hxs0 : refsInList k xs = 0 := by
              simpa [refsInObj] using (rc_one_unique_holder hInv.heap_ok hck hvx h1).2 a ⟨rc0, .buf e xs⟩ hcell
            have hheap_eq : heapRefs H1 k = heapRefs H k := by
              let H2 := incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs
              have hnxt : H2.next = H.next := by rw [incList_next]; rfl
              have hinc_hr : heapRefs H2 k = heapRefs H k := by
                rw [heapRefs_incList_eq]; exact heapRefs_setCell_obj_same H k a rc0 (rc0 - 1) (.buf e xs) hcell
              have hstep : heapRefs H1 k =
                  (List.range H.next).foldl
                    (fun acc m => acc + match H1.cells m with | some c => refsInObj k c.obj | none => 0) 0 +
                  (match H1.cells H.next with | some c => refsInObj k c.obj | none => 0) := by
                unfold heapRefs; rw [hcow_def.2]; dsimp only
                rw [List.range_succ, List.foldl_append]; simp only [List.foldl_cons, List.foldl_nil]; rfl
              rw [hstep, hcow_def.2]; dsimp only; rw [if_pos rfl]
              have hpre : (List.range H.next).foldl
                  (fun acc m => acc + match (if m = H.next then some ⟨1, .buf e xs⟩ else H2.cells m) with
                    | some c => refsInObj k c.obj | none => 0) 0 =
                  (List.range H.next).foldl
                    (fun acc m => acc + match H2.cells m with | some c => refsInObj k c.obj | none => 0) 0 :=
                foldl_congr_mem 0 (fun m hm => by simp [Nat.ne_of_lt (List.mem_range.1 hm)])
              change (List.range H.next).foldl (fun acc m => acc + match (if m = H.next then some ⟨1, .buf e xs⟩ else H2.cells m) with | some c => refsInObj k c.obj | none => 0) 0 + _ = _
              rw [hpre]
              have h2eq : (List.range H.next).foldl
                  (fun acc m => acc + match H2.cells m with | some c => refsInObj k c.obj | none => 0) 0 = heapRefs H2 k :=
                congrArg (fun n => (List.range n).foldl
                  (fun acc m => acc + match H2.cells m with | some c => refsInObj k c.obj | none => 0) 0) hnxt.symm
              rw [h2eq, hinc_hr]; simp [refsInObj, hxs0]
            have hrc2_eq : rc2 = 1 := by unfold liveRefs at hrc1_live hok1; aomega
            exact ⟨h1, objk, by rw [hrc2_eq] at hck'; exact hck'⟩⟩
      · intro r rt p τr hr
        obtain ⟨hre, hpr, hpo_r, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ :=
          hInv.view_ok r rt p τr hr
        have hnr : r ≠ root := by intro e; rw [e, hΓroot] at hr; cases hr
        by_cases hrr : rt = root
        · rw [hrr] at hrt hrvr; rw [hΓroot] at hrt; cases hrt; rw [hroot] at hrvr; cases hrvr
          obtain ⟨hn1, hn2⟩ := hno_conflict r rt p τr (Or.inl hr) hrr
          rw [prodOnly_projSteps_eq p.steps hpo_r] at hn1 hn2
          exact ⟨by simp [hnr, hre], hpr, hpo_r, hbr, u, τ₀, rv', subr, by rw [hrr]; exact hΓroot, by rw [hrr]; simp, hstr,
            (getSteps_setSteps_incomp hpo hpo_r hn1 hn2 hset).trans hgsr, valTy_mono_obj hsubr hobj_all⟩
        · exact ⟨by simp [hnr, hre], hpr, hpo_r, hbr, ur, τr₀, rvr, subr, hrt, by simp [hrr, hrvr], hstr, hgsr,
            valTy_mono_obj hsubr hobj_all⟩
      · intro r rt p τr hr
        obtain ⟨hre, hpr, hvs_r, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ :=
          hInv.mut_ok r rt p τr hr
        have hspr' : hasSplit p.steps = true →
            ∃ lo hi ab rcb eb xsb, rngr = some (lo, hi) ∧ lo ≤ hi ∧ τr = .buf eb ∧
              subr = .bufPtr ab ∧ H1.cells ab = some ⟨rcb, .buf eb xsb⟩ ∧ hi ≤ xsb.length := by
          intro hsp
          obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
          obtain ⟨rcb2, hcb2⟩ := hobj_all ab rcb (.buf eb xsb) hcb
          exact ⟨lo, hi, ab, rcb2, eb, xsb, hrng, hlh, hτb, hsb, hcb2, hhi⟩
        have hnr : r ≠ root := by intro e; rw [e, hΓroot] at hr; cases hr
        by_cases hrr : rt = root
        · rw [hrr] at hrt hrvr; rw [hΓroot] at hrt; cases hrt; rw [hroot] at hrvr; cases hrvr
          obtain ⟨hn1, hn2⟩ := hno_conflict r rt p τr (Or.inr hr) hrr
          exact ⟨by simp [hnr, hre], hpr, hvs_r, u, τ₀, rv', subr, rngr, hbr, by rw [hrr]; exact hΓroot, by rw [hrr]; simp, hstr,
            (getSteps_setSteps_incomp hpo (prodOnly_projSteps p.steps) hn1 hn2 hset).trans hgsr,
            valTy_mono_obj hsubr hobj_all, hnsr, hspr'⟩
        · exact ⟨by simp [hnr, hre], hpr, hvs_r, ur, τr₀, rvr, subr, rngr, hbr, hrt, by simp [hrr, hrvr], hstr,
            hgsr, valTy_mono_obj hsubr hobj_all, hnsr, hspr'⟩
    exact ⟨a', H1, rv', rank1, hcow, hset, hc1, hget', hInv1, fun h => absurd h hrc1⟩

private theorem rc_one_buf_after_cow {H : Heap} {env : Env} {B : BorrowEnv} {Γ : VCtx} {maxV : Nat}
    {cloSig : Nat → VTy × VTy × Bool} {rank : Addr → Nat}
    {root : Var} {e : VTy} {rv : Val} {steps : List VStep} {a : Addr} {xs : List Val}
    (hInv : VInv H env B Γ maxV cloSig rank)
    (hroot : env root = some rv)
    (hget : getSteps rv steps = some (.bufPtr a))
    (hc1 : H.cells a = some ⟨1, .buf e xs⟩) :
    (∀ x v, x ≠ root → env x = some v → refsInVal a v = 0) ∧
    (∀ b c, H.cells b = some c → refsInObj a c.obj = 0) ∧
    refsInVal a rv = 1 ∧ heapRefs H a = 0 := by
  have hrm := hInv.heap_ok.env_lt hroot
  have hge1 : 1 ≤ refsInVal a rv := by
    simpa [refsInVal] using getSteps_refsInVal_le rv steps (.bufPtr a) a hget
  have hle_env : refsInVal a rv ≤ envRefs env maxV a := refsInVal_le_envRefs hrm hroot
  have hrc_live : 1 = liveRefs H env maxV a := (hInv.heap_ok.rc_exact a ⟨1, .buf e xs⟩ hc1).2
  have hcnt : refsInVal a rv = 1 := by unfold liveRefs at hrc_live; aomega
  have hheap0 : heapRefs H a = 0 := by unfold liveRefs at hrc_live; aomega
  obtain ⟨he, hh⟩ := rc_one_unique_holder hInv.heap_ok hc1 hroot hcnt
  exact ⟨he, hh, hcnt, hheap0⟩

private theorem no_conflict_borrow_ne {H env B Γ maxV cloSig rank}
    (hInv : VInv H env B Γ maxV cloSig rank) {b r rt : Var} {pb p : VPath} {e τ : VTy}
    (hb : Γ b = some (.mut rt pb (.buf e))) (hns : hasSplit pb.steps = false)
    (hr : Γ r = some (.view rt p τ) ∨ Γ r = some (.mut rt p τ)) (hne : r ≠ b) :
    stepsPref pb.steps (projSteps p.steps) = false ∧
    stepsPref (projSteps p.steps) pb.steps = false := by
  obtain ⟨_, hprb, hvsb, _, τ₀, _, _, _, _, hΓrt, _, hstb, _, _, _, _⟩ := hInv.mut_ok b rt pb (.buf e) hb
  have hpob : prodOnly pb.steps = true := validSteps_no_split_prodOnly pb.steps hvsb hns
  have hcomp : VPath.comp pb p = false := hInv.mut_excl b r rt rt pb p (.buf e) τ (Ne.symm hne) hb hr
  rw [prodOnly_projSteps_eq pb.steps hpob] at hstb
  rcases hr with hrv | hrm
  · obtain ⟨_, hpr, hpo, _, _, τ₀', _, _, hΓrt', _, hst, _, _⟩ := hInv.view_ok r rt p τ hrv
    rw [hΓrt] at hΓrt'; cases hΓrt'
    have hcomp' : VPath.comp ⟨rt, pb.steps⟩ ⟨rt, p.steps⟩ = false := by
      cases pb; cases p; dsimp only at hprb hpr; subst hprb; subst hpr; exact hcomp
    exact proj_incomp_of_comp_false hpob (prodOnly_validSteps p.steps hpo) hcomp' hstb
      (by rwa [prodOnly_projSteps_eq p.steps hpo])
      (fun h => by rw [prodOnly_hasSplit_false p.steps hpo] at h; cases h)
  · obtain ⟨_, hpr, hvs, _, τ₀', _, _, _, _, hΓrt', _, hst, _, _, _, hsp⟩ := hInv.mut_ok r rt p τ hrm
    rw [hΓrt] at hΓrt'; cases hΓrt'
    have hcomp' : VPath.comp ⟨rt, pb.steps⟩ ⟨rt, p.steps⟩ = false := by
      cases pb; cases p; dsimp only at hprb hpr; subst hprb; subst hpr; exact hcomp
    exact proj_incomp_of_comp_false hpob hvs hcomp' hstb hst
      (fun h => by obtain ⟨_, _, _, _, eb, _, _, _, hτ, _, _, _⟩ := hsp h; exact ⟨eb, hτ⟩)

private theorem mem_of_mem_dropLast {α : Type} : ∀ {l : List α} {x : α}, x ∈ l.dropLast → x ∈ l
  | [], _, h => by simp [List.dropLast] at h
  | [_], _, h => by simp [List.dropLast] at h
  | a :: b :: rest, x, h => by
    have h' : x ∈ a :: (b :: rest).dropLast := h
    rcases List.mem_cons.1 h' with rfl | h''
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_of_mem_dropLast (l := b :: rest) h'')

private theorem heapRefs_mono_cells {H H' : Heap}
    (hnext : H'.next = H.next)
    (hsub : ∀ k rc obj, H'.cells k = some ⟨rc, obj⟩ → ∃ rc0, H.cells k = some ⟨rc0, obj⟩)
    (a : Addr) : heapRefs H' a ≤ heapRefs H a := by
  have hfold : ∀ (l : List Nat) (init1 init2 : Nat), init1 ≤ init2 →
      l.foldl (fun acc b => acc + match H'.cells b with | some c => refsInObj a c.obj | none => 0) init1 ≤
      l.foldl (fun acc b => acc + match H.cells b with | some c => refsInObj a c.obj | none => 0) init2 := by
    intro l
    induction l with
    | nil => intro i1 i2 h; exact h
    | cons b bs ih =>
      intro i1 i2 h
      apply ih
      cases hb' : H'.cells b with
      | none =>
        cases hb0 : H.cells b with
        | none => simpa [hb', hb0] using h
        | some c0 => simp [hb', hb0]; aomega
      | some c' =>
        cases c' with
        | mk rc' obj' =>
          obtain ⟨rc0, h0⟩ := hsub b rc' obj' hb'
          simp [hb', h0]; exact h
  unfold heapRefs
  rw [hnext]
  exact hfold (List.range H.next) 0 0 (Nat.le_refl 0)

/-! ## 6. Main soundness theorem (`veval_sound`) -/

/-- **Main soundness theorem for the unified V2 memory model:**
every well-typed command executes cleanly without getting stuck, preserving `HeapOk`,
`HeapTyped`, acyclicity, borrow exclusivity, disjoint split ranges, and `AllRcOne` uniqueness. -/
theorem veval_sound {ct : CloTable} {cloSig : Nat → VTy × VTy × Bool}
    (hct : CloTableOk ct cloSig)
    {Ex : VCtx → Prop} {Γ : VCtx} {c : VCmd} {o : Option VCtx}
    (hty : HasVCmd Ex Γ c o) :
    ∀ {maxV : Nat} {H : Heap} {env : Env} {B : BorrowEnv} {rank : Addr → Nat},
      varsBounded maxV c → CloBound cloSig c →
      VInv H env B Γ maxV cloSig rank →
      ∃ H' env' B' exited rank',
        veval ct H env B c = some (H', env', B', exited) ∧
        (exited = false → ∃ Γ', o = some Γ' ∧ VInv H' env' B' Γ' maxV cloSig rank') ∧
        (exited = true → ∃ Γe, Ex Γe ∧ VInv H' env' B' Γe maxV cloSig rank') := by
  induction hty with
  | skip =>
    intro _ H env B rank _ _ hInv
    exact ⟨H, env, B, false, rank, rfl, fun _ => ⟨_, rfl, hInv⟩, fun h => by cases h⟩
  | seq _ _ ih1 ih2 =>
    intro _ H env B rank ⟨hb1, hb2⟩ ⟨hc1, hc2⟩ hInv
    obtain ⟨H1, env1, B1, ex1, rank1, he1, hf1, ht1⟩ := ih1 hb1 hc1 hInv
    cases ex1 with
    | true =>
      obtain ⟨Γe, hEx, hInv1⟩ := ht1 rfl
      exact ⟨H1, env1, B1, true, rank1, by simp [veval, he1], (fun h => by cases h),
        fun _ => ⟨Γe, hEx, hInv1⟩⟩
    | false =>
      obtain ⟨Γ1', heq, hInv1⟩ := hf1 rfl; cases heq
      obtain ⟨H2, env2, B2, ex2, rank2, he2, hf2, ht2⟩ := ih2 hb2 hc2 hInv1
      exact ⟨H2, env2, B2, ex2, rank2, by simp [veval, he1, he2], hf2, ht2⟩
  | seqDead _ ih1 =>
    intro _ H env B rank ⟨hb1, _⟩ ⟨hc1, _⟩ hInv
    obtain ⟨H1, env1, B1, ex1, rank1, he1, hf1, ht1⟩ := ih1 hb1 hc1 hInv
    cases ex1 with
    | false => obtain ⟨_, h, _⟩ := hf1 rfl; cases h
    | true => exact ⟨H1, env1, B1, true, rank1, by simp [veval, he1], (fun h => by cases h), ht1⟩
  | @lit _ Γ0 x n hx =>
    intro maxV H env B rank hxm _ hInv
    have hxn := (hInv.gone_ok x (Or.inl hx)).1
    refine ⟨H, env.set x (some (.int n)), B, false, rank, rfl, fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    exact hInv.set_fresh_val hxm hx (.int n) (fun _ a ha => by simp [refsInVal] at ha)
      (heapOk_same_refs hInv.heap_ok
        (fun y hy => by rw [Env.set_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.heap_ok.env_bound y hy)
        (fun k => by have := envRefs_set_eq env hxm none (some (.int n)) hxn k; simp [refsInVal] at this; aomega))
  | @pair _ Γ0 x a b ua ub τa τb hx hab hxa hxb ha hb hca hcb =>
    intro maxV H env B rank ⟨hxm, ham, hbm⟩ _ hInv
    obtain ⟨_, va, hva, hvta, hrca⟩ := hInv.val_ok a ua τa ha
    obtain ⟨_, vb, hvb, hvtb, hrcb⟩ := hInv.val_ok b ub τb hb
    have hno_a := no_borrow_at_root hInv hca
    have hno_b := no_borrow_at_root hInv hcb
    let env' := ((env.set a none).set b none).set x (some (.pair va vb))
    have hOk' := heapOk_same_refs hInv.heap_ok (env' := env')
      (fun y hy => by simp [env', show y ≠ x by aomega, show y ≠ b by aomega, show y ≠ a by aomega, hInv.heap_ok.env_bound y hy])
      (fun k => by
        have h1 := envRefs_set_eq ((env.set a none).set b none) hxm none (some (.pair va vb))
          (by simp [hxa, hxb, (hInv.gone_ok x (Or.inl hx)).1]) k
        have h2 := envRefs_set_eq (env.set a none) hbm (some vb) none (by simp [Ne.symm hab, hvb]) k
        have h3 := envRefs_set_eq env ham (some va) none hva k
        simp only [refsInVal] at h1 h2 h3; dsimp only [env']; aomega)
    have hpair_rc1 : joinUniq ua ub = .uniq → AllRcOne H (.pair va vb) := by
      intro hj k hk; cases ua <;> cases ub <;> simp [joinUniq] at hj; simp only [refsInVal] at hk
      by_cases hka : refsInVal k va > 0
      · obtain ⟨h1a, objk, hck⟩ := hrca rfl k hka
        have h0b := (rc_one_unique_holder hInv.heap_ok hck hva h1a).1 b vb (Ne.symm hab) hvb
        exact ⟨by simp [refsInVal, h1a, h0b], objk, hck⟩
      · obtain ⟨h1b, objk, hck⟩ := hrcb rfl k (by aomega)
        exact ⟨by simp [refsInVal, show refsInVal k va = 0 by aomega, h1b], objk, hck⟩
    refine ⟨H, env', B, false, rank, by simp [veval, hva, hvb, env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
      fun y hy => by simp [show y ≠ x by aomega, show y ≠ b by aomega, show y ≠ a by aomega]; exact hInv.ctx_bound y hy,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro z uz τz hz
      by_cases hzx : z = x
      · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
        exact ⟨(hInv.gone_ok x (Or.inl hx)).2, .pair va vb, by simp [env'], .pair hvta hvtb, hpair_rc1⟩
      · by_cases hzb : z = b
        · subst z; simp [hzx] at hz
        · by_cases hza : z = a
          · subst z; simp [hzx, hzb] at hz
          · simp [hzx, hzb, hza] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
            exact ⟨hbz, vz, by simp [env', hzx, hzb, hza, hvz], hvtz, hrcz⟩
    · intro r rt p τr hr
      have hrx : r ≠ x := by intro e; subst r; simp at hr
      have hrb : r ≠ b := by intro e; subst r; simp [hrx] at hr
      have hra : r ≠ a := by intro e; subst r; simp [hrx, hrb] at hr
      simp [hrx, hrb, hra] at hr
      obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
      have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
      exact ⟨by simp [env', hrx, hrb, hra, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
        by simp [hrtx, hno_b r rt p τr (Or.inl hr), hno_a r rt p τr (Or.inl hr), hrt],
        by simp [env', hrtx, hno_b r rt p τr (Or.inl hr), hno_a r rt p τr (Or.inl hr), hrv], hst, hgs, hsub⟩
    · intro r rt p τr hr
      have hrx : r ≠ x := by intro e; subst r; simp at hr
      have hrb : r ≠ b := by intro e; subst r; simp [hrx] at hr
      have hra : r ≠ a := by intro e; subst r; simp [hrx, hrb] at hr
      simp [hrx, hrb, hra] at hr
      obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r rt p τr hr
      have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
      exact ⟨by simp [env', hrx, hrb, hra, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
        by simp [hrtx, hno_b r rt p τr (Or.inr hr), hno_a r rt p τr (Or.inr hr), hrt],
        by simp [env', hrtx, hno_b r rt p τr (Or.inr hr), hno_a r rt p τr (Or.inr hr), hrv], hst, hgs, hsub, hns, hsp⟩
    · intro z hz
      by_cases hzb : z = b
      · subst z; exact ⟨by simp [env', Ne.symm hxb], (hInv.val_ok b ub τb hb).1⟩
      · by_cases hza : z = a
        · subst z; exact ⟨by simp [env', Ne.symm hxa, hab], (hInv.val_ok a ua τa ha).1⟩
        · have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzx, hzb, hza] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
          exact ⟨by simp [env', hzx, hzb, hza, he], hb'⟩
    · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
      have k1 : r₁ ≠ x ∧ r₁ ≠ b ∧ r₁ ≠ a := ⟨by intro e; subst r₁; simp at h1,
        by intro e; subst r₁; simp [Ne.symm hxb] at h1, by intro e; subst r₁; simp [Ne.symm hxa, hab] at h1⟩
      have k2 : r₂ ≠ x ∧ r₂ ≠ b ∧ r₂ ≠ a := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
        by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hxb] at h2,
        by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hxa, hab] at h2⟩
      simp [k1.1, k1.2.1, k1.2.2] at h1; simp [k2.1, k2.2.1, k2.2.2] at h2
      exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
    · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂
      have k1 : r₁ ≠ x ∧ r₁ ≠ b ∧ r₁ ≠ a := ⟨by intro e; subst r₁; simp at h1,
        by intro e; subst r₁; simp [Ne.symm hxb] at h1, by intro e; subst r₁; simp [Ne.symm hxa, hab] at h1⟩
      have k2 : r₂ ≠ x ∧ r₂ ≠ b ∧ r₂ ≠ a := ⟨by intro e; subst r₂; simp at h2,
        by intro e; subst r₂; simp [Ne.symm hxb] at h2, by intro e; subst r₂; simp [Ne.symm hxa, hab] at h2⟩
      simp [k1.1, k1.2.1, k1.2.2] at h1; simp [k2.1, k2.2.1, k2.2.2] at h2
      exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂
  | @unpair _ Γ0 a b x u τa τb hx ha hb hab hcx =>
    intro maxV H env B rank ⟨ham, hbm, hxm⟩ _ hInv
    obtain ⟨hbx, vx, hvx, hvtx, hrcx⟩ := hInv.val_ok x u (.prod τa τb) hx
    cases hvtx with
    | @pair va vb _ _ hvta hvtb =>
      have hax : a ≠ x := by intro e; subst a; rw [hx] at ha; cases ha
      have hbx_ne : b ≠ x := by intro e; subst b; rw [hx] at hb; cases hb
      have hno_x := no_borrow_at_root hInv hcx
      let env' := ((env.set x none).set a (some va)).set b (some vb)
      have hOk' := heapOk_same_refs hInv.heap_ok (env' := env')
        (fun y hy => by simp [env', show y ≠ b by aomega, show y ≠ a by aomega, show y ≠ x by aomega, hInv.heap_ok.env_bound y hy])
        (fun k => by
          have h1 := envRefs_set_eq ((env.set x none).set a (some va)) hbm none (some vb)
            (by simp [Ne.symm hab, hbx_ne, (hInv.gone_ok b (Or.inl hb)).1]) k
          have h2 := envRefs_set_eq (env.set x none) ham none (some va)
            (by simp [hax, (hInv.gone_ok a (Or.inl ha)).1]) k
          have h3 := envRefs_set_eq env hxm (some (.pair va vb)) none hvx k
          simp only [refsInVal] at h1 h2 h3; dsimp only [env']; aomega)
      refine ⟨H, env', B, false, rank, by simp [veval, hvx, env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
      refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
        fun y hy => by simp [show y ≠ b by aomega, show y ≠ a by aomega, show y ≠ x by aomega]; exact hInv.ctx_bound y hy,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro z uz τz hz
        by_cases hzb : z = b
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨(hInv.gone_ok b (Or.inl hb)).2, vb, by simp [env'], hvtb, fun hu k hk => by
            obtain ⟨h1, objk, hck⟩ := hrcx hu k (by simp [refsInVal]; aomega)
            simp [refsInVal] at h1; exact ⟨by aomega, objk, hck⟩⟩
        · by_cases hza : z = a
          · subst z; simp [hzb] at hz; obtain ⟨rfl, rfl⟩ := hz
            exact ⟨(hInv.gone_ok a (Or.inl ha)).2, va, by simp [env', hab], hvta, fun hu k hk => by
              obtain ⟨h1, objk, hck⟩ := hrcx hu k (by simp [refsInVal]; aomega)
              simp [refsInVal] at h1; exact ⟨by aomega, objk, hck⟩⟩
          · by_cases hzx : z = x
            · subst z; simp [hzb, hza] at hz
            · simp [hzb, hza, hzx] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
              exact ⟨hbz, vz, by simp [env', hzb, hza, hzx, hvz], hvtz, hrcz⟩
      · intro r rt p τr hr
        have hrb : r ≠ b := by intro e; subst r; simp at hr
        have hra : r ≠ a := by intro e; subst r; simp [hrb] at hr
        have hrx : r ≠ x := by intro e; subst r; simp [hrb, hra] at hr
        simp [hrb, hra, hrx] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtx := hno_x r rt p τr (Or.inl hr)
        have hrtb : rt ≠ b := by intro e; rw [e, hb] at hrt; cases hrt
        have hrta : rt ≠ a := by intro e; rw [e, ha] at hrt; cases hrt
        exact ⟨by simp [env', hrb, hra, hrx, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtb, hrta, hrtx, hrt], by simp [env', hrtb, hrta, hrtx, hrv], hst, hgs, hsub⟩
      · intro r rt p τr hr
        have hrb : r ≠ b := by intro e; subst r; simp at hr
        have hra : r ≠ a := by intro e; subst r; simp [hrb] at hr
        have hrx : r ≠ x := by intro e; subst r; simp [hrb, hra] at hr
        simp [hrb, hra, hrx] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r rt p τr hr
        have hrtx := hno_x r rt p τr (Or.inr hr)
        have hrtb : rt ≠ b := by intro e; rw [e, hb] at hrt; cases hrt
        have hrta : rt ≠ a := by intro e; rw [e, ha] at hrt; cases hrt
        exact ⟨by simp [env', hrb, hra, hrx, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtb, hrta, hrtx, hrt], by simp [env', hrtb, hrta, hrtx, hrv], hst, hgs, hsub, hns, hsp⟩
      · intro z hz
        by_cases hzx : z = x
        · subst z; exact ⟨by simp [env', Ne.symm hbx_ne, Ne.symm hax], hbx⟩
        · have hzb : z ≠ b := by intro e; subst z; rcases hz with h | h <;> simp at h
          have hza : z ≠ a := by intro e; subst z; rcases hz with h | h <;> simp [hab] at h
          simp [hzb, hza, hzx] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
          exact ⟨by simp [env', hzb, hza, hzx, he], hb'⟩
      · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
        have k1 : r₁ ≠ b ∧ r₁ ≠ a ∧ r₁ ≠ x := ⟨by intro e; subst r₁; simp at h1,
          by intro e; subst r₁; simp [hab] at h1, by intro e; subst r₁; simp [Ne.symm hbx_ne, Ne.symm hax] at h1⟩
        have k2 : r₂ ≠ b ∧ r₂ ≠ a ∧ r₂ ≠ x := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [hab] at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hbx_ne, Ne.symm hax] at h2⟩
        simp [k1.1, k1.2.1, k1.2.2] at h1; simp [k2.1, k2.2.1, k2.2.2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2
      · intro r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂
        have k1 : r₁ ≠ b ∧ r₁ ≠ a ∧ r₁ ≠ x := ⟨by intro e; subst r₁; simp at h1,
          by intro e; subst r₁; simp [hab] at h1, by intro e; subst r₁; simp [Ne.symm hbx_ne, Ne.symm hax] at h1⟩
        have k2 : r₂ ≠ b ∧ r₂ ≠ a ∧ r₂ ≠ x := ⟨by intro e; subst r₂; simp at h2,
          by intro e; subst r₂; simp [hab] at h2, by intro e; subst r₂; simp [Ne.symm hbx_ne, Ne.symm hax] at h2⟩
        simp [k1.1, k1.2.1, k1.2.2] at h1; simp [k2.1, k2.2.1, k2.2.2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂
  | @inl _ Γ0 x a u τa t hx hxa ha hca =>
    intro maxV H env B rank ⟨hxm, ham⟩ _ hInv
    obtain ⟨hba, va, hva, hvta, hrca⟩ := hInv.val_ok a u τa ha
    have hno_a := no_borrow_at_root hInv hca
    let env' := (env.set a none).set x (some (.inl va))
    have hOk' := heapOk_same_refs hInv.heap_ok (env' := env')
      (fun y hy => by simp [env', show y ≠ x by aomega, show y ≠ a by aomega, hInv.heap_ok.env_bound y hy])
      (fun k => by
        have h1 := envRefs_set_eq (env.set a none) hxm none (some (.inl va))
          (by simp [hxa, (hInv.gone_ok x (Or.inl hx)).1]) k
        have h2 := envRefs_set_eq env ham (some va) none hva k
        simp only [refsInVal] at h1 h2; dsimp only [env']; aomega)
    refine ⟨H, env', B, false, rank, by simp [veval, hva, env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
      fun y hy => by simp [show y ≠ x by aomega, show y ≠ a by aomega]; exact hInv.ctx_bound y hy,
      fun z uz τz hz => by
        by_cases hzx : z = x
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨(hInv.gone_ok x (Or.inl hx)).2, .inl va, by simp [env'], .inl hvta,
            fun hu k hk => hrca hu k (by simpa [refsInVal] using hk)⟩
        · by_cases hza : z = a
          · subst z; simp [hzx] at hz
          · simp [hzx, hza] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
            exact ⟨hbz, vz, by simp [env', hzx, hza, hvz], hvtz, hrcz⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        have hra : r ≠ a := by intro e; subst r; simp [hrx] at hr
        simp [hrx, hra] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [env', hrx, hra, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtx, hno_a r rt p τr (Or.inl hr), hrt], by simp [env', hrtx, hno_a r rt p τr (Or.inl hr), hrv], hst, hgs, hsub⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        have hra : r ≠ a := by intro e; subst r; simp [hrx] at hr
        simp [hrx, hra] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [env', hrx, hra, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtx, hno_a r rt p τr (Or.inr hr), hrt], by simp [env', hrtx, hno_a r rt p τr (Or.inr hr), hrv], hst, hgs, hsub, hns, hsp⟩,
      fun z hz => by
        by_cases hza : z = a
        · subst z; exact ⟨by simp [env', Ne.symm hxa], hba⟩
        · have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzx, hza] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [env', hzx, hza, he], hb'⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ x ∧ r₁ ≠ a := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hxa] at h1⟩
        have k2 : r₂ ≠ x ∧ r₂ ≠ a := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hxa] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ x ∧ r₁ ≠ a := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hxa] at h1⟩
        have k2 : r₂ ≠ x ∧ r₂ ≠ a := ⟨by intro e; subst r₂; simp at h2, by intro e; subst r₂; simp [Ne.symm hxa] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @inr _ Γ0 x b u τb s hx hxb hb hcb =>
    intro maxV H env B rank ⟨hxm, hbm⟩ _ hInv
    obtain ⟨hbb, vb, hvb, hvtb, hrcb⟩ := hInv.val_ok b u τb hb
    have hno_b := no_borrow_at_root hInv hcb
    let env' := (env.set b none).set x (some (.inr vb))
    have hOk' := heapOk_same_refs hInv.heap_ok (env' := env')
      (fun y hy => by simp [env', show y ≠ x by aomega, show y ≠ b by aomega, hInv.heap_ok.env_bound y hy])
      (fun k => by
        have h1 := envRefs_set_eq (env.set b none) hxm none (some (.inr vb))
          (by simp [hxb, (hInv.gone_ok x (Or.inl hx)).1]) k
        have h2 := envRefs_set_eq env hbm (some vb) none hvb k
        simp only [refsInVal] at h1 h2; dsimp only [env']; aomega)
    refine ⟨H, env', B, false, rank, by simp [veval, hvb, env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
      fun y hy => by simp [show y ≠ x by aomega, show y ≠ b by aomega]; exact hInv.ctx_bound y hy,
      fun z uz τz hz => by
        by_cases hzx : z = x
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨(hInv.gone_ok x (Or.inl hx)).2, .inr vb, by simp [env'], .inr hvtb,
            fun hu k hk => hrcb hu k (by simpa [refsInVal] using hk)⟩
        · by_cases hzb : z = b
          · subst z; simp [hzx] at hz
          · simp [hzx, hzb] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
            exact ⟨hbz, vz, by simp [env', hzx, hzb, hvz], hvtz, hrcz⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        have hrb : r ≠ b := by intro e; subst r; simp [hrx] at hr
        simp [hrx, hrb] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [env', hrx, hrb, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtx, hno_b r rt p τr (Or.inl hr), hrt], by simp [env', hrtx, hno_b r rt p τr (Or.inl hr), hrv], hst, hgs, hsub⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        have hrb : r ≠ b := by intro e; subst r; simp [hrx] at hr
        simp [hrx, hrb] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [env', hrx, hrb, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtx, hno_b r rt p τr (Or.inr hr), hrt], by simp [env', hrtx, hno_b r rt p τr (Or.inr hr), hrv], hst, hgs, hsub, hns, hsp⟩,
      fun z hz => by
        by_cases hzb : z = b
        · subst z; exact ⟨by simp [env', Ne.symm hxb], hbb⟩
        · have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzx, hzb] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [env', hzx, hzb, he], hb'⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ x ∧ r₁ ≠ b := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hxb] at h1⟩
        have k2 : r₂ ≠ x ∧ r₂ ≠ b := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hxb] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ x ∧ r₁ ≠ b := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hxb] at h1⟩
        have k2 : r₂ ≠ x ∧ r₂ ≠ b := ⟨by intro e; subst r₂; simp at h2, by intro e; subst r₂; simp [Ne.symm hxb] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @case _ Γ0 x y u a b c₁ c₂ o₁ o₂ o0 hx hy hcx _ _ hnone hsome ih1 ih2 =>
    intro maxV H env B rank ⟨hxm, hym, hb1, hb2⟩ ⟨hc1, hc2⟩ hInv
    obtain ⟨hbx, vx, hvx, hvtx, hrcx⟩ := hInv.val_ok x u (.sum a b) hx
    have hyx : y ≠ x := by intro e; subst y; rw [hx] at hy; cases hy
    have hno_x := no_borrow_at_root hInv hcx
    have hbranch : ∀ {v : Val} {τv : VTy},
        (∀ k, refsInVal k v = refsInVal k vx) → ValTy H cloSig v τv → (u = .uniq → AllRcOne H v) →
        VInv H ((env.set x none).set y (some v)) B
          (setV (setV Γ0 x (some .gone)) y (some (.val u τv))) maxV cloSig rank := by
      intro v τv hreq hvt hrc
      let env' := (env.set x none).set y (some v)
      have hOk' := heapOk_same_refs hInv.heap_ok (env' := env')
        (fun z hz => by simp [env', show z ≠ y by aomega, show z ≠ x by aomega, hInv.heap_ok.env_bound z hz])
        (fun k => by
          have h1 := envRefs_set_eq (env.set x none) hym none (some v)
            (by simp [hyx, (hInv.gone_ok y (Or.inl hy)).1]) k
          have h2 := envRefs_set_eq env hxm (some vx) none hvx k
          have h3 := hreq k; simp only at h1 h2; dsimp only [env']; aomega)
      refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
        fun z hz => by simp [show z ≠ y by aomega, show z ≠ x by aomega]; exact hInv.ctx_bound z hz,
        fun z uz τz hz => by
          by_cases hzy : z = y
          · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
            exact ⟨(hInv.gone_ok y (Or.inl hy)).2, v, by simp, hvt, hrc⟩
          · by_cases hzx : z = x
            · subst z; simp [hzy] at hz
            · simp [hzy, hzx] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
              exact ⟨hbz, vz, by simp [hzy, hzx, hvz], hvtz, hrcz⟩,
        fun r rt p τr hr => by
          have hry : r ≠ y := by intro e; subst r; simp at hr
          have hrx : r ≠ x := by intro e; subst r; simp [hry] at hr
          simp [hry, hrx] at hr
          obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
          have hrty : rt ≠ y := by intro e; rw [e, hy] at hrt; cases hrt
          exact ⟨by simp [hry, hrx, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
            by simp [hrty, hno_x r rt p τr (Or.inl hr), hrt], by simp [hrty, hno_x r rt p τr (Or.inl hr), hrv], hst, hgs, hsub⟩,
        fun r rt p τr hr => by
          have hry : r ≠ y := by intro e; subst r; simp at hr
          have hrx : r ≠ x := by intro e; subst r; simp [hry] at hr
          simp [hry, hrx] at hr
          obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r rt p τr hr
          have hrty : rt ≠ y := by intro e; rw [e, hy] at hrt; cases hrt
          exact ⟨by simp [hry, hrx, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
            by simp [hrty, hno_x r rt p τr (Or.inr hr), hrt], by simp [hrty, hno_x r rt p τr (Or.inr hr), hrv], hst, hgs, hsub, hns, hsp⟩,
        fun z hz => by
          by_cases hzx : z = x
          · subst z; exact ⟨by simp [Ne.symm hyx], hbx⟩
          · have hzy : z ≠ y := by intro e; subst z; rcases hz with h | h <;> simp at h
            simp [hzy, hzx] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [hzy, hzx, he], hb'⟩,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
          have k1 : r₁ ≠ y ∧ r₁ ≠ x := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hyx] at h1⟩
          have k2 : r₂ ≠ y ∧ r₂ ≠ x := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
            by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hyx] at h2⟩
          simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
          exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
          have k1 : r₁ ≠ y ∧ r₁ ≠ x := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hyx] at h1⟩
          have k2 : r₂ ≠ y ∧ r₂ ≠ x := ⟨by intro e; subst r₂; simp at h2, by intro e; subst r₂; simp [Ne.symm hyx] at h2⟩
          simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
          exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
    cases hvtx with
    | @inl vl _ _ hvl =>
      have hInv1 := hbranch (v := vl) (τv := a) (fun _ => rfl) hvl (fun hu k hk => hrcx hu k (by simpa [refsInVal] using hk))
      obtain ⟨H', env', B', ex', rank', he, hf, ht⟩ := ih1 hb1 hc1 hInv1
      refine ⟨H', env', B', ex', rank', by simp [veval, hvx, he], fun hnf => ?_, ht⟩
      obtain ⟨Γf, ho1, hInv'⟩ := hf hnf
      cases o0 with
      | none => rw [(hnone rfl).1] at ho1; cases ho1
      | some Γ' =>
        obtain ⟨hr1, _, _⟩ := hsome Γ' rfl
        exact ⟨Γ', rfl, hInv'.weaken (hr1 Γf ho1)⟩
    | @inr vr _ _ hvr =>
      have hInv2 := hbranch (v := vr) (τv := b) (fun _ => rfl) hvr (fun hu k hk => hrcx hu k (by simpa [refsInVal] using hk))
      obtain ⟨H', env', B', ex', rank', he, hf, ht⟩ := ih2 hb2 hc2 hInv2
      refine ⟨H', env', B', ex', rank', by simp [veval, hvx, he], fun hnf => ?_, ht⟩
      obtain ⟨Γf, ho2, hInv'⟩ := hf hnf
      cases o0 with
      | none => rw [(hnone rfl).2] at ho2; cases ho2
      | some Γ' =>
        obtain ⟨_, hr2, _⟩ := hsome Γ' rfl
        exact ⟨Γ', rfl, hInv'.weaken (hr2 Γf ho2)⟩
  | @move _ Γ0 x y u τ hx hxy hy hcy =>
    intro maxV H env B rank ⟨hxm, hym⟩ _ hInv
    obtain ⟨hby, vy, hvy, hvty, hrcy⟩ := hInv.val_ok y u τ hy
    have hno_y := no_borrow_at_root hInv hcy
    let env' := (env.set y none).set x (some vy)
    have hOk' := heapOk_same_refs hInv.heap_ok (env' := env')
      (fun z hz => by simp [env', show z ≠ x by aomega, show z ≠ y by aomega, hInv.heap_ok.env_bound z hz])
      (fun k => by
        have h1 := envRefs_set_eq (env.set y none) hxm none (some vy)
          (by simp [hxy, (hInv.gone_ok x (Or.inl hx)).1]) k
        have h2 := envRefs_set_eq env hym (some vy) none hvy k
        simp only at h1 h2; dsimp only [env']; aomega)
    refine ⟨H, env', B, false, rank, by simp [veval, hvy, env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
      fun z hz => by simp [show z ≠ x by aomega, show z ≠ y by aomega]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        by_cases hzx : z = x
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨(hInv.gone_ok x (Or.inl hx)).2, vy, by simp [env'], hvty, hrcy⟩
        · by_cases hzy : z = y
          · subst z; simp [hzx] at hz
          · simp [hzx, hzy] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
            exact ⟨hbz, vz, by simp [env', hzx, hzy, hvz], hvtz, hrcz⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        have hry : r ≠ y := by intro e; subst r; simp [hrx] at hr
        simp [hrx, hry] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [env', hrx, hry, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtx, hno_y r rt p τr (Or.inl hr), hrt], by simp [env', hrtx, hno_y r rt p τr (Or.inl hr), hrv], hst, hgs, hsub⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        have hry : r ≠ y := by intro e; subst r; simp [hrx] at hr
        simp [hrx, hry] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [env', hrx, hry, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtx, hno_y r rt p τr (Or.inr hr), hrt], by simp [env', hrtx, hno_y r rt p τr (Or.inr hr), hrv], hst, hgs, hsub, hns, hsp⟩,
      fun z hz => by
        by_cases hzy : z = y
        · subst z; exact ⟨by simp [env', Ne.symm hxy], hby⟩
        · have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzx, hzy] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [env', hzx, hzy, he], hb'⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ x ∧ r₁ ≠ y := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hxy] at h1⟩
        have k2 : r₂ ≠ x ∧ r₂ ≠ y := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hxy] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ x ∧ r₁ ≠ y := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hxy] at h1⟩
        have k2 : r₂ ≠ x ∧ r₂ ≠ y := ⟨by intro e; subst r₂; simp at h2, by intro e; subst r₂; simp [Ne.symm hxy] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @retainCopy _ Γ0 x y u τ hx hxy hy hns _ =>
    intro maxV H env B rank ⟨hxm, hym⟩ _ hInv
    obtain ⟨_, vy, hvy, hvty, _⟩ := hInv.val_ok y u τ hy
    have hxn := (hInv.gone_ok x (Or.inl hx)).1
    by_cases hp : (capOf τ == .plain) = true
    · simp only [hp, ite_true]
      have hcap : capOf τ = .plain := eq_of_beq hp
      have h0 := plainNoPtrs_of_valTy hvty hcap
      have hinc_eq := plain_incVal_eq (H := H) h0
      refine ⟨H, env.set x (some vy), B, false, rank, by simp [veval, hvy, hinc_eq],
        fun _ => ⟨_, rfl, hInv.set_fresh_val hxm hx hvty
          (fun _ a ha => by rw [h0 a] at ha; cases ha)
          (heapOk_same_refs hInv.heap_ok
            (fun z hz => by rw [Env.set_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.heap_ok.env_bound z hz)
            (fun k => by have := envRefs_set_eq env hxm none (some vy) hxn k; simp [h0 k] at this; aomega))⟩,
        fun h => by cases h⟩
    · have hpf : (capOf τ == .plain) = false := by cases h : (capOf τ == .plain) <;> simp_all
      simp only [hpf, Bool.false_eq_true, ite_false]
      obtain ⟨hOk', hTy', hRank', hmono⟩ := heapOk_incVal hInv.heap_ok hInv.heap_typed hInv.rank_ok hvty hns hxm hxn
      have hinc := incVal_preserves (H := H) (v := vy) hInv.heap_typed hInv.rank_ok
      have hInv_deg := hInv.degrade_shared hy hym
      have hInc_inv : VInv (incVal H vy) (env.set x (some vy)) B
          (setV (setV Γ0 y (some (.val .shared τ))) x (some (.val .shared τ))) maxV cloSig rank := by
        refine ⟨hOk', hTy', hRank',
          fun z hz => by simp [show z ≠ x by aomega, show z ≠ y by aomega]; exact hInv.ctx_bound z hz,
          fun z uz τz hz => by
            by_cases hzx : z = x
            · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
              exact ⟨(hInv.gone_ok x (Or.inl hx)).2, vy, by simp, hmono vy τ hvty, fun h => by cases h⟩
            · simp [hzx] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv_deg.val_ok z uz τz hz
              refine ⟨hb, vz, by simp [hzx, hvz], hmono vz τz hvtz, fun hu k hk => ?_⟩
              have hzy : z ≠ y := by intro e; subst z; simp at hz; obtain ⟨rfl, _⟩ := hz; cases hu
              simp [hzy] at hz
              obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
              have hv0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).1 y vy (Ne.symm hzy) hvy
              exact ⟨h1, objk, by rw [hinc.2.2.2.2.2.1 k 1 objk hck, hv0]⟩,
          fun r rt p τr hr => by
            have hrx : r ≠ x := by intro e; subst r; simp at hr
            simp [hrx] at hr
            obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv_deg.view_ok r rt p τr hr
            have hrtx : rt ≠ x := by intro e; rw [e] at hrt; simp [hxy, hx] at hrt
            exact ⟨by simp [hrx, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
              by simp [hrtx, hrt], by simp [hrtx, hrv], hst, hgs, hmono sub τr hsub⟩,
          fun r rt p τr hr => by
            have hrx : r ≠ x := by intro e; subst r; simp at hr
            simp [hrx] at hr
            obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hnsr, hspr⟩ :=
              hInv_deg.mut_ok r rt p τr hr
            have hrtx : rt ≠ x := by intro e; rw [e] at hrt; simp [hxy, hx] at hrt
            refine ⟨by simp [hrx, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
              by simp [hrtx, hrt], by simp [hrtx, hrv], hst, hgs, hmono sub τr hsub, hnsr, fun hsp => ?_⟩
            obtain ⟨lo, hi, a, rc, eb, xs, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
            exact ⟨lo, hi, a, rc + refsInVal a vy, eb, xs, hrng, hlh, hτb, hsb,
              hinc.2.2.2.2.2.1 a rc (.buf eb xs) hcb, hhi⟩,
          fun z hz => by
            have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
            simp [hzx] at hz; obtain ⟨he, hb⟩ := hInv_deg.gone_ok z hz; exact ⟨by simp [hzx, he], hb⟩,
          fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
            have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
            have k2 : r₂ ≠ x := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
            simp [k1] at h1; simp [k2] at h2
            exact hInv_deg.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
          fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
            have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
            have k2 : r₂ ≠ x := by intro e; subst r₂; simp at h2
            simp [k1] at h1; simp [k2] at h2
            exact hInv_deg.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
      exact ⟨incVal H vy, env.set x (some vy), B, false, rank, by simp [veval, hvy],
        fun _ => ⟨_, rfl, hInc_inv⟩, fun h => by cases h⟩
  | @drop _ Γ0 x u τ hx hns hcx =>
    intro maxV H env B rank hxm _ hInv
    obtain ⟨hbx, vx, hvx, hvtx, _⟩ := hInv.val_ok x u τ hx
    have hno_x := no_borrow_at_root hInv hcx
    obtain ⟨rank', hRank', hbd⟩ := exists_bounded_rank hInv.heap_ok.cells_bound hInv.heap_typed hInv.rank_ok
    have hfuel : ∀ b, refsInVal b vx > 0 → rank' b < H.next := fun b hb => by
      obtain ⟨cb, hcb⟩ := livePtrs_of_valTy hvtx b hb; exact hbd b (by rw [hcb]; simp)
    obtain ⟨hOk', hTy', hRank'', hNext', hval_keep, _, hObj, hFreed⟩ :=
      decVal_drop_ok hInv.heap_ok hInv.heap_typed hRank' hInv.env_live hvx hvtx hns hfuel
    let H' := decVal H.next H vx
    let env' := env.set x none
    have hbuf_keep : ∀ {rt : Var} {rv : Val} {ss : List VStep} {a : Addr} {rc : Nat} {e : VTy} {xs : List Val},
        env' rt = some rv → getSteps rv ss = some (.bufPtr a) →
        H.cells a = some ⟨rc, .buf e xs⟩ → ∃ rc', H'.cells a = some ⟨rc', .buf e xs⟩ := by
      intro rt rv ss a rc e xs hrt hgs hca
      cases ha' : H'.cells a with
      | none =>
        have hz := hFreed a ha'
        have hle1 : 1 ≤ refsInVal a rv := by simpa [refsInVal] using getSteps_refsInVal_le rv ss (.bufPtr a) a hgs
        have hle2 := refsInVal_le_envRefs (hOk'.env_lt hrt) hrt (a := a)
        unfold liveRefs at hz; simp only [env'] at hz hle2; aomega
      | some c' =>
        cases c' with
        | mk rc' obj' =>
          obtain ⟨rc0, h0⟩ := hObj a rc' obj' ha'
          rw [hca] at h0; cases h0; exact ⟨rc', rfl⟩
    refine ⟨H', env', B, false, rank', by simp [veval, hvx, H', env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hTy', hRank'',
      fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        have hzx : z ≠ x := by intro e; subst z; simp at hz
        simp [hzx] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
        refine ⟨hb, vz, by simp [env', hzx, hvz], hval_keep z vz τz (by simp [hzx, hvz]) hvtz, fun hu k hk => ?_⟩
        obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
        cases hk' : H'.cells k with
        | none =>
          have hz0 := hFreed k hk'
          have hvz' : env' z = some vz := by simp [env', hzx, hvz]
          have hle := refsInVal_le_envRefs (hOk'.env_lt hvz') hvz' (a := k)
          unfold liveRefs at hz0; simp only [env'] at hz0 hle; aomega
        | some ck' =>
          cases ck' with
          | mk rck' objk' =>
            obtain ⟨rc0, h0⟩ := hObj k rck' objk' hk'
            rw [hck] at h0; cases h0
            have hrc_pos := (hOk'.rc_exact k ⟨rck', objk⟩ hk').1
            have hok1 : rck' = liveRefs H' env' maxV k := (hOk'.rc_exact k ⟨rck', objk⟩ hk').2
            have hok0 : 1 = liveRefs H env maxV k := (hInv.heap_ok.rc_exact k ⟨1, objk⟩ hck).2
            have he := envRefs_set_eq env hxm (some vx) none hvx k
            have hh := heapRefs_mono_cells hNext' hObj k
            simp only at he; unfold liveRefs at hok0 hok1; dsimp only [H', env'] at hok1
            have hrc_eq : rck' = 1 := by aomega
            exact ⟨h1, objk, by simp [hrc_eq]⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        simp [hrx] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtx := hno_x r rt p τr (Or.inl hr)
        have hrvt : ValTy H cloSig rv τ₀ := by
          obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok rt ur τ₀ hrt; rw [hw] at hrv; cases hrv; exact hwt
        have hrvt' := hval_keep rt rv τ₀ (by simp [hrtx, hrv]) hrvt
        obtain ⟨sub', hgs', hsub'⟩ := stepTy_getSteps hrvt' hst
        rw [hgs] at hgs'; cases hgs'
        exact ⟨by simp [env', hrx, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtx, hrt], by simp [env', hrtx, hrv], hst, hgs, hsub'⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        simp [hrx] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hnsr, hspr⟩ := hInv.mut_ok r rt p τr hr
        have hrtx := hno_x r rt p τr (Or.inr hr)
        have hrvt : ValTy H cloSig rv τ₀ := by
          obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok rt ur τ₀ hrt; rw [hw] at hrv; cases hrv; exact hwt
        have hrvt' := hval_keep rt rv τ₀ (by simp [hrtx, hrv]) hrvt
        obtain ⟨sub', hgs', hsub'⟩ := stepTy_getSteps hrvt' hst
        rw [hgs] at hgs'; cases hgs'
        refine ⟨by simp [env', hrx, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtx, hrt], by simp [env', hrtx, hrv], hst, hgs, hsub', hnsr, fun hsp => ?_⟩
        obtain ⟨lo, hi, a, rc, eb, xs, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
        subst hsb
        obtain ⟨rc', hcb'⟩ := hbuf_keep (by simp [env', hrtx, hrv] : env' rt = some rv) hgs hcb
        exact ⟨lo, hi, a, rc', eb, xs, hrng, hlh, hτb, rfl, hcb', hhi⟩,
      fun z hz => by
        by_cases hzx : z = x
        · subst z; exact ⟨by simp [env'], hbx⟩
        · simp [hzx] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz; exact ⟨by simp [env', hzx, he], hb⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ x := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ x := by intro e; subst r₂; simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @newBuf _ Γ0 x e hx =>
    intro maxV H env B rank hxm _ hInv
    have hxn := (hInv.gone_ok x (Or.inl hx)).1
    have hxb := (hInv.gone_ok x (Or.inl hx)).2
    have hall := allocObj_preserves (obj := .buf e []) (v := .bufPtr H.next)
      hInv.heap_ok hInv.heap_typed hInv.rank_ok hInv.env_live hxn hxm
      (fun _ => rfl) (fun _ => by simp [refsInVal, eq_comm]) rfl
    obtain ⟨_, _, hca, hOk', hTy', hRank', hkeep⟩ := hall
    let H' := (allocObj H (.buf e [])).2
    have hkeep_ex : ∀ b rc obj, H.cells b = some ⟨rc, obj⟩ → ∃ rc', H'.cells b = some ⟨rc', obj⟩ :=
      fun b rc obj hb => ⟨rc, hkeep b rc obj hb⟩
    refine ⟨H', env.set x (some (.bufPtr H.next)), B, false, rank,
      by simp [veval, allocObj, H'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hTy', hRank',
      fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        by_cases hzx : z = x
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          refine ⟨hxb, .bufPtr H.next, by simp, .bufPtr hca, fun _ k hk => ?_⟩
          simp [refsInVal] at hk; split at hk
          · rename_i heq; subst k; exact ⟨by simp [refsInVal], .buf e [], hca⟩
          · aomega
        · simp [hzx] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
          exact ⟨hb, vz, by simp [hzx, hvz], valTy_mono_obj hvtz hkeep_ex,
            fun hu k hk => by obtain ⟨h1, objk, hck⟩ := hrcz hu k hk; exact ⟨h1, objk, hkeep k 1 objk hck⟩⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        simp [hrx] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [hrx, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtx, hrt], by simp [hrtx, hrv], hst, hgs, valTy_mono_obj hsub hkeep_ex⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        simp [hrx] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hnsr, hspr⟩ := hInv.mut_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        refine ⟨by simp [hrx, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtx, hrt], by simp [hrtx, hrv], hst, hgs, valTy_mono_obj hsub hkeep_ex, hnsr, fun hsp => ?_⟩
        obtain ⟨lo, hi, a, rc, eb, xs, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
        exact ⟨lo, hi, a, rc, eb, xs, hrng, hlh, hτb, hsb, hkeep a rc (.buf eb xs) hcb, hhi⟩,
      fun z hz => by
        have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
        simp [hzx] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz; exact ⟨by simp [hzx, he], hb⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ x := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ x := by intro e; subst r₂; simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @newRes _ Γ0 x hx =>
    intro maxV H env B rank hxm _ hInv
    have hxn := (hInv.gone_ok x (Or.inl hx)).1
    have hxb := (hInv.gone_ok x (Or.inl hx)).2
    have hall := allocObj_preserves (obj := .res) (v := .resPtr H.next)
      hInv.heap_ok hInv.heap_typed hInv.rank_ok hInv.env_live hxn hxm
      (fun _ => rfl) (fun _ => by simp [refsInVal, eq_comm]) trivial
    obtain ⟨_, _, hca, hOk', hTy', hRank', hkeep⟩ := hall
    let H' := (allocObj H .res).2
    have hkeep_ex : ∀ b rc obj, H.cells b = some ⟨rc, obj⟩ → ∃ rc', H'.cells b = some ⟨rc', obj⟩ :=
      fun b rc obj hb => ⟨rc, hkeep b rc obj hb⟩
    refine ⟨H', env.set x (some (.resPtr H.next)), B, false, rank,
      by simp [veval, allocObj, H'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hTy', hRank',
      fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        by_cases hzx : z = x
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          refine ⟨hxb, .resPtr H.next, by simp, .resPtr hca, fun _ k hk => ?_⟩
          simp [refsInVal] at hk; split at hk
          · rename_i heq; subst k; exact ⟨by simp [refsInVal], .res, hca⟩
          · aomega
        · simp [hzx] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
          exact ⟨hb, vz, by simp [hzx, hvz], valTy_mono_obj hvtz hkeep_ex,
            fun hu k hk => by obtain ⟨h1, objk, hck⟩ := hrcz hu k hk; exact ⟨h1, objk, hkeep k 1 objk hck⟩⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        simp [hrx] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [hrx, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtx, hrt], by simp [hrtx, hrv], hst, hgs, valTy_mono_obj hsub hkeep_ex⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        simp [hrx] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hnsr, hspr⟩ := hInv.mut_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        refine ⟨by simp [hrx, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtx, hrt], by simp [hrtx, hrv], hst, hgs, valTy_mono_obj hsub hkeep_ex, hnsr, fun hsp => ?_⟩
        obtain ⟨lo, hi, a, rc, eb, xs, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
        exact ⟨lo, hi, a, rc, eb, xs, hrng, hlh, hτb, hsb, hkeep a rc (.buf eb xs) hcb, hhi⟩,
      fun z hz => by
        have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
        simp [hzx] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz; exact ⟨by simp [hzx, he], hb⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ x := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ x := by intro e; subst r₂; simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @closeRes _ Γ0 x u hx hcx =>
    intro maxV H env B rank hxm _ hInv
    obtain ⟨hbx, vx, hvx, hvtx, _⟩ := hInv.val_ok x u .res hx
    cases hvtx with
    | @resPtr a rc hca =>
      have hrc1 : rc = 1 := hInv.heap_ok.res_unique a ⟨rc, .res⟩ hca rfl
      subst rc
      obtain ⟨huniq_env, huniq_heap⟩ := rc_one_unique_holder hInv.heap_ok hca hvx (by simp [refsInVal])
      have hno_x := no_borrow_at_root hInv hcx
      let H' := H.setCell a none
      let env' := env.set x none
      have ham := hInv.heap_ok.cell_lt hca
      have hhr : ∀ k, heapRefs H' k = heapRefs H k := fun k => by
        have := heapRefs_setCell_none ham hca k; simpa [refsInObj] using this
      have hval_keep : ∀ {v τ}, refsInVal a v = 0 → ValTy H cloSig v τ → ValTy H' cloSig v τ :=
        fun h0 hv => valTy_mono_refs hv (fun k rck objk hk hck => by
          have hka : k ≠ a := by intro e; subst k; aomega
          exact ⟨rck, by simp [H', hka, hck]⟩)
      have hOk' : HeapOk H' env' maxV :=
        ⟨fun k hk => by
            have hka : k ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ham hk)
            simp [H', hka, hInv.heap_ok.cells_bound k hk],
          fun z hz => by simp [env', show z ≠ x by dsimp only [varsBounded] at hxm; aomega, hInv.heap_ok.env_bound z hz],
          fun k ck hk => by
            have hka : k ≠ a := by intro e; subst k; simp [H'] at hk
            simp [H', hka] at hk
            have hok := hInv.heap_ok.rc_exact k ck hk
            have he := envRefs_set_eq env hxm (some (.resPtr a)) none hvx k
            simp [refsInVal, Ne.symm hka] at he
            refine ⟨hok.1, ?_⟩; unfold liveRefs at hok ⊢; rw [hhr k]; dsimp only [env']; aomega,
          fun k ck hk hres => by
            have hka : k ≠ a := by intro e; subst k; simp [H'] at hk
            simp [H', hka] at hk; exact hInv.heap_ok.res_unique k ck hk hres,
          fun k rck ek xsk hk hse => by
            have hka : k ≠ a := by intro e; subst k; simp [H'] at hk
            simp [H', hka] at hk; exact hInv.heap_ok.strict_buf_unique k rck ek xsk hk hse⟩
      have hTy' : HeapTyped H' cloSig := fun k rck ek xsk hk y hy => by
        have hka : k ≠ a := by intro e; subst k; simp [H'] at hk
        simp [H', hka] at hk
        have h0 : refsInList a xsk = 0 := by simpa [refsInObj] using huniq_heap k ⟨rck, .buf ek xsk⟩ hk
        have hy0 : refsInVal a y = 0 := by have := refsInVal_le_refsInList (a := a) hy; aomega
        exact hval_keep hy0 (hInv.heap_typed k rck ek xsk hk y hy)
      have hRank' : RankOk H' rank := fun k rck ek xsk hk b hb => by
        have hka : k ≠ a := by intro e; subst k; simp [H'] at hk
        simp [H', hka] at hk; exact hInv.rank_ok k rck ek xsk hk b hb
      refine ⟨H', env', B, false, rank, by simp [veval, hvx, hca, H', env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
      refine ⟨hOk', hTy', hRank',
        fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
        fun z uz τz hz => by
          have hzx : z ≠ x := by intro e; subst z; simp at hz
          simp [hzx] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
          have h0 := huniq_env z vz hzx hvz
          exact ⟨hb, vz, by simp [env', hzx, hvz], hval_keep h0 hvtz,
            fun hu k hk => by
              obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
              have hka : k ≠ a := by intro e; subst k; aomega
              exact ⟨h1, objk, by simp [H', hka, hck]⟩⟩,
        fun r rt p τr hr => by
          have hrx : r ≠ x := by intro e; subst r; simp at hr
          simp [hrx] at hr
          obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
          have hrtx := hno_x r rt p τr (Or.inl hr)
          have h0 := getSteps_refsInVal_le rv p.steps sub a hgs
          have h0r := huniq_env rt rv hrtx hrv
          exact ⟨by simp [env', hrx, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
            by simp [hrtx, hrt], by simp [env', hrtx, hrv], hst, hgs, hval_keep (by aomega) hsub⟩,
        fun r rt p τr hr => by
          have hrx : r ≠ x := by intro e; subst r; simp at hr
          simp [hrx] at hr
          obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hnsr, hspr⟩ := hInv.mut_ok r rt p τr hr
          have hrtx := hno_x r rt p τr (Or.inr hr)
          have h0 := getSteps_refsInVal_le rv (projSteps p.steps) sub a hgs
          have h0r := huniq_env rt rv hrtx hrv
          refine ⟨by simp [env', hrx, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
            by simp [hrtx, hrt], by simp [env', hrtx, hrv], hst, hgs, hval_keep (by aomega) hsub, hnsr, fun hsp => ?_⟩
          obtain ⟨lo, hi, ab, rcb, eb, xs, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
          subst hsb
          have hba : ab ≠ a := by intro e; subst ab; simp [refsInVal] at h0; aomega
          exact ⟨lo, hi, ab, rcb, eb, xs, hrng, hlh, hτb, rfl, by simp [H', hba, hcb], hhi⟩,
        fun z hz => by
          by_cases hzx : z = x
          · subst z; exact ⟨by simp [env'], hbx⟩
          · simp [hzx] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz; exact ⟨by simp [env', hzx, he], hb⟩,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
          have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
          have k2 : r₂ ≠ x := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
          simp [k1] at h1; simp [k2] at h2
          exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
          have k1 : r₁ ≠ x := by intro e; subst r₁; simp at h1
          have k2 : r₂ ≠ x := by intro e; subst r₂; simp at h2
          simp [k1] at h1; simp [k2] at h2
          exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @bufPush _ Γ0 b y root p e uy hb hs hy hyr hcy =>
    intro maxV H env B rank ⟨hbm, hym⟩ _ hInv
    obtain ⟨hbe, hprb, hvsb, u, τ₀, rv, sub, rng, hbb, hΓrt, hrv, hstb, hgsb, hsubb, _, _⟩ :=
      hInv.mut_ok b root p (.buf e) hb
    have hpob : prodOnly p.steps = true := validSteps_no_split_prodOnly p.steps hvsb hs
    rw [prodOnly_projSteps_eq p.steps hpob] at hstb hgsb
    cases hsubb with
    | @bufPtr a rc0 _ xs hca =>
      obtain ⟨hby, vy, hvy, hvty, _⟩ := hInv.val_ok y uy e hy
      have hcow_some : ∃ a' H1, cowBuf H a = some (a', H1) := by
        unfold cowBuf; rw [hca]; by_cases h1 : rc0 = 1
        · subst rc0; exact ⟨a, H, by simp⟩
        · have hf : (rc0 == 1) = false := by cases hq : (rc0 == 1); rfl; have := eq_of_beq hq; aomega
          simp [hf]; exact ⟨_, _, rfl⟩
      obtain ⟨a', H1, hcow⟩ := hcow_some
      obtain ⟨rv', hset, hget'⟩ := setSteps_exists_of_getSteps (nw := .bufPtr a') hgsb
      obtain ⟨hc1, hOk1, hTy1, ⟨rank1, hRank1⟩, hobj_all⟩ :=
        cowBuf_preserves hInv.heap_ok hInv.heap_typed hInv.rank_ok hInv.env_live hca hrv hgsb hcow hset
      have hrm := hInv.heap_ok.env_lt hrv
      have hno_y := no_borrow_at_root hInv hcy
      have hby_ne : b ≠ y := by intro eq; subst b; rw [hy] at hb; cases hb
      have hbr_ne : b ≠ root := by intro eq; subst b; rw [hΓrt] at hb; cases hb
      -- Unique holder after `cowBuf` in `(H1, env.set root (some rv'))`.
      have hrc1_live : 1 = liveRefs H1 (env.set root (some rv')) maxV a' :=
        (hOk1.rc_exact a' ⟨1, .buf e xs⟩ hc1).2
      have hge1 : 1 ≤ refsInVal a' rv' := by simpa [refsInVal] using getSteps_refsInVal_le rv' p.steps (.bufPtr a') a' hget'
      have hrt1 : (env.set root (some rv')) root = some rv' := Env.set_self _ _ _
      have hle_env := refsInVal_le_envRefs (hOk1.env_lt hrt1) hrt1 (a := a')
      have hcnt : refsInVal a' rv' = 1 := by unfold liveRefs at hrc1_live; aomega
      have hheap0 : heapRefs H1 a' = 0 := by unfold liveRefs at hrc1_live; aomega
      obtain ⟨huniq_env, huniq_heap⟩ := rc_one_unique_holder hOk1 hc1 hrt1 hcnt
      have hvy_no_a' : refsInVal a' vy = 0 := huniq_env y vy hyr (by simp [hyr, hvy])
      have hvy_ty1 : ValTy H1 cloSig vy e := valTy_mono_obj hvty hobj_all
      obtain ⟨rank2, hRank2⟩ := rank_bump_source hOk1.cells_bound hTy1 hRank1 hc1 hheap0 hvy_no_a'
        (livePtrs_of_valTy hvy_ty1)
      let H2 := H1.setCell a' (some ⟨1, .buf e (xs ++ [vy])⟩)
      let env2 := (env.set y none).set root (some rv')
      have ha'_lt : a' < H1.next := hOk1.cell_lt hc1
      have hhr2 : ∀ k, heapRefs H2 k = heapRefs H1 k + refsInVal k vy := fun k => by
        have := heapRefs_setCell_buf (rc2 := 1) (e2 := e) (xs2 := xs ++ [vy]) ha'_lt hc1 k
        rw [refsInList_append] at this; change heapRefs H2 k + refsInList k xs = heapRefs H1 k + (refsInList k xs + (refsInVal k vy + 0)) at this; aomega
      have hOk2 : HeapOk H2 env2 maxV :=
        ⟨fun k hk => by
            have hka : k ≠ a' := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha'_lt hk)
            simp [H2, hka, hOk1.cells_bound k hk],
          fun z hz => by have hzr : z ≠ root := Nat.ne_of_gt (Nat.lt_of_lt_of_le hrm hz); have hzy : z ≠ y := Nat.ne_of_gt (Nat.lt_of_lt_of_le hym hz); simp [env2, hzr, hzy]; exact hInv.heap_ok.env_bound z hz,
          fun k ck hk => by
            have h1 := envRefs_set_eq (env.set root (some rv')) hym (some vy) none (by simp [hyr, hvy]) k
            have henv_eq : envRefs env2 maxV k + refsInVal k vy = envRefs (env.set root (some rv')) maxV k := by
              have hswap : env2 = (env.set root (some rv')).set y none := by
                funext z; by_cases hzr : z = root
                · subst z; simp [env2, Ne.symm hyr]
                · by_cases hzy : z = y <;> simp [env2, Env.set, hzr, hzy, hyr]
              rw [hswap]; simp only at h1; aomega
            by_cases hka : k = a'
            · subst k; simp [H2] at hk; subst hk
              refine ⟨Nat.one_pos, ?_⟩; unfold liveRefs at hrc1_live ⊢
              rw [hhr2 a']; aomega
            · simp [H2, hka] at hk
              have hok := hOk1.rc_exact k ck hk
              refine ⟨hok.1, ?_⟩; unfold liveRefs at hok ⊢; rw [hhr2 k]; aomega,
          fun k ck hk hres => by
            have hka : k ≠ a' := by intro eq; subst k; simp [H2] at hk; subst hk; cases hres
            simp [H2, hka] at hk; exact hOk1.res_unique k ck hk hres,
          fun k rck ek xsk hk hse => by
            by_cases hka : k = a'
            · subst k; simp [H2] at hk; exact hk.1.symm
            · simp [H2, hka] at hk; exact hOk1.strict_buf_unique k rck ek xsk hk hse⟩
      have hval_H2_other : ∀ {v τv}, refsInVal a' v = 0 → ValTy H1 cloSig v τv → ValTy H2 cloSig v τv :=
        fun h0 hv => valTy_mono_refs hv (fun k rck objk hk hck => by
          have hka : k ≠ a' := by intro eq; subst k; aomega
          exact ⟨rck, by simp [H2, hka, hck]⟩)
      have hTy2 : HeapTyped H2 cloSig := fun k rck ek xsk hk z hz => by
        by_cases hka : k = a'
        · subst k; simp [H2] at hk; obtain ⟨-, rfl, rfl⟩ := hk
          rcases List.mem_append.1 hz with hxs | hlast
          · have hx0 : refsInVal a' z = 0 := by
              have h1 := refsInVal_le_refsInList (a := a') hxs
              have h2 : refsInList a' xs = 0 := by simpa [refsInObj] using huniq_heap a' ⟨1, .buf e xs⟩ hc1
              aomega
            exact hval_H2_other hx0 (hTy1 a' 1 e xs hc1 z hxs)
          · simp at hlast; subst z; exact hval_H2_other hvy_no_a' hvy_ty1
        · simp [H2, hka] at hk
          have h0 : refsInList a' xsk = 0 := by simpa [refsInObj] using huniq_heap k ⟨rck, .buf ek xsk⟩ hk
          have hz0 : refsInVal a' z = 0 := by have := refsInVal_le_refsInList (a := a') hz; aomega
          exact hval_H2_other hz0 (hTy1 k rck ek xsk hk z hz)
      have hrv'_ty1 : ValTy H1 cloSig rv' τ₀ := by
        obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok root u τ₀ hΓrt; rw [hw] at hrv; cases hrv
        exact stepTy_setSteps_ty (valTy_mono_obj hwt hobj_all) hstb (ValTy.bufPtr hc1) hset
      have hrv'_ty2 : ValTy H2 cloSig rv' τ₀ :=
        no_slice_at_unique_bufPtr hc1 hget' hcnt hrv'_ty1
      have huniq_rc1 : u = .uniq → rc0 = 1 := fun hu => by
        obtain ⟨_, w, hw, _, hall⟩ := hInv.val_ok root .uniq τ₀ (hu ▸ hΓrt)
        rw [hw] at hrv; cases hrv
        have hpos : refsInVal a rv > 0 := by
          have := getSteps_refsInVal_le rv p.steps (.bufPtr a) a hgsb; simp [refsInVal] at this; aomega
        obtain ⟨_, _, h1⟩ := hall rfl a hpos; rw [hca] at h1; cases h1; rfl
      have hcow_id : rc0 = 1 → a' = a ∧ H1 = H ∧ rv' = rv := fun h1 => by
        subst rc0; rw [cowBuf_of_rc_one hca] at hcow; cases hcow
        rw [setSteps_getSteps_self rv p.steps (.bufPtr a) hgsb] at hset; cases hset
        exact ⟨rfl, rfl, rfl⟩
      refine ⟨H2, env2, B, false, rank2,
        by simp [veval, hbb, hvy, hrv, hgsb, hcow, hc1, hset, H2, env2],
        fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
      refine ⟨hOk2, hTy2, hRank2,
        fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
        fun z uz τz hz => by
          have hzy : z ≠ y := by intro eq; subst z; simp at hz
          simp [hzy] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
          by_cases hzr : z = root
          · subst z; rw [hΓrt] at hz; cases hz; rw [hrv] at hvz; cases hvz
            refine ⟨hbz, rv', by simp [env2], hrv'_ty2, fun hu => ?_⟩
            obtain ⟨ha_eq, hH1_eq, hrv_eq⟩ := hcow_id (huniq_rc1 hu)
            intro k hk
            rw [hrv_eq] at hk
            obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
            rw [hrv_eq]
            by_cases hka : k = a'
            · subst k; rw [hH1_eq] at hc1; rw [hc1] at hck; cases hck; exact ⟨h1, .buf e (xs ++ [vy]), by simp [H2]⟩
            · rw [← hH1_eq] at hck; exact ⟨h1, objk, by simp [H2, hka, hck]⟩
          · have hvz1 : env.set root (some rv') z = some vz := by simp [hzr, hvz]
            have h0 := huniq_env z vz hzr hvz1
            refine ⟨hbz, vz, by simp [env2, hzr, hzy, hvz], hval_H2_other h0 (valTy_mono_obj hvtz hobj_all), fun hu k hk => ?_⟩
            obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
            obtain ⟨rc2, hck1⟩ := hobj_all k 1 objk hck
            have hka : k ≠ a' := by intro eq; subst k; aomega
            have hvy0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).1 y vy (Ne.symm hzy) hvy
            have hrc2_pos := (hOk2.rc_exact k ⟨rc2, objk⟩ (by simp [H2, hka, hck1])).1
            have hok2 := (hOk2.rc_exact k ⟨rc2, objk⟩ (by simp [H2, hka, hck1])).2
            have hok1 := (hOk1.rc_exact k ⟨rc2, objk⟩ hck1).2
            -- `k` is in `z ≠ root` with `rc = 1` in `H`, so `k` was not `a` (since `a` has `rc0 ≥ 2` or `a = a'`), hence `rc2 = 1`.
            have hne_a : k ≠ a := by
              intro eq; subst k; rw [hca] at hck; cases hck
              have := hcow_id rfl; exact hka this.1.symm
            have hrc2_eq : rc2 = 1 := by
              have hxs0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).2 a ⟨rc0, .buf e xs⟩ hca
              simp [refsInObj] at hxs0
              have hok0 : 1 = liveRefs H env maxV k := (hInv.heap_ok.rc_exact k ⟨1, objk⟩ hck).2
              unfold liveRefs at hok0 hok2
              have he := envRefs_set_eq (env.set root (some rv')) hym (some vy) none (by simp [hyr, hvy]) k
              have hhe := hhr2 k
              -- `envRefs (env.set root (some rv')) ≤ envRefs env` for `k ≠ root`
              have hroot0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).1 root rv (Ne.symm hzr) hrv
              have hset_eq := setSteps_refsInVal_eq rv p.steps (.bufPtr a) (.bufPtr a') rv' k hgsb hset
              simp [refsInVal, Ne.symm hne_a, Ne.symm hka] at hset_eq
              have hr_eq := envRefs_set_eq env hrm (some rv) (some rv') hrv k
              simp only at hr_eq he
              by_cases hrc1' : rc0 = 1
              · obtain ⟨rfl, rfl, rfl⟩ := hcow_id hrc1'; rw [hck] at hck1; cases hck1; rfl
              · have hbf : (rc0 == 1) = false := by cases hq : (rc0 == 1); rfl; have := eq_of_beq hq; aomega
                have hcow' := hcow; unfold cowBuf at hcow'; rw [hca] at hcow'; simp [hbf, allocObj] at hcow'
                have hnxt : (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).next = H.next := by rw [incList_next]; rfl
                have hH1_eq : H1 = ⟨fun m => if m = H.next then some ⟨1, .buf e xs⟩ else (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).cells m, H.next + 1⟩ := by
                  obtain ⟨_, hsnd⟩ := hcow'; rw [hnxt] at hsnd; exact hsnd.symm
                have hkm : k < H.next := hInv.heap_ok.cell_lt hck
                rw [hH1_eq] at hck1; dsimp only at hck1
                simp [show k ≠ H.next by aomega, incList_spec, hne_a, hck, hxs0] at hck1
                exact hck1.symm
            exact ⟨h1, objk, by rw [hrc2_eq] at hck1; simp [H2, hka, hck1]⟩,
        fun r rt pr τr hr => by
          have hry : r ≠ y := by intro eq; subst r; simp at hr
          simp [hry] at hr
          obtain ⟨hre, hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv.view_ok r rt pr τr hr
          have hrty := hno_y r rt pr τr (Or.inl hr)
          by_cases hrr : rt = root
          · rw [hrr] at hrt hrvr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr
            have hrb : r ≠ b := by intro eq; subst r; rw [hb] at hr; cases hr
            obtain ⟨hn1, hn2⟩ := no_conflict_borrow_ne hInv hb hs (Or.inl (by rwa [← hrr])) hrb
            rw [prodOnly_projSteps_eq pr.steps hpo] at hn1 hn2
            have hgs' := (getSteps_setSteps_incomp hpob hpo hn1 hn2 hset).trans hgsr
            have hsum := getSteps_incomp_refs_sum_le (a := a') hn1 hn2 hget' hgs'
            simp [refsInVal] at hsum
            have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
            exact ⟨by simp [env2, hry, hnr, hre], hpr, hpo, hbr, u, τ₀, rv', subr, by rw [hrr]; simp [Ne.symm hyr, hΓrt],
              by rw [hrr]; simp [env2], hstr, hgs', hval_H2_other (by aomega) (valTy_mono_obj hsubr hobj_all)⟩
          · have h0 := getSteps_refsInVal_le rvr pr.steps subr a' hgsr
            have h0r := huniq_env rt rvr hrr (by simp [hrr, hrvr])
            have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
            exact ⟨by simp [env2, hry, hnr, hre], hpr, hpo, hbr, ur, τr₀, rvr, subr, by simp [hrty, hrt],
              by simp [env2, hrr, hrty, hrvr], hstr, hgsr, hval_H2_other (by aomega) (valTy_mono_obj hsubr hobj_all)⟩,
        fun r rt pr τr hr => by
          have hry : r ≠ y := by intro eq; subst r; simp at hr
          simp [hry] at hr
          obtain ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ :=
            hInv.mut_ok r rt pr τr hr
          have hrty := hno_y r rt pr τr (Or.inr hr)
          by_cases hrb : r = b
          · subst r; rw [hb] at hr; cases hr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr; rw [hbb] at hbr; cases hbr
            rw [prodOnly_projSteps_eq p.steps hpob] at hstr ⊢
            have hnb : b ≠ root := by intro e; rw [e, hΓrt] at hb; cases hb
            refine ⟨by simp [env2, hry, hnb, hre], hpr, hvs, u, τ₀, rv', .bufPtr a', rng, hbb,
              by simp [Ne.symm hyr, hΓrt], by simp [env2], hstr, hget',
              .bufPtr (show H2.cells a' = some ⟨1, .buf e (xs ++ [vy])⟩ by simp [H2]), hnsr, fun hsp => by rw [hs] at hsp; cases hsp⟩
          · by_cases hrr : rt = root
            · rw [hrr] at hrt hrvr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr
              obtain ⟨hn1, hn2⟩ := no_conflict_borrow_ne hInv hb hs (Or.inr (by rwa [← hrr])) hrb
              have hgs' := (getSteps_setSteps_incomp hpob (prodOnly_projSteps pr.steps) hn1 hn2 hset).trans hgsr
              have hsum := getSteps_incomp_refs_sum_le (a := a') hn1 hn2 hget' hgs'
              simp [refsInVal] at hsum
              have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
              refine ⟨by simp [env2, hry, hnr, hre], hpr, hvs, u, τ₀, rv', subr, rngr, hbr,
                by rw [hrr]; simp [Ne.symm hyr, hΓrt], by rw [hrr]; simp [env2], hstr, hgs',
                hval_H2_other (by aomega) (valTy_mono_obj hsubr hobj_all), hnsr, fun hsp => ?_⟩
              obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
              subst hsb; have hba : ab ≠ a' := by intro eq; subst ab; simp [refsInVal] at hsum; aomega
              obtain ⟨rcb2, hcb2⟩ := hobj_all ab rcb (.buf eb xsb) hcb
              exact ⟨lo, hi, ab, rcb2, eb, xsb, hrng, hlh, hτb, rfl, by simp [H2, hba, hcb2], hhi⟩
            · have h0 := getSteps_refsInVal_le rvr (projSteps pr.steps) subr a' hgsr
              have h0r := huniq_env rt rvr hrr (by simp [hrr, hrvr])
              have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
              refine ⟨by simp [env2, hry, hnr, hre], hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr,
                by simp [hrty, hrt], by simp [env2, hrr, hrty, hrvr], hstr, hgsr,
                hval_H2_other (by aomega) (valTy_mono_obj hsubr hobj_all), hnsr, fun hsp => ?_⟩
              obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
              subst hsb; have hba : ab ≠ a' := by intro eq; subst ab; simp [refsInVal] at h0; aomega
              obtain ⟨rcb2, hcb2⟩ := hobj_all ab rcb (.buf eb xsb) hcb
              exact ⟨lo, hi, ab, rcb2, eb, xsb, hrng, hlh, hτb, rfl, by simp [H2, hba, hcb2], hhi⟩,
        fun z hz => by
          by_cases hzy : z = y
          · subst z; exact ⟨by simp [env2, hyr], hby⟩
          · simp [hzy] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
            have hzr : z ≠ root := by intro eq; subst z; rcases hz with hz | hz <;> rw [hΓrt] at hz <;> cases hz
            exact ⟨by simp [env2, hzr, hzy, he], hb'⟩,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
          have k1 : r₁ ≠ y := by intro eq; subst r₁; simp at h1
          have k2 : r₂ ≠ y := by intro eq; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
          simp [k1] at h1; simp [k2] at h2
          exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
          have k1 : r₁ ≠ y := by intro eq; subst r₁; simp at h1
          have k2 : r₂ ≠ y := by intro eq; subst r₂; simp at h2
          simp [k1] at h1; simp [k2] at h2
          exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @bufPop _ Γ0 dst b root p e hdst hdst_r hb hs =>
    intro maxV H env B rank ⟨hdstm, _⟩ _ hInv
    obtain ⟨hbe, hprb, hvsb, u, τ₀, rv, sub, rng, hbb, hΓrt, hrv, hstb, hgsb, hsubb, _, _⟩ :=
      hInv.mut_ok b root p (.buf e) hb
    have hpob : prodOnly p.steps = true := validSteps_no_split_prodOnly p.steps hvsb hs
    rw [prodOnly_projSteps_eq p.steps hpob] at hstb hgsb
    cases hsubb with
    | @bufPtr a rc0 _ xs hca =>
      have hcow_some : ∃ a' H1, cowBuf H a = some (a', H1) := by
        unfold cowBuf; rw [hca]; by_cases h1 : rc0 = 1
        · subst rc0; exact ⟨a, H, by simp⟩
        · have hf : (rc0 == 1) = false := by cases hq : (rc0 == 1); rfl; have := eq_of_beq hq; aomega
          simp [hf]; exact ⟨_, _, rfl⟩
      obtain ⟨a', H1, hcow⟩ := hcow_some
      obtain ⟨rv', hset, hget'⟩ := setSteps_exists_of_getSteps (nw := .bufPtr a') hgsb
      obtain ⟨hc1, hOk1, hTy1, ⟨rank1, hRank1⟩, hobj_all⟩ :=
        cowBuf_preserves hInv.heap_ok hInv.heap_typed hInv.rank_ok hInv.env_live hca hrv hgsb hcow hset
      have hrm := hInv.heap_ok.env_lt hrv
      have hrc1_live : 1 = liveRefs H1 (env.set root (some rv')) maxV a' :=
        (hOk1.rc_exact a' ⟨1, .buf e xs⟩ hc1).2
      have hge1 : 1 ≤ refsInVal a' rv' := by simpa [refsInVal] using getSteps_refsInVal_le rv' p.steps (.bufPtr a') a' hget'
      have hrt1 : (env.set root (some rv')) root = some rv' := Env.set_self _ _ _
      have hle_env := refsInVal_le_envRefs (hOk1.env_lt hrt1) hrt1 (a := a')
      have hcnt : refsInVal a' rv' = 1 := by unfold liveRefs at hrc1_live; aomega
      have hheap0 : heapRefs H1 a' = 0 := by unfold liveRefs at hrc1_live; aomega
      obtain ⟨huniq_env, huniq_heap⟩ := rc_one_unique_holder hOk1 hc1 hrt1 hcnt
      have hdst_b : dst ≠ b := by intro eq; subst dst; rw [hdst] at hb; cases hb
      have hdst_n : env dst = none := (hInv.gone_ok dst (Or.inl hdst)).1
      have hdst_bn : B dst = none := (hInv.gone_ok dst (Or.inl hdst)).2
      have hrv'_ty1 : ValTy H1 cloSig rv' τ₀ := by
        obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok root u τ₀ hΓrt; rw [hw] at hrv; cases hrv
        exact stepTy_setSteps_ty (valTy_mono_obj hwt hobj_all) hstb (ValTy.bufPtr hc1) hset
      have huniq_rc1 : u = .uniq → rc0 = 1 := fun hu => by
        obtain ⟨_, w, hw, _, hall⟩ := hInv.val_ok root .uniq τ₀ (hu ▸ hΓrt)
        rw [hw] at hrv; cases hrv
        have hpos : refsInVal a rv > 0 := by
          have := getSteps_refsInVal_le rv p.steps (.bufPtr a) a hgsb; simp [refsInVal] at this; aomega
        obtain ⟨_, _, h1⟩ := hall rfl a hpos; rw [hca] at h1; cases h1; rfl
      have hcow_id : rc0 = 1 → a' = a ∧ H1 = H ∧ rv' = rv := fun h1 => by
        subst rc0; rw [cowBuf_of_rc_one hca] at hcow; cases hcow
        rw [setSteps_getSteps_self rv p.steps (.bufPtr a) hgsb] at hset; cases hset
        exact ⟨rfl, rfl, rfl⟩
      cases hgl : xs.getLast? with
      | none =>
        let env2 := (env.set root (some rv')).set dst (some (.inr (.int 0)))
        have hOk2 := heapOk_same_refs hOk1 (env' := env2)
          (fun z hz => by simp [env2, show z ≠ dst by aomega, hOk1.env_bound z hz])
          (fun k => by
            have := envRefs_set_eq (env.set root (some rv')) hdstm none (some (.inr (.int 0))) (by simp [hdst_r, hdst_n]) k
            simp [refsInVal] at this; aomega)
        refine ⟨H1, env2, B, false, rank1, by simp [veval, hbb, hrv, hgsb, hcow, hc1, hgl, hset, env2],
          fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
        refine ⟨hOk2, hTy1, hRank1,
          fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
          fun z uz τz hz => by
            by_cases hzd : z = dst
            · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
              exact ⟨hdst_bn, .inr (.int 0), by simp [env2], .inr (.int 0), fun h => by cases h⟩
            · simp [hzd] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
              by_cases hzr : z = root
              · subst z; rw [hΓrt] at hz; cases hz; rw [hrv] at hvz; cases hvz
                refine ⟨hbz, rv', by simp [env2, Ne.symm hdst_r], hrv'_ty1, fun hu => ?_⟩
                obtain ⟨rfl, rfl, rfl⟩ := hcow_id (huniq_rc1 hu); exact hrcz hu
              · refine ⟨hbz, vz, by simp [env2, hzd, hzr, hvz], valTy_mono_obj hvtz hobj_all, fun hu k hk => ?_⟩
                obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
                obtain ⟨rc2, hck1⟩ := hobj_all k 1 objk hck
                have hrc2_eq : rc2 = 1 := by
                  by_cases hrc1' : rc0 = 1
                  · obtain ⟨rfl, rfl, rfl⟩ := hcow_id hrc1'; rw [hck] at hck1; cases hck1; rfl
                  · have hne_a : k ≠ a := by
                      intro eq; subst k; rw [hca] at hck; cases hck; exact hrc1' rfl
                    have hbf : (rc0 == 1) = false := by cases hq : (rc0 == 1); rfl; have := eq_of_beq hq; aomega
                    have hcow' := hcow; unfold cowBuf at hcow'; rw [hca] at hcow'; simp [hbf, allocObj] at hcow'
                    have hnxt : (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).next = H.next := by rw [incList_next]; rfl
                    have hH1_eq : H1 = ⟨fun m => if m = H.next then some ⟨1, .buf e xs⟩ else (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).cells m, H.next + 1⟩ := by
                      obtain ⟨_, hsnd⟩ := hcow'; rw [hnxt] at hsnd; exact hsnd.symm
                    have hxs0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).2 a ⟨rc0, .buf e xs⟩ hca
                    simp [refsInObj] at hxs0
                    have hkm : k < H.next := hInv.heap_ok.cell_lt hck
                    rw [hH1_eq] at hck1; dsimp only at hck1
                    simp [show k ≠ H.next by aomega, incList_spec, hne_a, hck, hxs0] at hck1
                    exact hck1.symm
                exact ⟨h1, objk, by rw [hrc2_eq] at hck1; exact hck1⟩,
          fun r rt pr τr hr => by
            have hrd : r ≠ dst := by intro eq; subst r; simp at hr
            simp [hrd] at hr
            obtain ⟨hre, hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv.view_ok r rt pr τr hr
            have hrtd : rt ≠ dst := by intro eq; rw [eq, hdst] at hrt; cases hrt
            by_cases hrr : rt = root
            · rw [hrr] at hrt hrvr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr
              have hrb : r ≠ b := by intro eq; subst r; rw [hb] at hr; cases hr
              obtain ⟨hn1, hn2⟩ := no_conflict_borrow_ne hInv hb hs (Or.inl (by rwa [← hrr])) hrb
              rw [prodOnly_projSteps_eq pr.steps hpo] at hn1 hn2
              have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
              exact ⟨by simp [env2, hrd, hnr, hre], hpr, hpo, hbr, u, τ₀, rv', subr, by rw [hrr]; simp [Ne.symm hdst_r, hΓrt],
                by rw [hrr]; simp [env2, Ne.symm hdst_r], hstr, (getSteps_setSteps_incomp hpob hpo hn1 hn2 hset).trans hgsr,
                valTy_mono_obj hsubr hobj_all⟩
            · have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
              exact ⟨by simp [env2, hrd, hnr, hre], hpr, hpo, hbr, ur, τr₀, rvr, subr, by simp [hrtd, hrt],
                by simp [env2, hrtd, hrr, hrvr], hstr, hgsr, valTy_mono_obj hsubr hobj_all⟩,
          fun r rt pr τr hr => by
            have hrd : r ≠ dst := by intro eq; subst r; simp at hr
            simp [hrd] at hr
            obtain ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ := hInv.mut_ok r rt pr τr hr
            have hrtd : rt ≠ dst := by intro eq; rw [eq, hdst] at hrt; cases hrt
            have hspr' : hasSplit pr.steps = true →
                ∃ lo hi ab rcb eb xsb, rngr = some (lo, hi) ∧ lo ≤ hi ∧ τr = .buf eb ∧
                  subr = .bufPtr ab ∧ H1.cells ab = some ⟨rcb, .buf eb xsb⟩ ∧ hi ≤ xsb.length := by
              intro hsp; obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
              obtain ⟨rcb2, hcb2⟩ := hobj_all ab rcb (.buf eb xsb) hcb
              exact ⟨lo, hi, ab, rcb2, eb, xsb, hrng, hlh, hτb, hsb, hcb2, hhi⟩
            by_cases hrb : r = b
            · subst r; rw [hb] at hr; cases hr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr; rw [hbb] at hbr; cases hbr
              rw [prodOnly_projSteps_eq p.steps hpob] at hstr ⊢
              have hnb : b ≠ root := by intro e; rw [e, hΓrt] at hb; cases hb
              exact ⟨by simp [env2, hrd, hnb, hre], hpr, hvs, u, τ₀, rv', .bufPtr a', rng, hbb,
                by simp [Ne.symm hdst_r, hΓrt], by simp [env2, Ne.symm hdst_r], hstr, hget',
                .bufPtr hc1, hnsr, fun hsp => by rw [hs] at hsp; cases hsp⟩
            · by_cases hrr : rt = root
              · rw [hrr] at hrt hrvr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr
                obtain ⟨hn1, hn2⟩ := no_conflict_borrow_ne hInv hb hs (Or.inr (by rwa [← hrr])) hrb
                have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
                exact ⟨by simp [env2, hrd, hnr, hre], hpr, hvs, u, τ₀, rv', subr, rngr, hbr,
                  by rw [hrr]; simp [Ne.symm hdst_r, hΓrt], by rw [hrr]; simp [env2, Ne.symm hdst_r], hstr,
                  (getSteps_setSteps_incomp hpob (prodOnly_projSteps pr.steps) hn1 hn2 hset).trans hgsr,
                  valTy_mono_obj hsubr hobj_all, hnsr, hspr'⟩
              · have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
                exact ⟨by simp [env2, hrd, hnr, hre], hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr,
                  by simp [hrtd, hrt], by simp [env2, hrtd, hrr, hrvr], hstr, hgsr,
                  valTy_mono_obj hsubr hobj_all, hnsr, hspr'⟩,
          fun z hz => by
            have hzd : z ≠ dst := by intro eq; subst z; rcases hz with hz | hz <;> simp at hz
            simp [hzd] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
            have hzr : z ≠ root := by intro eq; subst z; rcases hz with hz | hz <;> rw [hΓrt] at hz <;> cases hz
            exact ⟨by simp [env2, hzd, hzr, he], hb'⟩,
          fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
            have k1 : r₁ ≠ dst := by intro eq; subst r₁; simp at h1
            have k2 : r₂ ≠ dst := by intro eq; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
            simp [k1] at h1; simp [k2] at h2
            exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
          fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
            have k1 : r₁ ≠ dst := by intro eq; subst r₁; simp at h1
            have k2 : r₂ ≠ dst := by intro eq; subst r₂; simp at h2
            simp [k1] at h1; simp [k2] at h2
            exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
      | some last =>
        obtain ⟨hsplit_refs, hlast_mem⟩ := refsInList_dropLast_getLast hgl
        let H2 := H1.setCell a' (some ⟨1, .buf e xs.dropLast⟩)
        let env2 := (env.set root (some rv')).set dst (some (.inl last))
        have ha'_lt : a' < H1.next := hOk1.cell_lt hc1
        have hhr2 : ∀ k, heapRefs H2 k + refsInVal k last = heapRefs H1 k := fun k => by
          have hsb := heapRefs_setCell_buf (rc2 := 1) (e2 := e) (xs2 := xs.dropLast) ha'_lt hc1 k
          change heapRefs H2 k + refsInList k xs = heapRefs H1 k + refsInList k xs.dropLast at hsb
          have hs' := hsplit_refs k; aomega
        have hlast_no_a' : refsInVal a' last = 0 := by
          have h1 := refsInVal_le_refsInList (a := a') hlast_mem
          have h2 : refsInList a' xs = 0 := by simpa [refsInObj] using huniq_heap a' ⟨1, .buf e xs⟩ hc1
          aomega
        have hOk2 : HeapOk H2 env2 maxV :=
          ⟨fun k hk => by
              have hka : k ≠ a' := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha'_lt hk)
              simp [H2, hka, hOk1.cells_bound k hk],
            fun z hz => by have hzd : z ≠ dst := Nat.ne_of_gt (Nat.lt_of_lt_of_le hdstm hz); have hzr : z ≠ root := Nat.ne_of_gt (Nat.lt_of_lt_of_le (hInv.heap_ok.env_lt hrv) hz); simp [env2, hzd, hzr]; exact hInv.heap_ok.env_bound z hz,
            fun k ck hk => by
              have he := envRefs_set_eq (env.set root (some rv')) hdstm none (some (.inl last)) (by simp [hdst_r, hdst_n]) k
              simp only [refsInVal] at he
              by_cases hka : k = a'
              · subst k; simp [H2] at hk; subst hk
                refine ⟨Nat.one_pos, ?_⟩; unfold liveRefs at hrc1_live ⊢
                have hh := hhr2 a'; dsimp only [env2]; aomega
              · simp [H2, hka] at hk
                have hok := hOk1.rc_exact k ck hk
                refine ⟨hok.1, ?_⟩; unfold liveRefs at hok ⊢; have hh := hhr2 k; dsimp only [env2]; aomega,
            fun k ck hk hres => by
              have hka : k ≠ a' := by intro eq; subst k; simp [H2] at hk; subst hk; cases hres
              simp [H2, hka] at hk; exact hOk1.res_unique k ck hk hres,
            fun k rck ek xsk hk hse => by
              by_cases hka : k = a'
              · subst k; simp [H2] at hk; exact hk.1.symm
              · simp [H2, hka] at hk; exact hOk1.strict_buf_unique k rck ek xsk hk hse⟩
        have hval_H2_other : ∀ {v τv}, refsInVal a' v = 0 → ValTy H1 cloSig v τv → ValTy H2 cloSig v τv :=
          fun h0 hv => valTy_mono_refs hv (fun k rck objk hk hck => by
            have hka : k ≠ a' := by intro eq; subst k; aomega
            exact ⟨rck, by simp [H2, hka, hck]⟩)
        have hTy2 : HeapTyped H2 cloSig := fun k rck ek xsk hk z hz => by
          by_cases hka : k = a'
          · subst k; simp [H2] at hk; obtain ⟨-, rfl, rfl⟩ := hk
            have hzm : z ∈ xs := mem_of_mem_dropLast hz
            have hz0 : refsInVal a' z = 0 := by
              have h1 := refsInVal_le_refsInList (a := a') hzm
              have h2 : refsInList a' xs = 0 := by simpa [refsInObj] using huniq_heap a' ⟨1, .buf e xs⟩ hc1
              aomega
            exact hval_H2_other hz0 (hTy1 a' 1 e xs hc1 z hzm)
          · simp [H2, hka] at hk
            have h0 : refsInList a' xsk = 0 := by simpa [refsInObj] using huniq_heap k ⟨rck, .buf ek xsk⟩ hk
            have hz0 : refsInVal a' z = 0 := by have := refsInVal_le_refsInList (a := a') hz; aomega
            exact hval_H2_other hz0 (hTy1 k rck ek xsk hk z hz)
        have hRank2 : RankOk H2 rank1 := fun k rck ek xsk hk m hm => by
          by_cases hka : k = a'
          · subst k; simp [H2] at hk; obtain ⟨-, rfl, rfl⟩ := hk
            have hs' := hsplit_refs m
            exact hRank1 a' 1 e xs hc1 m (by aomega)
          · simp [H2, hka] at hk; exact hRank1 k rck ek xsk hk m hm
        have hrv'_ty2 := no_slice_at_unique_bufPtr (xs' := xs.dropLast) hc1 hget' hcnt hrv'_ty1
        have hlast_ty2 : ValTy H2 cloSig last e :=
          hval_H2_other hlast_no_a' (hTy1 a' 1 e xs hc1 last hlast_mem)
        refine ⟨H2, env2, B, false, rank1, by simp [veval, hbb, hrv, hgsb, hcow, hc1, hgl, hset, H2, env2],
          fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
        refine ⟨hOk2, hTy2, hRank2,
          fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
          fun z uz τz hz => by
            by_cases hzd : z = dst
            · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
              exact ⟨hdst_bn, .inl last, by simp [env2], .inl hlast_ty2, fun h => by cases h⟩
            · simp [hzd] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
              by_cases hzr : z = root
              · subst z; rw [hΓrt] at hz; cases hz; rw [hrv] at hvz; cases hvz
                refine ⟨hbz, rv', by simp [env2, Ne.symm hdst_r], hrv'_ty2, fun hu => ?_⟩
                obtain ⟨ha_eq, hH1_eq, hrv_eq⟩ := hcow_id (huniq_rc1 hu)
                intro k hk; rw [hrv_eq] at hk
                obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
                rw [hrv_eq]
                by_cases hka : k = a'
                · subst k; rw [hH1_eq] at hc1; rw [hc1] at hck; cases hck; exact ⟨h1, .buf e xs.dropLast, by simp [H2]⟩
                · rw [← hH1_eq] at hck; exact ⟨h1, objk, by simp [H2, hka, hck]⟩
              · have h0 := huniq_env z vz hzr (by simp [hzr, hvz])
                refine ⟨hbz, vz, by simp [env2, hzd, hzr, hvz], hval_H2_other h0 (valTy_mono_obj hvtz hobj_all), fun hu k hk => ?_⟩
                obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
                obtain ⟨rc2, hck1⟩ := hobj_all k 1 objk hck
                have hka : k ≠ a' := by intro eq; subst k; aomega
                have hrc2_eq : rc2 = 1 := by
                  by_cases hrc1' : rc0 = 1
                  · obtain ⟨rfl, rfl, rfl⟩ := hcow_id hrc1'; rw [hck] at hck1; cases hck1; rfl
                  · have hne_a : k ≠ a := by intro eq; subst k; rw [hca] at hck; cases hck; exact hrc1' rfl
                    have hbf : (rc0 == 1) = false := by cases hq : (rc0 == 1); rfl; have := eq_of_beq hq; aomega
                    have hcow' := hcow; unfold cowBuf at hcow'; rw [hca] at hcow'; simp [hbf, allocObj] at hcow'
                    have hnxt : (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).next = H.next := by rw [incList_next]; rfl
                    have hH1_eq : H1 = ⟨fun m => if m = H.next then some ⟨1, .buf e xs⟩ else (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).cells m, H.next + 1⟩ := by
                      obtain ⟨_, hsnd⟩ := hcow'; rw [hnxt] at hsnd; exact hsnd.symm
                    have hxs0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).2 a ⟨rc0, .buf e xs⟩ hca
                    simp [refsInObj] at hxs0
                    have hkm : k < H.next := hInv.heap_ok.cell_lt hck
                    rw [hH1_eq] at hck1; dsimp only at hck1
                    simp [show k ≠ H.next by aomega, incList_spec, hne_a, hck, hxs0] at hck1
                    exact hck1.symm
                exact ⟨h1, objk, by rw [hrc2_eq] at hck1; simp [H2, hka, hck1]⟩,
          fun r rt pr τr hr => by
            have hrd : r ≠ dst := by intro eq; subst r; simp at hr
            simp [hrd] at hr
            obtain ⟨hre, hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv.view_ok r rt pr τr hr
            have hrtd : rt ≠ dst := by intro eq; rw [eq, hdst] at hrt; cases hrt
            by_cases hrr : rt = root
            · rw [hrr] at hrt hrvr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr
              have hrb : r ≠ b := by intro eq; subst r; rw [hb] at hr; cases hr
              obtain ⟨hn1, hn2⟩ := no_conflict_borrow_ne hInv hb hs (Or.inl (by rwa [← hrr])) hrb
              rw [prodOnly_projSteps_eq pr.steps hpo] at hn1 hn2
              have hgs' := (getSteps_setSteps_incomp hpob hpo hn1 hn2 hset).trans hgsr
              have hsum := getSteps_incomp_refs_sum_le (a := a') hn1 hn2 hget' hgs'
              simp [refsInVal] at hsum
              have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
              exact ⟨by simp [env2, hrd, hnr, hre], hpr, hpo, hbr, u, τ₀, rv', subr, by rw [hrr]; simp [Ne.symm hdst_r, hΓrt],
                by rw [hrr]; simp [env2, Ne.symm hdst_r], hstr, hgs', hval_H2_other (by aomega) (valTy_mono_obj hsubr hobj_all)⟩
            · have h0 := getSteps_refsInVal_le rvr pr.steps subr a' hgsr
              have h0r := huniq_env rt rvr hrr (by simp [hrr, hrvr])
              have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
              exact ⟨by simp [env2, hrd, hnr, hre], hpr, hpo, hbr, ur, τr₀, rvr, subr, by simp [hrtd, hrt],
                by simp [env2, hrtd, hrr, hrvr], hstr, hgsr, hval_H2_other (by aomega) (valTy_mono_obj hsubr hobj_all)⟩,
          fun r rt pr τr hr => by
            have hrd : r ≠ dst := by intro eq; subst r; simp at hr
            simp [hrd] at hr
            obtain ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ := hInv.mut_ok r rt pr τr hr
            have hrtd : rt ≠ dst := by intro eq; rw [eq, hdst] at hrt; cases hrt
            by_cases hrb : r = b
            · subst r; rw [hb] at hr; cases hr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr; rw [hbb] at hbr; cases hbr
              rw [prodOnly_projSteps_eq p.steps hpob] at hstr ⊢
              have hnb : b ≠ root := by intro e; rw [e, hΓrt] at hb; cases hb
              exact ⟨by simp [env2, hrd, hnb, hre], hpr, hvs, u, τ₀, rv', .bufPtr a', rng, hbb,
                by simp [Ne.symm hdst_r, hΓrt], by simp [env2, Ne.symm hdst_r], hstr, hget',
                .bufPtr (show H2.cells a' = some ⟨1, .buf e xs.dropLast⟩ by simp [H2]), hnsr, fun hsp => by rw [hs] at hsp; cases hsp⟩
            · by_cases hrr : rt = root
              · rw [hrr] at hrt hrvr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr
                obtain ⟨hn1, hn2⟩ := no_conflict_borrow_ne hInv hb hs (Or.inr (by rwa [← hrr])) hrb
                have hgs' := (getSteps_setSteps_incomp hpob (prodOnly_projSteps pr.steps) hn1 hn2 hset).trans hgsr
                have hsum := getSteps_incomp_refs_sum_le (a := a') hn1 hn2 hget' hgs'
                simp [refsInVal] at hsum
                have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
                refine ⟨by simp [env2, hrd, hnr, hre], hpr, hvs, u, τ₀, rv', subr, rngr, hbr,
                  by rw [hrr]; simp [Ne.symm hdst_r, hΓrt], by rw [hrr]; simp [env2, Ne.symm hdst_r], hstr, hgs',
                  hval_H2_other (by aomega) (valTy_mono_obj hsubr hobj_all), hnsr, fun hsp => ?_⟩
                obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
                subst hsb; have hba : ab ≠ a' := by intro eq; subst ab; simp [refsInVal] at hsum; aomega
                obtain ⟨rcb2, hcb2⟩ := hobj_all ab rcb (.buf eb xsb) hcb
                exact ⟨lo, hi, ab, rcb2, eb, xsb, hrng, hlh, hτb, rfl, by simp [H2, hba, hcb2], hhi⟩
              · have h0 := getSteps_refsInVal_le rvr (projSteps pr.steps) subr a' hgsr
                have h0r := huniq_env rt rvr hrr (by simp [hrr, hrvr])
                have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
                refine ⟨by simp [env2, hrd, hnr, hre], hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr,
                  by simp [hrtd, hrt], by simp [env2, hrtd, hrr, hrvr], hstr, hgsr,
                  hval_H2_other (by aomega) (valTy_mono_obj hsubr hobj_all), hnsr, fun hsp => ?_⟩
                obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
                subst hsb; have hba : ab ≠ a' := by intro eq; subst ab; simp [refsInVal] at h0; aomega
                obtain ⟨rcb2, hcb2⟩ := hobj_all ab rcb (.buf eb xsb) hcb
                exact ⟨lo, hi, ab, rcb2, eb, xsb, hrng, hlh, hτb, rfl, by simp [H2, hba, hcb2], hhi⟩,
          fun z hz => by
            have hzd : z ≠ dst := by intro eq; subst z; rcases hz with hz | hz <;> simp at hz
            simp [hzd] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
            have hzr : z ≠ root := by intro eq; subst z; rcases hz with hz | hz <;> rw [hΓrt] at hz <;> cases hz
            exact ⟨by simp [env2, hzd, hzr, he], hb'⟩,
          fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
            have k1 : r₁ ≠ dst := by intro eq; subst r₁; simp at h1
            have k2 : r₂ ≠ dst := by intro eq; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
            simp [k1] at h1; simp [k2] at h2
            exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
          fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
            have k1 : r₁ ≠ dst := by intro eq; subst r₁; simp at h1
            have k2 : r₂ ≠ dst := by intro eq; subst r₂; simp at h2
            simp [k1] at h1; simp [k2] at h2
            exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @bufResize _ Γ0 b root p e hb hs hns =>
    intro maxV H env B rank _ _ hInv
    obtain ⟨hbe, hprb, hvsb, u, τ₀, rv, sub, rng, hbb, hΓrt, hrv, hstb, hgsb, hsubb, _, _⟩ :=
      hInv.mut_ok b root p (.buf e) hb
    have hpob : prodOnly p.steps = true := validSteps_no_split_prodOnly p.steps hvsb hs
    rw [prodOnly_projSteps_eq p.steps hpob] at hstb hgsb
    cases hsubb with
    | @bufPtr a rc0 _ xs hca =>
      have hcow_some : ∃ a' H1, cowBuf H a = some (a', H1) := by
        unfold cowBuf; rw [hca]; by_cases h1 : rc0 = 1
        · subst rc0; exact ⟨a, H, by simp⟩
        · have hf : (rc0 == 1) = false := by cases hq : (rc0 == 1); rfl; have := eq_of_beq hq; aomega
          simp [hf]; exact ⟨_, _, rfl⟩
      obtain ⟨a', H1, hcow⟩ := hcow_some
      obtain ⟨rv', hset, hget'⟩ := setSteps_exists_of_getSteps (nw := .bufPtr a') hgsb
      obtain ⟨hc1, hOk1, hTy1, ⟨rank1, hRank1⟩, hobj_all⟩ :=
        cowBuf_preserves hInv.heap_ok hInv.heap_typed hInv.rank_ok hInv.env_live hca hrv hgsb hcow hset
      let env1 := env.set root (some rv')
      have hrc1_live : 1 = liveRefs H1 env1 maxV a' := (hOk1.rc_exact a' ⟨1, .buf e xs⟩ hc1).2
      have hge1 : 1 ≤ refsInVal a' rv' := by simpa [refsInVal] using getSteps_refsInVal_le rv' p.steps (.bufPtr a') a' hget'
      have hrt1 : env1 root = some rv' := Env.set_self _ _ _
      have hle_env := refsInVal_le_envRefs (hOk1.env_lt hrt1) hrt1 (a := a')
      have hcnt : refsInVal a' rv' = 1 := by unfold liveRefs at hrc1_live; aomega
      obtain ⟨huniq_env, _⟩ := rc_one_unique_holder hOk1 hc1 hrt1 hcnt
      obtain ⟨rank', hRank', hbd⟩ := exists_bounded_rank hOk1.cells_bound hTy1 hRank1
      let H2 := H1.setCell a' (some ⟨1, .buf e []⟩)
      have hH2_next : H2.next = H1.next := rfl
      have hfuel : ∀ k, refsInList k xs > 0 → rank' k < H2.next := fun k hk => by
        obtain ⟨ck, hck⟩ := liveList_of_heapTyped hTy1 hc1 k hk
        exact hbd k (by rw [hck]; simp)
      have henv1_live : ∀ y vy, env1 y = some vy → LivePtrs H1 vy := fun y vy hy => by
        by_cases hyr : y = root
        · subst y; simp [env1] at hy; subst hy
          obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok root u τ₀ hΓrt; rw [hw] at hrv; cases hrv
          exact livePtrs_of_valTy (stepTy_setSteps_ty (valTy_mono_obj hwt hobj_all) hstb (ValTy.bufPtr hc1) hset)
        · simp [env1, hyr] at hy
          cases hg : Γ0 y with
          | none => rw [(hInv.gone_ok y (Or.inl hg)).1] at hy; cases hy
          | some ey =>
            cases ey with
            | gone => rw [(hInv.gone_ok y (Or.inr hg)).1] at hy; cases hy
            | view r0 p0 τ0 => rw [(hInv.view_ok y r0 p0 τ0 hg).1] at hy; cases hy
            | «mut» r0 p0 τ0 => rw [(hInv.mut_ok y r0 p0 τ0 hg).1] at hy; cases hy
            | val uy τy =>
              obtain ⟨_, wy, hwy, hwty, _⟩ := hInv.val_ok y uy τy hg; rw [hwy] at hy; cases hy
              exact livePtrs_of_valTy (valTy_mono_obj hwty hobj_all)
      obtain ⟨hOk3, hTy3, hRank3, hNext3, hval3, _, hObj3, hFreed3⟩ :=
        decList_clear_ok hOk1 hTy1 hRank' henv1_live hc1 hrt1 hget' hns hfuel
      let H3 := decList H2.next H2 xs
      have hrv'_ty1 : ValTy H1 cloSig rv' τ₀ := by
        obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok root u τ₀ hΓrt; rw [hw] at hrv; cases hrv
        exact stepTy_setSteps_ty (valTy_mono_obj hwt hobj_all) hstb (ValTy.bufPtr hc1) hset
      have hObj3_H2 : ∀ k rc obj, H3.cells k = some ⟨rc, obj⟩ → ∃ rc0, H2.cells k = some ⟨rc0, obj⟩ := by
        intro k rc obj hk
        rcases hObj3 k rc obj hk with ⟨rfl, rfl⟩ | ⟨hka, rc0, h0⟩
        · exact ⟨1, by simp [H2]⟩
        · exact ⟨rc0, by simp [H2, hka, h0]⟩
      have ha'_alive : ∃ rc', H3.cells a' = some ⟨rc', .buf e []⟩ := by
        cases h3 : H3.cells a' with
        | none =>
          have hz := hFreed3 a' h3
          unfold liveRefs at hz; dsimp only [env1] at hz hle_env; aomega
        | some c3 =>
          cases c3 with
          | mk rc3 obj3 =>
            rcases hObj3 a' rc3 obj3 h3 with ⟨-, rfl⟩ | ⟨hne, _⟩
            · exact ⟨rc3, rfl⟩
            · exact absurd rfl hne
      have hcow_id : rc0 = 1 → a' = a ∧ H1 = H ∧ rv' = rv := fun h1 => by
        subst rc0; rw [cowBuf_of_rc_one hca] at hcow; cases hcow
        rw [setSteps_getSteps_self rv p.steps (.bufPtr a) hgsb] at hset; cases hset
        exact ⟨rfl, rfl, rfl⟩
      have huniq_rc1 : u = .uniq → rc0 = 1 := fun hu => by
        obtain ⟨_, w, hw, _, hall⟩ := hInv.val_ok root .uniq τ₀ (hu ▸ hΓrt)
        rw [hw] at hrv; cases hrv
        have hpos : refsInVal a rv > 0 := by
          have := getSteps_refsInVal_le rv p.steps (.bufPtr a) a hgsb; simp [refsInVal] at this; aomega
        obtain ⟨_, _, h1⟩ := hall rfl a hpos; rw [hca] at h1; cases h1; rfl
      refine ⟨H3, env1, B, false, rank', by simp [veval, hbb, hrv, hgsb, hcow, hc1, hset, H3, H2, env1],
        fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
      refine ⟨hOk3, hTy3, hRank3, hInv.ctx_bound, ?_, ?_, ?_, ?_, hInv.mut_excl, hInv.split_disj⟩
      · intro z uz τz hz
        obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
        by_cases hzr : z = root
        · subst z; rw [hΓrt] at hz; cases hz; rw [hrv] at hvz; cases hvz
          refine ⟨hbz, rv', by simp [env1], hval3 root rv' τ₀ (by simp) hrv'_ty1, fun hu k hk => ?_⟩
          obtain ⟨ha_eq, hH1_eq, hrv_eq⟩ := hcow_id (huniq_rc1 hu)
          rw [hrv_eq] at hk
          obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
          rw [hrv_eq]
          rw [← hH1_eq] at hck
          cases hk3 : H3.cells k with
          | none =>
            have hz0 := hFreed3 k hk3
            have hrt3 : env1 root = some rv' := Env.set_self _ _ _
            have hle := refsInVal_le_envRefs (hOk3.env_lt hrt3) hrt3 (a := k)
            unfold liveRefs at hz0; dsimp only [env1] at hz0 hle; rw [← hrv_eq] at hk; aomega
          | some ck3 =>
            cases ck3 with
            | mk rck3 objk3 =>
              have hh := heapRefs_mono_cells (H := H2) (H' := H3) hNext3 hObj3_H2 k
              have hrc_pos := (hOk3.rc_exact k ⟨rck3, objk3⟩ hk3).1
              have hok3 := (hOk3.rc_exact k ⟨rck3, objk3⟩ hk3).2
              by_cases hka : k = a'
              · rw [hka] at hk3 hck hok3 hh h1 ⊢
                obtain ⟨rc', hrc'⟩ := ha'_alive
                rw [hrc'] at hk3; cases hk3
                have hhr2_le : heapRefs H2 a' ≤ heapRefs H1 a' := by
                  have := heapRefs_setCell_buf (rc2 := 1) (e2 := e) (xs2 := []) (hOk1.cell_lt hc1) hc1 a'
                  change heapRefs H2 a' + refsInList a' xs = heapRefs H1 a' + 0 at this; aomega
                unfold liveRefs at hrc1_live hok3
                dsimp only [H3, H2, env1] at hok3 hrc1_live hh hhr2_le hrc_pos
                have hrc_eq : rck3 = 1 := by aomega
                exact ⟨h1, .buf e [], by simp [hrc_eq]⟩
              · rcases hObj3 k rck3 objk3 hk3 with ⟨heq, _⟩ | ⟨_, rc0', h0'⟩
                · exact absurd heq hka
                · rw [hck] at h0'; cases h0'
                  have hok1 : 1 = liveRefs H1 env1 maxV k := (hOk1.rc_exact k ⟨1, objk⟩ hck).2
                  have hhr2_le : heapRefs H2 k ≤ heapRefs H1 k := by
                    have := heapRefs_setCell_buf (rc2 := 1) (e2 := e) (xs2 := []) (hOk1.cell_lt hc1) hc1 k
                    change heapRefs H2 k + refsInList k xs = heapRefs H1 k + 0 at this; aomega
                  unfold liveRefs at hok1 hok3
                  dsimp only [H3, H2, env1] at hok1 hok3 hh hhr2_le hrc_pos
                  have hrc_eq : rck3 = 1 := by aomega
                  exact ⟨h1, objk, by simp [hrc_eq]⟩
        · have hvz1 : env1 z = some vz := by simp [env1, hzr, hvz]
          have h0 := huniq_env z vz hzr hvz1
          refine ⟨hbz, vz, hvz1, hval3 z vz τz hvz1 (valTy_mono_obj hvtz hobj_all), fun hu k hk => ?_⟩
          obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
          have hka : k ≠ a' := by intro eq; subst k; aomega
          obtain ⟨rc2, hck1⟩ := hobj_all k 1 objk hck
          have hrc2_eq : rc2 = 1 := by
            by_cases hrc1' : rc0 = 1
            · obtain ⟨rfl, rfl, rfl⟩ := hcow_id hrc1'; rw [hck] at hck1; cases hck1; rfl
            · have hne_a : k ≠ a := by intro eq; subst k; rw [hca] at hck; cases hck; exact hrc1' rfl
              have hbf : (rc0 == 1) = false := by cases hq : (rc0 == 1); rfl; have := eq_of_beq hq; aomega
              have hcow' := hcow; unfold cowBuf at hcow'; rw [hca] at hcow'; simp [hbf, allocObj] at hcow'
              have hnxt : (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).next = H.next := by rw [incList_next]; rfl
              have hH1_eq : H1 = ⟨fun m => if m = H.next then some ⟨1, .buf e xs⟩ else (incList (H.setCell a (some ⟨rc0 - 1, .buf e xs⟩)) xs).cells m, H.next + 1⟩ := by
                obtain ⟨_, hsnd⟩ := hcow'; rw [hnxt] at hsnd; exact hsnd.symm
              have hxs0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).2 a ⟨rc0, .buf e xs⟩ hca
              simp [refsInObj] at hxs0
              have hkm : k < H.next := hInv.heap_ok.cell_lt hck
              rw [hH1_eq] at hck1; dsimp only at hck1
              simp [show k ≠ H.next by aomega, incList_spec, hne_a, hck, hxs0] at hck1
              exact hck1.symm
          rw [hrc2_eq] at hck1
          cases hk3 : H3.cells k with
          | none =>
            have hz0 := hFreed3 k hk3
            have hle := refsInVal_le_envRefs (hOk3.env_lt hvz1) hvz1 (a := k)
            unfold liveRefs at hz0; dsimp only [env1] at hz0 hle; aomega
          | some ck3 =>
            cases ck3 with
            | mk rck3 objk3 =>
              rcases hObj3 k rck3 objk3 hk3 with ⟨heq, _⟩ | ⟨_, rc0', h0'⟩
              · exact absurd heq hka
              · rw [hck1] at h0'; cases h0'
                have hrc_pos := (hOk3.rc_exact k ⟨rck3, objk⟩ hk3).1
                have hok3 := (hOk3.rc_exact k ⟨rck3, objk⟩ hk3).2
                have hok1 : 1 = liveRefs H1 env1 maxV k := (hOk1.rc_exact k ⟨1, objk⟩ hck1).2
                have hh := heapRefs_mono_cells (H := H2) (H' := H3) hNext3 hObj3_H2 k
                have hhr2_le : heapRefs H2 k ≤ heapRefs H1 k := by
                  have := heapRefs_setCell_buf (rc2 := 1) (e2 := e) (xs2 := []) (hOk1.cell_lt hc1) hc1 k
                  change heapRefs H2 k + refsInList k xs = heapRefs H1 k + 0 at this; aomega
                unfold liveRefs at hok1 hok3
                dsimp only [H3, H2, env1] at hok1 hok3 hh hhr2_le hrc_pos
                have hrc_eq : rck3 = 1 := by aomega
                exact ⟨h1, objk, by simp [hrc_eq]⟩
      · intro r rt pr τr hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv.view_ok r rt pr τr hr
        by_cases hrr : rt = root
        · rw [hrr] at hrt hrvr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr
          have hrb : r ≠ b := by intro eq; subst r; rw [hb] at hr; cases hr
          obtain ⟨hn1, hn2⟩ := no_conflict_borrow_ne hInv hb hs (Or.inl (by rwa [← hrr])) hrb
          rw [prodOnly_projSteps_eq pr.steps hpo] at hn1 hn2
          have hgs' := (getSteps_setSteps_incomp hpob hpo hn1 hn2 hset).trans hgsr
          obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps (hval3 root rv' τ₀ (by simp) hrv'_ty1) hstr
          rw [hgs'] at hg2; cases hg2
          have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
          exact ⟨by simp [env1, hnr, hre], hpr, hpo, hbr, u, τ₀, rv', subr, by rw [hrr]; exact hΓrt, by rw [hrr]; simp [env1], hstr, hgs', ht2⟩
        · have hvrt : ValTy H cloSig rvr τr₀ := by
            obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok rt ur τr₀ hrt; rw [hw] at hrvr; cases hrvr; exact hwt
          have hrt1 : env1 rt = some rvr := by simp [env1, hrr, hrvr]
          obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps (hval3 rt rvr τr₀ hrt1 (valTy_mono_obj hvrt hobj_all)) hstr
          rw [hgsr] at hg2; cases hg2
          have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
          exact ⟨by simp [env1, hnr, hre], hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrt1, hstr, hgsr, ht2⟩
      · intro r rt pr τr hr
        obtain ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ := hInv.mut_ok r rt pr τr hr
        by_cases hrb : r = b
        · subst r; rw [hb] at hr; cases hr; rw [hrv] at hrvr; cases hrvr; rw [hΓrt] at hrt; cases hrt; rw [hbb] at hbr; cases hbr
          rw [prodOnly_projSteps_eq p.steps hpob] at hstr ⊢
          obtain ⟨rc', hrc'⟩ := ha'_alive
          have hnb : b ≠ root := by intro e; rw [e, hΓrt] at hb; cases hb
          exact ⟨by simp [env1, hnb, hre], hpr, hvs, u, τ₀, rv', .bufPtr a', rng, hbb, hΓrt, by simp [env1], hstr, hget',
            .bufPtr hrc', hnsr, fun hsp => by rw [hs] at hsp; cases hsp⟩
        · by_cases hrr : rt = root
          · rw [hrr] at hrt hrvr; rw [hΓrt] at hrt; cases hrt; rw [hrv] at hrvr; cases hrvr
            obtain ⟨hn1, hn2⟩ := no_conflict_borrow_ne hInv hb hs (Or.inr (by rwa [← hrr])) hrb
            have hgs' := (getSteps_setSteps_incomp hpob (prodOnly_projSteps pr.steps) hn1 hn2 hset).trans hgsr
            obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps (hval3 root rv' τ₀ (by simp) hrv'_ty1) hstr
            rw [hgs'] at hg2; cases hg2
            have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
            refine ⟨by simp [env1, hnr, hre], hpr, hvs, u, τ₀, rv', subr, rngr, hbr, by rw [hrr]; exact hΓrt, by rw [hrr]; simp [env1], hstr, hgs', ht2, hnsr, fun hsp => ?_⟩
            obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
            subst hsb
            have hsum := getSteps_incomp_refs_sum_le (a := a') hn1 hn2 hget' hgs'
            simp [refsInVal] at hsum
            have hba : ab ≠ a' := by intro eq; rw [eq] at hsum; simp at hsum; aomega
            obtain ⟨rcb2, hcb2⟩ := hobj_all ab rcb (.buf eb xsb) hcb
            cases hab3 : H3.cells ab with
            | none =>
              have hz0 := hFreed3 ab hab3
              have hl1 : 1 ≤ refsInVal ab rv' := by
                simpa [refsInVal] using getSteps_refsInVal_le rv' (projSteps pr.steps) (.bufPtr ab) ab hgs'
              have hrt3 : env1 root = some rv' := Env.set_self _ _ _
              have hl2 := refsInVal_le_envRefs (hOk3.env_lt hrt3) hrt3 (a := ab)
              unfold liveRefs at hz0; dsimp only [env1] at hz0 hl2; aomega
            | some c3 =>
              cases c3 with
              | mk rc3 obj3 =>
                rcases hObj3 ab rc3 obj3 hab3 with ⟨heq, _⟩ | ⟨_, rc0', h0'⟩
                · exact absurd heq hba
                · rw [hcb2] at h0'; cases h0'
                  exact ⟨lo, hi, ab, rc3, eb, xsb, hrng, hlh, hτb, rfl, hab3, hhi⟩
          · have hvrt : ValTy H cloSig rvr τr₀ := by
              obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok rt ur τr₀ hrt; rw [hw] at hrvr; cases hrvr; exact hwt
            have hrt1 : env1 rt = some rvr := by simp [env1, hrr, hrvr]
            obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps (hval3 rt rvr τr₀ hrt1 (valTy_mono_obj hvrt hobj_all)) hstr
            rw [hgsr] at hg2; cases hg2
            have hnr : r ≠ root := by intro e; rw [e, hΓrt] at hr; cases hr
            refine ⟨by simp [env1, hnr, hre], hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrt1, hstr, hgsr, ht2, hnsr, fun hsp => ?_⟩
            obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb, hcb, hhi⟩ := hspr hsp
            subst hsb
            have h0 := getSteps_refsInVal_le rvr (projSteps pr.steps) (.bufPtr ab) ab hgsr
            have h0r := huniq_env rt rvr hrr hrt1
            have hba : ab ≠ a' := by intro eq; subst ab; simp [refsInVal] at h0; aomega
            obtain ⟨rcb2, hcb2⟩ := hobj_all ab rcb (.buf eb xsb) hcb
            cases hab3 : H3.cells ab with
            | none =>
              have hz0 := hFreed3 ab hab3
              have hl1 : 1 ≤ refsInVal ab rvr := by simpa [refsInVal] using h0
              have hl2 := refsInVal_le_envRefs (hOk3.env_lt hrt1) hrt1 (a := ab)
              unfold liveRefs at hz0; dsimp only [env1] at hz0 hl2; aomega
            | some c3 =>
              cases c3 with
              | mk rc3 obj3 =>
                rcases hObj3 ab rc3 obj3 hab3 with ⟨heq, _⟩ | ⟨_, rc0', h0'⟩
                · exact absurd heq hba
                · rw [hcb2] at h0'; cases h0'
                  exact ⟨lo, hi, ab, rc3, eb, xsb, hrng, hlh, hτb, rfl, hab3, hhi⟩
      · intro z hz
        obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
        have hzr : z ≠ root := by intro eq; subst z; rcases hz with hz | hz <;> rw [hΓrt] at hz <;> cases hz
        exact ⟨by simp [env1, hzr, he], hb'⟩
  | @makeSlice _ Γ0 s b u e lo hi hs hsb hb hns _ =>
    intro maxV H env B rank ⟨hsm, _⟩ _ hInv
    obtain ⟨_, vb, hvb, hvtb, _⟩ := hInv.val_ok b u (.buf e) hb
    cases hvtb with
    | @bufPtr a rc _ xs hca =>
      let hi' := min hi xs.length
      let lo' := min lo hi'
      have hlo_hi : lo' ≤ hi' := Nat.min_le_right _ _
      have hhi_len : hi' ≤ xs.length := Nat.min_le_right _ _
      have hsn := (hInv.gone_ok s (Or.inl hs)).1
      have hsb_none := (hInv.gone_ok s (Or.inl hs)).2
      have hinc_eq : incAddr H a = incVal H (.sliceVal a lo' hi') := rfl
      have hsl_ty : ValTy H cloSig (.sliceVal a lo' hi') (.slice e) := .sliceVal hca hns hlo_hi hhi_len
      obtain ⟨hOk', hTy', hRank', hmono⟩ :=
        heapOk_incVal hInv.heap_ok hInv.heap_typed hInv.rank_ok hsl_ty (by simp [capOf]) hsm hsn
      rw [← hinc_eq] at hOk' hTy' hRank' hmono
      have hinc := incAddr_spec H
      have hInv_deg := hInv.degrade_shared hb (hInv.heap_ok.env_lt hvb)
      refine ⟨incAddr H a, env.set s (some (.sliceVal a lo' hi')), B, false, rank,
        by simp [veval, hvb, hca, hi', lo'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
      refine ⟨hOk', hTy', hRank',
        fun z hz => by simp [show z ≠ s by aomega, show z ≠ b by aomega]; exact hInv.ctx_bound z hz,
        fun z uz τz hz => by
          by_cases hzs : z = s
          · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
            exact ⟨hsb_none, .sliceVal a lo' hi', by simp, hmono _ _ hsl_ty, fun h => by cases h⟩
          · simp [hzs] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv_deg.val_ok z uz τz hz
            refine ⟨hbz, vz, by simp [hzs, hvz], hmono vz τz hvtz, fun hu k hk => ?_⟩
            have hzb' : z ≠ b := by intro eq; subst z; simp at hz; obtain ⟨rfl, _⟩ := hz; cases hu
            simp [hzb'] at hz; obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
            have hka : k ≠ a := by
              intro eq; subst k
              have := (rc_one_unique_holder hInv.heap_ok hck hvz h1).1 b (.bufPtr a) (Ne.symm hzb') hvb
              simp [refsInVal] at this
            exact ⟨h1, objk, by rw [hinc k a, hck]; simp [Ne.symm hka]⟩,
        fun r rt pr τr hr => by
          have hrs : r ≠ s := by intro eq; subst r; simp at hr
          simp [hrs] at hr
          obtain ⟨hre, hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv_deg.view_ok r rt pr τr hr
          have hrts : rt ≠ s := by intro eq; rw [eq] at hrt; simp [hsb, hs] at hrt
          exact ⟨by simp [hrs, hre], hpr, hpo, hbr, ur, τr₀, rvr, subr, by simp [hrts, hrt],
            by simp [hrts, hrvr], hstr, hgsr, hmono subr τr hsubr⟩,
        fun r rt pr τr hr => by
          have hrs : r ≠ s := by intro eq; subst r; simp at hr
          simp [hrs] at hr
          obtain ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ :=
            hInv_deg.mut_ok r rt pr τr hr
          have hrts : rt ≠ s := by intro eq; rw [eq] at hrt; simp [hsb, hs] at hrt
          refine ⟨by simp [hrs, hre], hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, by simp [hrts, hrt],
            by simp [hrts, hrvr], hstr, hgsr, hmono subr τr hsubr, hnsr, fun hsp => ?_⟩
          obtain ⟨lo0, hi0, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb', hcb, hhi⟩ := hspr hsp
          exact ⟨lo0, hi0, ab, rcb + (if a = ab then 1 else 0), eb, xsb, hrng, hlh, hτb, hsb',
            by rw [hinc ab a, hcb], hhi⟩,
        fun z hz => by
          have hzs : z ≠ s := by intro eq; subst z; rcases hz with hz | hz <;> simp at hz
          simp [hzs] at hz; obtain ⟨he, hb'⟩ := hInv_deg.gone_ok z hz; exact ⟨by simp [hzs, he], hb'⟩,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
          have k1 : r₁ ≠ s := by intro eq; subst r₁; simp at h1
          have k2 : r₂ ≠ s := by intro eq; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
          simp [k1] at h1; simp [k2] at h2
          exact hInv_deg.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
          have k1 : r₁ ≠ s := by intro eq; subst r₁; simp at h1
          have k2 : r₂ ≠ s := by intro eq; subst r₂; simp at h2
          simp [k1] at h1; simp [k2] at h2
          exact hInv_deg.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @sliceGet _ Γ0 dst s u e i hdst hds hs hns _ =>
    intro maxV H env B rank ⟨hdstm, _⟩ _ hInv
    obtain ⟨_, vs, hvs, hvts, _⟩ := hInv.val_ok s u (.slice e) hs
    have hdst_n := (hInv.gone_ok dst (Or.inl hdst)).1
    have hdst_b := (hInv.gone_ok dst (Or.inl hdst)).2
    cases hvts with
    | @sliceVal a rc lo hi _ xs hca _ _ hhi_len =>
      by_cases hlt : lo + i < hi
      · have hidx : lo + i < xs.length := Nat.lt_of_lt_of_le hlt hhi_len
        have hget_el : xs[lo + i]? = some xs[lo + i] := List.getElem?_eq_getElem hidx
        let elem := xs[lo + i]
        have hel_mem : elem ∈ xs := List.getElem_mem hidx
        have hel_ty : ValTy H cloSig elem e := hInv.heap_typed a rc e xs hca elem hel_mem
        obtain ⟨hOk0, hTy', hRank', hmono⟩ :=
          heapOk_incVal hInv.heap_ok hInv.heap_typed hInv.rank_ok hel_ty hns hdstm hdst_n
        have hOk' := heapOk_same_refs hOk0 (env' := env.set dst (some (.inl elem)))
          (fun y hy => by simp [show y ≠ dst by aomega, hInv.heap_ok.env_bound y hy])
          (fun k => by
            have h1 := envRefs_set_eq env hdstm none (some (.inl elem)) hdst_n k
            have h2 := envRefs_set_eq env hdstm none (some elem) hdst_n k
            simp only [refsInVal] at h1 h2; aomega)
        have hinc := incVal_preserves (H := H) (v := elem) hInv.heap_typed hInv.rank_ok
        refine ⟨incVal H elem, env.set dst (some (.inl elem)), B, false, rank,
          by simp [veval, hvs, hca, hlt, hget_el, elem], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
        refine ⟨hOk', hTy', hRank',
          fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
          fun z uz τz hz => by
            by_cases hzd : z = dst
            · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
              exact ⟨hdst_b, .inl elem, by simp, .inl (hmono elem e hel_ty), fun h => by cases h⟩
            · simp [hzd] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
              refine ⟨hbz, vz, by simp [hzd, hvz], hmono vz τz hvtz, fun hu k hk => ?_⟩
              obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
              have h0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).2 a ⟨rc, .buf e xs⟩ hca
              have hle := refsInVal_le_refsInList (a := k) hel_mem
              simp [refsInObj] at h0
              exact ⟨h1, objk, by rw [hinc.2.2.2.2.2.1 k 1 objk hck, show refsInVal k elem = 0 by aomega]⟩,
          fun r rt pr τr hr => by
            have hrd : r ≠ dst := by intro eq; subst r; simp at hr
            simp [hrd] at hr
            obtain ⟨hre, hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv.view_ok r rt pr τr hr
            have hrtd : rt ≠ dst := by intro eq; rw [eq, hdst] at hrt; cases hrt
            exact ⟨by simp [hrd, hre], hpr, hpo, hbr, ur, τr₀, rvr, subr, by simp [hrtd, hrt],
              by simp [hrtd, hrvr], hstr, hgsr, hmono subr τr hsubr⟩,
          fun r rt pr τr hr => by
            have hrd : r ≠ dst := by intro eq; subst r; simp at hr
            simp [hrd] at hr
            obtain ⟨hre, hpr, hvsr, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ :=
              hInv.mut_ok r rt pr τr hr
            have hrtd : rt ≠ dst := by intro eq; rw [eq, hdst] at hrt; cases hrt
            refine ⟨by simp [hrd, hre], hpr, hvsr, ur, τr₀, rvr, subr, rngr, hbr, by simp [hrtd, hrt],
              by simp [hrtd, hrvr], hstr, hgsr, hmono subr τr hsubr, hnsr, fun hsp => ?_⟩
            obtain ⟨lo0, hi0, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb', hcb, hhi⟩ := hspr hsp
            exact ⟨lo0, hi0, ab, rcb + refsInVal ab elem, eb, xsb, hrng, hlh, hτb, hsb',
              hinc.2.2.2.2.2.1 ab rcb (.buf eb xsb) hcb, hhi⟩,
          fun z hz => by
            have hzd : z ≠ dst := by intro eq; subst z; rcases hz with hz | hz <;> simp at hz
            simp [hzd] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [hzd, he], hb'⟩,
          fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
            have k1 : r₁ ≠ dst := by intro eq; subst r₁; simp at h1
            have k2 : r₂ ≠ dst := by intro eq; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
            simp [k1] at h1; simp [k2] at h2
            exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
          fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
            have k1 : r₁ ≠ dst := by intro eq; subst r₁; simp at h1
            have k2 : r₂ ≠ dst := by intro eq; subst r₂; simp at h2
            simp [k1] at h1; simp [k2] at h2
            exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
      · refine ⟨H, env.set dst (some (.inr (.int 0))), B, false, rank,
          by simp [veval, hvs, hca, hlt], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
        exact hInv.set_fresh_val hdstm hdst (.inr (.int 0)) (fun h => by cases h)
          (heapOk_same_refs hInv.heap_ok
            (fun z hz => by rw [Env.set_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.heap_ok.env_bound z hz)
            (fun k => by have := envRefs_set_eq env hdstm none (some (.inr (.int 0))) hdst_n k; simp [refsInVal] at this; aomega))
  | @wrapOpaque _ Γ0 x y u τ id c hx hxy hy hcap hcy =>
    intro maxV H env B rank ⟨hxm, hym⟩ _ hInv
    obtain ⟨hby, vy, hvy, hvty, hrcy⟩ := hInv.val_ok y u τ hy
    have hno_y := no_borrow_at_root hInv hcy
    let env' := (env.set y none).set x (some (.opaqueVal id vy))
    have hOk' := heapOk_same_refs hInv.heap_ok (env' := env')
      (fun z hz => by simp [env', show z ≠ x by aomega, show z ≠ y by aomega, hInv.heap_ok.env_bound z hz])
      (fun k => by
        have h1 := envRefs_set_eq (env.set y none) hxm none (some (.opaqueVal id vy))
          (by simp [hxy, (hInv.gone_ok x (Or.inl hx)).1]) k
        have h2 := envRefs_set_eq env hym (some vy) none hvy k
        simp only [refsInVal] at h1 h2; dsimp only [env']; aomega)
    refine ⟨H, env', B, false, rank, by simp [veval, hvy, env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
      fun z hz => by simp [show z ≠ x by aomega, show z ≠ y by aomega]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        by_cases hzx : z = x
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨(hInv.gone_ok x (Or.inl hx)).2, .opaqueVal id vy, by simp [env'],
            .opaqueVal hcap hvty, fun hu k hk => hrcy hu k (by simpa [refsInVal] using hk)⟩
        · by_cases hzy : z = y
          · subst z; simp [hzx] at hz
          · simp [hzx, hzy] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
            exact ⟨hbz, vz, by simp [env', hzx, hzy, hvz], hvtz, hrcz⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        have hry : r ≠ y := by intro e; subst r; simp [hrx] at hr
        simp [hrx, hry] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [env', hrx, hry, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtx, hno_y r rt p τr (Or.inl hr), hrt], by simp [env', hrtx, hno_y r rt p τr (Or.inl hr), hrv], hst, hgs, hsub⟩,
      fun r rt p τr hr => by
        have hrx : r ≠ x := by intro e; subst r; simp at hr
        have hry : r ≠ y := by intro e; subst r; simp [hrx] at hr
        simp [hrx, hry] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r rt p τr hr
        have hrtx : rt ≠ x := by intro e; rw [e, hx] at hrt; cases hrt
        exact ⟨by simp [env', hrx, hry, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtx, hno_y r rt p τr (Or.inr hr), hrt], by simp [env', hrtx, hno_y r rt p τr (Or.inr hr), hrv], hst, hgs, hsub, hns, hsp⟩,
      fun z hz => by
        by_cases hzy : z = y
        · subst z; exact ⟨by simp [env', Ne.symm hxy], hby⟩
        · have hzx : z ≠ x := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzx, hzy] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [env', hzx, hzy, he], hb'⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ x ∧ r₁ ≠ y := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hxy] at h1⟩
        have k2 : r₂ ≠ x ∧ r₂ ≠ y := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hxy] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ x ∧ r₁ ≠ y := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hxy] at h1⟩
        have k2 : r₂ ≠ x ∧ r₂ ≠ y := ⟨by intro e; subst r₂; simp at h2, by intro e; subst r₂; simp [Ne.symm hxy] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @borrowView _ Γ0 r x u τ₀ τ steps hr hrx hx hp hst hcm =>
    intro maxV H env B rank ⟨hrm, _⟩ _ hInv
    obtain ⟨_, vx, hvx, hvtx, _⟩ := hInv.val_ok x u τ₀ hx
    obtain ⟨sub, hgs, hsub⟩ := stepTy_getSteps hvtx hst
    have hrn := (hInv.gone_ok r (Or.inl hr)).1
    refine ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, rfl, fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hInv.heap_ok, hInv.heap_typed, hInv.rank_ok,
      fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        have hzr : z ≠ r := by intro e; subst z; simp at hz
        simp [hzr] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
        exact ⟨by simp [hzr, hb], vz, hvz, hvtz, hrcz⟩,
      fun r' rt p τr hr' => by
        by_cases heq : r' = r
        · subst r'; simp at hr'; obtain ⟨rfl, rfl, rfl⟩ := hr'
          exact ⟨hrn, rfl, hp, by simp, u, τ₀, vx, sub, by simp [Ne.symm hrx, hx], hvx, hst, hgs, hsub⟩
        · simp [heq] at hr'
          obtain ⟨hre, hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv.view_ok r' rt p τr hr'
          have hrtr : rt ≠ r := by intro e; rw [e, hr] at hrt; cases hrt
          exact ⟨hre, hpr, hpo, by simp [heq, hbr], ur, τr₀, rvr, subr, by simp [hrtr, hrt], hrvr, hstr, hgsr, hsubr⟩,
      fun r' rt p τr hr' => by
        have heq : r' ≠ r := by intro e; subst r'; simp at hr'
        simp [heq] at hr'
        obtain ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ := hInv.mut_ok r' rt p τr hr'
        have hrtr : rt ≠ r := by intro e; rw [e, hr] at hrt; cases hrt
        exact ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, by simp [heq, hbr], by simp [hrtr, hrt], hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩,
      fun z hz => by
        have hzr : z ≠ r := by intro e; subst z; rcases hz with h | h <;> simp at h
        simp [hzr] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz; exact ⟨he, by simp [hzr, hb]⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ r := by intro e; subst r₁; simp at h1
        simp [k1] at h1
        by_cases k2 : r₂ = r
        · subst r₂; rcases h2 with h2 | h2 <;> simp at h2
          obtain ⟨rfl, rfl, rfl⟩ := h2
          cases hcb : VPath.comp p₁ ⟨x, steps⟩ with
          | false => rfl
          | true => exact absurd (by rw [VPath.comp_comm]; exact hcb) (fun hc => hcm ⟨r₁, rt₁, p₁, τ₁, h1, hc⟩)
        · simp [k2] at h2; exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ r := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ r := by intro e; subst r₂; simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps (by simpa [k1] using hb₁) (by simpa [k2] using hb₂)⟩
  | @borrowMut _ Γ0 r x u τ₀ τ steps hr hrx hx hp hst hca =>
    intro maxV H env B rank ⟨hrm, _⟩ _ hInv
    obtain ⟨_, vx, hvx, hvtx, _⟩ := hInv.val_ok x u τ₀ hx
    obtain ⟨sub, hgs, hsub⟩ := stepTy_getSteps hvtx hst
    have hrn := (hInv.gone_ok r (Or.inl hr)).1
    have hno_conflict : ∀ r' rt p τr, (Γ0 r' = some (.view rt p τr) ∨ Γ0 r' = some (.mut rt p τr)) →
        rt = x → stepsPref steps (projSteps p.steps) = false ∧ stepsPref (projSteps p.steps) steps = false := by
      intro r' rt p τr hr' hrt; subst rt
      have hcomp : VPath.comp ⟨x, steps⟩ p = false := by
        cases hc : VPath.comp ⟨x, steps⟩ p with
        | false => rfl
        | true => exact absurd ⟨r', x, p, τr, hr', hc⟩ hca
      rcases hr' with hrv | hrm'
      · obtain ⟨_, hpr, hpo, _, _, τ₀', _, _, hrt', _, hst', _, _⟩ := hInv.view_ok r' x p τr hrv
        rw [hx] at hrt'; cases hrt'
        have hcomp' : VPath.comp ⟨x, steps⟩ ⟨x, p.steps⟩ = false := by
          cases p; dsimp only at hpr; subst hpr; exact hcomp
        exact proj_incomp_of_comp_false hp (prodOnly_validSteps p.steps hpo) hcomp' hst
          (by rwa [prodOnly_projSteps_eq p.steps hpo])
          (fun h => by rw [prodOnly_hasSplit_false p.steps hpo] at h; cases h)
      · obtain ⟨_, hpr, hvs, _, τ₀', _, _, _, _, hrt', _, hst', _, _, _, hsp⟩ := hInv.mut_ok r' x p τr hrm'
        rw [hx] at hrt'; cases hrt'
        have hcomp' : VPath.comp ⟨x, steps⟩ ⟨x, p.steps⟩ = false := by
          cases p; dsimp only at hpr; subst hpr; exact hcomp
        exact proj_incomp_of_comp_false hp hvs hcomp' hst hst'
          (fun h => by obtain ⟨_, _, _, _, eb, _, _, _, hτ, _, _, _⟩ := hsp h; exact ⟨eb, hτ⟩)
    have hfinish : ∀ {H' : Heap} {vx' sub' : Val} {rank' : Addr → Nat},
        VInv H' (env.set x (some vx')) B Γ0 maxV cloSig rank' →
        getSteps vx' steps = some sub' → ValTy H' cloSig sub' τ →
        VInv H' (env.set x (some vx')) (B.set r (some ⟨x, steps, none⟩))
          (setV Γ0 r (some (.mut x ⟨x, steps⟩ τ))) maxV cloSig rank' := by
      intro H' vx' sub' rank' hInv' hgs' hsub'
      refine ⟨hInv'.heap_ok, hInv'.heap_typed, hInv'.rank_ok,
        fun z hz => by rw [setV_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv'.ctx_bound z hz,
        fun z uz τz hz => by
          have hzr : z ≠ r := by intro e; subst z; simp at hz
          simp [hzr] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv'.val_ok z uz τz hz
          exact ⟨by simp [hzr, hb], vz, hvz, hvtz, hrcz⟩,
        fun r' rt p τr hr' => by
          have heq : r' ≠ r := by intro e; subst r'; simp at hr'
          simp [heq] at hr'
          obtain ⟨hre, hpr, hpo, hbr, ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv'.view_ok r' rt p τr hr'
          have hrtr : rt ≠ r := by intro e; rw [e, hr] at hrt; cases hrt
          exact ⟨hre, hpr, hpo, by simp [heq, hbr], ur, τr₀, rvr, subr, by simp [hrtr, hrt], hrvr, hstr, hgsr, hsubr⟩,
        fun r' rt p τr hr' => by
          by_cases heq : r' = r
          · subst r'; simp at hr'; obtain ⟨rfl, rfl, rfl⟩ := hr'
            have hpo_eq := prodOnly_projSteps_eq steps hp
            exact ⟨by simp [hrx, hrn], rfl, prodOnly_validSteps steps hp, u, τ₀, vx', sub', none, by simp,
              by simp [Ne.symm hrx, hx], by simp, by rwa [hpo_eq], by rwa [hpo_eq], hsub',
              fun _ => rfl, fun h => by rw [prodOnly_hasSplit_false steps hp] at h; cases h⟩
          · simp [heq] at hr'
            obtain ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, hbr, hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ := hInv'.mut_ok r' rt p τr hr'
            have hrtr : rt ≠ r := by intro e; rw [e, hr] at hrt; cases hrt
            exact ⟨hre, hpr, hvs, ur, τr₀, rvr, subr, rngr, by simp [heq, hbr], by simp [hrtr, hrt], hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩,
        fun z hz => by
          have hzr : z ≠ r := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzr] at hz; obtain ⟨he, hb⟩ := hInv'.gone_ok z hz; exact ⟨he, by simp [hzr, hb]⟩,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
          by_cases k1 : r₁ = r
          · subst r₁; simp at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
            have k2 : r₂ ≠ r := Ne.symm hne
            simp [k2] at h2
            cases hc : VPath.comp ⟨x, steps⟩ p₂ with
            | false => rfl
            | true => exact absurd ⟨r₂, rt₂, p₂, τ₂, h2, hc⟩ hca
          · simp [k1] at h1
            by_cases k2 : r₂ = r
            · subst r₂; rcases h2 with h2 | h2 <;> simp at h2
              obtain ⟨rfl, rfl, rfl⟩ := h2
              cases hc : VPath.comp p₁ ⟨x, steps⟩ with
              | false => rfl
              | true => exact absurd ⟨r₁, rt₁, p₁, τ₁, Or.inr h1, by rw [VPath.comp_comm]; exact hc⟩ hca
            · simp [k2] at h2; exact hInv'.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
          have k1 : r₁ ≠ r := by intro e; subst r₁; simp at h1; simp at hb₁
          have k2 : r₂ ≠ r := by intro e; subst r₂; simp at h2; simp at hb₂
          simp [k1] at h1; simp [k2] at h2
          exact hInv'.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps (by simpa [k1] using hb₁) (by simpa [k2] using hb₂)⟩
    cases hsub with
    | @bufPtr a rc0 e xs hca =>
      obtain ⟨a', H1, vx', rank1, hcow, hset, hc1, hgs', hInv1, _⟩ :=
        buf_mut_cow_ok hInv hx hvx hp hst hgs hca hno_conflict
      exact ⟨H1, env.set x (some vx'), B.set r (some ⟨x, steps, none⟩), false, rank1,
        by simp [veval, hvx, hgs, hcow, hset], fun _ => ⟨_, rfl, hfinish hInv1 hgs' (.bufPtr hc1)⟩,
        fun h => by cases h⟩
    | int n =>
      have henv : env.set x (some vx) = env := by funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
      exact ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, by simp [veval, hvx, hgs],
        fun _ => ⟨_, rfl, by rw [← henv]; exact hfinish (by rwa [henv]) hgs (.int n)⟩, fun h => by cases h⟩
    | pair ha hb =>
      have henv : env.set x (some vx) = env := by funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
      exact ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, by simp [veval, hvx, hgs],
        fun _ => ⟨_, rfl, by rw [← henv]; exact hfinish (by rwa [henv]) hgs (.pair ha hb)⟩, fun h => by cases h⟩
    | inl ha =>
      have henv : env.set x (some vx) = env := by funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
      exact ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, by simp [veval, hvx, hgs],
        fun _ => ⟨_, rfl, by rw [← henv]; exact hfinish (by rwa [henv]) hgs (.inl ha)⟩, fun h => by cases h⟩
    | inr hb =>
      have henv : env.set x (some vx) = env := by funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
      exact ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, by simp [veval, hvx, hgs],
        fun _ => ⟨_, rfl, by rw [← henv]; exact hfinish (by rwa [henv]) hgs (.inr hb)⟩, fun h => by cases h⟩
    | sliceVal hc hns hlo hhi =>
      have henv : env.set x (some vx) = env := by funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
      exact ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, by simp [veval, hvx, hgs],
        fun _ => ⟨_, rfl, by rw [← henv]; exact hfinish (by rwa [henv]) hgs (.sliceVal hc hns hlo hhi)⟩, fun h => by cases h⟩
    | resPtr hc =>
      have henv : env.set x (some vx) = env := by funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
      exact ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, by simp [veval, hvx, hgs],
        fun _ => ⟨_, rfl, by rw [← henv]; exact hfinish (by rwa [henv]) hgs (.resPtr hc)⟩, fun h => by cases h⟩
    | opaqueVal hc hr' =>
      have henv : env.set x (some vx) = env := by funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
      exact ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, by simp [veval, hvx, hgs],
        fun _ => ⟨_, rfl, by rw [← henv]; exact hfinish (by rwa [henv]) hgs (.opaqueVal hc hr')⟩, fun h => by cases h⟩
    | cloVal hc hs' hr' =>
      have henv : env.set x (some vx) = env := by funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
      exact ⟨H, env, B.set r (some ⟨x, steps, none⟩), false, rank, by simp [veval, hvx, hgs],
        fun _ => ⟨_, rfl, by rw [← henv]; exact hfinish (by rwa [henv]) hgs (.cloVal hc hs' hr')⟩, fun h => by cases h⟩
  | @splitMut _ Γ0 r l rr root p e id hr hl hrr hlr hlr' hrrr =>
    intro maxV H env B rank ⟨hrm, hlm, hrrm⟩ _ hInv
    obtain ⟨hre, hpr, hvs, u, τ₀, rv, sub, rng, hbr, hΓrt, hrv, hst, hgs, hsub, hns_rng, hsp_rng⟩ :=
      hInv.mut_ok r root p (.buf e) hr
    cases hsub with
    | @bufPtr a rc _ xs hca =>
      have hlo_hi_len : let (lo, hi) := rng.getD (0, xs.length); lo ≤ hi ∧ hi ≤ xs.length := by
        cases hsp : hasSplit p.steps with
        | false => rw [hns_rng hsp]; simp
        | true =>
          obtain ⟨lo, hi, a0, rc0, e0, xs0, hrng, hlh, _, hsb0, hc0, hhi⟩ := hsp_rng hsp
          cases hsb0; rw [hca] at hc0; cases hc0; rw [hrng]; exact ⟨hlh, hhi⟩
      let lo := (rng.getD (0, xs.length)).1
      let hi := (rng.getD (0, xs.length)).2
      let mid := (lo + hi) / 2
      have hlo_mid : lo ≤ mid := by aomega
      have hmid_hi : mid ≤ hi := by aomega
      have hhi_len : hi ≤ xs.length := hlo_hi_len.2
      let B1 := ((B.set r none).set l (some ⟨root, p.steps ++ [.splitL id], some (lo, mid)⟩)).set
        rr (some ⟨root, p.steps ++ [.splitR id], some (mid, hi)⟩)
      let Γ1 := setV (setV (setV Γ0 r (some .gone)) l (some (.mut root (p.ext (.splitL id)) (.buf e))))
        rr (some (.mut root (p.ext (.splitR id)) (.buf e)))
      have hlr_rt : l ≠ root := by intro eq; subst l; rw [hΓrt] at hl; cases hl
      have hrr_rt : rr ≠ root := by intro eq; subst rr; rw [hΓrt] at hrr; cases hrr
      have hr_rt : r ≠ root := by intro eq; subst r; rw [hΓrt] at hr; cases hr
      have hprojL : projSteps (p.steps ++ [.splitL id]) = projSteps p.steps := by
        rw [projSteps_append]; simp [projSteps]
      have hprojR : projSteps (p.steps ++ [.splitR id]) = projSteps p.steps := by
        rw [projSteps_append]; simp [projSteps]
      have hsp_of_same_proj : ∀ r2 p2 τ2 lo2 hi2, r2 ≠ r →
          Γ0 r2 = some (.mut root p2 τ2) → projSteps p2.steps = projSteps p.steps →
          B r2 = some ⟨root, p2.steps, some (lo2, hi2)⟩ → rng = some (lo, hi) ∧ (hi ≤ lo2 ∨ hi2 ≤ lo) := by
        intro r2 p2 τ2 lo2 hi2 hne2 h2 hps2 hb2
        cases hsp : hasSplit p.steps with
        | true =>
          obtain ⟨lo0, hi0, _, _, _, _, hrng, _, _, _, _, _⟩ := hsp_rng hsp
          have hlo_eq : lo0 = lo := by simp [lo, hrng]
          have hhi_eq : hi0 = hi := by simp [hi, hrng]
          subst hlo_eq hhi_eq
          exact ⟨hrng, hInv.split_disj r r2 root root p p2 (.buf e) τ2 lo hi lo2 hi2 (Ne.symm hne2) hr h2 rfl hps2.symm (by rwa [hrng] at hbr) hb2⟩
        | false =>
          have hpo := validSteps_no_split_prodOnly p.steps hvs hsp
          rw [prodOnly_projSteps_eq p.steps hpo] at hps2
          obtain ⟨_, _, hvs2, _⟩ := hInv.mut_ok r2 root p2 τ2 h2
          have hpref : stepsPref p.steps p2.steps = true :=
            stepsPref_split_proj hpo hvs2 (by rw [hps2]; exact stepsPref_refl _)
          have hcomp := hInv.mut_excl r r2 root root p p2 (.buf e) τ2 (Ne.symm hne2) hr (Or.inr h2)
          have ⟨_, hpr2, _, _⟩ := hInv.mut_ok r2 root p2 τ2 h2
          cases p; cases p2; dsimp only at hpr hpr2; subst hpr; subst hpr2
          simp [VPath.comp, VPath.pref, hpref] at hcomp
      refine ⟨H, env, B1, false, rank, by simp [veval, hbr, hrv, hgs, hca, lo, hi, mid, B1],
        fun _ => ⟨Γ1, rfl, ?_⟩, fun h => by cases h⟩
      refine ⟨hInv.heap_ok, hInv.heap_typed, hInv.rank_ok,
        fun z hz => by simp [Γ1, show z ≠ rr by aomega, show z ≠ l by aomega, show z ≠ r by aomega]; exact hInv.ctx_bound z hz,
        fun z uz τz hz => by
          have k1 : z ≠ rr := by intro e; subst z; simp [Γ1] at hz
          have k2 : z ≠ l := by intro e; subst z; simp [Γ1, k1] at hz
          have k3 : z ≠ r := by intro e; subst z; simp [Γ1, k1, k2] at hz
          simp [Γ1, k1, k2, k3] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
          exact ⟨by simp [B1, k1, k2, k3, hbz], vz, hvz, hvtz, hrcz⟩,
        fun r' rt p' τr hr' => by
          have k1 : r' ≠ rr := by intro e; subst r'; simp [Γ1] at hr'
          have k2 : r' ≠ l := by intro e; subst r'; simp [Γ1, k1] at hr'
          have k3 : r' ≠ r := by intro e; subst r'; simp [Γ1, k1, k2] at hr'
          simp [Γ1, k1, k2, k3] at hr'
          obtain ⟨hre', hpr', hpo', hbr', ur, τr₀, rvr, subr, hrt, hrvr, hstr, hgsr, hsubr⟩ := hInv.view_ok r' rt p' τr hr'
          have crt : rt ≠ rr ∧ rt ≠ l ∧ rt ≠ r := ⟨(by intro e; rw [e, hrr] at hrt; cases hrt),
            (by intro e; rw [e, hl] at hrt; cases hrt), (by intro e; rw [e, hr] at hrt; cases hrt)⟩
          exact ⟨hre', hpr', hpo', by simp [B1, k1, k2, k3, hbr'], ur, τr₀, rvr, subr,
            by simp [Γ1, crt.1, crt.2.1, crt.2.2, hrt], hrvr, hstr, hgsr, hsubr⟩,
        fun r' rt p' τr hr' => by
          by_cases k1 : r' = rr
          · subst r'; simp [Γ1] at hr'; obtain ⟨rfl, rfl, rfl⟩ := hr'
            exact ⟨(hInv.gone_ok rr (Or.inl hrr)).1, hpr, validSteps_append_split p.steps id _ hvs (Or.inr rfl),
              u, τ₀, rv, .bufPtr a, some (mid, hi), by simp [B1, VPath.ext],
              by simp [Γ1, Ne.symm hrr_rt, Ne.symm hlr_rt, Ne.symm hr_rt, hΓrt], hrv,
              by simpa [VPath.ext, hprojR] using hst, by simpa [VPath.ext, hprojR] using hgs, .bufPtr hca,
              (fun hs' => by rw [show (p.ext (.splitR id)).steps = p.steps ++ [.splitR id] from rfl,
                hasSplit_append_split p.steps id _ (Or.inr rfl)] at hs'; cases hs'),
              fun _ => ⟨mid, hi, a, rc, e, xs, rfl, hmid_hi, rfl, rfl, hca, hhi_len⟩⟩
          · by_cases k2 : r' = l
            · subst r'; simp [Γ1, k1] at hr'; obtain ⟨rfl, rfl, rfl⟩ := hr'
              exact ⟨(hInv.gone_ok l (Or.inl hl)).1, hpr, validSteps_append_split p.steps id _ hvs (Or.inl rfl),
                u, τ₀, rv, .bufPtr a, some (lo, mid), by simp [B1, k1, VPath.ext],
                by simp [Γ1, Ne.symm hrr_rt, Ne.symm hlr_rt, Ne.symm hr_rt, hΓrt], hrv,
                by simpa [VPath.ext, hprojL] using hst, by simpa [VPath.ext, hprojL] using hgs, .bufPtr hca,
                (fun hs' => by rw [show (p.ext (.splitL id)).steps = p.steps ++ [.splitL id] from rfl,
                  hasSplit_append_split p.steps id _ (Or.inl rfl)] at hs'; cases hs'),
                fun _ => ⟨lo, mid, a, rc, e, xs, rfl, hlo_mid, rfl, rfl, hca, by aomega⟩⟩
            · have k3 : r' ≠ r := by intro e; subst r'; simp [Γ1, k1, k2] at hr'
              simp [Γ1, k1, k2, k3] at hr'
              obtain ⟨hre', hpr', hvs', ur, τr₀, rvr, subr, rngr, hbr', hrt, hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ :=
                hInv.mut_ok r' rt p' τr hr'
              have crt : rt ≠ rr ∧ rt ≠ l ∧ rt ≠ r := ⟨(by intro e; rw [e, hrr] at hrt; cases hrt),
                (by intro e; rw [e, hl] at hrt; cases hrt), (by intro e; rw [e, hr] at hrt; cases hrt)⟩
              exact ⟨hre', hpr', hvs', ur, τr₀, rvr, subr, rngr, by simp [B1, k1, k2, k3, hbr'],
                by simp [Γ1, crt.1, crt.2.1, crt.2.2, hrt], hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩,
        fun z hz => by
          by_cases hzr : z = r
          · subst z; exact ⟨hre, by simp [B1, Ne.symm hrrr, Ne.symm hlr']⟩
          · have k1 : z ≠ rr := by intro e; subst z; rcases hz with h | h <;> simp [Γ1] at h
            have k2 : z ≠ l := by intro e; subst z; rcases hz with h | h <;> simp [Γ1, k1] at h
            simp [Γ1, k1, k2, hzr] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz
            exact ⟨he, by simp [B1, k1, k2, hzr, hb']⟩,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
          by_cases a1 : r₁ = rr
          · subst r₁; simp [Γ1] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
            by_cases a2 : r₂ = l
            · subst r₂; rcases h2 with h2 | h2 <;> simp [Γ1, hlr] at h2
              obtain ⟨rfl, rfl, rfl⟩ := h2; rw [VPath.comp_comm]; exact split_incomp p id
            · have a2r : r₂ ≠ r := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Γ1, Ne.symm hrrr, a2] at h2
              simp [Γ1, Ne.symm hne, a2, a2r] at h2
              exact comp_ext_false_of_comp_false (hInv.mut_excl r r₂ root rt₂ p p₂ (.buf e) τ₂ (Ne.symm a2r) hr h2)
          · by_cases b1 : r₁ = l
            · subst r₁; simp [Γ1, a1] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
              by_cases a2 : r₂ = rr
              · subst r₂; rcases h2 with h2 | h2 <;> simp [Γ1] at h2
                obtain ⟨rfl, rfl, rfl⟩ := h2; exact split_incomp p id
              · have a2r : r₂ ≠ r := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Γ1, a2, Ne.symm hlr'] at h2
                simp [Γ1, a2, Ne.symm hne, a2r] at h2
                exact comp_ext_false_of_comp_false (hInv.mut_excl r r₂ root rt₂ p p₂ (.buf e) τ₂ (Ne.symm a2r) hr h2)
            · have c1 : r₁ ≠ r := by intro e; subst r₁; simp [Γ1, a1, b1] at h1
              simp [Γ1, a1, b1, c1] at h1
              by_cases a2 : r₂ = rr
              · subst r₂; rcases h2 with h2 | h2 <;> simp [Γ1] at h2
                obtain ⟨rfl, rfl, rfl⟩ := h2
                rw [VPath.comp_comm]
                exact comp_ext_false_of_comp_false (hInv.mut_excl r r₁ root rt₁ p p₁ (.buf e) τ₁ (Ne.symm c1) hr (Or.inr h1))
              · by_cases b2 : r₂ = l
                · subst r₂; rcases h2 with h2 | h2 <;> simp [Γ1, a2] at h2
                  obtain ⟨rfl, rfl, rfl⟩ := h2
                  rw [VPath.comp_comm]
                  exact comp_ext_false_of_comp_false (hInv.mut_excl r r₁ root rt₁ p p₁ (.buf e) τ₁ (Ne.symm c1) hr (Or.inr h1))
                · have c2 : r₂ ≠ r := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Γ1, a2, b2] at h2
                  simp [Γ1, a2, b2, c2] at h2
                  exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
          by_cases a1 : r₁ = rr
          · subst r₁; simp [Γ1] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
            simp [B1] at hb₁; obtain ⟨_, rfl, rfl⟩ := hb₁
            by_cases a2 : r₂ = l
            · subst r₂; simp [Γ1, hlr] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
              simp [B1, hlr] at hb₂; obtain ⟨_, rfl, rfl⟩ := hb₂; exact Or.inr (Nat.le_refl _)
            · have c2 : r₂ ≠ r := by intro e; subst r₂; simp [Γ1, Ne.symm hrrr, a2] at h2
              simp [Γ1, Ne.symm hne, a2, c2] at h2; simp [B1, Ne.symm hne, a2, c2] at hb₂
              rw [← hrt] at h2 hb₂; have hp2 : projSteps p₂.steps = projSteps p.steps := by rw [← hps]; exact hprojR
              obtain ⟨_, hdj⟩ := hsp_of_same_proj r₂ p₂ τ₂ lo₂ hi₂ c2 h2 hp2 hb₂; aomega
          · by_cases b1 : r₁ = l
            · subst r₁; simp [Γ1, a1] at h1; obtain ⟨rfl, rfl, rfl⟩ := h1
              simp [B1, a1] at hb₁; obtain ⟨_, rfl, rfl⟩ := hb₁
              by_cases a2 : r₂ = rr
              · subst r₂; simp [Γ1] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
                simp [B1] at hb₂; obtain ⟨_, rfl, rfl⟩ := hb₂; exact Or.inl (Nat.le_refl _)
              · have c2 : r₂ ≠ r := by intro e; subst r₂; simp [Γ1, a2, Ne.symm hlr'] at h2
                simp [Γ1, a2, Ne.symm hne, c2] at h2; simp [B1, a2, Ne.symm hne, c2] at hb₂
                rw [← hrt] at h2 hb₂; have hp2 : projSteps p₂.steps = projSteps p.steps := by rw [← hps]; exact hprojL
                obtain ⟨_, hdj⟩ := hsp_of_same_proj r₂ p₂ τ₂ lo₂ hi₂ c2 h2 hp2 hb₂; aomega
            · have c1 : r₁ ≠ r := by intro e; subst r₁; simp [Γ1, a1, b1] at h1
              simp [Γ1, a1, b1, c1] at h1; simp [B1, a1, b1, c1] at hb₁
              by_cases a2 : r₂ = rr
              · subst r₂; simp [Γ1] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
                simp [B1] at hb₂; obtain ⟨_, rfl, rfl⟩ := hb₂
                rw [hrt] at h1 hb₁; have hp1 : projSteps p₁.steps = projSteps p.steps := by rw [hps]; exact hprojR
                obtain ⟨_, hdj⟩ := hsp_of_same_proj r₁ p₁ τ₁ lo₁ hi₁ c1 h1 hp1 hb₁; aomega
              · by_cases b2 : r₂ = l
                · subst r₂; simp [Γ1, a2] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
                  simp [B1, a2] at hb₂; obtain ⟨_, rfl, rfl⟩ := hb₂
                  rw [hrt] at h1 hb₁; have hp1 : projSteps p₁.steps = projSteps p.steps := by rw [hps]; exact hprojL
                  obtain ⟨_, hdj⟩ := hsp_of_same_proj r₁ p₁ τ₁ lo₁ hi₁ c1 h1 hp1 hb₁; aomega
                · have c2 : r₂ ≠ r := by intro e; subst r₂; simp [Γ1, a2, b2] at h2
                  simp [Γ1, a2, b2, c2] at h2; simp [B1, a2, b2, c2] at hb₂
                  exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @endBorrowView _ Γ0 r root p τ hr =>
    intro maxV H env B rank _ _ hInv
    have hre := (hInv.view_ok r root p τ hr).1
    refine ⟨H, env, B.set r none, false, rank, rfl, fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hInv.heap_ok, hInv.heap_typed, hInv.rank_ok,
      fun z hz => by by_cases hzr : z = r; subst z; exact Or.inr (by simp); simp [hzr]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        have hzr : z ≠ r := by intro e; subst z; simp at hz
        simp [hzr] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
        exact ⟨by simp [hzr, hb], vz, hvz, hvtz, hrcz⟩,
      fun r' rt p' τr hr' => by
        have hrr : r' ≠ r := by intro e; subst r'; simp at hr'
        simp [hrr] at hr'
        obtain ⟨hre', hpr', hpo', hbr', ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r' rt p' τr hr'
        have hrtr : rt ≠ r := by intro e; rw [e, hr] at hrt; cases hrt
        exact ⟨hre', hpr', hpo', by simp [hrr, hbr'], ur, τ₀, rv, sub, by simp [hrtr, hrt], hrv, hst, hgs, hsub⟩,
      fun r' rt p' τr hr' => by
        have hrr : r' ≠ r := by intro e; subst r'; simp at hr'
        simp [hrr] at hr'
        obtain ⟨hre', hpr', hvs', ur, τ₀, rv, sub, rng, hbr', hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r' rt p' τr hr'
        have hrtr : rt ≠ r := by intro e; rw [e, hr] at hrt; cases hrt
        exact ⟨hre', hpr', hvs', ur, τ₀, rv, sub, rng, by simp [hrr, hbr'], by simp [hrtr, hrt], hrv, hst, hgs, hsub, hns, hsp⟩,
      fun z hz => by
        by_cases hzr : z = r
        · subst z; exact ⟨hre, by simp⟩
        · simp [hzr] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz; exact ⟨he, by simp [hzr, hb]⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ r := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ r := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
        simp [k1] at h1; simp [k2] at h2; exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ r := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ r := by intro e; subst r₂; simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps (by simpa [k1] using hb₁) (by simpa [k2] using hb₂)⟩
  | @endBorrowMut _ Γ0 r root p τ hr =>
    intro maxV H env B rank _ _ hInv
    have hre := (hInv.mut_ok r root p τ hr).1
    refine ⟨H, env, B.set r none, false, rank, rfl, fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hInv.heap_ok, hInv.heap_typed, hInv.rank_ok,
      fun z hz => by by_cases hzr : z = r; subst z; exact Or.inr (by simp); simp [hzr]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        have hzr : z ≠ r := by intro e; subst z; simp at hz
        simp [hzr] at hz; obtain ⟨hb, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
        exact ⟨by simp [hzr, hb], vz, hvz, hvtz, hrcz⟩,
      fun r' rt p' τr hr' => by
        have hrr : r' ≠ r := by intro e; subst r'; simp at hr'
        simp [hrr] at hr'
        obtain ⟨hre', hpr', hpo', hbr', ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r' rt p' τr hr'
        have hrtr : rt ≠ r := by intro e; rw [e, hr] at hrt; cases hrt
        exact ⟨hre', hpr', hpo', by simp [hrr, hbr'], ur, τ₀, rv, sub, by simp [hrtr, hrt], hrv, hst, hgs, hsub⟩,
      fun r' rt p' τr hr' => by
        have hrr : r' ≠ r := by intro e; subst r'; simp at hr'
        simp [hrr] at hr'
        obtain ⟨hre', hpr', hvs', ur, τ₀, rv, sub, rng, hbr', hrt, hrv, hst, hgs, hsub, hns, hsp⟩ := hInv.mut_ok r' rt p' τr hr'
        have hrtr : rt ≠ r := by intro e; rw [e, hr] at hrt; cases hrt
        exact ⟨hre', hpr', hvs', ur, τ₀, rv, sub, rng, by simp [hrr, hbr'], by simp [hrtr, hrt], hrv, hst, hgs, hsub, hns, hsp⟩,
      fun z hz => by
        by_cases hzr : z = r
        · subst z; exact ⟨hre, by simp⟩
        · simp [hzr] at hz; obtain ⟨he, hb⟩ := hInv.gone_ok z hz; exact ⟨he, by simp [hzr, hb]⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ r := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ r := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
        simp [k1] at h1; simp [k2] at h2; exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ r := by intro e; subst r₁; simp at h1
        have k2 : r₂ ≠ r := by intro e; subst r₂; simp at h2
        simp [k1] at h1; simp [k2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps (by simpa [k1] using hb₁) (by simpa [k2] using hb₂)⟩
  | @readView _ Γ0 dst r root p ur τ₀ τ hdst hdr hr hroot hns =>
    intro maxV H env B rank ⟨hdstm, _⟩ _ hInv
    obtain ⟨_, hpr, hpo, hbr, ur', τ₀', rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r root p τ hr
    rw [hroot] at hrt; cases hrt
    have hdst_n := (hInv.gone_ok dst (Or.inl hdst)).1
    have hdst_b := (hInv.gone_ok dst (Or.inl hdst)).2
    by_cases hp : (capOf τ == .plain) = true
    · simp only [hp, ite_true]
      have h0 := plainNoPtrs_of_valTy hsub (eq_of_beq hp)
      have hinc_eq := plain_incVal_eq (H := H) h0
      refine ⟨H, env.set dst (some sub), B, false, rank, by simp [veval, hbr, hrv, hgs, hinc_eq],
        fun _ => ⟨_, rfl, hInv.set_fresh_val hdstm hdst hsub
          (fun _ a ha => by rw [h0 a] at ha; cases ha)
          (heapOk_same_refs hInv.heap_ok
            (fun z hz => by rw [Env.set_ne _ _ (by (try dsimp only [varsBounded] at *); aomega)]; exact hInv.heap_ok.env_bound z hz)
            (fun k => by have := envRefs_set_eq env hdstm none (some sub) hdst_n k; simp [h0 k] at this; aomega))⟩,
        fun h => by cases h⟩
    · have hpf : (capOf τ == .plain) = false := by cases h : (capOf τ == .plain) <;> simp_all
      simp only [hpf, Bool.false_eq_true, ite_false]
      obtain ⟨hOk', hTy', hRank', hmono⟩ := heapOk_incVal hInv.heap_ok hInv.heap_typed hInv.rank_ok hsub hns hdstm hdst_n
      have hinc := incVal_preserves (H := H) (v := sub) hInv.heap_typed hInv.rank_ok
      have hInv_deg := hInv.degrade_shared hroot (hInv.heap_ok.env_lt hrv)
      refine ⟨incVal H sub, env.set dst (some sub), B, false, rank,
        by simp [veval, hbr, hrv, hgs], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
      refine ⟨hOk', hTy', hRank',
        fun z hz => by
          have hzr : z ≠ root := by intro e; rw [e] at hz; have := hInv.heap_ok.env_lt hrv; aomega
          simp [show z ≠ dst by aomega, hzr]; exact hInv.ctx_bound z hz,
        fun z uz τz hz => by
          by_cases hzd : z = dst
          · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
            exact ⟨hdst_b, sub, by simp, hmono sub τ hsub, fun h => by cases h⟩
          · simp [hzd] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv_deg.val_ok z uz τz hz
            refine ⟨hbz, vz, by simp [hzd, hvz], hmono vz τz hvtz, fun hu k hk => ?_⟩
            have hzr : z ≠ root := by intro e; subst z; simp at hz; obtain ⟨rfl, _⟩ := hz; cases hu
            simp [hzr] at hz; obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
            have hle := getSteps_refsInVal_le rv p.steps sub k hgs
            have h0 := (rc_one_unique_holder hInv.heap_ok hck hvz h1).1 root rv (Ne.symm hzr) hrv
            exact ⟨h1, objk, by rw [hinc.2.2.2.2.2.1 k 1 objk hck, show refsInVal k sub = 0 by aomega]⟩,
        fun r' rt pr τr hr' => by
          have hrd : r' ≠ dst := by intro e; subst r'; simp at hr'
          simp [hrd] at hr'
          obtain ⟨hre, hpr', hpo', hbr', ur0, τr₀, rvr, subr, hrt', hrvr, hstr, hgsr, hsubr⟩ := hInv_deg.view_ok r' rt pr τr hr'
          have hrtd : rt ≠ dst := by intro e; rw [e] at hrt'; simp [hdr, hdst] at hrt'
          exact ⟨by simp [hrd, hre], hpr', hpo', hbr', ur0, τr₀, rvr, subr, by simp [hrtd, hrt'],
            by simp [hrtd, hrvr], hstr, hgsr, hmono subr τr hsubr⟩,
        fun r' rt pr τr hr' => by
          have hrd : r' ≠ dst := by intro e; subst r'; simp at hr'
          simp [hrd] at hr'
          obtain ⟨hre, hpr', hvs, ur0, τr₀, rvr, subr, rngr, hbr', hrt', hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ :=
            hInv_deg.mut_ok r' rt pr τr hr'
          have hrtd : rt ≠ dst := by intro e; rw [e] at hrt'; simp [hdr, hdst] at hrt'
          refine ⟨by simp [hrd, hre], hpr', hvs, ur0, τr₀, rvr, subr, rngr, hbr', by simp [hrtd, hrt'],
            by simp [hrtd, hrvr], hstr, hgsr, hmono subr τr hsubr, hnsr, fun hsp => ?_⟩
          obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb', hcb, hhi⟩ := hspr hsp
          exact ⟨lo, hi, ab, rcb + refsInVal ab sub, eb, xsb, hrng, hlh, hτb, hsb',
            hinc.2.2.2.2.2.1 ab rcb (.buf eb xsb) hcb, hhi⟩,
        fun z hz => by
          have hzd : z ≠ dst := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzd] at hz; obtain ⟨he, hb'⟩ := hInv_deg.gone_ok z hz; exact ⟨by simp [hzd, he], hb'⟩,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
          have k1 : r₁ ≠ dst := by intro e; subst r₁; simp at h1
          have k2 : r₂ ≠ dst := by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2
          simp [k1] at h1; simp [k2] at h2; exact hInv_deg.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
        fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
          have k1 : r₁ ≠ dst := by intro e; subst r₁; simp at h1
          have k2 : r₂ ≠ dst := by intro e; subst r₂; simp at h2
          simp [k1] at h1; simp [k2] at h2; exact hInv_deg.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @writeMut _ Γ0 r y root p ur uy τ₀ τ hr hs hroot hns hy hyr hcy =>
    intro maxV H env B rank ⟨hrm, hym⟩ _ hInv
    obtain ⟨hre, hpr, hvs, ur', τ₀', rv, old, rng, hbr, hrt, hrv, hst, hgs, hold_ty, _, _⟩ := hInv.mut_ok r root p τ hr
    rw [hroot] at hrt; cases hrt
    have hpob : prodOnly p.steps = true := validSteps_no_split_prodOnly p.steps hvs hs
    rw [prodOnly_projSteps_eq p.steps hpob] at hst hgs
    obtain ⟨hby, vy, hvy, hvy_ty, hrcy⟩ := hInv.val_ok y uy τ hy
    obtain ⟨rv', hset, _⟩ := setSteps_exists_of_getSteps (nw := vy) hgs
    obtain ⟨rank', hRank', hbd⟩ := exists_bounded_rank hInv.heap_ok.cells_bound hInv.heap_typed hInv.rank_ok
    have hfuel : ∀ b, refsInVal b old > 0 → rank' b < H.next := fun b hb => by
      obtain ⟨cb, hcb⟩ := livePtrs_of_valTy hold_ty b hb; exact hbd b (by rw [hcb]; simp)
    have hrefs : ∀ k, refsInVal k rv' + refsInVal k old = refsInVal k rv + refsInVal k vy :=
      fun k => setSteps_refsInVal_eq rv p.steps old vy rv' k hgs hset
    obtain ⟨hOk', hTy', hRank'', hNext', hval_keep, _, hObj, hFreed⟩ :=
      decVal_overwrite_ok hInv.heap_ok hInv.heap_typed hRank' hInv.env_live hyr hrv hvy hold_ty hns hrefs hfuel
    let H' := decVal H.next H old
    let env' := (env.set y none).set root (some rv')
    have hno_y := no_borrow_at_root hInv hcy
    have hrv_ty : ValTy H cloSig rv τ₀ := by
      obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok root ur τ₀ hroot; rw [hw] at hrv; cases hrv; exact hwt
    have hrv'_tyH : ValTy H cloSig rv' τ₀ := stepTy_setSteps_ty hrv_ty hst hvy_ty hset
    have hrv'_ty' := hval_keep root rv' τ₀ (by simp) hrv'_tyH
    have hroot_m := hInv.heap_ok.env_lt hrv
    have hym' := hInv.heap_ok.env_lt hvy
    have hno_conflict : ∀ r' rt p' τr, (Γ0 r' = some (.view rt p' τr) ∨ Γ0 r' = some (.mut rt p' τr)) →
        rt = root → r' ≠ r →
        stepsPref p.steps (projSteps p'.steps) = false ∧ stepsPref (projSteps p'.steps) p.steps = false := by
      intro r' rt p' τr hr' hrt' hne'; subst rt
      have hcomp := hInv.mut_excl r r' root root p p' τ τr (Ne.symm hne') hr hr'
      rcases hr' with hrv' | hrm'
      · obtain ⟨_, hpr', hpo', _, _, τ₀'', _, _, hrt'', _, hst', _, _⟩ := hInv.view_ok r' root p' τr hrv'
        rw [hroot] at hrt''; cases hrt''
        have hcomp' : VPath.comp ⟨root, p.steps⟩ ⟨root, p'.steps⟩ = false := by
          cases p; cases p'; dsimp only at hpr hpr'; subst hpr; subst hpr'; exact hcomp
        exact proj_incomp_of_comp_false hpob (prodOnly_validSteps p'.steps hpo') hcomp' hst
          (by rwa [prodOnly_projSteps_eq p'.steps hpo'])
          (fun h => by rw [prodOnly_hasSplit_false p'.steps hpo'] at h; cases h)
      · obtain ⟨_, hpr', hvs', _, τ₀'', _, _, _, _, hrt'', _, hst', _, _, _, hsp⟩ := hInv.mut_ok r' root p' τr hrm'
        rw [hroot] at hrt''; cases hrt''
        have hcomp' : VPath.comp ⟨root, p.steps⟩ ⟨root, p'.steps⟩ = false := by
          cases p; cases p'; dsimp only at hpr hpr'; subst hpr; subst hpr'; exact hcomp
        exact proj_incomp_of_comp_false hpob hvs' hcomp' hst hst'
          (fun h => by obtain ⟨_, _, _, _, eb, _, _, _, hτ, _, _, _⟩ := hsp h; exact ⟨eb, hτ⟩)
    refine ⟨H', env', B, false, rank', by simp [veval, hbr, hvy, hrv, hgs, hset, H', env'],
      fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hTy', hRank'',
      fun z hz => by simp [show z ≠ root by aomega, show z ≠ y by aomega]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        by_cases hzr : z = root
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          obtain ⟨hb_rt, w_rt, hw_rt, _, hrc_rt⟩ := hInv.val_ok root ur τ₀ hroot
          rw [hrv] at hw_rt; cases hw_rt
          refine ⟨hb_rt, rv', by simp [env'], hrv'_ty', fun hj k hk => ?_⟩
          cases ur <;> cases uy <;> simp [joinUniq] at hj
          have hsum_le : refsInVal k rv + refsInVal k vy ≤ 1 := by
            by_cases kr : refsInVal k rv > 0
            · obtain ⟨h1, objk, hck⟩ := hrc_rt rfl k kr
              have h0 := (rc_one_unique_holder hInv.heap_ok hck hrv h1).1 y vy hyr hvy
              aomega
            · obtain ⟨h1, objk, hck⟩ := hrcy rfl k (by have := hrefs k; aomega)
              aomega
          have hrk_eq := hrefs k
          have h1rv' : refsInVal k rv' = 1 := by aomega
          have h0old : refsInVal k old = 0 := by aomega
          have hcell_H : ∃ objk, H.cells k = some ⟨1, objk⟩ := by
            by_cases kr : refsInVal k rv > 0
            · obtain ⟨_, objk, hck⟩ := hrc_rt rfl k kr; exact ⟨objk, hck⟩
            · obtain ⟨_, objk, hck⟩ := hrcy rfl k (by aomega); exact ⟨objk, hck⟩
          obtain ⟨objk, hck⟩ := hcell_H
          cases hk' : H'.cells k with
          | none =>
            have hz0 := hFreed k hk'
            have hrt_e : env' root = some rv' := Env.set_self _ _ _
            have hle := refsInVal_le_envRefs (hOk'.env_lt hrt_e) hrt_e (a := k)
            unfold liveRefs at hz0; dsimp only [env'] at hz0 hle; aomega
          | some ck' =>
            cases ck' with
            | mk rck' objk' =>
              obtain ⟨rc0, h0⟩ := hObj k rck' objk' hk'; rw [hck] at h0; cases h0
              have hok0 : 1 = liveRefs H env maxV k := (hInv.heap_ok.rc_exact k ⟨1, objk⟩ hck).2
              have hok1 := (hOk'.rc_exact k ⟨rck', objk⟩ hk').2
              have hrc_pos := (hOk'.rc_exact k ⟨rck', objk⟩ hk').1
              have h1e := envRefs_set_eq (env.set y none) hroot_m (some rv) (some rv') (by simp [Ne.symm hyr, hrv]) k
              have h2e := envRefs_set_eq env hym' (some vy) none hvy k
              have hh := heapRefs_mono_cells hNext' hObj k
              simp only at h1e h2e; unfold liveRefs at hok0 hok1; dsimp only [H', env'] at hok1
              have hrc_eq : rck' = 1 := by aomega
              exact ⟨h1rv', objk, by simp [hrc_eq]⟩
        · have hzy : z ≠ y := by intro e; subst z; simp [hzr] at hz
          simp [hzr, hzy] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
          have hvz' : env' z = some vz := by simp [env', hzr, hzy, hvz]
          refine ⟨hbz, vz, hvz', hval_keep z vz τz hvz' hvtz, fun hu k hk => ?_⟩
          obtain ⟨h1, objk, hck⟩ := hrcz hu k hk
          cases hk' : H'.cells k with
          | none =>
            have hz0 := hFreed k hk'
            have hle := refsInVal_le_envRefs (hOk'.env_lt hvz') hvz' (a := k)
            unfold liveRefs at hz0; simp only [env'] at hz0 hle; aomega
          | some ck' =>
            cases ck' with
            | mk rck' objk' =>
              obtain ⟨rc0, h0⟩ := hObj k rck' objk' hk'; rw [hck] at h0; cases h0
              have hok0 : 1 = liveRefs H env maxV k := (hInv.heap_ok.rc_exact k ⟨1, objk⟩ hck).2
              have hok1 := (hOk'.rc_exact k ⟨rck', objk⟩ hk').2
              have hrc_pos := (hOk'.rc_exact k ⟨rck', objk⟩ hk').1
              have h0r := (rc_one_unique_holder hInv.heap_ok hck hvz h1).1 root rv (Ne.symm hzr) hrv
              have h0y := (rc_one_unique_holder hInv.heap_ok hck hvz h1).1 y vy (Ne.symm hzy) hvy
              have h1e := envRefs_set_eq (env.set y none) hroot_m (some rv) (some rv') (by simp [Ne.symm hyr, hrv]) k
              have h2e := envRefs_set_eq env hym' (some vy) none hvy k
              have hh := heapRefs_mono_cells hNext' hObj k
              have he_k := hrefs k
              simp only at h1e h2e; unfold liveRefs at hok0 hok1; dsimp only [H', env'] at hok1
              have hrc_eq : rck' = 1 := by aomega
              exact ⟨h1, objk, by simp [hrc_eq]⟩,
      fun r' rt pr τr hr' => by
        have k1 : r' ≠ root := by intro e; subst r'; simp at hr'
        have k2 : r' ≠ y := by intro e; subst r'; simp [k1] at hr'
        simp [k1, k2] at hr'
        obtain ⟨hre', hpr', hpo', hbr', ur0, τr₀, rvr, subr, hrt', hrvr, hstr, hgsr, hsubr⟩ := hInv.view_ok r' rt pr τr hr'
        have hrty := hno_y r' rt pr τr (Or.inl hr')
        by_cases hrr : rt = root
        · rw [hrr] at hrt' hrvr; rw [hroot] at hrt'; cases hrt'; rw [hrv] at hrvr; cases hrvr
          have hne_r : r' ≠ r := by intro e; subst r'; rw [hr] at hr'; cases hr'
          obtain ⟨hn1, hn2⟩ := hno_conflict r' rt pr τr (Or.inl hr') hrr hne_r
          rw [prodOnly_projSteps_eq pr.steps hpo'] at hn1 hn2
          have hgs' := (getSteps_setSteps_incomp hpob hpo' hn1 hn2 hset).trans hgsr
          obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps hrv'_ty' hstr
          rw [hgs'] at hg2; cases hg2
          exact ⟨by simp [env', k1, k2, hre'], hpr', hpo', hbr', joinUniq ur uy, τ₀, rv', subr, by rw [hrr]; simp,
            by rw [hrr]; simp [env'], hstr, hgs', ht2⟩
        · have hvrt : ValTy H cloSig rvr τr₀ := by
            obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok rt ur0 τr₀ hrt'; rw [hw] at hrvr; cases hrvr; exact hwt
          obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps (hval_keep rt rvr τr₀ (by simp [hrr, hrty, hrvr]) hvrt) hstr
          rw [hgsr] at hg2; cases hg2
          exact ⟨by simp [env', k1, k2, hre'], hpr', hpo', hbr', ur0, τr₀, rvr, subr, by simp [hrr, hrty, hrt'],
            by simp [env', hrr, hrty, hrvr], hstr, hgsr, ht2⟩,
      fun r' rt pr τr hr' => by
        have k1 : r' ≠ root := by intro e; subst r'; simp at hr'
        have k2 : r' ≠ y := by intro e; subst r'; simp [k1] at hr'
        simp [k1, k2] at hr'
        obtain ⟨hre', hpr', hvs', ur0, τr₀, rvr, subr, rngr, hbr', hrt', hrvr, hstr, hgsr, hsubr, hnsr, hspr⟩ :=
          hInv.mut_ok r' rt pr τr hr'
        have hrty := hno_y r' rt pr τr (Or.inr hr')
        by_cases hne_r : r' = r
        · subst r'; rw [hr] at hr'; cases hr'; rw [hroot] at hrt'; cases hrt'; rw [hrv] at hrvr; cases hrvr; rw [hbr] at hbr'; cases hbr'
          rw [prodOnly_projSteps_eq p.steps hpob] at hstr ⊢
          have hgs_vy : getSteps rv' p.steps = some vy := by
            have := setSteps_exists_of_getSteps (nw := vy) hgs
            obtain ⟨rv'', hs'', hg''⟩ := this; rw [hset] at hs''; cases hs''; exact hg''
          obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps hrv'_ty' hstr
          rw [hgs_vy] at hg2; cases hg2
          exact ⟨by simp [env', k1, k2, hre'], hpr', hvs', joinUniq ur uy, τ₀, rv', vy, rng, hbr, by simp,
            by simp [env'], hstr, hgs_vy, ht2, hnsr, fun hsp => by rw [hs] at hsp; cases hsp⟩
        · by_cases hrr : rt = root
          · rw [hrr] at hrt' hrvr; rw [hroot] at hrt'; cases hrt'; rw [hrv] at hrvr; cases hrvr
            obtain ⟨hn1, hn2⟩ := hno_conflict r' rt pr τr (Or.inr hr') hrr hne_r
            have hgs' := (getSteps_setSteps_incomp hpob (prodOnly_projSteps pr.steps) hn1 hn2 hset).trans hgsr
            obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps hrv'_ty' hstr
            rw [hgs'] at hg2; cases hg2
            refine ⟨by simp [env', k1, k2, hre'], hpr', hvs', joinUniq ur uy, τ₀, rv', subr, rngr, hbr',
              by rw [hrr]; simp, by rw [hrr]; simp [env'], hstr, hgs', ht2, hnsr, fun hsp => ?_⟩
            obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb', hcb, hhi⟩ := hspr hsp
            subst hsb'
            cases hab' : H'.cells ab with
            | none =>
              have hz := hFreed ab hab'
              have hl1 : 1 ≤ refsInVal ab rv' := by simpa [refsInVal] using getSteps_refsInVal_le rv' (projSteps pr.steps) (.bufPtr ab) ab hgs'
              have hrt_e : env' root = some rv' := Env.set_self _ _ _
              have hl2 := refsInVal_le_envRefs (hOk'.env_lt hrt_e) hrt_e (a := ab)
              unfold liveRefs at hz; dsimp only [env'] at hz hl2; aomega
            | some c' =>
              cases c' with
              | mk rc' obj' =>
                obtain ⟨rc0, h0⟩ := hObj ab rc' obj' hab'; rw [hcb] at h0; cases h0
                exact ⟨lo, hi, ab, rc', eb, xsb, hrng, hlh, hτb, rfl, hab', hhi⟩
          · have hvrt : ValTy H cloSig rvr τr₀ := by
              obtain ⟨_, w, hw, hwt, _⟩ := hInv.val_ok rt ur0 τr₀ hrt'; rw [hw] at hrvr; cases hrvr; exact hwt
            obtain ⟨sub2, hg2, ht2⟩ := stepTy_getSteps (hval_keep rt rvr τr₀ (by simp [hrr, hrty, hrvr]) hvrt) hstr
            rw [hgsr] at hg2; cases hg2
            refine ⟨by simp [env', k1, k2, hre'], hpr', hvs', ur0, τr₀, rvr, subr, rngr, hbr',
              by simp [hrr, hrty, hrt'], by simp [env', hrr, hrty, hrvr], hstr, hgsr, ht2, hnsr, fun hsp => ?_⟩
            obtain ⟨lo, hi, ab, rcb, eb, xsb, hrng, hlh, hτb, hsb', hcb, hhi⟩ := hspr hsp
            subst hsb'
            cases hab' : H'.cells ab with
            | none =>
              have hz := hFreed ab hab'
              have hl1 : 1 ≤ refsInVal ab rvr := by simpa [refsInVal] using getSteps_refsInVal_le rvr (projSteps pr.steps) (.bufPtr ab) ab hgsr
              have hrt_e : env' rt = some rvr := by simp [env', hrr, hrty, hrvr]
              have hl2 := refsInVal_le_envRefs (hOk'.env_lt hrt_e) hrt_e (a := ab)
              unfold liveRefs at hz; simp only [env'] at hz hl2; aomega
            | some c' =>
              cases c' with
              | mk rc' obj' =>
                obtain ⟨rc0, h0⟩ := hObj ab rc' obj' hab'; rw [hcb] at h0; cases h0
                exact ⟨lo, hi, ab, rc', eb, xsb, hrng, hlh, hτb, rfl, hab', hhi⟩,
      fun z hz => by
        by_cases hzy : z = y
        · subst z; exact ⟨by simp [env', hyr], hby⟩
        · have hzr : z ≠ root := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzr, hzy] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [env', hzr, hzy, he], hb'⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ root ∧ r₁ ≠ y := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [hyr] at h1⟩
        have k2 : r₂ ≠ root ∧ r₂ ≠ y := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [hyr] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ root ∧ r₁ ≠ y := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [hyr] at h1⟩
        have k2 : r₂ ≠ root ∧ r₂ ≠ y := ⟨by intro e; subst r₂; simp at h2, by intro e; subst r₂; simp [hyr] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @mkClo _ Γ0 f cap ucap τcap tag arg ret mutArg hf hfc hc hns hcc =>
    intro maxV H env B rank ⟨hfm, hcapm⟩ hsig hInv
    obtain ⟨hbc, vc, hvc, hvtc, hrc⟩ := hInv.val_ok cap ucap τcap hc
    have hno_c := no_borrow_at_root hInv hcc
    let env' := (env.set cap none).set f (some (.cloVal vc tag))
    have hOk' := heapOk_same_refs hInv.heap_ok (env' := env')
      (fun z hz => by simp [env', show z ≠ f by aomega, show z ≠ cap by aomega, hInv.heap_ok.env_bound z hz])
      (fun k => by
        have h1 := envRefs_set_eq (env.set cap none) hfm none (some (.cloVal vc tag))
          (by simp [hfc, (hInv.gone_ok f (Or.inl hf)).1]) k
        have h2 := envRefs_set_eq env hcapm (some vc) none hvc k
        simp only [refsInVal] at h1 h2; dsimp only [env']; aomega)
    refine ⟨H, env', B, false, rank, by simp [veval, hvc, env'], fun _ => ⟨_, rfl, ?_⟩, fun h => by cases h⟩
    refine ⟨hOk', hInv.heap_typed, hInv.rank_ok,
      fun z hz => by simp [show z ≠ f by aomega, show z ≠ cap by aomega]; exact hInv.ctx_bound z hz,
      fun z uz τz hz => by
        by_cases hzf : z = f
        · subst z; simp at hz; obtain ⟨rfl, rfl⟩ := hz
          exact ⟨(hInv.gone_ok f (Or.inl hf)).2, .cloVal vc tag, by simp [env'],
            .cloVal hns hsig hvtc, fun hu k hk => hrc hu k (by simpa [refsInVal] using hk)⟩
        · by_cases hzc : z = cap
          · subst z; simp [hzf] at hz
          · simp [hzf, hzc] at hz; obtain ⟨hbz, vz, hvz, hvtz, hrcz⟩ := hInv.val_ok z uz τz hz
            exact ⟨hbz, vz, by simp [env', hzf, hzc, hvz], hvtz, hrcz⟩,
      fun r rt p τr hr => by
        have hrf : r ≠ f := by intro e; subst r; simp at hr
        have hrcap : r ≠ cap := by intro e; subst r; simp [hrf] at hr
        simp [hrf, hrcap] at hr
        obtain ⟨hre, hpr, hpo, hbr, ur, τ₀, rv, sub, hrt, hrv, hst, hgs, hsub⟩ := hInv.view_ok r rt p τr hr
        have hrtf : rt ≠ f := by intro e; rw [e, hf] at hrt; cases hrt
        exact ⟨by simp [env', hrf, hrcap, hre], hpr, hpo, hbr, ur, τ₀, rv, sub,
          by simp [hrtf, hno_c r rt p τr (Or.inl hr), hrt], by simp [env', hrtf, hno_c r rt p τr (Or.inl hr), hrv], hst, hgs, hsub⟩,
      fun r rt p τr hr => by
        have hrf : r ≠ f := by intro e; subst r; simp at hr
        have hrcap : r ≠ cap := by intro e; subst r; simp [hrf] at hr
        simp [hrf, hrcap] at hr
        obtain ⟨hre, hpr, hvs, ur, τ₀, rv, sub, rng, hbr, hrt, hrv, hst, hgs, hsub, hns', hsp⟩ := hInv.mut_ok r rt p τr hr
        have hrtf : rt ≠ f := by intro e; rw [e, hf] at hrt; cases hrt
        exact ⟨by simp [env', hrf, hrcap, hre], hpr, hvs, ur, τ₀, rv, sub, rng, hbr,
          by simp [hrtf, hno_c r rt p τr (Or.inr hr), hrt], by simp [env', hrtf, hno_c r rt p τr (Or.inr hr), hrv], hst, hgs, hsub, hns', hsp⟩,
      fun z hz => by
        by_cases hzc : z = cap
        · subst z; exact ⟨by simp [env', Ne.symm hfc], hbc⟩
        · have hzf : z ≠ f := by intro e; subst z; rcases hz with h | h <;> simp at h
          simp [hzf, hzc] at hz; obtain ⟨he, hb'⟩ := hInv.gone_ok z hz; exact ⟨by simp [env', hzf, hzc, he], hb'⟩,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2 => by
        have k1 : r₁ ≠ f ∧ r₁ ≠ cap := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hfc] at h1⟩
        have k2 : r₂ ≠ f ∧ r₂ ≠ cap := ⟨by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp at h2,
          by intro e; subst r₂; rcases h2 with h2 | h2 <;> simp [Ne.symm hfc] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.mut_excl r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ hne h1 h2,
      fun r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂ => by
        have k1 : r₁ ≠ f ∧ r₁ ≠ cap := ⟨by intro e; subst r₁; simp at h1, by intro e; subst r₁; simp [Ne.symm hfc] at h1⟩
        have k2 : r₂ ≠ f ∧ r₂ ≠ cap := ⟨by intro e; subst r₂; simp at h2, by intro e; subst r₂; simp [Ne.symm hfc] at h2⟩
        simp [k1.1, k1.2] at h1; simp [k2.1, k2.2] at h2
        exact hInv.split_disj r₁ r₂ rt₁ rt₂ p₁ p₂ τ₁ τ₂ lo₁ hi₁ lo₂ hi₂ hne h1 h2 hrt hps hb₁ hb₂⟩
  | @callCloVal _ Γ0 dst f arg uf ua carg cret hd hdf hda hf ha hcm hca =>
    intro maxV H env B rank ⟨hdm, _, _⟩ _ hInv
    obtain ⟨_, vf, hvf, hvft, _⟩ := hInv.val_ok f uf (.clo carg cret false) hf
    obtain ⟨hba, av, hav, _, _⟩ := hInv.val_ok arg ua carg ha
    cases hvft with
    | @cloVal vc _ _ _ _ tag _ hsig _ =>
      obtain ⟨res, H', rank', hcall, hInv'⟩ :=
        hct.call_val hInv hdm hd hdf hda hf ha hvf hav hsig hcm hca
      exact ⟨H', (env.set arg none).set dst (some res), B, false, rank',
        by simp [veval, hvf, hba, hav, hcall], fun _ => ⟨_, rfl, hInv'⟩, fun h => by cases h⟩
  | @callCloMut _ Γ0 dst f arg uf root p carg cret hd hdf hdr hf ha hcm =>
    intro maxV H env B rank ⟨hdm, _, _⟩ _ hInv
    obtain ⟨_, vf, hvf, hvft, _⟩ := hInv.val_ok f uf (.clo carg cret true) hf
    obtain ⟨_, _, _, _, _, rv, av, rng, hbr, _, hrv, _, hgs, _, _, _⟩ := hInv.mut_ok arg root p carg ha
    cases hvft with
    | @cloVal vc _ _ _ _ tag _ hsig _ =>
      obtain ⟨res, H', rank', hcall, hInv'⟩ :=
        hct.call_mut hInv hdm hd hdf hdr hf ha hvf ⟨rv, hrv, hgs⟩ hsig hcm
      exact ⟨H', env.set dst (some res), B, false, rank',
        by simp [veval, hvf, hbr, hrv, hgs, hcall], fun _ => ⟨_, rfl, hInv'⟩, fun h => by cases h⟩
  | exit he =>
    intro _ H env B rank _ _ hInv
    exact ⟨H, env, B, true, rank, rfl, (fun h => by cases h), fun _ => ⟨_, he, hInv⟩⟩
  | @blk _ Γ0 Γ' d c o _ _ hreach _ ih =>
    intro _ H env B rank ⟨_, hbc⟩ hcc hInv
    obtain ⟨H', env', B', ex', rank', he, hf, ht⟩ := ih hbc hcc hInv
    cases ex' with
    | false =>
      obtain ⟨Γf, ho, hInv'⟩ := hf rfl
      exact ⟨H', env', B', false, rank', by simp [veval, he], fun _ => ⟨Γ', rfl, hInv'.weaken (hreach Γf ho)⟩,
        fun h => by cases h⟩
    | true =>
      obtain ⟨Γe, hbe, hInv'⟩ := ht rfl
      exact ⟨H', env', B', false, rank', by simp [veval, he], fun _ => ⟨Γ', rfl, hInv'.weaken hbe⟩,
        fun h => by cases h⟩

/-! ## 7. Leak-freedom and zero-copy corollaries -/

private theorem no_cells_of_zero_envRefs {H : Heap} {cloSig : Nat → VTy × VTy × Bool}
    {env : Env} {maxV : Nat} {rank : Addr → Nat}
    (hOk : HeapOk H env maxV) (hTy : HeapTyped H cloSig) (hRank : RankOk H rank)
    (hzero : ∀ a, envRefs env maxV a = 0) : ∀ a, H.cells a = none := by
  obtain ⟨rank', hRank', hbd⟩ := exists_bounded_rank hOk.cells_bound hTy hRank
  have haux : ∀ (d : Nat) (a : Addr), H.next - rank' a ≤ d → H.cells a = none := by
    intro d; induction d with
    | zero =>
      intro a hd; cases ha : H.cells a with
      | none => rfl
      | some _ => have := hbd a (by rw [ha]; simp); aomega
    | succ d ih =>
      intro a hd; cases ha : H.cells a with
      | none => rfl
      | some c =>
        have hrc := hOk.rc_exact a c ha
        have hh : heapRefs H a > 0 := by have := hzero a; unfold liveRefs at hrc; aomega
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
  intro a; exact haux H.next a (by aomega)

/-- **Strict linearity + no escaping borrows (`blk` exit guarantee):**
every well-typed block returns with zero active borrows; if its result type is non-strict,
zero `.res` cells remain allocated anywhere in the heap; if its result type is `plain`, zero
heap cells of any kind remain allocated. -/
theorem strict_linear_no_leak {ct : CloTable} {cloSig : Nat → VTy × VTy × Bool}
    (hct : CloTableOk ct cloSig)
    {Ex : VCtx → Prop} {Γ Γ' : VCtx} {d : Var} {c : VCmd} {u : Uniq} {τ : VTy}
    {maxV : Nat} {H : Heap} {env : Env} {B : BorrowEnv} {rank : Addr → Nat}
    (hty : HasVCmd Ex Γ (.blk d c) (some Γ'))
    (hd : Γ' d = some (.val u τ))
    (hb : varsBounded maxV (.blk d c)) (hc : CloBound cloSig (.blk d c))
    (hInv : VInv H env B Γ maxV cloSig rank) :
    ∃ (H' : Heap) (env' : Env) (B' : BorrowEnv) (_rank' : Addr → Nat),
      veval ct H env B (.blk d c) = some (H', env', B', false) ∧
      B' = emptyBorrow ∧
      (capOf τ ≠ .strict → ∀ a rc, H'.cells a ≠ some ⟨rc, .res⟩) ∧
      (capOf τ = .plain → ∀ a, H'.cells a = none) := by
  have hdone : VDone d Γ' := by cases hty with | blk _ _ _ hdn => exact hdn
  obtain ⟨H', env', B', ex', rank', he, hf, ht⟩ := veval_sound hct hty hb hc hInv
  cases ex' with
  | true =>
    cases hty with
    | blk _ _ _ _ => simp [veval] at he; split at he <;> simp at he
  | false =>
    obtain ⟨Γf, hΓeq, hInv'⟩ := hf rfl; cases hΓeq
    refine ⟨H', env', B', rank', he, hInv'.no_borrows_of_vdone hdone, ?_, ?_⟩
    · intro hns a rc hres
      have hall := no_strict_cells_of_nonStrict_env hInv'.heap_ok hInv'.heap_typed hInv'.rank_ok
        (fun x v hx => by
          by_cases hxd : x = d
          · subst x
            obtain ⟨_, w, hw, hwt, _⟩ := hInv'.val_ok d u τ hd; rw [hw] at hx; cases hx
            exact nonStrictAt_of_valTy hwt hns
          · rw [(hInv'.gone_ok x (hdone.2 x hxd)).1] at hx; cases hx)
        a (by rw [hres]; simp) ⟨rc, .res⟩ hres
      exact hall
    · intro hp a
      exact no_cells_of_zero_envRefs hInv'.heap_ok hInv'.heap_typed hInv'.rank_ok
        (fun k => foldl_add_eq_zero_iff.2 ⟨rfl, fun x _ => by
          by_cases hxd : x = d
          · subst x; obtain ⟨_, w, hw, hwt, _⟩ := hInv'.val_ok d u τ hd
            simp [hw, plainNoPtrs_of_valTy hwt hp k]
          · simp [(hInv'.gone_ok x (hdone.2 x hxd)).1]⟩) a

/-- **Branchless zero-copy fast path for unique owners:**
borrowing a `uniq` buffer mutably performs zero heap copies and zero RC traffic (`H' = H`). -/
theorem mut_cow_zero_copy_when_uniq {ct : CloTable} {cloSig : Nat → VTy × VTy × Bool}
    {H : Heap} {env : Env} {B : BorrowEnv} {Γ : VCtx} {maxV : Nat} {rank : Addr → Nat}
    {r x : Var} {e : VTy}
    (hInv : VInv H env B Γ maxV cloSig rank)
    (hx : Γ x = some (.val .uniq (.buf e))) :
    veval ct H env B (.borrowMut r x []) = some (H, env, B.set r (some ⟨x, [], none⟩), false) := by
  obtain ⟨_, vx, hvx, hvtx, hrc⟩ := hInv.val_ok x .uniq (.buf e) hx
  cases hvtx with
  | @bufPtr a rc _ xs hca =>
    obtain ⟨_, obj, h1⟩ := hrc rfl a (by simp [refsInVal])
    rw [hca] at h1; cases h1
    have hcow : cowBuf H a = some (a, H) := cowBuf_of_rc_one hca
    have henv : env.set x (some (.bufPtr a)) = env := by
      funext z; by_cases hz : z = x <;> simp [Env.set, hz, hvx]
    simp [veval, hvx, getSteps, hcow, setSteps, henv]

end Iona.V2

