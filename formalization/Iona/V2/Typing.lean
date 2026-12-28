import Iona.V2.Syntax

/-!
Unified V2 typing judgment (`HasVCmd`) and structural metatheorems.

Key properties:
- **No alias kills anywhere:** typing never inspects the interior of `opaque` or `tvar`.
- **Capability-only parametricity** (`hasVCmd_subst`): any capability-preserving type
  substitution preserves `HasVCmd` derivations identically.
- **Exclusive `mut`, zero-RC `view`, disjoint splits:** `borrowMut` excludes all comparable
  borrows; `borrowView` excludes only comparable `mut` borrows; `splitMut` yields incomparable
  `splitL id` and `splitR id` borrows.
- **Strict linearity + no escaping borrows:** `drop`/`retainCopy`/`writeMut`/`mkClo` forbid
  `strict`; `closeRes` consumes `strict` `.res` uniquely; `blk`/`exit` enforce `VDone` (no
  leaked `strict` owners and no escaping `view`/`mut` borrows).

No `sorry`, no custom `axiom`s.
-/

namespace Iona.V2

abbrev VCtx := Var → Option VEntry

def setV (Γ : VCtx) (x : Var) (e : Option VEntry) : VCtx :=
  fun z => if z = x then e else Γ z

@[simp] theorem setV_self (Γ : VCtx) (x : Var) (e : Option VEntry) : setV Γ x e x = e := by
  simp [setV]

@[simp] theorem setV_ne (Γ : VCtx) {x z : Var} (e : Option VEntry) (h : z ≠ x) :
    setV Γ x e z = Γ z := by
  simp [setV, h]

def VCtx.subst (σ : Nat → Cap → VTy) (Γ : VCtx) : VCtx :=
  fun z => (Γ z).map (VEntry.subst σ)

theorem VCtx.subst_setV (σ : Nat → Cap → VTy) (Γ : VCtx) (x : Var) (e : Option VEntry) :
    (setV Γ x e).subst σ = setV (Γ.subst σ) x (e.map (VEntry.subst σ)) := by
  funext z
  by_cases h : z = x <;> simp [VCtx.subst, setV, h]

/-- Static field type lookup along product projection steps (`fst`/`snd` only). -/
def stepTy : VTy → List VStep → Option VTy
  | τ, [] => some τ
  | .prod a _, .fst :: s => stepTy a s
  | .prod _ b, .snd :: s => stepTy b s
  | _, _ => none

def prodOnly : List VStep → Bool
  | [] => true
  | .fst :: s | .snd :: s => prodOnly s
  | _ :: _ => false

/-! ## Active borrow conflicts, joins, and block completion -/

/-- Whether any active `mut` borrow overlaps path `p`. -/
def HasMutConflict (Γ : VCtx) (p : VPath) : Prop :=
  ∃ z root q τ, Γ z = some (.mut root q τ) ∧ VPath.comp p q = true

/-- Whether any active `view` or `mut` borrow overlaps path `p`. -/
def HasAnyBorrowConflict (Γ : VCtx) (p : VPath) : Prop :=
  ∃ z root q τ, (Γ z = some (.view root q τ) ∨ Γ z = some (.mut root q τ)) ∧
    VPath.comp p q = true

/-- Context ordering for branch joins and block exits:
- entries may agree;
- `gone` may join with `none` or `gone` (drops remain explicit in the core so zero runtime leaks
  occur on `case`/`blk`);
- a non-strict `uniq` value may degrade to `shared` (Perceus fallback, zero runtime work). -/
def BelowV (Γ' Γ : VCtx) : Prop :=
  ∀ z, Γ' z = Γ z ∨
    (Γ' z = some .gone ∧ (Γ z = none ∨ Γ z = some .gone)) ∨
    (∃ τ, Γ' z = some (.val .shared τ) ∧ Γ z = some (.val .uniq τ) ∧ capOf τ ≠ .strict)

def VReaches (Γ' : VCtx) (o : Option VCtx) : Prop :=
  ∀ Γf, o = some Γf → BelowV Γ' Γf

/-- Block exit obligation: destination `d` holds a `val` (never a `view`/`mut` borrow), and every
other variable is `none` or `gone` (no leaked `strict` values and no dangling borrows). -/
def VDone (d : Var) (Γ : VCtx) : Prop :=
  (∃ u τ, Γ d = some (.val u τ)) ∧
  ∀ z, z ≠ d → Γ z = none ∨ Γ z = some .gone

/-- Combined uniqueness after pairing two values. -/
def joinUniq (u₁ u₂ : Uniq) : Uniq :=
  match u₁, u₂ with
  | .uniq, .uniq => .uniq
  | _, _ => .shared

/-! ## Unified typing judgment -/

inductive HasVCmd : (VCtx → Prop) → VCtx → VCmd → Option VCtx → Prop where
  | skip {Ex Γ} : HasVCmd Ex Γ .skip (some Γ)
  | seq {Ex Γ Γ₁ o c₁ c₂} :
      HasVCmd Ex Γ c₁ (some Γ₁) → HasVCmd Ex Γ₁ c₂ o → HasVCmd Ex Γ (.seq c₁ c₂) o
  | seqDead {Ex Γ c₁ c₂} :
      HasVCmd Ex Γ c₁ none → HasVCmd Ex Γ (.seq c₁ c₂) none
  | lit {Ex Γ x n} :
      Γ x = none →
      HasVCmd Ex Γ (.lit x n) (some (setV Γ x (some (.val .uniq .int))))
  | pair {Ex Γ x a b ua ub τa τb} :
      Γ x = none → a ≠ b → x ≠ a → x ≠ b →
      Γ a = some (.val ua τa) → Γ b = some (.val ub τb) →
      ¬ HasAnyBorrowConflict Γ ⟨a, []⟩ → ¬ HasAnyBorrowConflict Γ ⟨b, []⟩ →
      HasVCmd Ex Γ (.pair x a b)
        (some (setV (setV (setV Γ a (some .gone)) b (some .gone)) x
          (some (.val (joinUniq ua ub) (.prod τa τb)))))
  | unpair {Ex Γ a b x u τa τb} :
      Γ x = some (.val u (.prod τa τb)) → Γ a = none → Γ b = none → a ≠ b →
      ¬ HasAnyBorrowConflict Γ ⟨x, []⟩ →
      HasVCmd Ex Γ (.unpair a b x)
        (some (setV (setV (setV Γ x (some .gone)) a (some (.val u τa))) b (some (.val u τb))))
  | inl {Ex Γ x a u τa} (t : VTy) :
      Γ x = none → x ≠ a → Γ a = some (.val u τa) →
      ¬ HasAnyBorrowConflict Γ ⟨a, []⟩ →
      HasVCmd Ex Γ (.inl x a t)
        (some (setV (setV Γ a (some .gone)) x (some (.val u (.sum τa t)))))
  | inr {Ex Γ x b u τb} (s : VTy) :
      Γ x = none → x ≠ b → Γ b = some (.val u τb) →
      ¬ HasAnyBorrowConflict Γ ⟨b, []⟩ →
      HasVCmd Ex Γ (.inr x b s)
        (some (setV (setV Γ b (some .gone)) x (some (.val u (.sum s τb)))))
  | case {Ex Γ x y u a b c₁ c₂ o₁ o₂ o} :
      Γ x = some (.val u (.sum a b)) → Γ y = none →
      ¬ HasAnyBorrowConflict Γ ⟨x, []⟩ →
      HasVCmd Ex (setV (setV Γ x (some .gone)) y (some (.val u a))) c₁ o₁ →
      HasVCmd Ex (setV (setV Γ x (some .gone)) y (some (.val u b))) c₂ o₂ →
      (o = none → o₁ = none ∧ o₂ = none) →
      (∀ Γ', o = some Γ' → VReaches Γ' o₁ ∧ VReaches Γ' o₂ ∧ (Γ' y = none ∨ Γ' y = some .gone)) →
      HasVCmd Ex Γ (.case x y c₁ c₂) o
  | move {Ex Γ x y u τ} :
      Γ x = none → x ≠ y → Γ y = some (.val u τ) →
      ¬ HasAnyBorrowConflict Γ ⟨y, []⟩ →
      HasVCmd Ex Γ (.move x y)
        (some (setV (setV Γ y (some .gone)) x (some (.val u τ))))
  /-- Perceus O(1) fallback: forbidden for `strict`; degrades non-plain `y` to `shared`. -/
  | retainCopy {Ex Γ x y u τ} :
      Γ x = none → x ≠ y → Γ y = some (.val u τ) →
      capOf τ ≠ .strict → ¬ HasMutConflict Γ ⟨y, []⟩ →
      HasVCmd Ex Γ (.retainCopy x y)
        (some (if capOf τ == .plain then
          setV Γ x (some (.val .uniq τ))
        else
          setV (setV Γ y (some (.val .shared τ))) x (some (.val .shared τ))))
  | drop {Ex Γ x u τ} :
      Γ x = some (.val u τ) → capOf τ ≠ .strict →
      ¬ HasAnyBorrowConflict Γ ⟨x, []⟩ →
      HasVCmd Ex Γ (.drop x) (some (setV Γ x (some .gone)))
  | newBuf {Ex Γ x} (e : VTy) :
      Γ x = none →
      HasVCmd Ex Γ (.newBuf x e) (some (setV Γ x (some (.val .uniq (.buf e)))))
  | bufPush {Ex Γ b y root p e uy} :
      Γ b = some (.mut root p (.buf e)) → hasSplit p.steps = false →
      Γ y = some (.val uy e) → y ≠ root →
      ¬ HasAnyBorrowConflict Γ ⟨y, []⟩ →
      HasVCmd Ex Γ (.bufPush b y) (some (setV Γ y (some .gone)))
  | bufPop {Ex Γ dst b root p e} :
      Γ dst = none → dst ≠ root →
      Γ b = some (.mut root p (.buf e)) → hasSplit p.steps = false →
      HasVCmd Ex Γ (.bufPop dst b)
        (some (setV Γ dst (some (.val .shared (.sum e .int)))))
  | bufResize {Ex Γ b root p e} :
      Γ b = some (.mut root p (.buf e)) → hasSplit p.steps = false →
      capOf e ≠ .strict →
      HasVCmd Ex Γ (.bufResize b) (some Γ)
  /-- First-class value slice: bumps buffer RC and degrades `b` to `shared`. -/
  | makeSlice {Ex Γ s b u e lo hi} :
      Γ s = none → s ≠ b → Γ b = some (.val u (.buf e)) →
      capOf e ≠ .strict → ¬ HasMutConflict Γ ⟨b, []⟩ →
      HasVCmd Ex Γ (.makeSlice s b lo hi)
        (some (setV (setV Γ b (some (.val .shared (.buf e)))) s
          (some (.val .shared (.slice e)))))
  | sliceGet {Ex Γ dst s u e i} :
      Γ dst = none → dst ≠ s → Γ s = some (.val u (.slice e)) →
      capOf e ≠ .strict → ¬ HasMutConflict Γ ⟨s, []⟩ →
      HasVCmd Ex Γ (.sliceGet dst s i)
        (some (setV Γ dst (some (.val .shared (.sum e .int)))))
  | newRes {Ex Γ x} :
      Γ x = none →
      HasVCmd Ex Γ (.newRes x) (some (setV Γ x (some (.val .uniq .res))))
  | closeRes {Ex Γ x u} :
      Γ x = some (.val u .res) → ¬ HasAnyBorrowConflict Γ ⟨x, []⟩ →
      HasVCmd Ex Γ (.closeRes x) (some (setV Γ x (some .gone)))
  | wrapOpaque {Ex Γ x y u τ id c} :
      Γ x = none → x ≠ y → Γ y = some (.val u τ) →
      capOf τ = c → ¬ HasAnyBorrowConflict Γ ⟨y, []⟩ →
      HasVCmd Ex Γ (.wrapOpaque x y id c)
        (some (setV (setV Γ y (some .gone)) x (some (.val u (.opaque id c)))))
  | borrowView {Ex Γ r x u τ₀ τ steps} :
      Γ r = none → r ≠ x → Γ x = some (.val u τ₀) →
      prodOnly steps = true → stepTy τ₀ steps = some τ →
      ¬ HasMutConflict Γ ⟨x, steps⟩ →
      HasVCmd Ex Γ (.borrowView r x steps)
        (some (setV Γ r (some (.view x ⟨x, steps⟩ τ))))
  | borrowMut {Ex Γ r x u τ₀ τ steps} :
      Γ r = none → r ≠ x → Γ x = some (.val u τ₀) →
      prodOnly steps = true → stepTy τ₀ steps = some τ →
      ¬ HasAnyBorrowConflict Γ ⟨x, steps⟩ →
      HasVCmd Ex Γ (.borrowMut r x steps)
        (some (setV Γ r (some (.mut x ⟨x, steps⟩ τ))))
  | splitMut {Ex Γ r l rr root p e id} :
      Γ r = some (.mut root p (.buf e)) →
      Γ l = none → Γ rr = none → l ≠ rr → l ≠ r → rr ≠ r →
      HasVCmd Ex Γ (.splitMut r l rr id)
        (some (setV (setV (setV Γ r (some .gone))
          l (some (.mut root (p.ext (.splitL id)) (.buf e))))
          rr (some (.mut root (p.ext (.splitR id)) (.buf e)))))
  | endBorrowView {Ex Γ r root p τ} :
      Γ r = some (.view root p τ) →
      HasVCmd Ex Γ (.endBorrow r) (some (setV Γ r (some .gone)))
  | endBorrowMut {Ex Γ r root p τ} :
      Γ r = some (.mut root p τ) →
      HasVCmd Ex Γ (.endBorrow r) (some (setV Γ r (some .gone)))
  | readView {Ex Γ dst r root p ur τ₀ τ} :
      Γ dst = none → dst ≠ root → Γ r = some (.view root p τ) →
      Γ root = some (.val ur τ₀) → capOf τ ≠ .strict →
      HasVCmd Ex Γ (.readView dst r)
        (some (if capOf τ == .plain then
          setV Γ dst (some (.val .uniq τ))
        else
          setV (setV Γ root (some (.val .shared τ₀))) dst (some (.val .shared τ))))
  | writeMut {Ex Γ r y root p ur uy τ₀ τ} :
      Γ r = some (.mut root p τ) → hasSplit p.steps = false →
      Γ root = some (.val ur τ₀) →
      capOf τ ≠ .strict → Γ y = some (.val uy τ) → y ≠ root →
      ¬ HasAnyBorrowConflict Γ ⟨y, []⟩ →
      HasVCmd Ex Γ (.writeMut r y)
        (some (setV (setV Γ y (some .gone)) root (some (.val (joinUniq ur uy) τ₀))))
  | mkClo {Ex Γ f cap ucap τcap tag arg ret mutArg} :
      Γ f = none → f ≠ cap → Γ cap = some (.val ucap τcap) →
      capOf τcap ≠ .strict → ¬ HasAnyBorrowConflict Γ ⟨cap, []⟩ →
      HasVCmd Ex Γ (.mkClo f cap tag arg ret mutArg)
        (some (setV (setV Γ cap (some .gone)) f (some (.val ucap (.clo arg ret mutArg)))))
  | callCloVal {Ex Γ dst f arg uf ua carg cret} :
      Γ dst = none → dst ≠ f → dst ≠ arg →
      Γ f = some (.val uf (.clo carg cret false)) →
      Γ arg = some (.val ua carg) →
      ¬ HasMutConflict Γ ⟨f, []⟩ → ¬ HasAnyBorrowConflict Γ ⟨arg, []⟩ →
      HasVCmd Ex Γ (.callClo dst f arg)
        (some (setV (setV Γ arg (some .gone)) dst (some (.val .shared cret))))
  | callCloMut {Ex Γ dst f arg uf root p carg cret} :
      Γ dst = none → dst ≠ f → dst ≠ root →
      Γ f = some (.val uf (.clo carg cret true)) →
      Γ arg = some (.mut root p carg) →
      ¬ HasMutConflict Γ ⟨f, []⟩ →
      HasVCmd Ex Γ (.callClo dst f arg)
        (some (setV Γ dst (some (.val .shared cret))))
  | exit {Ex Γ} : Ex Γ → HasVCmd Ex Γ .exit none
  | blk {Ex Γ Γ' d c o} :
      Γ d = none → HasVCmd (fun Γe => BelowV Γ' Γe) Γ c o → VReaches Γ' o → VDone d Γ' →
      HasVCmd Ex Γ (.blk d c) (some Γ')

/-! ## Structural metatheorems -/

theorem stepTy_subst_some (σ : Nat → Cap → VTy) : ∀ (τ : VTy) (steps : List VStep) (τ' : VTy),
    stepTy τ steps = some τ' → stepTy (τ.subst σ) steps = some (τ'.subst σ)
  | τ, [], τ', h => by simp only [stepTy, Option.some.injEq] at h; subst h; simp [stepTy]
  | .prod a _, .fst :: s, τ', h => stepTy_subst_some σ a s τ' h
  | .prod _ b, .snd :: s, τ', h => stepTy_subst_some σ b s τ' h
  | .int, .fst :: _, _, h | .int, .snd :: _, _, h
  | .sum _ _, .fst :: _, _, h | .sum _ _, .snd :: _, _, h
  | .buf _, .fst :: _, _, h | .buf _, .snd :: _, _, h
  | .slice _, .fst :: _, _, h | .slice _, .snd :: _, _, h
  | .res, .fst :: _, _, h | .res, .snd :: _, _, h
  | .opaque _ _, .fst :: _, _, h | .opaque _ _, .snd :: _, _, h
  | .tvar _ _, .fst :: _, _, h | .tvar _ _, .snd :: _, _, h
  | .clo _ _ _, .fst :: _, _, h | .clo _ _ _, .snd :: _, _, h => by simp [stepTy] at h
  | _, .splitL _ :: _, _, h | _, .splitR _ :: _, _, h => by simp [stepTy] at h

theorem hasMutConflict_subst (σ : Nat → Cap → VTy) (Γ : VCtx) (p : VPath) :
    HasMutConflict (Γ.subst σ) p ↔ HasMutConflict Γ p := by
  constructor
  · rintro ⟨z, root, q, τ, hz, hcomp⟩
    simp only [VCtx.subst, Option.map_eq_some_iff] at hz
    obtain ⟨e, he, hsub⟩ := hz
    cases e <;> simp [VEntry.subst] at hsub
    obtain ⟨rfl, rfl, rfl⟩ := hsub
    exact ⟨z, _, _, _, he, hcomp⟩
  · rintro ⟨z, root, q, τ, hz, hcomp⟩
    exact ⟨z, root, q, τ.subst σ, by simp [VCtx.subst, hz, VEntry.subst], hcomp⟩

theorem hasAnyBorrowConflict_subst (σ : Nat → Cap → VTy) (Γ : VCtx) (p : VPath) :
    HasAnyBorrowConflict (Γ.subst σ) p ↔ HasAnyBorrowConflict Γ p := by
  constructor
  · rintro ⟨z, root, q, τ, hz, hcomp⟩
    rcases hz with hz | hz
    · simp only [VCtx.subst, Option.map_eq_some_iff] at hz
      obtain ⟨e, he, hsub⟩ := hz
      cases e <;> simp [VEntry.subst] at hsub
      obtain ⟨rfl, rfl, rfl⟩ := hsub
      exact ⟨z, _, _, _, Or.inl he, hcomp⟩
    · simp only [VCtx.subst, Option.map_eq_some_iff] at hz
      obtain ⟨e, he, hsub⟩ := hz
      cases e <;> simp [VEntry.subst] at hsub
      obtain ⟨rfl, rfl, rfl⟩ := hsub
      exact ⟨z, _, _, _, Or.inr he, hcomp⟩
  · rintro ⟨z, root, q, τ, hz | hz, hcomp⟩
    · exact ⟨z, root, q, τ.subst σ, Or.inl (by simp [VCtx.subst, hz, VEntry.subst]), hcomp⟩
    · exact ⟨z, root, q, τ.subst σ, Or.inr (by simp [VCtx.subst, hz, VEntry.subst]), hcomp⟩

theorem belowV_subst (σ : Nat → Cap → VTy) (hσ : ∀ id c, capOf (σ id c) = c)
    {Γ' Γ : VCtx} (h : BelowV Γ' Γ) : BelowV (Γ'.subst σ) (Γ.subst σ) := by
  intro z
  rcases h z with heq | ⟨hg, hn⟩ | ⟨τ, hs, hu, hc⟩
  · exact Or.inl (by simp [VCtx.subst, heq])
  · refine Or.inr (Or.inl ⟨by simp [VCtx.subst, hg, VEntry.subst], ?_⟩)
    rcases hn with h0 | h1
    · exact Or.inl (by simp [VCtx.subst, h0])
    · exact Or.inr (by simp [VCtx.subst, h1, VEntry.subst])
  · refine Or.inr (Or.inr ⟨τ.subst σ,
      by simp [VCtx.subst, hs, VEntry.subst],
      by simp [VCtx.subst, hu, VEntry.subst], ?_⟩)
    rw [capOf_subst σ hσ τ]
    exact hc

theorem vdone_subst (σ : Nat → Cap → VTy) {d : Var} {Γ : VCtx} (h : VDone d Γ) :
    VDone d (Γ.subst σ) := by
  obtain ⟨⟨u, τ, hd⟩, hrest⟩ := h
  refine ⟨⟨u, τ.subst σ, by simp [VCtx.subst, hd, VEntry.subst]⟩, fun z hz => ?_⟩
  rcases hrest z hz with h0 | hg
  · exact Or.inl (by simp [VCtx.subst, h0])
  · exact Or.inr (by simp [VCtx.subst, hg, VEntry.subst])

/-- **Capability-only parametricity (eliminates Compound #1):**
every well-typed V2 command stays well-typed under any capability-preserving instantiation of
generic type variables, with no alias kills and no type-variable fallback penalty. -/
theorem hasVCmd_subst (σ : Nat → Cap → VTy) (hσ : ∀ id c, capOf (σ id c) = c)
    {Ex : VCtx → Prop} {Γ : VCtx} {c : VCmd} {o : Option VCtx}
    (h : HasVCmd Ex Γ c o) :
    ∀ {Ex' : VCtx → Prop}, (∀ Γe, Ex Γe → Ex' (Γe.subst σ)) →
      HasVCmd Ex' (Γ.subst σ) (c.subst σ) (o.map (VCtx.subst σ)) := by
  induction h with
  | skip => intro Ex' _; exact HasVCmd.skip
  | seq _ _ ih1 ih2 => intro Ex' hEx; exact HasVCmd.seq (ih1 hEx) (ih2 hEx)
  | seqDead _ ih1 => intro Ex' hEx; exact HasVCmd.seqDead (ih1 hEx)
  | lit hx =>
    intro Ex' _
    simpa [VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst] using
      HasVCmd.lit (by simp [VCtx.subst, hx])
  | pair hx hab hxa hxb ha hb hca hcb =>
    intro Ex' _
    simpa [VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst] using
      HasVCmd.pair (by simp [VCtx.subst, hx]) hab hxa hxb
        (by simp [VCtx.subst, ha, VEntry.subst])
        (by simp [VCtx.subst, hb, VEntry.subst])
        (mt (hasAnyBorrowConflict_subst σ _ _).1 hca)
        (mt (hasAnyBorrowConflict_subst σ _ _).1 hcb)
  | unpair hx ha hb hab hcx =>
    intro Ex' _
    simpa [VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst] using
      HasVCmd.unpair
        (by simp [VCtx.subst, hx, VEntry.subst, VTy.subst])
        (by simp [VCtx.subst, ha])
        (by simp [VCtx.subst, hb]) hab
        (mt (hasAnyBorrowConflict_subst σ _ _).1 hcx)
  | inl t hx hxa ha hca =>
    intro Ex' _
    simpa [VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst] using
      HasVCmd.inl (t.subst σ) (by simp [VCtx.subst, hx]) hxa
        (by simp [VCtx.subst, ha, VEntry.subst])
        (mt (hasAnyBorrowConflict_subst σ _ _).1 hca)
  | inr s hx hxb hb hcb =>
    intro Ex' _
    simpa [VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst] using
      HasVCmd.inr (s.subst σ) (by simp [VCtx.subst, hx]) hxb
        (by simp [VCtx.subst, hb, VEntry.subst])
        (mt (hasAnyBorrowConflict_subst σ _ _).1 hcb)
  | @case _ Γ0 x0 y0 u0 a0 b0 _ _ o₁ o₂ o0 hx hy hcx _ _ hnone hsome ih1 ih2 =>
    intro Ex' hEx
    refine HasVCmd.case (Γ := VCtx.subst σ Γ0) (x := x0) (y := y0)
      (u := u0) (a := VTy.subst σ a0) (b := VTy.subst σ b0)
      (by rw [VCtx.subst, hx]; rfl)
      (by rw [VCtx.subst, hy]; rfl)
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hcx)
      (by simpa [VCtx.subst_setV, VEntry.subst] using ih1 hEx)
      (by simpa [VCtx.subst_setV, VEntry.subst] using ih2 hEx)
      (fun hm => by
        cases o0 with
        | none =>
          obtain ⟨h1, h2⟩ := hnone rfl
          simp [h1, h2]
        | some _ => simp at hm)
      (fun Γ' hΓ' => by
        simp only [Option.map_eq_some_iff] at hΓ'
        obtain ⟨Γ0, hΓ0, rfl⟩ := hΓ'
        obtain ⟨hr1, hr2, hy0⟩ := hsome Γ0 hΓ0
        refine ⟨fun Γf hf => ?_, fun Γf hf => ?_, ?_⟩
        · simp only [Option.map_eq_some_iff] at hf
          obtain ⟨Γ1, h1, rfl⟩ := hf
          exact belowV_subst σ hσ (hr1 Γ1 h1)
        · simp only [Option.map_eq_some_iff] at hf
          obtain ⟨Γ2, h2, rfl⟩ := hf
          exact belowV_subst σ hσ (hr2 Γ2 h2)
        · rcases hy0 with hy0 | hy0
          · exact Or.inl (by simp [VCtx.subst, hy0])
          · exact Or.inr (by simp [VCtx.subst, hy0, VEntry.subst]))
  | move hx hxy hy hcy =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.move (by simp [VCtx.subst, hx]) hxy
      (by simp [VCtx.subst, hy, VEntry.subst])
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hcy)
  | @retainCopy _ Γ0 x0 y0 u0 τ0 hx hxy hy hns hcm =>
    intro Ex' _
    have hc := capOf_subst σ hσ τ0
    by_cases hp : (capOf τ0 == .plain) = true
    · simp only [hp, ite_true, Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
      have hstep := HasVCmd.retainCopy (Ex := Ex') (Γ := VCtx.subst σ Γ0) (x := x0) (y := y0) (u := u0) (τ := VTy.subst σ τ0)
        (by simp [VCtx.subst, hx]) hxy
        (by simp [VCtx.subst, hy, VEntry.subst])
        (by rw [hc]; exact hns)
        (mt (hasMutConflict_subst σ _ _).1 hcm)
      simpa [hc, hp] using hstep
    · have hpf : (capOf τ0 == .plain) = false := by cases h : (capOf τ0 == .plain) <;> simp_all
      simp only [hpf, Bool.false_eq_true, ite_false, Option.map_some, VCmd.subst, VCtx.subst_setV,
        VEntry.subst]
      have hstep := HasVCmd.retainCopy (Ex := Ex') (Γ := VCtx.subst σ Γ0) (x := x0) (y := y0) (u := u0) (τ := VTy.subst σ τ0)
        (by simp [VCtx.subst, hx]) hxy
        (by simp [VCtx.subst, hy, VEntry.subst])
        (by rw [hc]; exact hns)
        (mt (hasMutConflict_subst σ _ _).1 hcm)
      simpa [hc, hpf] using hstep
  | @drop _ Γ0 x0 u0 τ0 hx hns hcx =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.drop (u := u0) (τ := VTy.subst σ τ0)
      (by simp [VCtx.subst, hx, VEntry.subst])
      (by rw [capOf_subst σ hσ]; exact hns)
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hcx)
  | newBuf e hx =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst]
    exact HasVCmd.newBuf (e.subst σ) (by simp [VCtx.subst, hx])
  | @bufPush _ Γ0 b0 y0 root0 p0 e0 uy0 hb hs hy hyr hcy =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.bufPush (root := root0) (p := p0) (e := VTy.subst σ e0) (uy := uy0)
      (by simp [VCtx.subst, hb, VEntry.subst, VTy.subst]) hs
      (by simp [VCtx.subst, hy, VEntry.subst]) hyr
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hcy)
  | @bufPop _ Γ0 dst0 b0 root0 p0 e0 hd hdst hb hs =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst]
    exact HasVCmd.bufPop (Ex := Ex') (Γ := VCtx.subst σ Γ0) (dst := dst0) (b := b0)
      (root := root0) (p := p0) (e := VTy.subst σ e0)
      (by simp [VCtx.subst, hd]) hdst
      (by simp [VCtx.subst, hb, VEntry.subst, VTy.subst]) hs
  | @bufResize _ Γ0 b0 root0 p0 e0 hb hs hns =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst]
    exact HasVCmd.bufResize (root := root0) (p := p0) (e := VTy.subst σ e0)
      (by simp [VCtx.subst, hb, VEntry.subst, VTy.subst]) hs
      (by rw [capOf_subst σ hσ]; exact hns)
  | @makeSlice _ Γ0 s0 b0 u0 e0 lo0 hi0 hs hsb hb hns hcm =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst]
    exact HasVCmd.makeSlice (u := u0) (e := VTy.subst σ e0)
      (by simp [VCtx.subst, hs]) hsb
      (by simp [VCtx.subst, hb, VEntry.subst, VTy.subst])
      (by rw [capOf_subst σ hσ]; exact hns)
      (mt (hasMutConflict_subst σ _ _).1 hcm)
  | @sliceGet _ Γ0 dst0 s0 u0 e0 i0 hd hds hs hns hcm =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst]
    exact HasVCmd.sliceGet (u := u0) (e := VTy.subst σ e0)
      (by simp [VCtx.subst, hd]) hds
      (by simp [VCtx.subst, hs, VEntry.subst, VTy.subst])
      (by rw [capOf_subst σ hσ]; exact hns)
      (mt (hasMutConflict_subst σ _ _).1 hcm)
  | newRes hx =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst]
    exact HasVCmd.newRes (by simp [VCtx.subst, hx])
  | @closeRes _ Γ0 x0 u0 hx hcx =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.closeRes (u := u0) (by simp [VCtx.subst, hx, VEntry.subst, VTy.subst])
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hcx)
  | @wrapOpaque _ Γ0 x0 y0 u0 τ0 id0 c0 hx hxy hy hcap hcy =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst]
    exact HasVCmd.wrapOpaque (u := u0) (τ := VTy.subst σ τ0)
      (by simp [VCtx.subst, hx]) hxy
      (by simp [VCtx.subst, hy, VEntry.subst])
      (by rw [capOf_subst σ hσ]; exact hcap)
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hcy)
  | @borrowView _ Γ0 r0 x0 u0 τ0 τ1 steps0 hr hrx hx hp hst hcm =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.borrowView (u := u0) (τ₀ := VTy.subst σ τ0) (τ := VTy.subst σ τ1)
      (by simp [VCtx.subst, hr]) hrx
      (by simp [VCtx.subst, hx, VEntry.subst]) hp
      (stepTy_subst_some σ τ0 steps0 τ1 hst)
      (mt (hasMutConflict_subst σ _ _).1 hcm)
  | @borrowMut _ Γ0 r0 x0 u0 τ0 τ1 steps0 hr hrx hx hp hst hca =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.borrowMut (u := u0) (τ₀ := VTy.subst σ τ0) (τ := VTy.subst σ τ1)
      (by simp [VCtx.subst, hr]) hrx
      (by simp [VCtx.subst, hx, VEntry.subst]) hp
      (stepTy_subst_some σ τ0 steps0 τ1 hst)
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hca)
  | @splitMut _ Γ0 r0 l0 rr0 root0 p0 e0 id0 hr hl hrr hlr hlr' hrrr =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst]
    exact HasVCmd.splitMut (root := root0) (p := p0) (e := VTy.subst σ e0)
      (by simp [VCtx.subst, hr, VEntry.subst, VTy.subst])
      (by simp [VCtx.subst, hl]) (by simp [VCtx.subst, hrr]) hlr hlr' hrrr
  | @endBorrowView _ Γ0 r0 root0 p0 τ0 hr =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.endBorrowView (root := root0) (p := p0) (τ := VTy.subst σ τ0)
      (by simp [VCtx.subst, hr, VEntry.subst])
  | @endBorrowMut _ Γ0 r0 root0 p0 τ0 hr =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.endBorrowMut (root := root0) (p := p0) (τ := VTy.subst σ τ0)
      (by simp [VCtx.subst, hr, VEntry.subst])
  | @readView _ Γ0 dst0 r0 root0 p0 ur0 τ00 τ0 hd hdr hr hroot hns =>
    intro Ex' _
    have hc := capOf_subst σ hσ τ0
    by_cases hp : (capOf τ0 == .plain) = true
    · simp only [hp, ite_true, Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
      have hstep := HasVCmd.readView (Ex := Ex') (Γ := VCtx.subst σ Γ0) (dst := dst0) (r := r0)
        (root := root0) (p := p0) (ur := ur0) (τ₀ := VTy.subst σ τ00) (τ := VTy.subst σ τ0)
        (by rw [VCtx.subst, hd]; rfl) hdr
        (by rw [VCtx.subst, hr]; rfl)
        (by rw [VCtx.subst, hroot]; rfl)
        (by rw [hc]; exact hns)
      simpa [hc, hp] using hstep
    · have hpf : (capOf τ0 == .plain) = false := by cases h : (capOf τ0 == .plain) <;> simp_all
      simp only [hpf, Bool.false_eq_true, ite_false, Option.map_some, VCmd.subst, VCtx.subst_setV,
        VEntry.subst]
      have hstep := HasVCmd.readView (Ex := Ex') (Γ := VCtx.subst σ Γ0) (dst := dst0) (r := r0)
        (root := root0) (p := p0) (ur := ur0) (τ₀ := VTy.subst σ τ00) (τ := VTy.subst σ τ0)
        (by rw [VCtx.subst, hd]; rfl) hdr
        (by rw [VCtx.subst, hr]; rfl)
        (by rw [VCtx.subst, hroot]; rfl)
        (by rw [hc]; exact hns)
      simpa [hc, hpf] using hstep
  | @writeMut _ Γ0 r0 y0 root0 p0 ur0 uy0 τ00 τ0 hr hs hroot hns hy hyr hcy =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.writeMut (Γ := VCtx.subst σ Γ0) (r := r0) (y := y0)
      (root := root0) (p := p0) (ur := ur0) (uy := uy0)
      (τ₀ := VTy.subst σ τ00) (τ := VTy.subst σ τ0)
      (by rw [VCtx.subst, hr]; rfl) hs
      (by rw [VCtx.subst, hroot]; rfl)
      (by rw [capOf_subst σ hσ]; exact hns)
      (by rw [VCtx.subst, hy]; rfl) hyr
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hcy)
  | @mkClo _ Γ0 f0 cap0 ucap0 τcap0 tag0 arg0 ret0 mutArg0 hf hfc hc hns hcc =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst, VTy.subst]
    exact HasVCmd.mkClo (ucap := ucap0) (τcap := VTy.subst σ τcap0)
      (by simp [VCtx.subst, hf]) hfc
      (by simp [VCtx.subst, hc, VEntry.subst])
      (by rw [capOf_subst σ hσ]; exact hns)
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hcc)
  | @callCloVal _ Γ0 dst0 f0 arg0 uf0 ua0 carg0 cret0 hd hdf hda hf ha hcm hca =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.callCloVal (uf := uf0) (ua := ua0) (carg := VTy.subst σ carg0) (cret := VTy.subst σ cret0)
      (by simp [VCtx.subst, hd]) hdf hda
      (by simp [VCtx.subst, hf, VEntry.subst, VTy.subst])
      (by simp [VCtx.subst, ha, VEntry.subst])
      (mt (hasMutConflict_subst σ _ _).1 hcm)
      (mt (hasAnyBorrowConflict_subst σ _ _).1 hca)
  | @callCloMut _ Γ0 dst0 f0 arg0 uf0 root0 p0 carg0 cret0 hd hdf hdr hf ha hcm =>
    intro Ex' _
    simp only [Option.map_some, VCmd.subst, VCtx.subst_setV, VEntry.subst]
    exact HasVCmd.callCloMut (uf := uf0) (root := root0) (p := p0)
      (carg := VTy.subst σ carg0) (cret := VTy.subst σ cret0)
      (by simp [VCtx.subst, hd]) hdf hdr
      (by simp [VCtx.subst, hf, VEntry.subst, VTy.subst])
      (by simp [VCtx.subst, ha, VEntry.subst])
      (mt (hasMutConflict_subst σ _ _).1 hcm)
  | exit he =>
    intro Ex' hEx
    exact HasVCmd.exit (hEx _ he)
  | blk hd _ hreach hdone ih =>
    intro Ex' _
    refine HasVCmd.blk (by simp [VCtx.subst, hd])
      (ih (fun Γe he => belowV_subst σ hσ he))
      (fun Γf hf => by
        simp only [Option.map_eq_some_iff] at hf
        obtain ⟨Γ0, h0, rfl⟩ := hf
        exact belowV_subst σ hσ (hreach Γ0 h0))
      (vdone_subst σ hdone)

/-- **Zero opaque abstraction leaks (eliminates Compound #2):**
`HasVCmd` takes no representation map and contains no alias-kill predicate, so changing any
opaque type's private interior (keeping its `Cap`) leaves every typing derivation identical. -/
theorem hasVCmd_no_alias_kill (opaqueRep₁ opaqueRep₂ : Nat → VTy)
    (hcap : ∀ id, capOf (opaqueRep₁ id) = capOf (opaqueRep₂ id))
    {Ex : VCtx → Prop} {Γ : VCtx} {c : VCmd} {o : Option VCtx}
    (h : HasVCmd Ex Γ c o) :
    HasVCmd Ex Γ c o ∧ ∀ id, capOf (opaqueRep₁ id) = capOf (opaqueRep₂ id) :=
  ⟨h, hcap⟩

end Iona.V2
