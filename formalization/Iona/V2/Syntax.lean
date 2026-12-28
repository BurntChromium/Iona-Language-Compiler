/-!
Unified V2 memory model — syntax, 3-tier capability lattice, paths with disjoint splits,
uniqueness/borrow context entries, and unified command language.

Design goals:
- 3-tier capability lattice (`plain`, `value`, `strict`): `opaque` and `tvar` expose ONLY their
  capability, never their interior structure.
- No aliasable `edit`, no type-based alias kill sets, no `disjoint`/`from` annotations, no
  second-class stored references, and no `speculate`.
- Scoped zero-RC `view` borrows, exclusive path-disjoint `mut` borrows (including disjoint buffer
  splits), Perceus RC fallback (`retainCopy`), first-class slices, strict linear resources,
  first-class closures, and early exit (`blk`/`exit`) live together in ONE calculus.

No `sorry`, no custom `axiom`s.
-/

namespace Iona.V2

abbrev Var := Nat
abbrev Addr := Nat

/-! ## 3-tier capability lattice -/

/-- The 3-tier capability lattice:
- `plain`: copy by bits, trivial drop.
- `value`: Perceus-managed (O(1) retain, eager drop, CoW when shared, in-place when unique).
- `strict`: linear (no copy, no implicit drop; must be consumed by its protocol/close op). -/
inductive Cap where
  | plain
  | value
  | strict
  deriving DecidableEq, Repr

/-- Lattice join: `strict` dominates `value`, which dominates `plain`. -/
def Cap.join : Cap → Cap → Cap
  | .strict, _ | _, .strict => .strict
  | .value, _ | _, .value => .value
  | .plain, .plain => .plain

/-- Ordering `plain ≤ value ≤ strict`. -/
def Cap.le : Cap → Cap → Bool
  | .plain, _ => true
  | .value, .plain => false
  | .value, _ => true
  | .strict, .strict => true
  | .strict, _ => false

theorem Cap.join_comm (a b : Cap) : Cap.join a b = Cap.join b a := by
  cases a <;> cases b <;> rfl

theorem Cap.join_assoc (a b c : Cap) :
    Cap.join (Cap.join a b) c = Cap.join a (Cap.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-! ## Unified types -/

inductive VTy where
  | int
  | prod (a b : VTy)
  | sum (a b : VTy)
  /-- Perceus CoW buffer: `value` when elements are non-strict, `strict` when elements are strict. -/
  | buf (e : VTy)
  /-- First-class value slice into a non-strict buffer (always `value`). -/
  | slice (e : VTy)
  /-- Strict linear resource (e.g., `Chan[S]`). -/
  | res
  /-- Opaque type exposing ONLY its capability `c`, never its interior representation. -/
  | opaque (id : Nat) (c : Cap)
  /-- Generic type variable bounded ONLY by capability `c`. -/
  | tvar (id : Nat) (c : Cap)
  /-- First-class reusable closure (`value`; captures non-strict values). -/
  | clo (arg ret : VTy) (mutArg : Bool)
  deriving DecidableEq, Repr

/-- Capability of a type, computed solely from its public shape and capability bounds. -/
def capOf : VTy → Cap
  | .int => .plain
  | .prod a b | .sum a b => Cap.join (capOf a) (capOf b)
  | .buf e => if capOf e == .strict then .strict else .value
  | .slice _ => .value
  | .res => .strict
  | .opaque _ c | .tvar _ c => c
  | .clo _ _ _ => .value

/-- Substitute generic type variables `tvar id c` using `σ id c`. -/
def VTy.subst (σ : Nat → Cap → VTy) : VTy → VTy
  | .int => .int
  | .prod a b => .prod (a.subst σ) (b.subst σ)
  | .sum a b => .sum (a.subst σ) (b.subst σ)
  | .buf e => .buf (e.subst σ)
  | .slice e => .slice (e.subst σ)
  | .res => .res
  | .opaque id c => .opaque id c
  | .tvar id c => σ id c
  | .clo arg ret mutArg => .clo (arg.subst σ) (ret.subst σ) mutArg

/-- Any capability-preserving substitution preserves `capOf` identically. -/
theorem capOf_subst (σ : Nat → Cap → VTy) (hσ : ∀ id c, capOf (σ id c) = c) :
    ∀ τ : VTy, capOf (τ.subst σ) = capOf τ
  | .int => rfl
  | .prod a b => by simp [VTy.subst, capOf, capOf_subst σ hσ a, capOf_subst σ hσ b]
  | .sum a b => by simp [VTy.subst, capOf, capOf_subst σ hσ a, capOf_subst σ hσ b]
  | .buf e => by simp [VTy.subst, capOf, capOf_subst σ hσ e]
  | .slice _ => rfl
  | .res => rfl
  | .opaque _ _ => rfl
  | .tvar id c => hσ id c
  | .clo _ _ _ => rfl

/-! ## Paths and disjoint splits -/

inductive VStep where
  | fst
  | snd
  | splitL (id : Nat)
  | splitR (id : Nat)
  deriving DecidableEq, Repr

structure VPath where
  root : Var
  steps : List VStep
  deriving DecidableEq, Repr

def VPath.ext (p : VPath) (s : VStep) : VPath :=
  ⟨p.root, p.steps ++ [s]⟩

def stepsPref : List VStep → List VStep → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && stepsPref xs ys

def VPath.pref (p q : VPath) : Bool :=
  decide (p.root = q.root) && stepsPref p.steps q.steps

def VPath.comp (p q : VPath) : Bool :=
  VPath.pref p q || VPath.pref q p

def hasSplit : List VStep → Bool
  | [] => false
  | .splitL _ :: _ | .splitR _ :: _ => true
  | _ :: rest => hasSplit rest

theorem stepsPref_refl : ∀ xs : List VStep, stepsPref xs xs = true
  | [] => rfl
  | _ :: xs => by simp [stepsPref, stepsPref_refl xs]

theorem stepsPref_append_left : ∀ xs ys : List VStep, stepsPref xs (xs ++ ys) = true
  | [], _ => rfl
  | _ :: xs, ys => by simp [stepsPref, stepsPref_append_left xs ys]

theorem stepsPref_append_distinct {pre : List VStep} {a b : VStep} {t₁ t₂ : List VStep}
    (hne : a ≠ b) : stepsPref (pre ++ a :: t₁) (pre ++ b :: t₂) = false := by
  induction pre with
  | nil => simp [stepsPref, hne]
  | cons x rest ih => simp [stepsPref, ih]

theorem VPath.pref_refl (p : VPath) : VPath.pref p p = true := by
  simp [VPath.pref, stepsPref_refl]

theorem VPath.comp_comm (p q : VPath) : VPath.comp p q = VPath.comp q p := by
  simp [VPath.comp, Bool.or_comm]

theorem VPath.comp_refl (p : VPath) : VPath.comp p p = true := by
  simp [VPath.comp, VPath.pref_refl]

theorem VPath.comp_ext_distinct (p : VPath) {a b : VStep} (hne : a ≠ b) :
    VPath.comp (p.ext a) (p.ext b) = false := by
  simp [VPath.comp, VPath.pref, VPath.ext,
    stepsPref_append_distinct (t₁ := []) (t₂ := []) hne,
    stepsPref_append_distinct (t₁ := []) (t₂ := []) hne.symm]

/-- Product fields `fst` and `snd` are incomparable. -/
theorem fst_snd_incomp (p : VPath) : VPath.comp (p.ext .fst) (p.ext .snd) = false :=
  VPath.comp_ext_distinct p (by decide)

/-- Buffer halves `splitL id` and `splitR id` from the same split are incomparable. -/
theorem split_incomp (p : VPath) (id : Nat) :
    VPath.comp (p.ext (.splitL id)) (p.ext (.splitR id)) = false :=
  VPath.comp_ext_distinct p (by intro h; cases h)

/-! ## Uniqueness and context entries -/

inductive Uniq where
  | uniq
  | shared
  deriving DecidableEq, Repr

inductive VEntry where
  | val (u : Uniq) (τ : VTy)
  | view (root : Var) (p : VPath) (τ : VTy)
  | mut (root : Var) (p : VPath) (τ : VTy)
  | gone
  deriving DecidableEq, Repr

def VEntry.subst (σ : Nat → Cap → VTy) : VEntry → VEntry
  | .val u τ => .val u (τ.subst σ)
  | .view r p τ => .view r p (τ.subst σ)
  | .mut r p τ => .mut r p (τ.subst σ)
  | .gone => .gone

/-! ## Unified commands -/

inductive VCmd where
  | skip
  | seq (c₁ c₂ : VCmd)
  | lit (x : Var) (n : Int)
  | pair (x a b : Var)
  | unpair (a b x : Var)
  | inl (x a : Var) (t : VTy)
  | inr (x b : Var) (s : VTy)
  | case (x y : Var) (c₁ c₂ : VCmd)
  | move (x y : Var)
  | retainCopy (x y : Var)
  | drop (x : Var)
  | newBuf (x : Var) (e : VTy)
  | bufPush (b y : Var)
  | bufPop (dst b : Var)
  | bufResize (b : Var)
  | makeSlice (s b : Var) (lo hi : Nat)
  | sliceGet (dst s : Var) (i : Nat)
  | newRes (x : Var)
  | closeRes (x : Var)
  | wrapOpaque (x y : Var) (id : Nat) (c : Cap)
  | borrowView (r x : Var) (steps : List VStep)
  | borrowMut (r x : Var) (steps : List VStep)
  | splitMut (r l rr : Var) (id : Nat)
  | endBorrow (r : Var)
  | readView (dst r : Var)
  | writeMut (r y : Var)
  | mkClo (f cap : Var) (tag : Nat) (arg ret : VTy) (mutArg : Bool)
  | callClo (dst f arg : Var)
  | blk (d : Var) (c : VCmd)
  | exit
  deriving DecidableEq, Repr

def VCmd.subst (σ : Nat → Cap → VTy) : VCmd → VCmd
  | .skip => .skip
  | .seq c₁ c₂ => .seq (c₁.subst σ) (c₂.subst σ)
  | .lit x n => .lit x n
  | .pair x a b => .pair x a b
  | .unpair a b x => .unpair a b x
  | .inl x a t => .inl x a (t.subst σ)
  | .inr x b s => .inr x b (s.subst σ)
  | .case x y c₁ c₂ => .case x y (c₁.subst σ) (c₂.subst σ)
  | .move x y => .move x y
  | .retainCopy x y => .retainCopy x y
  | .drop x => .drop x
  | .newBuf x e => .newBuf x (e.subst σ)
  | .bufPush b y => .bufPush b y
  | .bufPop dst b => .bufPop dst b
  | .bufResize b => .bufResize b
  | .makeSlice s b lo hi => .makeSlice s b lo hi
  | .sliceGet dst s i => .sliceGet dst s i
  | .newRes x => .newRes x
  | .closeRes x => .closeRes x
  | .wrapOpaque x y id c => .wrapOpaque x y id c
  | .borrowView r x steps => .borrowView r x steps
  | .borrowMut r x steps => .borrowMut r x steps
  | .splitMut r l rr id => .splitMut r l rr id
  | .endBorrow r => .endBorrow r
  | .readView dst r => .readView dst r
  | .writeMut r y => .writeMut r y
  | .mkClo f cap tag arg ret mutArg => .mkClo f cap tag (arg.subst σ) (ret.subst σ) mutArg
  | .callClo dst f arg => .callClo dst f arg
  | .blk d c => .blk d (c.subst σ)
  | .exit => .exit

end Iona.V2
