import Iona.Buffer.Alias
import Iona.Core.Soundness

/-!
Compound composition counterexamples: cracks in Iona's earlier memory model that do not appear in
the isolated micro-calculi, only when two features are composed.

1. **Generics × type-based alias kill** (`generic_structural_kill_dangles`,
   `generic_sound_kill_kills_all`):
   a structural kill on generic types leaves `tvar` kills empty and dangles on instantiation;
   conversely, *any* parametric kill sound under all instantiations must kill every `(tvar 0, tvar 1)`
   pair even when instantiated to `(Int, Int)`.
2. **Opaque module abstraction × type-based alias kill** (`opaque_rep_change_breaks_caller`):
   changing a private field inside a record from flat products to one containing a sum (in
   `Iona.Core.killA`) or a buffer (in `Iona.BufAlias.Kill`) silently flips a caller's unrelated
   `view Int` from alive to killed.
3. **Higher-order `view` closures (unknown capture type) × non-exclusive `edit`**
   (`hof_hidden_capture_dangles`, `hof_type_blind_kill_rejects_unrelated`):
   without exposing capture types, either a resize/pop dangles a `view` capture pointing into the
   buffer, or any sound type-blind kill must kill unrelated `view` closures (breaking
   `vec.retain (fn x -> x != threshold)`).
4. **Early exit (`blk`/`exit`) × references** (`exit_without_ref_kill_dangles`):
   combining `EarlyExit`'s owned-only `XDone` check with `borrow` and `read` lets a block exit
   with a reference to a dropped local.
5. **Traits × `disjoint` and undeclared writes** (`trait_disjoint_mismatch_dangles`,
   `trait_empty_contract_dangles`):
   calling a `disj = true` impl through a `disj = false` trait signature, or calling a writing impl
   through a `W = []` trait signature, gets stuck (`eval = none`) at runtime.
6. **Aliasable `edit` × view referential transparency and commutation**
   (`alias_edit_mutates_live_view`, `alias_edit_breaks_commutation`):
   even on pure `.int` values with no sums or buffers, aliasable `edit` lets a `view` change value
   between two reads and makes two sequentially typed writes fail to commute.

No `sorry`, no custom `axiom`s.
-/

namespace Iona.Audit

/-! ## 1. Generics × type-based alias kill -/

/-- Types extended with generic type variables. -/
inductive GTy where
  | int
  | tvar (id : Nat)
  | prod (a b : GTy)
  | sum (a b : GTy)
  | buf (frozen : Bool) (e : GTy)
  | slice (e : GTy)

/-- Substitute type variables for concrete `BufAlias.Ty` values. -/
def GTy.subst (σ : Nat → BufAlias.Ty) : GTy → BufAlias.Ty
  | .int => .int
  | .tvar id => σ id
  | .prod a b => .prod (a.subst σ) (b.subst σ)
  | .sum a b => .sum (a.subst σ) (b.subst σ)
  | .buf f e => .buf f (e.subst σ)
  | .slice e => .slice (e.subst σ)

/-- Structural subterm relation on `GTy`: stops at `tvar`. -/
inductive GSub : GTy → GTy → Prop where
  | refl (τ : GTy) : GSub τ τ
  | prodL {σ a b : GTy} : GSub σ a → GSub σ (.prod a b)
  | prodR {σ a b : GTy} : GSub σ b → GSub σ (.prod a b)
  | sumL {σ a b : GTy} : GSub σ a → GSub σ (.sum a b)
  | sumR {σ a b : GTy} : GSub σ b → GSub σ (.sum a b)
  | buf {f : Bool} {σ e : GTy} : GSub σ e → GSub σ (.buf f e)
  | slice {σ e : GTy} : GSub σ e → GSub σ (.slice e)

/-- Structural extension of `BufAlias.Kill` to `GTy`: treats `tvar` as having no known interior. -/
inductive KillG : GTy → GTy → Prop where
  | sumL {a b σ : GTy} : GSub σ a → KillG (.sum a b) σ
  | sumR {a b σ : GTy} : GSub σ b → KillG (.sum a b) σ
  | sumNestL {a b σ : GTy} : KillG a σ → KillG (.sum a b) σ
  | sumNestR {a b σ : GTy} : KillG b σ → KillG (.sum a b) σ
  | prodL {a b σ : GTy} : KillG a σ → KillG (.prod a b) σ
  | prodR {a b σ : GTy} : KillG b σ → KillG (.prod a b) σ
  | bufSlice {f : Bool} {e : GTy} : KillG (.buf f e) (.slice e)
  | bufSub {f : Bool} {e σ : GTy} : GSub σ e → KillG (.buf f e) σ
  | bufNest {f : Bool} {e σ : GTy} : KillG e σ → KillG (.buf f e) σ
  | sliceNest {e σ : GTy} : KillG e σ → KillG (.slice e) σ

private def σBuf : Nat → BufAlias.Ty
  | 0 => .buf false .int
  | _ => .int

private def σSum : Nat → BufAlias.Ty
  | 0 => .sum .int .int
  | _ => .int

private def σInt : Nat → BufAlias.Ty := fun _ => .int

private def gBufM : BufAlias.Mem := fun c => if c = 0 then .buf false 1 [.leaf 7] else .leaf 0
private def gBufM' : BufAlias.Mem := fun c => if c = 0 then .buf false 2 [] else .leaf 0
private def gBufRef : BufAlias.Ref := ⟨[0], 0, [.elem 1 0], none, .int⟩
private def gBufEv : BufAlias.Ev := ⟨[1], 0, [], .write, .buf false .int⟩

private def gSumM : BufAlias.Mem := fun c => if c = 0 then .left (.leaf 7) else .leaf 0
private def gSumM' : BufAlias.Mem := fun c => if c = 0 then .right (.leaf 0) else .leaf 0
private def gSumTy : Nat → BufAlias.Ty := fun c => if c = 0 then .sum .int .int else .int
private def gSumRef : BufAlias.Ref := ⟨[0], 0, [.lft], none, .int⟩
private def gSumEv : BufAlias.Ev := ⟨[1], 0, [], .write, .sum .int .int⟩

/-- A structural kill rule on generic types rejects nothing for `(tvar 0, tvar 1)`, yet both the
buffer instantiation (`σBuf`) and sum instantiation (`σSum`) leave a `view (tvar 1)` dangling. -/
theorem generic_structural_kill_dangles :
    ¬ KillG (.tvar 0) (.tvar 1) ∧
    -- Buffer instantiation: `T = Buf[Int], U = Int`
    (GTy.subst σBuf (.tvar 0) = .buf false .int ∧
     GTy.subst σBuf (.tvar 1) = .int ∧
     BufAlias.RefOk BufAlias.exTy BufAlias.exBase gBufM gBufRef ∧
     BufAlias.MemStep BufAlias.exTy gBufM gBufEv gBufM' ∧
     ¬ BufAlias.Valid gBufM' gBufRef ∧
     BufAlias.Kill (GTy.subst σBuf (.tvar 0)) (GTy.subst σBuf (.tvar 1))) ∧
    -- Sum instantiation: `T = Sum Int Int, U = Int`
    (GTy.subst σSum (.tvar 0) = .sum .int .int ∧
     GTy.subst σSum (.tvar 1) = .int ∧
     BufAlias.RefOk gSumTy BufAlias.exBase gSumM gSumRef ∧
     BufAlias.MemStep gSumTy gSumM gSumEv gSumM' ∧
     ¬ BufAlias.Valid gSumM' gSumRef ∧
     BufAlias.Kill (GTy.subst σSum (.tvar 0)) (GTy.subst σSum (.tvar 1))) := by
  refine ⟨(by intro h; cases h), ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩⟩
  · exact ⟨rfl, ⟨.leaf 7, rfl, fun _ _ _ h => by cases h⟩,
      0, by simp [gBufRef], [], rfl, List.nil_prefix⟩
  · refine ⟨.buf false .int, .buf false 1 [.leaf 7], .buf false 2 [], .buf false 2 [],
      rfl, rfl, rfl, ?_, BufAlias.HasTy.buf (fun x hx => by simp at hx),
      by simp [BufAlias.allocs, BufAlias.allocsL], ?_, rfl⟩
    · funext c
      by_cases hc : c = 0 <;> simp [gBufM, gBufM', gBufEv, hc]
    · intro b hb
      simp [BufAlias.allocs, BufAlias.allocsL] at hb
      subst hb
      refine Or.inr (fun c => ?_)
      by_cases hc : c = 0 <;> simp [gBufM, hc, BufAlias.allocs, BufAlias.allocsL]
  · rintro ⟨x, hx, -⟩
    simp [gBufM', gBufRef, BufAlias.get] at hx
  · exact BufAlias.Kill.bufSub (BufAlias.Sub.refl .int)
  · exact ⟨rfl, ⟨.leaf 7, rfl, fun _ _ _ h => by cases h⟩,
      0, by simp [gSumRef], [], rfl, List.nil_prefix⟩
  · refine ⟨.sum .int .int, .left (.leaf 7), .right (.leaf 0), .right (.leaf 0),
      rfl, rfl, rfl, ?_, BufAlias.HasTy.right (BufAlias.HasTy.leaf 0),
      by simp [BufAlias.allocs], by simp [BufAlias.allocs], rfl⟩
    funext c
    by_cases hc : c = 0 <;> simp [gSumM, gSumM', gSumEv, hc]
  · rintro ⟨x, hx, -⟩
    simp [gSumM', gSumRef, BufAlias.get] at hx
  · exact BufAlias.Kill.sumL (BufAlias.Sub.refl .int)

/-- Conversely, *any* parametric kill predicate sound under all instantiations must kill
`(tvar 0, tvar 1)` unconditionally — even though `¬ BufAlias.Kill .int .int`. -/
theorem generic_sound_kill_kills_all (K : GTy → GTy → Prop)
    (hsound : ∀ σ τ₁ τ₂, BufAlias.Kill (GTy.subst σ τ₁) (GTy.subst σ τ₂) → K τ₁ τ₂) :
    K (.tvar 0) (.tvar 1) ∧
    ¬ BufAlias.Kill (GTy.subst σInt (.tvar 0)) (GTy.subst σInt (.tvar 1)) := by
  refine ⟨hsound σBuf (.tvar 0) (.tvar 1) (BufAlias.Kill.bufSub (BufAlias.Sub.refl .int)), ?_⟩
  intro h
  cases h

/-! ## 2. Opaque module abstraction × type-based alias kill -/

/-- Private representation before refactoring: flat record `(Int, Int)`. -/
def repFlat : Iona.Ty := .prod .int .int

/-- Private representation after refactoring: record gains a sum field `(Int, Sum Int Int)`. -/
def repSum : Iona.Ty := .prod .int (.sum .int .int)

/-- Same refactoring in `BufAlias`: flat `(Int, Int)` vs `(Int, Buf[Int])`. -/
def repFlatB : BufAlias.Ty := .prod .int .int
def repBufB : BufAlias.Ty := .prod .int (.buf false .int)

/-- A caller holding `x : view Int` (root 2) alongside `c : edit Cache` (root 1, not disjoint) has
`x` alive when `Cache` is flat and killed (`some .gone`) when `Cache`'s private interior changes
to hold a sum or a buffer. -/
theorem opaque_rep_change_breaks_caller :
    let isAbs : Var → Bool := fun z => decide (z = 1 ∨ z = 2)
    let dis : Var → Var → Bool := fun _ _ => false
    let Γ : Ctx := setC (fun _ => none) 10 (some (.ref .view [⟨2, []⟩] .int))
    killA isAbs dis ⟨1, []⟩ repFlat Γ 10 = Γ 10 ∧
    killA isAbs dis ⟨1, []⟩ repSum Γ 10 = some .gone ∧
    ¬ BufAlias.Kill repFlatB .int ∧
    BufAlias.Kill repBufB .int := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro h
    cases h with
    | prodL hl => cases hl
    | prodR hr => cases hr
  · exact BufAlias.Kill.prodR (BufAlias.Kill.bufSub (BufAlias.Sub.refl .int))

/-! ## 3. Higher-order `view` closures (unknown capture type) × non-exclusive `edit` -/

/-- A HOF receives `a : edit Buf[Int]` (root 1) and a `view` closure whose capture kind is `view`
but whose captured reference type is hidden (represented only as an abstract reference `r`). -/
def hofM : BufAlias.Mem := gBufM
def hofM' : BufAlias.Mem := gBufM'
def hofTy : Nat → BufAlias.Ty := BufAlias.exTy
def hofBase : BufAlias.Base := fun ρ => if ρ = 2 then some (1, []) else some (0, [])

/-- Closure capture aliasing element 0 of `a`. -/
def hofCapAlias : BufAlias.Ref := ⟨[0], 0, [.elem 1 0], none, .int⟩

/-- Closure capture pointing at an unrelated cell 1 (e.g., `threshold` in `vec.retain`). -/
def hofCapUnrelated : BufAlias.Ref := ⟨[2], 1, [], none, .int⟩

/-- Resize/pop event on `a` (root 1). -/
def hofEv : BufAlias.Ev := ⟨[1], 0, [], .write, .buf false .int⟩

/-- If a HOF does not kill a `view` closure on a `Buf[Int]` write, instantiating the capture with
`view Int` into element 0 leaves it dangling at runtime. -/
theorem hof_hidden_capture_dangles :
    BufAlias.RefOk hofTy hofBase hofM hofCapAlias ∧
    BufAlias.MemStep hofTy hofM hofEv hofM' ∧
    ¬ BufAlias.Valid hofM' hofCapAlias ∧
    BufAlias.Killed (fun _ _ => False) hofEv hofCapAlias := by
  refine ⟨⟨rfl, ⟨.leaf 7, rfl, fun _ _ _ h => by cases h⟩,
      0, by simp [hofCapAlias], [], rfl, List.nil_prefix⟩,
    generic_structural_kill_dangles.2.1.2.2.2.1,
    generic_structural_kill_dangles.2.1.2.2.2.2.1,
    ⟨1, by simp [hofEv], 0, by simp [hofCapAlias],
      Or.inr ⟨by omega, fun h => h, BufAlias.Kill.bufSub (BufAlias.Sub.refl .int), trivial⟩⟩⟩

/-- Conversely, *any* HOF kill rule that knows only the closure's capture kind (`view`, not the
captured type) and is sound against aliasing captures must kill `Buf[Int]` writes unconditionally,
which also kills an unrelated capture (like `threshold` in cell 1). -/
theorem hof_type_blind_kill_rejects_unrelated (killViewClo : BufAlias.Ty → Bool)
    (hsound : ∀ w cap, BufAlias.Kill w cap → killViewClo w = true) :
    killViewClo hofEv.ty = true ∧
    BufAlias.RefOk hofTy hofBase hofM hofCapUnrelated ∧
    BufAlias.Valid hofM' hofCapUnrelated := by
  refine ⟨hsound hofEv.ty hofCapAlias.ty (BufAlias.Kill.bufSub (BufAlias.Sub.refl .int)),
    ⟨rfl, ⟨.leaf 0, rfl, fun _ _ _ h => by cases h⟩,
      2, by simp [hofCapUnrelated], [], rfl, List.nil_prefix⟩,
    ⟨.leaf 0, rfl, fun _ _ _ h => by cases h⟩⟩

/-! ## 4. Early exit (`blk`/`exit`) × references -/

namespace ExitRef

/-- Compact compound calculus combining `EarlyExit`'s `blk`/`exit` and owned-only `XDone` check
with `borrow` and `read`, reusing `Iona.Ctx`, `Iona.Store`, `Iona.RefEnv`, and `Iona.resolve`. -/
inductive ERCmd where
  | skip
  | seq (c₁ c₂ : ERCmd)
  | lit (x : Var) (n : Int)
  | borrow (r : Var) (m : Mode) (p : Path)
  | drop (x : Var)
  | read (x r : Var)
  | blk (d : Var) (c : ERCmd)
  | exit

/-- Owned-only done predicate copied from `Iona.Exit.XDone`. -/
def ERDone (d : Var) (Γ : Ctx) : Prop :=
  (∃ τ, Γ d = some (.owned τ)) ∧ ∀ z τ, z ≠ d → Γ z ≠ some (.owned τ)

def ERReaches (Γ' : Ctx) (o : Option Ctx) : Prop := ∀ Γf, o = some Γf → Below Γ' Γf

/-- Evaluator tracking the exit flag, store, and reference environment. -/
def erEval : Store → RefEnv → ERCmd → Option (Store × RefEnv × Bool)
  | σ, R, .skip => some (σ, R, false)
  | σ, R, .seq c₁ c₂ =>
    match erEval σ R c₁ with
    | some (σ', R', false) => erEval σ' R' c₂
    | some (σ', R', true) => some (σ', R', true)
    | none => none
  | σ, R, .lit x n => some (setSlot σ x (some (.int n)), R, false)
  | σ, R, .borrow r m p => some (σ, setR R r (some (m, p)), false)
  | σ, R, .drop x => some (setSlot σ x none, R, false)
  | σ, R, .read x r =>
    match R r with
    | some (_, p) =>
      match resolve σ p with
      | some v => some (setSlot σ x (some v), R, false)
      | none => none
    | none => none
  | σ, R, .blk _ c =>
    match erEval σ R c with
    | some (σ', R', _) => some (σ', R', false)
    | none => none
  | σ, R, .exit => some (σ, R, true)

/-- Typing judgment where `drop` uses `setC Γ x (some .gone)` (as in `EarlyExit.HasX.drop`,
without `consumeVar`'s reference kill) and `blk`/`exit` enforce only `ERDone`. -/
inductive HasER : (Ctx → Prop) → Ctx → ERCmd → Option Ctx → Prop where
  | skip {Ex : Ctx → Prop} {Γ : Ctx} : HasER Ex Γ .skip (some Γ)
  | seq {Ex : Ctx → Prop} {Γ Γ₁ : Ctx} {c₁ c₂ : ERCmd} {o : Option Ctx} :
      HasER Ex Γ c₁ (some Γ₁) → HasER Ex Γ₁ c₂ o → HasER Ex Γ (.seq c₁ c₂) o
  | seqDead {Ex : Ctx → Prop} {Γ : Ctx} {c₁ c₂ : ERCmd} :
      HasER Ex Γ c₁ none → HasER Ex Γ (.seq c₁ c₂) none
  | lit {Ex : Ctx → Prop} {Γ : Ctx} {x : Var} {n : Int} :
      Γ x = none → HasER Ex Γ (.lit x n) (some (setC Γ x (some (.owned .int))))
  | borrow {Ex : Ctx → Prop} {Γ : Ctx} {r : Var} {m : Mode} {p : Path} {τ₀ τ : Ty} :
      Γ r = none → Γ p.root = some (.owned τ₀) → Ty.at τ₀ p.steps = some τ →
      plainS p.steps = true → HasER Ex Γ (.borrow r m p) (some (setC Γ r (some (.ref m [p] τ))))
  | drop {Ex : Ctx → Prop} {Γ : Ctx} {x : Var} {τ : Ty} :
      Γ x = some (.owned τ) → HasER Ex Γ (.drop x) (some (setC Γ x (some .gone)))
  | read {Ex : Ctx → Prop} {Γ : Ctx} {x r : Var} {m : Mode} {P : List Path} {τ : Ty} :
      Γ x = none → Γ r = some (.ref m P τ) → Copyable τ →
      HasER Ex Γ (.read x r) (some (setC Γ x (some (.owned τ))))
  | exit {Ex : Ctx → Prop} {Γ : Ctx} : Ex Γ → HasER Ex Γ .exit none
  | blk {Ex : Ctx → Prop} {Γ Γ' : Ctx} {d : Var} {c : ERCmd} {o : Option Ctx} :
      Γ d = none → HasER (fun Γe => Below Γ' Γe) Γ c o → ERReaches Γ' o → ERDone d Γ' →
      HasER Ex Γ (.blk d c) (some Γ')

/-- Program: inside `blk 0`, allocate local `u = 1` (slot 1), borrow `r = 2` to `u`, drop `u`,
set destination `d = 0`, and `exit`. -/
def leakBody : ERCmd :=
  .seq (.lit 1 7) (.seq (.borrow 2 .view ⟨1, []⟩) (.seq (.drop 1) (.seq (.lit 0 0) .exit)))

def leakProg : ERCmd := .blk 0 leakBody

def leakΓOut : Ctx :=
  setC (setC (setC (fun _ => none) 1 (some .gone)) 2 (some (.ref .view [⟨1, []⟩] .int)))
    0 (some (.owned .int))

/-- Without killing references rooted in dropped locals on `exit`, `leakProg` is accepted by
`HasER` (and satisfies `ERDone`), yet after the block returns, reference `2` points to slot `1`
whose value is `none` (so reading `2` is stuck). -/
theorem exit_without_ref_kill_dangles :
    HasER (fun _ => False) (fun _ => none) leakProg (some leakΓOut) ∧
    ERDone 0 leakΓOut ∧
    ∃ σ' R', erEval (fun _ => none) (fun _ => none) leakProg = some (σ', R', false) ∧
      R' 2 = some (.view, ⟨1, []⟩) ∧
      resolve σ' ⟨1, []⟩ = none ∧
      erEval σ' R' (.read 3 2) = none := by
  have hbody : HasER (fun Γe => Below leakΓOut Γe) (fun _ => none) leakBody none := by
    refine HasER.seq (HasER.lit rfl) ?_
    refine HasER.seq (HasER.borrow (τ₀ := .int) (τ := .int) (by decide) (by decide) rfl rfl) ?_
    refine HasER.seq (HasER.drop (τ := .int) (by decide)) ?_
    refine HasER.seq (HasER.lit (by decide)) ?_
    refine HasER.exit ?_
    refine fun z => Or.inl ?_
    cases z with
    | zero => rfl
    | succ z =>
      cases z with
      | zero => rfl
      | succ z => rfl
  have hdone : ERDone 0 leakΓOut := ⟨⟨.int, by decide⟩, fun z τ hz => by
    unfold leakΓOut
    simp [setC, hz]
    split <;> simp⟩
  have hprog : HasER (fun _ => False) (fun _ => none) leakProg (some leakΓOut) :=
    HasER.blk rfl hbody (fun Γf hf => by cases hf) hdone
  exact ⟨hprog, hdone, _, _, rfl, rfl, rfl, rfl⟩

end ExitRef

/-! ## 5. Traits × `disjoint` and undeclared writes -/

/-- Caller slots: `0` is a sum `inl 5`, `4` is an owned sum `inr 0`; refs `1` (edit whole slot 0)
and `2` (view payload `slot 0.inl`). -/
def trCtx : Ctx :=
  setC (setC (setC (setC (fun _ => none) 0 (some (.owned (.sum .int .int))))
    4 (some (.owned (.sum .int .int))))
    1 (some (.ref .edit [⟨0, []⟩] (.sum .int .int))))
    2 (some (.ref .view [⟨0, [.inl]⟩] .int))

def trσ : Store := fun z =>
  if z = 0 then some (.inl (.int 5)) else if z = 4 then some (.inr (.int 0)) else none

def trR : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨0, []⟩) else if z = 2 then some (.view, ⟨0, [.inl]⟩) else none

/-- Impl body: overwrites `a1` (param 7, root 10) with `xp` (param 9), then reads `a2` (param 8,
root 11) into `out` (5). -/
def trImplBody : Cmd := .seq (.assign 7 9) (.read 5 8)

def trDeclDisj : Decl := ⟨[(⟨10, []⟩, .sum .int .int)], [⟨11, []⟩], true⟩
def trDeclAlias : Decl := ⟨[(⟨10, []⟩, .sum .int .int)], [⟨11, []⟩], false⟩
def trDeclEmpty : Decl := ⟨[], [], false⟩

/-- An impl body that assumes `disj = true` is well-typed under `callRow`, yet calling it through
a trait signature with `disj = false` on aliased `(slot 0, slot 0.inl)` gets stuck (`eval = none`)
reading the overwritten variant's payload. -/
theorem trait_disjoint_mismatch_dangles :
    (∃ Δ', HasCmd
      (callRow (consumeVar trCtx 4) 10 11 (disRel 10 11 true) trDeclDisj.W trDeclDisj.Rd)
      (calleeCtx (consumeVar trCtx 4) 7 8 9 10 11 .edit .view (.sum .int .int) .int (.sum .int .int))
      trImplBody Δ') ∧
    eval trσ trR (.call 7 8 1 2 9 4 5 6 10 11 trDeclAlias trImplBody) = none := by
  refine ⟨⟨_, HasCmd.seq
    (HasCmd.assign (P := [⟨10, []⟩]) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (HasCmd.read (m := .view) (P := [⟨11, []⟩]) (τ := .int)
      (by decide) (by decide) Copyable.int (by decide))⟩, ?_⟩
  rfl

/-- Concrete impl that writes `xp` into `a1` and returns `0` in `out` (5). -/
def trWriteImplBody : Cmd := .seq (.assign 7 9) (.lit 5 0)

/-- If a caller types a trait call against `declEmpty` (`W = []`), the payload reference `2` stays
alive in the caller context so the subsequent `read 6 2` is well-typed — yet executing the concrete
writing impl followed by `read 6 2` gets stuck (`eval = none`). -/
theorem trait_empty_contract_dangles :
    (∃ Δ', HasCmd
      (callRow (consumeVar trCtx 4) 10 11 (disRel 10 11 false)
        [(⟨10, []⟩, .sum .int .int)] [])
      (calleeCtx (consumeVar trCtx 4) 7 8 9 10 11 .edit .view (.sum .int .int) .int (.sum .int .int))
      trWriteImplBody Δ') ∧
    (∃ Γ₁ Γ₂,
      HasCmd closed trCtx
        (.call 7 8 1 2 9 4 5 6 10 11 trDeclEmpty (.seq (.drop 9) (.lit 5 0))) Γ₁ ∧
      Γ₁ 2 = some (.ref .view [⟨0, [.inl]⟩] .int) ∧
      HasCmd closed Γ₁ (.read 3 2) Γ₂) ∧
    eval trσ trR (.seq (.call 7 8 1 2 9 4 5 6 10 11 trDeclEmpty trWriteImplBody) (.read 3 2))
      = none := by
  refine ⟨⟨_, HasCmd.seq
    (HasCmd.assign (P := [⟨10, []⟩]) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (HasCmd.lit (by decide))⟩, ?_, rfl⟩
  have hcall : HasCmd closed trCtx (.call 7 8 1 2 9 4 5 6 10 11 trDeclEmpty (.seq (.drop 9) (.lit 5 0)))
      (setC (killAll closed.kill (callKills 10 [⟨0, []⟩] [⟨0, [.inl]⟩] trDeclEmpty.W)
        (consumeVar trCtx 4)) 6 (some (.owned .int))) := by
    refine HasCmd.call (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 2) (xp := 9) (xa := 4)
      (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := trDeclEmpty)
      (body := .seq (.drop 9) (.lit 5 0))
      (m₁ := .edit) (m₂ := .view) (P₁ := [⟨0, []⟩]) (P₂ := [⟨0, [.inl]⟩])
      (t₁ := .sum .int .int) (t₂ := .int) (t := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun h => absurd h (by decide))
      (HasCmd.seq (HasCmd.drop (τ := .sum .int .int) (by decide)) (HasCmd.lit (by decide)))
      (RetBind.owned (tr := .int) (by decide) ?_ (by decide))
    intro x τ hx
    by_cases h5 : x = 5
    · exact h5
    · exfalso
      rw [setC_ne _ _ h5] at hx
      have h9 : x ≠ 9 := by
        rintro rfl
        simp [consumeVar_self] at hx
      let Γ0 := calleeCtx (consumeVar trCtx 4) 7 8 9 10 11 .edit .view
        (.sum .int .int) .int (.sum .int .int)
      have ho : Γ0 x = some (.owned τ) := by
        change killC ⟨9, []⟩ (setC Γ0 9 (some .gone)) x = some (.owned τ) at hx
        unfold killC at hx
        rw [setC_ne _ _ h9] at hx
        cases h0 : Γ0 x with
        | none => rw [h0] at hx; cases hx
        | some en =>
          cases en with
          | owned t => rw [h0] at hx; exact hx
          | ref m ps t => rw [h0] at hx; dsimp only at hx; split at hx <;> simp at hx
          | gone => rw [h0] at hx; cases hx
      dsimp only [Γ0] at ho
      unfold calleeCtx at ho
      by_cases h7 : x = 7
      · simp [h7] at ho
      by_cases h8 : x = 8
      · simp [h8] at ho
      by_cases h10 : x = 10 ∨ x = 11
      · simp [h7, h8, h9, h10] at ho
      simp [h7, h8, h9, h10] at ho
      cases hc : consumeVar trCtx 4 x <;> rw [hc] at ho <;> cases ho
  exact ⟨_, _, hcall, by decide,
    HasCmd.read (m := .view) (P := [⟨0, [.inl]⟩]) (τ := .int)
      (by decide) (by decide) Copyable.int (by decide)⟩

/-! ## 6. Aliasable `edit` × view referential transparency and commutation -/

/-- Pure `.int` context (no sums, no buffers): slot 0 holds 5, slot 4 holds 99; `a` (1) is an edit
reference and `b` (2) is a view reference, both aliasing slot 0. -/
def aeCtx : Ctx :=
  setC (setC (setC (setC (fun _ => none) 0 (some (.owned .int)))
    4 (some (.owned .int)))
    1 (some (.ref .edit [⟨0, []⟩] .int)))
    2 (some (.ref .view [⟨0, []⟩] .int))

def aeσ : Store := fun z =>
  if z = 0 then some (.int 5) else if z = 4 then some (.int 99) else none

def aeR : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨0, []⟩) else if z = 2 then some (.view, ⟨0, []⟩) else none

/-- Read `b` (8) into `v1` (12), write `xp` (9) through `a` (7), read `b` (8) into `v2` (13),
return 0 in `out` (5). -/
def aeBody : Cmd :=
  .seq (.read 12 8) (.seq (.assign 7 9) (.seq (.read 13 8) (.lit 5 0)))

def aeDecl : Decl := ⟨[(⟨10, []⟩, .int)], [⟨11, []⟩], false⟩

/-- Even with pure `.int` values (no sums or buffers), a well-typed callee with `a : edit Int`,
`b : view Int`, and `disj = false` observes `b` changing from `5` to `99` across the write to `a`. -/
theorem alias_edit_mutates_live_view :
    (∃ Δ', HasCmd
      (callRow (consumeVar aeCtx 4) 10 11 (disRel 10 11 false) aeDecl.W aeDecl.Rd)
      (calleeCtx (consumeVar aeCtx 4) 7 8 9 10 11 .edit .view .int .int .int)
      aeBody Δ') ∧
    ∃ σ' R',
      eval aeσ aeR (.call 7 8 1 2 9 4 5 6 10 11 aeDecl aeBody) = some (σ', R') ∧
      σ' 12 = some (.int 5) ∧
      σ' 13 = some (.int 99) ∧
      σ' 12 ≠ σ' 13 := by
  refine ⟨⟨_, HasCmd.seq
    (HasCmd.read (m := .view) (P := [⟨11, []⟩]) (τ := .int)
      (by decide) (by decide) Copyable.int (by decide))
    (HasCmd.seq
      (HasCmd.assign (P := [⟨10, []⟩]) (τ := .int)
        (by decide) (by decide) (by decide) (by decide))
      (HasCmd.seq
        (HasCmd.read (m := .view) (P := [⟨11, []⟩]) (τ := .int)
          (by decide) (by decide) Copyable.int (by decide))
        (HasCmd.lit (by decide))))⟩, ?_⟩
  refine ⟨_, _, rfl, rfl, rfl, by decide⟩

/-- Two `edit Int` references aliasing slot 0, with owned ints 1 (value 1) and 2 (value 2). -/
def cmCtx : Ctx :=
  setC (setC (setC (setC (setC (fun _ => none) 0 (some (.owned .int)))
    3 (some (.owned .int)))
    4 (some (.owned .int)))
    1 (some (.ref .edit [⟨0, []⟩] .int)))
    2 (some (.ref .edit [⟨0, []⟩] .int))

def cmσ : Store := fun z =>
  if z = 0 then some (.int 0)
  else if z = 3 then some (.int 1)
  else if z = 4 then some (.int 2)
  else none

def cmR : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨0, []⟩) else if z = 2 then some (.edit, ⟨0, []⟩) else none

/-- Two well-typed writes `assign a 3` and `assign b 4` under `disj = false` evaluate to different
final stores depending on order when `a` and `b` alias root `0` (`Val.int 2 ≠ Val.int 1`). -/
theorem alias_edit_breaks_commutation :
    (∃ Γ₁, HasCmd closed cmCtx (.seq (.assign 1 3) (.assign 2 4)) Γ₁) ∧
    (∃ Γ₂, HasCmd closed cmCtx (.seq (.assign 2 4) (.assign 1 3)) Γ₂) ∧
    ∃ σ₁ R₁ σ₂ R₂,
      eval cmσ cmR (.seq (.assign 1 3) (.assign 2 4)) = some (σ₁, R₁) ∧
      eval cmσ cmR (.seq (.assign 2 4) (.assign 1 3)) = some (σ₂, R₂) ∧
      σ₁ 0 = some (.int 2) ∧
      σ₂ 0 = some (.int 1) ∧
      σ₁ 0 ≠ σ₂ 0 := by
  refine ⟨⟨_, HasCmd.seq
    (HasCmd.assign (P := [⟨0, []⟩]) (τ := .int) (by decide) (by decide) (by decide) (by decide))
    (HasCmd.assign (P := [⟨0, []⟩]) (τ := .int) (by decide) (by decide) (by decide) (by decide))⟩,
    ⟨_, HasCmd.seq
    (HasCmd.assign (P := [⟨0, []⟩]) (τ := .int) (by decide) (by decide) (by decide) (by decide))
    (HasCmd.assign (P := [⟨0, []⟩]) (τ := .int) (by decide) (by decide) (by decide) (by decide))⟩,
    _, _, _, _, rfl, rfl, rfl, rfl, by decide⟩

end Iona.Audit
