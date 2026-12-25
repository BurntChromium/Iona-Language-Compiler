import Iona.Store

/-!
First-order core of Iona: commands over owned values and second-class references, with
static invalidation of references and the soundness theorem (proof obligation P0b).
-/

namespace Iona

inductive Mode where
  | view
  | edit
  deriving DecidableEq, Repr

inductive Entry where
  | owned (τ : Ty)
  | ref (m : Mode) (p : Path) (τ : Ty)
  | gone
  deriving DecidableEq, Repr

abbrev Ctx := Var → Option Entry
abbrev RefEnv := Var → Option (Mode × Path)

inductive Cmd where
  | skip
  | seq (c₁ c₂ : Cmd)
  | lit (x : Var) (n : Int)
  | move (x y : Var)
  | copy (x y : Var)
  | pair (x a b : Var)
  | inl (x a : Var) (t : Ty)
  | inr (x b : Var) (s : Ty)
  | unpair (a b x : Var)
  | case (x y : Var) (c₁ c₂ : Cmd)
  | borrow (r : Var) (m : Mode) (p : Path)
  | read (x r : Var)
  | assign (r y : Var)
  | drop (x : Var)
  | matchRef (r y : Var) (c₁ c₂ : Cmd)

inductive Copyable : Ty → Prop where
  | int : Copyable .int
  | prod {a b : Ty} : Copyable a → Copyable b → Copyable (.prod a b)
  | sum {a b : Ty} : Copyable a → Copyable b → Copyable (.sum a b)

/-- Boolean prefix test on step lists. -/
def stepsPre : List Step → List Step → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: s, y :: t => decide (x = y) && stepsPre s t

theorem stepsPre_iff : ∀ (s t : List Step), stepsPre s t = true ↔ ∃ r, t = s ++ r
  | [], t => by simp [stepsPre]
  | x :: s, [] => by simp [stepsPre]
  | x :: s, y :: t => by
    simp only [stepsPre, Bool.and_eq_true, decide_eq_true_eq, stepsPre_iff s t]
    constructor
    · rintro ⟨rfl, r, rfl⟩
      exact ⟨r, rfl⟩
    · rintro ⟨r, h⟩
      simp only [List.cons.injEq, List.cons_append] at h
      exact ⟨h.1.symm, r, h.2⟩

/-- Boolean form of `Path.Prefix`. -/
def pref (p q : Path) : Bool := decide (p.root = q.root) && stepsPre p.steps q.steps

theorem pref_iff (p q : Path) : pref p q = true ↔ Path.Prefix p q := by
  simp [pref, Path.Prefix, stepsPre_iff]

/-- Boolean form of `Path.StrictPrefix`. -/
def strictB (p q : Path) : Bool := pref p q && decide (p.steps.length < q.steps.length)

theorem strictB_iff (p q : Path) : strictB p q = true ↔ Path.StrictPrefix p q := by
  simp [strictB, Path.StrictPrefix, pref_iff]

/-- Boolean form of `Path.Comparable`. -/
def compB (p q : Path) : Bool := pref p q || pref q p

theorem compB_iff (p q : Path) : compB p q = true ↔ Path.Comparable p q := by
  simp [compB, Path.Comparable, pref_iff]

/-- A step list made only of product projections. -/
def plainS : List Step → Bool
  | [] => true
  | .fst :: s => plainS s
  | .snd :: s => plainS s
  | _ :: _ => false

/-- The path of a payload: the scrutinee's path extended by one variant step. -/
def Path.ext (p : Path) (s : Step) : Path := ⟨p.root, p.steps ++ [s]⟩

/-- A context binds each variable to an owned value, a reference, or nothing. -/
def setC (Γ : Ctx) (x : Var) (e : Option Entry) : Ctx := fun z => if z = x then e else Γ z

/-- Static invalidation for a write at `p`: references strictly inside `p` die. -/
def killW (p : Path) (Γ : Ctx) : Ctx := fun z =>
  match Γ z with
  | some (.ref _ q _) => if strictB p q then some .gone else Γ z
  | _ => Γ z

/-- Static invalidation for a consume at `p`: references comparable with `p` die. -/
def killC (p : Path) (Γ : Ctx) : Ctx := fun z =>
  match Γ z with
  | some (.ref _ q _) => if compB p q then some .gone else Γ z
  | _ => Γ z

/-- Consume the owner in variable `y`, killing every reference into it. -/
def consumeVar (Γ : Ctx) (y : Var) : Ctx := killC ⟨y, []⟩ (setC Γ y (some .gone))

/-- The store typing induced by a context: exactly the owned variables. -/
def storeTyOf (Γ : Ctx) : StoreTy := fun z =>
  match Γ z with
  | some (.owned τ) => some τ
  | _ => none

/-- Update the runtime reference environment at one variable. -/
def setR (R : RefEnv) (x : Var) (e : Option (Mode × Path)) : RefEnv :=
  fun z => if z = x then e else R z

theorem setC_self (Γ : Ctx) (x : Var) (e : Option Entry) : setC Γ x e x = e := by
  simp [setC]

theorem setC_ne (Γ : Ctx) {x z : Var} (e : Option Entry) (h : z ≠ x) :
    setC Γ x e z = Γ z := by
  simp [setC, h]

theorem killC_nonref (p : Path) (Γ : Ctx) (z : Var)
    (h : ∀ m q τ, Γ z ≠ some (.ref m q τ)) : killC p Γ z = Γ z := by
  unfold killC
  cases hz : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m q τ => exact absurd hz (h m q τ)

theorem killW_nonref (p : Path) (Γ : Ctx) (z : Var)
    (h : ∀ m q τ, Γ z ≠ some (.ref m q τ)) : killW p Γ z = Γ z := by
  unfold killW
  cases hz : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m q τ => exact absurd hz (h m q τ)

theorem storeTyOf_killC (p : Path) (Γ : Ctx) : storeTyOf (killC p Γ) = storeTyOf Γ := by
  funext z
  unfold storeTyOf killC
  cases hz : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m q τ => by_cases hc : compB p q = true <;> simp [hc]

theorem storeTyOf_killW (p : Path) (Γ : Ctx) : storeTyOf (killW p Γ) = storeTyOf Γ := by
  funext z
  unfold storeTyOf killW
  cases hz : Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m q τ => by_cases hc : strictB p q = true <;> simp [hc]

theorem killC_or (p : Path) (Γ : Ctx) (z : Var) :
    killC p Γ z = Γ z ∨ killC p Γ z = some .gone := by
  unfold killC
  cases hz : Γ z with
  | none => left; rfl
  | some e =>
    cases e with
    | owned τ => left; rfl
    | gone => left; rfl
    | ref m q τ => by_cases hc : compB p q = true <;> simp [hc]

theorem consumeVar_ne_eq (Γ : Ctx) (y z : Var) (h : z ≠ y) :
    consumeVar Γ y z = killC ⟨y, []⟩ Γ z := by
  unfold consumeVar killC
  rw [setC_ne _ _ h]

theorem consumeVar_ne_or (Γ : Ctx) (y z : Var) (h : z ≠ y) :
    consumeVar Γ y z = Γ z ∨ consumeVar Γ y z = some .gone := by
  rw [consumeVar_ne_eq _ _ _ h]
  exact killC_or _ _ _

theorem consumeVar_self (Γ : Ctx) (y : Var) : consumeVar Γ y y = some .gone := by
  unfold consumeVar killC
  simp [setC_self]

theorem consumeVar_of_nonref (Γ : Ctx) (y x : Var) (h : x ≠ y)
    (hx : ∀ m q τ, Γ x ≠ some (.ref m q τ)) : consumeVar Γ y x = Γ x := by
  rw [consumeVar_ne_eq _ _ _ h]
  exact killC_nonref _ _ _ hx

theorem consumeVar_ref (Γ : Ctx) (y z : Var) (m : Mode) (q : Path) (τ : Ty) (h : z ≠ y)
    (hz : Γ z = some (.ref m q τ)) :
    consumeVar Γ y z = if compB ⟨y, []⟩ q = true then some .gone else some (.ref m q τ) := by
  rw [consumeVar_ne_eq _ _ _ h]
  unfold killC
  simp [hz]

theorem storeTyOf_consumeVar_ne (Γ : Ctx) (y z : Var) (h : z ≠ y) :
    storeTyOf (consumeVar Γ y) z = storeTyOf Γ z := by
  have h1 : storeTyOf (consumeVar Γ y) = storeTyOf (setC Γ y (some .gone)) :=
    storeTyOf_killC _ _
  rw [h1]
  simp [storeTyOf, setC, h]

theorem storeTyOf_consumeVar_self (Γ : Ctx) (y : Var) :
    storeTyOf (consumeVar Γ y) y = none := by
  simp [storeTyOf, consumeVar_self]

theorem pathTy_congr {T T' : StoreTy} {q : Path} (h : T q.root = T' q.root) :
    pathTy T q = pathTy T' q := by
  unfold pathTy
  rw [h]

/-- Runtime invariant: the store holds exactly the owned values of the context, with
the right types, and every live reference resolves at its recorded path. -/
def Inv (Γ : Ctx) (σ : Store) (R : RefEnv) : Prop :=
  WellTyped (storeTyOf Γ) σ ∧
  (∀ x, Γ x = none → σ x = none ∧ R x = none) ∧
  (∀ x, Γ x = some .gone → σ x = none) ∧
  (∀ x m q τ, Γ x = some (.ref m q τ) →
    σ x = none ∧ R x = some (m, q) ∧ pathTy (storeTyOf Γ) q = some τ ∧
    (∃ u, resolve σ q = some u) ∧ ∃ τ₀, Γ q.root = some (.owned τ₀))

theorem setSlot_ne (σ : Store) (x z : Var) (o : Option Val) (h : z ≠ x) :
    setSlot σ x o z = σ z := by
  simp [setSlot, h]

theorem resolve_setSlot_ne (σ : Store) (x : Var) (o : Option Val) (q : Path) (h : q.root ≠ x) :
    resolve (setSlot σ x o) q = resolve σ q := by
  unfold resolve
  rw [setSlot_ne _ _ _ _ h]

theorem inv_owned {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var} {τ : Ty}
    (h : Inv Γ σ R) (hx : Γ x = some (.owned τ)) : ∃ v, σ x = some v ∧ HasTy v τ := by
  obtain ⟨hwt, -, -, -⟩ := h
  have h3 : storeTyOf Γ x = some τ := by simp [storeTyOf, hx]
  rcases hwt x with ⟨h1, h2⟩ | ⟨v, τ', hv, hτ', hty⟩
  · rw [h3] at h2
    simp at h2
  · rw [h3] at hτ'
    obtain rfl := Option.some.inj hτ'
    exact ⟨v, hv, hty⟩

theorem inv_consume {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var} {τ : Ty}
    (h : Inv Γ σ R) (_hy : Γ y = some (.owned τ)) :
    Inv (consumeVar Γ y) (setSlot σ y none) R := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = y
    · rw [hz]
      left
      exact ⟨by simp [setSlot], by rw [storeTyOf_consumeVar_self]⟩
    · rw [storeTyOf_consumeVar_ne _ _ _ hz, setSlot_ne _ _ _ _ hz]
      exact hwt z
  · intro z hz0
    by_cases hz : z = y
    · rw [hz, consumeVar_self] at hz0
      cases hz0
    · rcases consumeVar_ne_or Γ y z hz with h1 | h1
      · rw [setSlot_ne _ _ _ _ hz]
        exact hnone z (h1.symm.trans hz0)
      · rw [h1] at hz0
        cases hz0
  · intro z hz0
    by_cases hz : z = y
    · rw [hz]
      simp [setSlot]
    · rw [setSlot_ne _ _ _ _ hz]
      by_cases hr : ∃ m q τ, Γ z = some (.ref m q τ)
      · obtain ⟨m, q, τ', hq⟩ := hr
        exact (href z m q τ' hq).1
      · have hnr : ∀ m q τ', Γ z ≠ some (.ref m q τ') := fun m q τ' e => hr ⟨m, q, τ', e⟩
        rw [consumeVar_of_nonref Γ y z hz hnr] at hz0
        exact hgone z hz0
  · intro z m q τq hz0
    have hzy : z ≠ y := by
      intro e
      rw [e, consumeVar_self] at hz0
      cases hz0
    have hΓz : Γ z = some (.ref m q τq) := by
      rcases consumeVar_ne_or Γ y z hzy with h1 | h1
      · exact h1.symm.trans hz0
      · rw [h1] at hz0
        cases hz0
    have hnc : ¬ compB ⟨y, []⟩ q = true := by
      intro hc
      rw [consumeVar_ref Γ y z m q τq hzy hΓz, if_pos hc] at hz0
      cases hz0
    have hcomp : ¬ Path.Comparable ⟨y, []⟩ q := fun hc => hnc ((compB_iff _ _).mpr hc)
    obtain ⟨h1, h2, h3, h4, h5⟩ := href z m q τq hΓz
    have hne : q.root ≠ y := fun e => hcomp (Or.inl ⟨e.symm, q.steps, by simp⟩)
    refine ⟨by rw [setSlot_ne _ _ _ _ hzy]; exact h1, h2, ?_, ?_, ?_⟩
    · exact (pathTy_congr (storeTyOf_consumeVar_ne Γ y q.root hne)).trans h3
    · obtain ⟨u, hu⟩ := h4
      exact ⟨u, by rw [resolve_setSlot_ne _ _ _ _ hne]; exact hu⟩
    · obtain ⟨τ₀, hτ₀⟩ := h5
      refine ⟨τ₀, ?_⟩
      rw [consumeVar_of_nonref Γ y q.root hne
        (by intro m' q' τ' e; rw [hτ₀] at e; cases e)]
      exact hτ₀

theorem killW_or (p : Path) (Γ : Ctx) (z : Var) :
    killW p Γ z = Γ z ∨ killW p Γ z = some .gone := by
  unfold killW
  cases hz : Γ z with
  | none => left; rfl
  | some e =>
    cases e with
    | owned τ => left; rfl
    | gone => left; rfl
    | ref m q τ => by_cases hc : strictB p q = true <;> simp [hc]

theorem storeTy_setC_ref (Γ : Ctx) (r : Var) (m : Mode) (p : Path) (τ : Ty) (hr : Γ r = none) :
    storeTyOf (setC Γ r (some (.ref m p τ))) = storeTyOf Γ := by
  funext z
  by_cases hz : z = r
  · rw [hz]; simp [storeTyOf, setC, hr]
  · simp [storeTyOf, setC, hz]

theorem setR_self (R : RefEnv) (x : Var) (e : Option (Mode × Path)) : setR R x e x = e := by
  simp [setR]

theorem setR_ne (R : RefEnv) (x z : Var) (e : Option (Mode × Path)) (h : z ≠ x) :
    setR R x e z = R z := by
  simp [setR, h]

theorem get_plain (s : List Step) : ∀ (v : Val) (τ τ' : Ty),
    HasTy v τ → plainS s = true → Ty.at τ s = some τ' → ∃ u, v.get s = some u := by
  induction s with
  | nil => intro v τ τ' hv _ _; exact ⟨v, get_nil_of_ne_hole hv.ne_hole⟩
  | cons x s ih =>
    intro v τ τ' hv hp hat
    cases x with
    | fst =>
      cases hv with
      | pair ha hb => exact ih _ _ _ ha hp hat
      | int => simp [Ty.at] at hat
      | inl => simp [Ty.at] at hat
      | inr => simp [Ty.at] at hat
    | snd =>
      cases hv with
      | pair ha hb => exact ih _ _ _ hb hp hat
      | int => simp [Ty.at] at hat
      | inl => simp [Ty.at] at hat
      | inr => simp [Ty.at] at hat
    | inl => simp [plainS] at hp
    | inr => simp [plainS] at hp

theorem set_exists (s : List Step) : ∀ (v w u : Val), v.get s = some u → ∃ v', v.set s w = some v' := by
  induction s with
  | nil =>
    intro v w u h
    cases v with
    | hole => simp [Val.get] at h
    | _ => exact ⟨w, rfl⟩
  | cons x s ih =>
    intro v w u h
    cases v with
    | hole => simp [Val.get] at h
    | int n => cases x <;> simp [Val.get] at h
    | pair a b =>
      cases x with
      | fst =>
        have h' : a.get s = some u := h
        obtain ⟨a', ha'⟩ := ih a w u h'
        exact ⟨.pair a' b, by simp [Val.set, ha']⟩
      | snd =>
        have h' : b.get s = some u := h
        obtain ⟨b', hb'⟩ := ih b w u h'
        exact ⟨.pair a b', by simp [Val.set, hb']⟩
      | inl => simp [Val.get] at h
      | inr => simp [Val.get] at h
    | inl a =>
      cases x with
      | inl =>
        have h' : a.get s = some u := h
        obtain ⟨a', ha'⟩ := ih a w u h'
        exact ⟨.inl a', by simp [Val.set, ha']⟩
      | _ => simp [Val.get] at h
    | inr b =>
      cases x with
      | inr =>
        have h' : b.get s = some u := h
        obtain ⟨b', hb'⟩ := ih b w u h'
        exact ⟨.inr b', by simp [Val.set, hb']⟩
      | _ => simp [Val.get] at h

theorem write_exists {σ : Store} {p : Path} {u : Val} (v : Val) (h : resolve σ p = some u) :
    ∃ σ', write σ p v = some σ' := by
  unfold resolve at h
  cases hR : σ p.root with
  | none => simp [hR] at h
  | some R =>
    simp only [hR] at h
    obtain ⟨R', hR'⟩ := set_exists p.steps R v u h
    exact ⟨setSlot σ p.root (some R'), by simp [write, hR, hR']⟩

theorem write_slot {σ σ' : Store} {p : Path} {v : Val} (hw : write σ p v = some σ')
    (z : Var) (hz : z ≠ p.root) : σ' z = σ z := by
  unfold write at hw
  cases h1 : σ p.root with
  | none => simp [h1] at hw
  | some R =>
    cases h2 : R.set p.steps v with
    | none => simp [h1, h2] at hw
    | some R' =>
      simp only [h1, h2, Option.some.injEq] at hw
      subst hw
      simp [setSlot, hz]

theorem prefix_of_not_strict {p q : Path} (h1 : Path.Prefix p q) (h2 : ¬ Path.StrictPrefix p q) :
    Path.Prefix q p := by
  obtain ⟨hr, t, ht⟩ := h1
  have hl : t.length = 0 := by
    cases hn : t.length with
    | zero => rfl
    | succ k =>
      exact (h2 ⟨⟨hr, t, ht⟩, by rw [ht, List.length_append]; omega⟩).elim
  have ht0 : t = [] := List.length_eq_zero_iff.mp hl
  subst ht0
  exact ⟨hr.symm, [], by simp [ht]⟩

theorem inv_bind {Γ : Ctx} {σ : Store} {R : RefEnv} {x : Var} {τ : Ty} {v : Val}
    (h : Inv Γ σ R) (hx : Γ x = none) (hv : HasTy v τ) :
    Inv (setC Γ x (some (.owned τ))) (setSlot σ x (some v)) R := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  have hTy : ∀ z, z ≠ x → storeTyOf (setC Γ x (some (.owned τ))) z = storeTyOf Γ z := by
    intro z hz
    simp [storeTyOf, setC, hz]
  have hTyx : storeTyOf (setC Γ x (some (.owned τ))) x = some τ := by
    simp [storeTyOf, setC_self]
  have hroot : ∀ q : Path, (∃ τ₀, Γ q.root = some (.owned τ₀)) → q.root ≠ x := by
    rintro q ⟨τ₀, hq⟩ e
    rw [e, hx] at hq
    cases hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = x
    · rw [hz]
      right
      exact ⟨v, τ, by simp [setSlot], hTyx, hv⟩
    · rw [hTy z hz, setSlot_ne _ _ _ _ hz]
      exact hwt z
  · intro z hz0
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      rw [setSlot_ne _ _ _ _ hz]
      exact hnone z hz0
  · intro z hz0
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      rw [setSlot_ne _ _ _ _ hz]
      exact hgone z hz0
  · intro z m q τq hz0
    by_cases hz : z = x
    · exfalso
      rw [hz, setC_self] at hz0
      cases hz0
    · rw [setC_ne _ _ hz] at hz0
      obtain ⟨h1, h2, h3, h4, h5⟩ := href z m q τq hz0
      have hne : q.root ≠ x := hroot q h5
      refine ⟨by rw [setSlot_ne _ _ _ _ hz]; exact h1, h2, ?_, ?_, ?_⟩
      · exact (pathTy_congr (hTy q.root hne)).trans h3
      · obtain ⟨u, hu⟩ := h4
        exact ⟨u, by rw [resolve_setSlot_ne _ _ _ _ hne]; exact hu⟩
      · obtain ⟨τ₀, hτ₀⟩ := h5
        exact ⟨τ₀, by rw [setC_ne _ _ hne]; exact hτ₀⟩

theorem resolve_ext (σ : Store) (p : Path) (s : Step) :
    resolve σ (p.ext s) = (resolve σ p).bind (fun v => v.get [s]) := by
  have hroot : (p.ext s).root = p.root := rfl
  have hsteps : (p.ext s).steps = p.steps ++ [s] := rfl
  unfold resolve
  rw [hroot, hsteps]
  cases hσ : σ p.root with
  | none => rfl
  | some R => exact get_append p.steps [s] R

theorem resolve_ext_inl {σ : Store} {p : Path} {w : Val} {a : Ty}
    (h : resolve σ p = some (.inl w)) (hw : HasTy w a) :
    resolve σ (p.ext .inl) = some w := by
  rw [resolve_ext, h]
  exact get_nil_of_ne_hole hw.ne_hole

theorem pathTy_ext (T : StoreTy) (p : Path) (s : Step) :
    pathTy T (p.ext s) = (pathTy T p).bind (fun τ => Ty.at τ [s]) := by
  have hroot : (p.ext s).root = p.root := rfl
  have hsteps : (p.ext s).steps = p.steps ++ [s] := rfl
  unfold pathTy
  rw [hroot, hsteps]
  cases hT : T p.root with
  | none => rfl
  | some τR => exact Ty.at_append p.steps [s] τR

theorem pathTy_ext_inl {T : StoreTy} {p : Path} {a b : Ty}
    (h : pathTy T p = some (.sum a b)) : pathTy T (p.ext .inl) = some a := by
  rw [pathTy_ext, h]
  simp [Ty.at]

theorem pathTy_ext_inr {T : StoreTy} {p : Path} {a b : Ty}
    (h : pathTy T p = some (.sum a b)) : pathTy T (p.ext .inr) = some b := by
  rw [pathTy_ext, h]
  simp [Ty.at]

theorem resolve_ext_inr {σ : Store} {p : Path} {w : Val} {b : Ty}
    (h : resolve σ p = some (.inr w)) (hw : HasTy w b) :
    resolve σ (p.ext .inr) = some w := by
  rw [resolve_ext, h]
  exact get_nil_of_ne_hole hw.ne_hole

theorem hasTy_sum_cases {v : Val} {a b : Ty} (h : HasTy v (.sum a b)) :
    (∃ w, v = .inl w ∧ HasTy w a) ∨ (∃ w, v = .inr w ∧ HasTy w b) := by
  cases h with
  | inl hw => exact Or.inl ⟨_, rfl, hw⟩
  | inr hw => exact Or.inr ⟨_, rfl, hw⟩

theorem ne_of_some_none {Γ : Ctx} {z x : Var} {e : Entry} (hz : Γ z = some e)
    (hx : Γ x = none) : z ≠ x := by
  intro h
  rw [h, hx] at hz
  cases hz

theorem consumeVar_or (Γ : Ctx) (y z : Var) :
    consumeVar Γ y z = Γ z ∨ consumeVar Γ y z = some .gone := by
  by_cases h : z = y
  · rw [h]
    right
    exact consumeVar_self Γ y
  · exact consumeVar_ne_or Γ y z h

/-- A context entry that changes only to a non-owned entry stays non-owned. -/
theorem keeps_of_or {Δ Δ' : Ctx} {z : Var} {e : Entry}
    (h : Δ' z = Δ z ∨ Δ' z = some .gone) (hΔ : Δ z = some e) (hn : ∀ τ, e ≠ .owned τ) :
    ∃ e', Δ' z = some e' ∧ ∀ τ, e' ≠ .owned τ := by
  rcases h with h | h
  · exact ⟨e, h.trans hΔ, hn⟩
  · exact ⟨.gone, h, fun τ e' => by cases e'⟩

theorem consumeVar_keeps (Γ : Ctx) (y z : Var) {e : Entry} (hz : Γ z = some e)
    (hn : ∀ τ, e ≠ .owned τ) : ∃ e', consumeVar Γ y z = some e' ∧ ∀ τ, e' ≠ .owned τ :=
  keeps_of_or (consumeVar_or Γ y z) hz hn

/-- Binding a reference to a valid path under a fresh name: the payload-reference
analogue of `inv_borrow`, with the path's resolution and static type given. -/
theorem inv_bindRef {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var} {m : Mode} {q : Path}
    {τ : Ty} (h : Inv Γ σ R) (hy : Γ y = none) (hq : ∃ τ₀, Γ q.root = some (.owned τ₀))
    (hpt : pathTy (storeTyOf Γ) q = some τ) (hres : ∃ u, resolve σ q = some u) :
    Inv (setC Γ y (some (.ref m q τ))) σ (setR R y (some (m, q))) := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  have hST := storeTy_setC_ref Γ y m q τ hy
  obtain ⟨τ₀, hτ₀⟩ := hq
  have hyr : q.root ≠ y := by
    intro e
    rw [e, hy] at hτ₀
    cases hτ₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hST]
    exact hwt
  · intro z hz0
    have hz : z ≠ y := by
      intro e
      rw [e, setC_self] at hz0
      cases hz0
    rw [setC_ne _ _ hz] at hz0
    rw [setR_ne _ _ _ _ hz]
    exact hnone z hz0
  · intro z hz0
    have hz : z ≠ y := by
      intro e
      rw [e, setC_self] at hz0
      cases hz0
    rw [setC_ne _ _ hz] at hz0
    exact hgone z hz0
  · intro z m' q' τq hz0
    by_cases hz : z = y
    · rw [hz, setC_self] at hz0
      simp only [Option.some.injEq, Entry.ref.injEq] at hz0
      obtain ⟨rfl, rfl, rfl⟩ := hz0
      refine ⟨by rw [hz]; exact (hnone y hy).1, by rw [hz, setR_self], ?_, hres, τ₀, ?_⟩
      · rw [hST]
        exact hpt
      · rw [setC_ne _ _ hyr]
        exact hτ₀
    · rw [setC_ne _ _ hz] at hz0
      obtain ⟨h1, h2, h3, h4, h5⟩ := href z m' q' τq hz0
      have hne : q'.root ≠ y := by
        obtain ⟨τ₁, hτ₁⟩ := h5
        intro e
        rw [e, hy] at hτ₁
        cases hτ₁
      refine ⟨h1, by rw [setR_ne _ _ _ _ hz]; exact h2, ?_, h4, ?_⟩
      · rw [hST]
        exact h3
      · obtain ⟨τ₁, hτ₁⟩ := h5
        exact ⟨τ₁, by rw [setC_ne _ _ hne]; exact hτ₁⟩

/-- Ending a reference's scope: setting a non-owned entry to gone keeps the invariant,
since the store has no value there. -/
theorem inv_end {Γ : Ctx} {σ : Store} {R : RefEnv} {y : Var}
    (h : Inv Γ σ R) (hy : ∀ τ, Γ y ≠ some (.owned τ)) :
    Inv (setC Γ y (some .gone)) σ R := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  have hσy : σ y = none := by
    cases hΓy : Γ y with
    | none => exact (hnone y hΓy).1
    | some e =>
      cases e with
      | owned τ => exact absurd hΓy (hy τ)
      | ref m q τ => exact (href y m q τ hΓy).1
      | gone => exact hgone y hΓy
  have hTy : ∀ z, z ≠ y → storeTyOf (setC Γ y (some .gone)) z = storeTyOf Γ z := by
    intro z hz
    simp [storeTyOf, setC, hz]
  have hTyy : storeTyOf (setC Γ y (some .gone)) y = none := by
    simp [storeTyOf, setC_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z = y
    · subst hz
      left
      exact ⟨hσy, hTyy⟩
    · rw [hTy z hz]
      exact hwt z
  · intro x hx
    by_cases hxy : x = y
    · subst hxy
      rw [setC_self] at hx
      cases hx
    · rw [setC_ne _ _ hxy] at hx
      exact hnone x hx
  · intro x hx
    by_cases hxy : x = y
    · subst hxy
      exact hσy
    · rw [setC_ne _ _ hxy] at hx
      exact hgone x hx
  · intro x m q τ hx
    by_cases hxy : x = y
    · subst hxy
      rw [setC_self] at hx
      cases hx
    · rw [setC_ne _ _ hxy] at hx
      obtain ⟨h1, h2, h3, h4, h5⟩ := href x m q τ hx
      obtain ⟨τ₀, hτ₀⟩ := h5
      have hne : q.root ≠ y := by
        intro e
        rw [e] at hτ₀
        exact hy τ₀ hτ₀
      refine ⟨h1, h2, ?_, h4, τ₀, ?_⟩
      · exact (pathTy_congr (hTy q.root hne)).trans h3
      · rw [setC_ne _ _ hne]
        exact hτ₀

theorem inv_borrow {Γ : Ctx} {σ : Store} {R : RefEnv} {r : Var} {m : Mode} {p : Path}
    {τ₀ τ : Ty} (h : Inv Γ σ R) (hr : Γ r = none) (hp : Γ p.root = some (.owned τ₀))
    (hat : Ty.at τ₀ p.steps = some τ) (hpl : plainS p.steps = true) :
    Inv (setC Γ r (some (.ref m p τ))) σ (setR R r (some (m, p))) := by
  have hT : storeTyOf Γ p.root = some τ₀ := by simp [storeTyOf, hp]
  obtain ⟨v, hv, hvty⟩ := inv_owned h hp
  have hres : ∃ u, resolve σ p = some u := by
    obtain ⟨u, hu⟩ := get_plain p.steps v τ₀ τ hvty hpl hat
    exact ⟨u, by unfold resolve; rw [hv]; exact hu⟩
  have hpt : pathTy (storeTyOf Γ) p = some τ := by
    unfold pathTy
    rw [hT]
    exact hat
  exact inv_bindRef h hr ⟨τ₀, hp⟩ hpt hres

theorem ne_of_none_owned {Γ : Ctx} {x y : Var} {τ : Ty} (hx : Γ x = none)
    (hy : Γ y = some (.owned τ)) : x ≠ y := by
  intro e
  rw [e, hy] at hx
  cases hx

theorem ne_of_owned_none {Γ : Ctx} {x y : Var} {τ : Ty} (hx : Γ x = some (.owned τ))
    (hy : Γ y = none) : x ≠ y := by
  intro e
  rw [e, hy] at hx
  cases hx

theorem nonref_of_none {Γ : Ctx} {x : Var} (hx : Γ x = none) :
    ∀ m q τ, Γ x ≠ some (.ref m q τ) := fun m q τ e => by
  rw [hx] at e
  cases e

theorem inv_write {Γ : Ctx} {σ σ' : Store} {R : RefEnv} {p : Path} {v : Val} {τ τ₀ : Ty}
    (h : Inv Γ σ R) (hpt : pathTy (storeTyOf Γ) p = some τ) (hv : HasTy v τ)
    (hpo : Γ p.root = some (.owned τ₀)) (hw : write σ p v = some σ') :
    Inv (killW p Γ) σ' R := by
  obtain ⟨hwt, hnone, hgone, href⟩ := h
  have hT := storeTyOf_killW p Γ
  have hwt' := write_preserves_wellTyped hwt hpt hv hw
  have hne : ∀ z, (∀ τ', Γ z ≠ some (.owned τ')) → z ≠ p.root := by
    intro z hz e
    rw [e] at hz
    exact hz τ₀ hpo
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hT]
    exact hwt'
  · intro z hz0
    rcases killW_or p Γ z with h1 | h1
    · have hz : Γ z = none := h1.symm.trans hz0
      have hzr : z ≠ p.root := hne z (fun τ' e => by rw [hz] at e; cases e)
      exact ⟨by rw [write_slot hw z hzr]; exact (hnone z hz).1, (hnone z hz).2⟩
    · rw [h1] at hz0
      cases hz0
  · intro z hz0
    by_cases hr : ∃ m q τ', Γ z = some (.ref m q τ')
    · obtain ⟨m, q, τ', hq⟩ := hr
      have hzr : z ≠ p.root := hne z (fun τ'' e => by rw [hq] at e; cases e)
      rw [write_slot hw z hzr]
      exact (href z m q τ' hq).1
    · have hnr : ∀ m q τ', Γ z ≠ some (.ref m q τ') := fun m q τ' e => hr ⟨m, q, τ', e⟩
      have hg : Γ z = some .gone := (killW_nonref p Γ z hnr).symm.trans hz0
      have hzr : z ≠ p.root := hne z (fun τ'' e => by rw [hg] at e; cases e)
      rw [write_slot hw z hzr]
      exact hgone z hg
  · intro z m q τq hz0
    have hΓ : Γ z = some (.ref m q τq) := by
      rcases killW_or p Γ z with h1 | h1
      · exact h1.symm.trans hz0
      · rw [h1] at hz0
        cases hz0
    have hns : ¬ strictB p q = true := by
      intro hc
      have hk : killW p Γ z = some .gone := by
        unfold killW
        rw [hΓ]
        simp [hc]
      rw [hk] at hz0
      cases hz0
    obtain ⟨h1, h2, h3, h4, h5⟩ := href z m q τq hΓ
    have hzr : z ≠ p.root := hne z (fun τ'' e => by rw [hΓ] at e; cases e)
    refine ⟨by rw [write_slot hw z hzr]; exact h1, h2, ?_, ?_, ?_⟩
    · rw [hT]
      exact h3
    · obtain ⟨u, hu⟩ := h4
      by_cases hc : Path.Comparable p q
      · rcases hc with hpq | hqp
        · have hqp : Path.Prefix q p :=
            prefix_of_not_strict hpq (fun hs => hns ((strictB_iff p q).mpr hs))
          obtain ⟨u', hu', -⟩ := write_prefix_typed hwt hpt hv hw hqp h3
          exact ⟨u', hu'⟩
        · obtain ⟨u', hu', -⟩ := write_prefix_typed hwt hpt hv hw hqp h3
          exact ⟨u', hu'⟩
      · rw [write_incomparable hw hc]
        exact ⟨u, hu⟩
    · obtain ⟨τ₁, hτ₁⟩ := h5
      refine ⟨τ₁, ?_⟩
      rw [killW_nonref p Γ q.root (by intro m' q' τ' e; rw [hτ₁] at e; cases e)]
      exact hτ₁

/-- The typing rules: a command takes a context to the context it leaves behind. -/
inductive HasCmd : Ctx → Cmd → Ctx → Prop where
  | skip (Γ : Ctx) : HasCmd Γ .skip Γ
  | seq {Γ Γ₁ Γ₂ : Ctx} {c₁ c₂ : Cmd} :
      HasCmd Γ c₁ Γ₁ → HasCmd Γ₁ c₂ Γ₂ → HasCmd Γ (.seq c₁ c₂) Γ₂
  | lit {Γ : Ctx} {x : Var} {n : Int} :
      Γ x = none → HasCmd Γ (.lit x n) (setC Γ x (some (.owned .int)))
  | move {Γ : Ctx} {x y : Var} {τ : Ty} :
      Γ x = none → Γ y = some (.owned τ) →
        HasCmd Γ (.move x y) (setC (consumeVar Γ y) x (some (.owned τ)))
  | copy {Γ : Ctx} {x y : Var} {τ : Ty} :
      Γ x = none → Γ y = some (.owned τ) → Copyable τ →
        HasCmd Γ (.copy x y) (setC Γ x (some (.owned τ)))
  | pair {Γ : Ctx} {x a b : Var} {τa τb : Ty} :
      Γ x = none → Γ a = some (.owned τa) → consumeVar Γ a b = some (.owned τb) →
        HasCmd Γ (.pair x a b) (setC (consumeVar (consumeVar Γ a) b) x (some (.owned (.prod τa τb))))
  | inl {Γ : Ctx} {x a : Var} {τa : Ty} (t : Ty) :
      Γ x = none → Γ a = some (.owned τa) →
        HasCmd Γ (.inl x a t) (setC (consumeVar Γ a) x (some (.owned (.sum τa t))))
  | inr {Γ : Ctx} {x b : Var} {τb : Ty} (s : Ty) :
      Γ x = none → Γ b = some (.owned τb) →
        HasCmd Γ (.inr x b s) (setC (consumeVar Γ b) x (some (.owned (.sum s τb))))
  | unpair {Γ : Ctx} {a b x : Var} {τa τb : Ty} :
      Γ x = some (.owned (.prod τa τb)) → Γ a = none → Γ b = none → a ≠ b →
        HasCmd Γ (.unpair a b x)
          (setC (setC (consumeVar Γ x) a (some (.owned τa))) b (some (.owned τb)))
  | case {Γ Γ₁ Γ₂ : Ctx} {x y : Var} {c₁ c₂ : Cmd} {a b : Ty} :
      Γ x = some (.owned (.sum a b)) → Γ y = none →
      HasCmd (setC (consumeVar Γ x) y (some (.owned a))) c₁ Γ₁ →
      HasCmd (setC (consumeVar Γ x) y (some (.owned b))) c₂ Γ₂ → Γ₁ = Γ₂ →
        HasCmd Γ (.case x y c₁ c₂) Γ₁
  | borrow {Γ : Ctx} {r : Var} {m : Mode} {p : Path} {τ₀ τ : Ty} :
      Γ r = none → Γ p.root = some (.owned τ₀) → Ty.at τ₀ p.steps = some τ →
      plainS p.steps = true → HasCmd Γ (.borrow r m p) (setC Γ r (some (.ref m p τ)))
  | read {Γ : Ctx} {x r : Var} {m : Mode} {p : Path} {τ : Ty} :
      Γ x = none → Γ r = some (.ref m p τ) → Copyable τ →
        HasCmd Γ (.read x r) (setC Γ x (some (.owned τ)))
  | assign {Γ : Ctx} {r y : Var} {p : Path} {τ : Ty} :
      Γ r = some (.ref .edit p τ) → Γ y = some (.owned τ) →
      consumeVar Γ y r = some (.ref .edit p τ) →
        HasCmd Γ (.assign r y) (killW p (consumeVar Γ y))
  | drop {Γ : Ctx} {x : Var} {τ : Ty} :
      Γ x = some (.owned τ) → HasCmd Γ (.drop x) (consumeVar Γ x)
  | matchRef {Γ Γ₁ Γ₂ : Ctx} {r y : Var} {c₁ c₂ : Cmd} {m : Mode} {p : Path} {a b : Ty} :
      Γ r = some (.ref m p (.sum a b)) → Γ y = none →
      HasCmd (setC Γ y (some (.ref m (p.ext .inl) a))) c₁ Γ₁ →
      HasCmd (setC Γ y (some (.ref m (p.ext .inr) b))) c₂ Γ₂ →
      setC Γ₁ y (some .gone) = setC Γ₂ y (some .gone) →
        HasCmd Γ (.matchRef r y c₁ c₂) (setC Γ₁ y (some .gone))

/-- Every entry that is not owned stays non-owned under any command, so a reference
entry is never turned into an owner. Used to end a payload reference's scope. -/
theorem hasCmd_keeps {Γ Γ' : Ctx} {c : Cmd} (h : HasCmd Γ c Γ') :
    ∀ (z : Var) (e : Entry), Γ z = some e → (∀ τ, e ≠ .owned τ) →
      ∃ e', Γ' z = some e' ∧ ∀ τ, e' ≠ .owned τ := by
  induction h with
  | skip Γ => intro z e hz hn; exact ⟨e, hz, hn⟩
  | @seq Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, hz₁, hn₁⟩ := ih1 z e hz hn
    exact ih2 z e₁ hz₁ hn₁
  | @lit Γ x n hx =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @move Γ x y τ hx hy =>
    intro z e hz hn
    obtain ⟨e', h', hn'⟩ := consumeVar_keeps Γ y z hz hn
    exact ⟨e', (setC_ne _ _ (ne_of_some_none hz hx)).trans h', hn'⟩
  | @copy Γ x y τ hx hy hc =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @pair Γ x a b τa τb hx ha hb =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ a z hz hn
    obtain ⟨e₂, h₂, hn₂⟩ := consumeVar_keeps (consumeVar Γ a) b z h₁ hn₁
    exact ⟨e₂, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₂, hn₂⟩
  | @inl Γ x a τa t hx ha =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ a z hz hn
    exact ⟨e₁, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₁, hn₁⟩
  | @inr Γ x b τb s hx hb =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ b z hz hn
    exact ⟨e₁, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₁, hn₁⟩
  | @unpair Γ a b x τa τb hx ha hb hab =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ x z hz hn
    exact ⟨e₁, ((setC_ne _ _ (ne_of_some_none hz hb)).trans
      (setC_ne _ _ (ne_of_some_none hz ha))).trans h₁, hn₁⟩
  | @case Γ Γ₁ Γ₂ x y c₁ c₂ a b hx hy h1 h2 hΓ ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ x z hz hn
    exact ih1 z e₁ ((setC_ne _ _ (ne_of_some_none hz hy)).trans h₁) hn₁
  | @borrow Γ r m p τ₀ τ hr hp hat hpl =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hr)).trans hz, hn⟩
  | @read Γ x r m p τ hx hr hc =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @assign Γ r y p τ hr hy hcr =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ y z hz hn
    exact keeps_of_or (killW_or p (consumeVar Γ y) z) h₁ hn₁
  | @drop Γ x τ hx =>
    intro z e hz hn
    exact consumeVar_keeps Γ x z hz hn
  | @matchRef Γ Γ₁ Γ₂ r y c₁ c₂ m p a b hr hy h1 h2 hΓ ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := ih1 z e ((setC_ne _ _ (ne_of_some_none hz hy)).trans hz) hn
    exact ⟨e₁, (setC_ne _ _ (ne_of_some_none hz hy)).trans h₁, hn₁⟩

/-- The reference-aware evaluator. Stuck cases return `none`; it performs no invalidation. -/
def eval : Store → RefEnv → Cmd → Option (Store × RefEnv)
  | σ, R, .skip => some (σ, R)
  | σ, R, .seq c₁ c₂ =>
    (match eval σ R c₁ with
      | some (σ', R') => eval σ' R' c₂
      | none => none)
  | σ, R, .lit x n => some (setSlot σ x (some (.int n)), R)
  | σ, R, .move x y =>
    (match σ y with
      | some v => some (setSlot (setSlot σ y none) x (some v), R)
      | none => none)
  | σ, R, .copy x y =>
    (match σ y with
      | some v => some (setSlot σ x (some v), R)
      | none => none)
  | σ, R, .pair x a b =>
    (match σ a, σ b with
      | some va, some vb =>
        some (setSlot (setSlot (setSlot σ a none) b none) x (some (.pair va vb)), R)
      | _, _ => none)
  | σ, R, .inl x a _ =>
    (match σ a with
      | some v => some (setSlot (setSlot σ a none) x (some (.inl v)), R)
      | none => none)
  | σ, R, .inr x b _ =>
    (match σ b with
      | some v => some (setSlot (setSlot σ b none) x (some (.inr v)), R)
      | none => none)
  | σ, R, .unpair a b x =>
    (match σ x with
      | some (.pair va vb) => some (setSlot (setSlot (setSlot σ x none) a (some va)) b (some vb), R)
      | _ => none)
  | σ, R, .case x y c₁ c₂ =>
    (match σ x with
      | some (.inl v) => eval (setSlot (setSlot σ x none) y (some v)) R c₁
      | some (.inr v) => eval (setSlot (setSlot σ x none) y (some v)) R c₂
      | _ => none)
  | σ, R, .borrow r m p => some (σ, setR R r (some (m, p)))
  | σ, R, .read x r =>
    (match R r with
      | some (_, p) =>
        (match resolve σ p with
          | some u => some (setSlot σ x (some u), R)
          | none => none)
      | none => none)
  | σ, R, .assign r y =>
    (match R r, σ y with
      | some (_, p), some v =>
        (match write (setSlot σ y none) p v with
          | some σ' => some (σ', R)
          | none => none)
      | _, _ => none)
  | σ, R, .drop x => some (setSlot σ x none, R)
  | σ, R, .matchRef r y c₁ c₂ =>
    (match R r with
      | some (m, p) =>
        (match resolve σ p with
          | some (.inl _) => eval σ (setR R y (some (m, p.ext .inl))) c₁
          | some (.inr _) => eval σ (setR R y (some (m, p.ext .inr))) c₂
          | _ => none)
      | none => none)

/-- Progress and preservation together: a well-typed command runs from any invariant-respecting
state, and the state it reaches satisfies the invariant of the context it leaves. -/
theorem eval_sound {Γ : Ctx} {c : Cmd} {Γ' : Ctx} (h : HasCmd Γ c Γ') :
    ∀ (σ : Store) (R : RefEnv), Inv Γ σ R →
      ∃ σ' R', eval σ R c = some (σ', R') ∧ Inv Γ' σ' R' := by
  induction h with
  | skip Γ =>
    intro σ R hI
    exact ⟨σ, R, rfl, hI⟩
  | @seq Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro σ R hI
    obtain ⟨σ1, R1, e1, I1⟩ := ih1 σ R hI
    obtain ⟨σ2, R2, e2, I2⟩ := ih2 σ1 R1 I1
    exact ⟨σ2, R2, by simp [eval, e1, e2], I2⟩
  | @lit Γ x n hx =>
    intro σ R hI
    exact ⟨setSlot σ x (some (.int n)), R, rfl, inv_bind hI hx (HasTy.int n)⟩
  | @move Γ x y τ hx hy =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    have hx' : consumeVar Γ y x = none :=
      (consumeVar_of_nonref Γ y x (ne_of_none_owned hx hy) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ y none) x (some v), R, by simp [eval, hv], inv_bind I1 hx' hty⟩
  | @copy Γ x y τ hx hy hc =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    exact ⟨setSlot σ x (some v), R, by simp [eval, hv], inv_bind hI hx hty⟩
  | @pair Γ x a b τa τb hx ha hb =>
    intro σ R hI
    obtain ⟨va, hva, htya⟩ := inv_owned hI ha
    have I1 := inv_consume hI ha
    obtain ⟨vb, hvb, htyb⟩ := inv_owned I1 hb
    have I2 := inv_consume I1 hb
    have hba : b ≠ a := fun e => by
      rw [e, consumeVar_self] at hb
      cases hb
    have hσb : σ b = some vb := by
      rw [setSlot_ne _ _ _ _ hba] at hvb
      exact hvb
    have hx1 : consumeVar Γ a x = none :=
      (consumeVar_of_nonref Γ a x (ne_of_none_owned hx ha) (nonref_of_none hx)).trans hx
    have hx2 : consumeVar (consumeVar Γ a) b x = none :=
      (consumeVar_of_nonref _ b x (ne_of_none_owned hx1 hb) (nonref_of_none hx1)).trans hx1
    exact ⟨setSlot (setSlot (setSlot σ a none) b none) x (some (.pair va vb)), R,
      by simp [eval, hva, hσb], inv_bind I2 hx2 (HasTy.pair htya htyb)⟩
  | @inl Γ x a τa t hx ha =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI ha
    have I1 := inv_consume hI ha
    have hx' : consumeVar Γ a x = none :=
      (consumeVar_of_nonref Γ a x (ne_of_none_owned hx ha) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ a none) x (some (.inl v)), R, by simp [eval, hv],
      inv_bind I1 hx' (HasTy.inl hty)⟩
  | @inr Γ x b τb s hx hb =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hb
    have I1 := inv_consume hI hb
    have hx' : consumeVar Γ b x = none :=
      (consumeVar_of_nonref Γ b x (ne_of_none_owned hx hb) (nonref_of_none hx)).trans hx
    exact ⟨setSlot (setSlot σ b none) x (some (.inr v)), R, by simp [eval, hv],
      inv_bind I1 hx' (HasTy.inr hty)⟩
  | @unpair Γ a b x τa τb hx ha hb hab =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hx
    obtain ⟨va, vb, rfl, hta, htb⟩ : ∃ va vb, v = .pair va vb ∧ HasTy va τa ∧ HasTy vb τb := by
      cases hty with
      | pair h1 h2 => exact ⟨_, _, rfl, h1, h2⟩
    have I1 := inv_consume hI hx
    have ha1 : consumeVar Γ x a = none :=
      (consumeVar_of_nonref Γ x a (ne_of_none_owned ha hx) (nonref_of_none ha)).trans ha
    have I2 := inv_bind I1 ha1 hta
    have hb1 : setC (consumeVar Γ x) a (some (.owned τa)) b = none := by
      rw [setC_ne _ _ hab.symm]
      exact (consumeVar_of_nonref Γ x b (ne_of_none_owned hb hx) (nonref_of_none hb)).trans hb
    have I3 := inv_bind I2 hb1 htb
    exact ⟨setSlot (setSlot (setSlot σ x none) a (some va)) b (some vb), R,
      by simp [eval, hv], I3⟩
  | @case Γ Γ₁ Γ₂ x y c₁ c₂ a b hx hy h1 h2 hΓ ih1 ih2 =>
    intro σ R hI
    obtain ⟨w, hw, hty⟩ := inv_owned hI hx
    have hy' : consumeVar Γ x y = none :=
      (consumeVar_of_nonref Γ x y (ne_of_none_owned hy hx) (nonref_of_none hy)).trans hy
    have I1 := inv_consume hI hx
    cases hty with
    | inl h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I'⟩ := ih1 _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, I'⟩
    | inr h' =>
      have I2 := inv_bind I1 hy' h'
      obtain ⟨σ', R', e, I'⟩ := ih2 _ R I2
      exact ⟨σ', R', by simp only [eval, hw]; exact e, by rw [hΓ]; exact I'⟩
  | @borrow Γ r m p τ₀ τ hr hp hat hpl =>
    intro σ R hI
    exact ⟨σ, setR R r (some (m, p)), rfl, inv_borrow hI hr hp hat hpl⟩
  | @read Γ x r m p τ hx hr hc =>
    intro σ R hI
    obtain ⟨-, hRr, hpt, hu, -⟩ := hI.2.2.2 r m p τ hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u τ := resolve_wellTyped hI.1 hu hpt
    exact ⟨setSlot σ x (some u), R, by simp [eval, hRr, hu], inv_bind hI hx hty⟩
  | @assign Γ r y p τ hr hy hcr =>
    intro σ R hI
    obtain ⟨v, hv, hty⟩ := inv_owned hI hy
    have I1 := inv_consume hI hy
    obtain ⟨-, hRr, hpt, hu, hpo⟩ := I1.2.2.2 r .edit p τ hcr
    obtain ⟨u, hu'⟩ := hu
    obtain ⟨σ2, hw⟩ := write_exists v hu'
    obtain ⟨τ₀, hpo'⟩ := hpo
    exact ⟨σ2, R, by simp [eval, hRr, hv, hw], inv_write I1 hpt hty hpo' hw⟩
  | @drop Γ x τ hx =>
    intro σ R hI
    exact ⟨setSlot σ x none, R, rfl, inv_consume hI hx⟩
  | @matchRef Γ Γ₁ Γ₂ r y c₁ c₂ m p a b hr hy h1 h2 hΓ ih1 ih2 =>
    intro σ R hI
    obtain ⟨-, hRr, hpt, hu, hpo⟩ := hI.2.2.2 r m p (.sum a b) hr
    obtain ⟨u, hu⟩ := hu
    have hty : HasTy u (.sum a b) := resolve_wellTyped hI.1 hu hpt
    rcases hasTy_sum_cases hty with ⟨w, rfl, hw⟩ | ⟨w, rfl, hw⟩
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, p.ext .inl))) c₁ := by
        simp [eval, hRr, hu]
      have hy1 : ∀ τ, Γ₁ y ≠ some (.owned τ) := by
        obtain ⟨e', he', hn'⟩ := hasCmd_keeps h1 y (.ref m (p.ext .inl) a)
          (by rw [setC_self]) (fun τ h => by cases h)
        intro τ e
        exact hn' τ (Option.some.inj (he'.symm.trans e))
      obtain ⟨σ1, R1, e1, I1⟩ := ih1 σ _
        (inv_bindRef (q := p.ext .inl) hI hy hpo (pathTy_ext_inl hpt)
          ⟨w, resolve_ext_inl hu hw⟩)
      refine ⟨σ1, R1, ?_, inv_end I1 hy1⟩
      rw [hev]
      exact e1
    · have hev : eval σ R (.matchRef r y c₁ c₂)
          = eval σ (setR R y (some (m, p.ext .inr))) c₂ := by
        simp [eval, hRr, hu]
      have hy2 : ∀ τ, Γ₂ y ≠ some (.owned τ) := by
        obtain ⟨e', he', hn'⟩ := hasCmd_keeps h2 y (.ref m (p.ext .inr) b)
          (by rw [setC_self]) (fun τ h => by cases h)
        intro τ e
        exact hn' τ (Option.some.inj (he'.symm.trans e))
      obtain ⟨σ2, R2, e2, I2⟩ := ih2 σ _
        (inv_bindRef (q := p.ext .inr) hI hy hpo (pathTy_ext_inr hpt)
          ⟨w, resolve_ext_inr hu hw⟩)
      refine ⟨σ2, R2, ?_, ?_⟩
      · rw [hev]
        exact e2
      · rw [hΓ]
        exact inv_end I2 hy2

/-- Context with one owned integer at variable 0. -/
def exCtx0 : Ctx := fun z => if z = 0 then some (.owned .int) else none

/-- Two owned pairs, at variables 0 and 1. -/
def exCtx1 : Ctx := fun z =>
  if z = 0 then some (.owned (.prod .int .int))
  else if z = 1 then some (.owned (.prod .int .int)) else none

/-- Two edit references to the same integer, one assign through either, then a read through
the other: well typed, since aliased writable references are allowed. -/
theorem aliased_edits_typecheck : ∃ Γ', HasCmd exCtx0
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.seq (.borrow 2 .edit ⟨0, []⟩)
        (.seq (.lit 3 2) (.seq (.assign 1 3) (.read 4 2))))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .int) (τ := .int) (by decide) (by decide) (by decide) (by decide))
    (.seq (.borrow (τ₀ := .int) (τ := .int) (by decide) (by decide) (by decide) (by decide))
      (.seq (.lit (by decide))
        (.seq (.assign (p := ⟨0, []⟩) (τ := .int) (by decide) (by decide) (by decide))
          (.read (m := .edit) (p := ⟨0, []⟩) (τ := .int) (by decide) (by decide) .int))))⟩

/-- A view of a field, then an assign that overwrites the whole pair: the view dies, so the
later read is ill typed. -/
theorem write_kills_extension : ¬ ∃ Γ', HasCmd exCtx1
    (.seq (.borrow 2 .edit ⟨0, []⟩)
      (.seq (.borrow 3 .view ⟨0, [.fst]⟩)
        (.seq (.assign 2 1) (.read 4 3)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq h1 h2 =>
    cases h1
    cases h2 with
    | seq h3 h4 =>
      cases h3
      cases h4 with
      | seq h5 h6 =>
        cases h5 with
        | assign hr5 hy5 hc5 =>
          cases h6 with
          | read hx hr hc =>
            obtain ⟨rfl, -⟩ := hr5
            simp_all [exCtx1, killW, consumeVar, killC, setC, compB, pref, strictB, stepsPre]

/-- Context with one owned sum of integers at variable 0. -/
def exCtxSum : Ctx := fun z => if z = 0 then some (.owned (.sum .int .int)) else none

/-- Context with two owned sums of integers, at variables 0 and 5. -/
def exCtxSum2 : Ctx := fun z =>
  if z = 0 then some (.owned (.sum .int .int))
  else if z = 5 then some (.owned (.sum .int .int)) else none

/-- Context with two owned pairs whose first component is a sum, at variables 0 and 5. -/
def exCtxPair : Ctx := fun z =>
  if z = 0 then some (.owned (.prod (.sum .int .int) .int))
  else if z = 5 then some (.owned (.prod (.sum .int .int) .int)) else none

/-- Boundary control: borrow an edit reference to a sum, match it by reference, and in each
arm assign through the payload reference and read it back. A write through the payload
reference keeps it usable; the negatives below instead write or move the scrutinee's
root, which kills it. -/
theorem matchRef_typecheck : ∃ Γ', HasCmd exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2
        (.seq (.lit 3 5) (.seq (.assign 2 3) (.read 4 2)))
        (.seq (.lit 3 6) (.seq (.assign 2 3) (.read 4 2))))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .sum .int .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (.matchRef (m := .edit) (p := ⟨0, []⟩) (a := .int) (b := .int) (by decide) (by decide)
      (.seq (.lit (by decide))
        (.seq (.assign (p := ⟨0, [.inl]⟩) (τ := .int) (by decide) (by decide) (by decide))
          (.read (m := .edit) (p := ⟨0, [.inl]⟩) (τ := .int) (by decide) (by decide) .int)))
      (.seq (.lit (by decide))
        (.seq (.assign (p := ⟨0, [.inr]⟩) (τ := .int) (by decide) (by decide) (by decide))
          (.read (m := .edit) (p := ⟨0, [.inr]⟩) (τ := .int) (by decide) (by decide) .int)))
      (by
        funext z
        rcases z with _ | _ | _ | _ | _ | _ | z
        all_goals first
          | decide
          | simp [exCtxSum, setC, killW, consumeVar, killC]))⟩

/-- Control for `matchRef_scrutinee_write_kills_payload`: both arms write the whole sum
through the scrutinee, and nothing reads the payload. Typechecks. -/
theorem matchRef_scrutinee_write_control : ∃ Γ', HasCmd exCtxSum2
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.assign 1 5) (.assign 1 5))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .sum .int .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (.matchRef (m := .edit) (p := ⟨0, []⟩) (a := .int) (b := .int) (by decide) (by decide)
      (.assign (p := ⟨0, []⟩) (τ := .sum .int .int) (by decide) (by decide) (by decide))
      (.assign (p := ⟨0, []⟩) (τ := .sum .int .int) (by decide) (by decide) (by decide))
      (by
        funext z
        rcases z with _ | _ | _ | _ | _ | _ | z
        all_goals first
          | decide
          | simp [exCtxSum2, setC, killW, consumeVar, killC]))⟩

/-- Negative for `matchRef_scrutinee_write_control`: the same program with a read through
the payload reference after the write, in both arms. Untypeable: the write to the whole sum
kills the payload reference. -/
theorem matchRef_scrutinee_write_kills_payload : ¬ ∃ Γ', HasCmd exCtxSum2
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.seq (.assign 1 5) (.read 4 2))
        (.seq (.assign 1 5) (.read 4 2)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hb h2 =>
    cases hb
    cases h2 with
    | matchRef hr0 _ h1 _ _ =>
      simp [setC, Entry.ref.injEq] at hr0
      obtain ⟨rfl, rfl, -⟩ := hr0
      cases h1 with
      | seq h3 h4 =>
        cases h3 with
        | assign hr3 _ _ =>
          simp [setC, Entry.ref.injEq] at hr3
          obtain ⟨rfl, rfl⟩ := hr3
          cases h4 with
          | read _ hr _ =>
            simp [killW, consumeVar, killC, setC, Path.ext, compB, pref, strictB,
              stepsPre] at hr

/-- Control for `matchRef_pair_overwrite_kills_payload`: both arms overwrite the whole pair,
which is a strict prefix of the scrutinee. Typechecks. -/
theorem matchRef_pair_overwrite_control : ∃ Γ', HasCmd exCtxPair
    (.seq (.borrow 1 .edit ⟨0, [.fst]⟩)
      (.seq (.borrow 4 .edit ⟨0, []⟩)
        (.matchRef 1 2 (.assign 4 5) (.assign 4 5)))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .prod (.sum .int .int) .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (.seq (.borrow (τ₀ := .prod (.sum .int .int) .int) (τ := .prod (.sum .int .int) .int)
        (by decide) (by decide) (by decide) (by decide))
      (.matchRef (m := .edit) (p := ⟨0, [.fst]⟩) (a := .int) (b := .int) (by decide) (by decide)
        (.assign (p := ⟨0, []⟩) (τ := .prod (.sum .int .int) .int) (by decide) (by decide)
          (by decide))
        (.assign (p := ⟨0, []⟩) (τ := .prod (.sum .int .int) .int) (by decide) (by decide)
          (by decide))
        (by
          funext z
          rcases z with _ | _ | _ | _ | _ | _ | z
          all_goals first
            | decide
            | simp [exCtxPair, setC, killW, consumeVar, killC])))⟩

/-- Negative for `matchRef_pair_overwrite_control`: the same program with a read through
the payload reference after the overwrite, in both arms. Untypeable: the write at the pair,
a strict prefix of the scrutinee, kills the payload reference. -/
theorem matchRef_pair_overwrite_kills_payload : ¬ ∃ Γ', HasCmd exCtxPair
    (.seq (.borrow 1 .edit ⟨0, [.fst]⟩)
      (.seq (.borrow 4 .edit ⟨0, []⟩)
        (.matchRef 1 2 (.seq (.assign 4 5) (.read 6 2))
          (.seq (.assign 4 5) (.read 6 2))))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hb1 h2 =>
    cases hb1
    cases h2 with
    | seq hb2 h4 =>
      cases hb2
      cases h4 with
      | matchRef hr0 _ h1 _ _ =>
        simp [setC, Entry.ref.injEq] at hr0
        obtain ⟨rfl, rfl, -⟩ := hr0
        cases h1 with
        | seq h5 h6 =>
          cases h5 with
          | assign hr5 _ _ =>
            simp [setC, Entry.ref.injEq] at hr5
            obtain ⟨rfl, rfl⟩ := hr5
            cases h6 with
            | read _ hr _ =>
              simp [killW, consumeVar, killC, setC, Path.ext, compB, pref, strictB,
                stepsPre] at hr

/-- Control for `matchRef_drop_root_kills_payload`: both arms drop the root owner, with
nothing reading the payload. Typechecks. -/
theorem matchRef_drop_root_control : ∃ Γ', HasCmd exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.drop 0) (.drop 0))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .sum .int .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (.matchRef (m := .edit) (p := ⟨0, []⟩) (a := .int) (b := .int) (by decide) (by decide)
      (.drop (τ := .sum .int .int) (by decide)) (.drop (τ := .sum .int .int) (by decide))
      (by
        funext z
        rcases z with _ | _ | _ | _ | _ | _ | z
        all_goals first
          | decide
          | simp [exCtxSum, setC, consumeVar, killC]))⟩

/-- Negative for `matchRef_drop_root_control`: the same program with a read through the
payload reference after the drop, in both arms. Untypeable: consuming the root kills the
payload reference. -/
theorem matchRef_drop_root_kills_payload : ¬ ∃ Γ', HasCmd exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.seq (.drop 0) (.read 4 2))
        (.seq (.drop 0) (.read 4 2)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hb h2 =>
    cases hb
    cases h2 with
    | matchRef hr0 _ h1 _ _ =>
      simp [setC, Entry.ref.injEq] at hr0
      obtain ⟨rfl, rfl, -⟩ := hr0
      cases h1 with
      | seq h3 h4 =>
        cases h3 with
        | drop _ =>
          cases h4 with
          | read _ hr _ =>
            simp [consumeVar, killC, setC, Path.ext, compB, pref, stepsPre] at hr

/-- Control for `matchRef_move_root_kills_payload`: both arms move the root owner into
variable 3, with nothing reading the payload. Typechecks. -/
theorem matchRef_move_root_control : ∃ Γ', HasCmd exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.move 3 0) (.move 3 0))) Γ' :=
  ⟨_, .seq (.borrow (τ₀ := .sum .int .int) (τ := .sum .int .int)
      (by decide) (by decide) (by decide) (by decide))
    (.matchRef (m := .edit) (p := ⟨0, []⟩) (a := .int) (b := .int) (by decide) (by decide)
      (.move (τ := .sum .int .int) (by decide) (by decide))
        (.move (τ := .sum .int .int) (by decide) (by decide))
      (by
        funext z
        rcases z with _ | _ | _ | _ | _ | _ | z
        all_goals first
          | decide
          | simp [exCtxSum, setC, consumeVar, killC]))⟩

/-- Negative for `matchRef_move_root_control`: the same program with a read through the
payload reference after the move, in both arms. Untypeable: moving the root kills the
payload reference. -/
theorem matchRef_move_root_kills_payload : ¬ ∃ Γ', HasCmd exCtxSum
    (.seq (.borrow 1 .edit ⟨0, []⟩)
      (.matchRef 1 2 (.seq (.move 3 0) (.read 4 2))
        (.seq (.move 3 0) (.read 4 2)))) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hb h2 =>
    cases hb
    cases h2 with
    | matchRef hr0 _ h1 _ _ =>
      simp [setC, Entry.ref.injEq] at hr0
      obtain ⟨rfl, rfl, -⟩ := hr0
      cases h1 with
      | seq h3 h4 =>
        cases h3 with
        | move _ _ =>
          cases h4 with
          | read _ hr _ =>
            simp [consumeVar, killC, setC, Path.ext, compB, pref, stepsPre] at hr

end Iona
