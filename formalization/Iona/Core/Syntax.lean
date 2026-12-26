import Iona.Store.Basic

/-!
Syntax of the first-order core: modes, context entries, runtime reference
environments, commands and copyability.
-/

namespace Iona

inductive Mode where
  | view
  | edit
  deriving DecidableEq, Repr

/-- A context entry. A reference carries its origins `ps`: at run time it denotes one of them, so
`ps` is the set of paths the reference may be rooted at. -/
inductive Entry where
  | owned (τ : Ty)
  | ref (m : Mode) (ps : List Path) (τ : Ty)
  | gone
  deriving DecidableEq, Repr

/-- Injectivity of a singleton-origin reference entry. -/
theorem Entry.ref1_inj {m m' : Mode} {p q : Path} {τ τ' : Ty}
    (h : Entry.ref m [p] τ = Entry.ref m' [q] τ') : m = m' ∧ p = q ∧ τ = τ' := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

abbrev Ctx := Var → Option Entry

abbrev RefEnv := Var → Option (Mode × Path)

/-- The declared signature of a callee: the writes it may perform (with their types), the reads it
may perform, and whether its two reference parameters are declared disjoint. -/
structure Decl where
  W : List (Path × Ty)
  Rd : List Path
  disj : Bool
  deriving DecidableEq, Repr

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
  | reborrow (r s : Var) (step : Step)
  /-- Copy a reference: `r` denotes the same reference as `s`, which is freely copyable. -/
  | refcopy (r s : Var)
  /-- A non-recursive call. `a₁ a₂` are the callee's reference parameters, bound to the caller
  references `r₁ r₂`; `xp` is the owned parameter, filled from `xa`; `out` is the callee's result
  slot and `dst` the caller's; `ρ₁ ρ₂` are the abstract roots of the parameters in the body. -/
  | call (a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var) (decl : Decl) (body : Cmd)

inductive Copyable : Ty → Prop where
  | int : Copyable .int
  | prod {a b : Ty} : Copyable a → Copyable b → Copyable (.prod a b)
  | sum {a b : Ty} : Copyable a → Copyable b → Copyable (.sum a b)

end Iona
