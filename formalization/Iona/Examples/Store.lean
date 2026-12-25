import Iona.Store.Basic

/-!
Counterexamples to the unrestricted kill rules, with their example stores
(P0a). Checked, not used by the proofs.
-/

namespace Iona

/-! ## Counterexamples to the unrestricted kill rules -/

/-- Store with one slot holding `inl (inl 1)`. -/
def exStoreA : Store := fun x => if x = 0 then some (.inl (.inl (.int 1))) else none

/-- A same-type write at a sum path can leave a deeper reference dangling: the write
changes the variant, so the reference that went through the old variant is lost. -/
theorem write_extension_can_dangle : ∃ (σ σ' : Store) (π q : Path) (v old : Val) (τ : Ty),
    Path.StrictPrefix π q ∧ write σ π v = some σ' ∧ resolve σ π = some old ∧
      HasTy old τ ∧ HasTy v τ ∧ resolve σ q ≠ none ∧ resolve σ' q = none :=
  ⟨exStoreA, setSlot exStoreA 0 (some (.inl (.inr (.int 2)))), ⟨0, [.inl]⟩, ⟨0, [.inl, .inl]⟩,
    .inr (.int 2), .inl (.int 1), .sum .int .int,
    ⟨⟨rfl, [.inl], rfl⟩, by decide⟩, rfl, by decide,
    HasTy.inl (HasTy.int 1), HasTy.inr (HasTy.int 2), by decide, by decide⟩

/-- Store with one slot holding the pair `(1, 2)`. -/
def exStoreB : Store := fun x => if x = 0 then some (.pair (.int 1) (.int 2)) else none

/-- Consuming a pair component leaves the enclosing pair visible, with a hole inside it. -/
theorem consume_prefix_sees_hole : ∃ (σ σ' : Store) (π q : Path) (τ : Ty) (u u' : Val),
    Path.StrictPrefix q π ∧ consume σ π = some σ' ∧ resolve σ q = some u ∧ HasTy u τ ∧
      resolve σ' q = some u' ∧ ∀ τ', ¬ HasTy u' τ' :=
  ⟨exStoreB, setSlot exStoreB 0 (some (.pair .hole (.int 2))), ⟨0, [.fst]⟩, ⟨0, []⟩,
    .prod .int .int, .pair (.int 1) (.int 2), .pair .hole (.int 2),
    ⟨⟨rfl, [.fst], rfl⟩, by decide⟩, rfl, by decide,
    HasTy.pair (HasTy.int 1) (HasTy.int 2), by decide,
    fun _ h => by cases h with | pair h1 _ => cases h1⟩

end Iona
