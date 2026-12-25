import Iona.Store.Typing
import Iona.Store.Payload

/-!
The store lemmas of proof obligation P0a (docs/iona-semantics.md): writes and
consumes leave incomparable paths unchanged and keep the store well typed.
-/

namespace Iona

/-! ## Store lemmas (P0a) -/

/-- A same-type write leaves every path incomparable with the written path unchanged. -/
theorem write_incomparable {σ σ' : Store} {π q : Path} {v : Val}
    (hw : write σ π v = some σ') (hc : ¬ Path.Comparable π q) :
    resolve σ' q = resolve σ q := by
  unfold write at hw
  cases hR : σ π.root with
  | none => simp [hR] at hw
  | some R =>
    cases hS : R.set π.steps v with
    | none => simp [hR, hS] at hw
    | some R' =>
      simp only [hR, hS, Option.some.injEq] at hw
      subst hw
      by_cases hroot : q.root = π.root
      · have h1 : ¬ ∃ r, q.steps = π.steps ++ r :=
          fun ⟨r, h⟩ => hc (Or.inl ⟨hroot.symm, r, h⟩)
        have h2 : ¬ ∃ r, π.steps = q.steps ++ r :=
          fun ⟨r, h⟩ => hc (Or.inr ⟨hroot, r, h⟩)
        have hslot : setSlot σ π.root (some R') q.root = some R' := by
          simp [setSlot, hroot]
        have hold : σ q.root = some R := by rw [hroot]; exact hR
        simp only [resolve, hslot, hold]
        exact set_get_disjoint π.steps q.steps R R' v h1 h2 hS
      · have hslot : setSlot σ π.root (some R') q.root = σ q.root := by
          simp [setSlot, hroot]
        simp only [resolve, hslot]

/-- A write of a value of the static type of its path keeps the store well typed. -/
theorem write_preserves_wellTyped {T : StoreTy} {σ σ' : Store} {π : Path} {v : Val} {τ : Ty}
    (hwt : WellTyped T σ) (hπ : pathTy T π = some τ) (hv : HasTy v τ)
    (hw : write σ π v = some σ') : WellTyped T σ' := by
  unfold pathTy at hπ
  unfold write at hw
  cases hT : T π.root with
  | none => simp [hT] at hπ
  | some τR =>
    simp only [hT] at hπ
    cases hR : σ π.root with
    | none => simp [hR] at hw
    | some R =>
      cases hS : R.set π.steps v with
      | none => simp [hR, hS] at hw
      | some R' =>
        simp only [hR, hS, Option.some.injEq] at hw
        subst hw
        have hRty : HasTy R τR := hwt.slot hR hT
        have hR'ty : HasTy R' τR := set_typed v τ hv π.steps R R' τR hRty hπ hS
        intro x
        by_cases hx : x = π.root
        · subst hx
          right
          exact ⟨R', τR, by simp [setSlot], hT, hR'ty⟩
        · have hσx : setSlot σ π.root (some R') x = σ x := by simp [setSlot, hx]
          rw [hσx]
          exact hwt x

/-- A prefix of a written path still resolves after the write, at its static type. -/
theorem write_prefix_typed {T : StoreTy} {σ σ' : Store} {π q : Path} {v : Val} {τ τq : Ty}
    (hwt : WellTyped T σ) (hπ : pathTy T π = some τ) (hv : HasTy v τ)
    (hw : write σ π v = some σ') (hq : Path.Prefix q π) (hτq : pathTy T q = some τq) :
    ∃ u', resolve σ' q = some u' ∧ HasTy u' τq := by
  obtain ⟨hroot, t, ht⟩ := hq
  have hvne : v ≠ .hole := hv.ne_hole
  unfold pathTy at hπ hτq
  rw [hroot] at hτq
  unfold write at hw
  cases hT : T π.root with
  | none => simp [hT] at hπ
  | some τR =>
    simp only [hT] at hπ hτq
    cases hR : σ π.root with
    | none => simp [hR] at hw
    | some R =>
      cases hS : R.set π.steps v with
      | none => simp [hR, hS] at hw
      | some R' =>
        simp only [hR, hS, Option.some.injEq] at hw
        subst hw
        have hslot : setSlot σ π.root (some R') q.root = some R' := by
          simp [setSlot, hroot]
        have hRty : HasTy R τR := hwt.slot hR hT
        rw [ht] at hS hπ
        obtain ⟨u, u', h1, h2, h3⟩ := set_append_get hvne q.steps t R R' hS
        have hu : HasTy u τq := get_typed q.steps R u τR τq hRty h1 hτq
        have hat : Ty.at τq t = some τ := by
          rw [Ty.at_append, hτq] at hπ
          exact hπ
        refine ⟨u', ?_, set_typed v τ hv t u u' τq hu hat h2⟩
        simp only [resolve, hslot]
        exact h3

/-- A successful write at a path reads back as the written value. -/
theorem write_self {σ σ' : Store} {π : Path} {v : Val}
    (hw : write σ π v = some σ') (hv : v ≠ .hole) : resolve σ' π = some v := by
  unfold write at hw
  cases hR : σ π.root with
  | none => simp [hR] at hw
  | some R =>
    cases hS : R.set π.steps v with
    | none => simp [hR, hS] at hw
    | some R' =>
      simp only [hR, hS, Option.some.injEq] at hw
      subst hw
      have hslot : setSlot σ π.root (some R') π.root = some R' := by
        simp [setSlot]
      simp only [resolve, hslot]
      exact set_get_self hv π.steps R R' hS

/-- A consume at a path leaves every path incomparable with it unchanged. -/
theorem consume_incomparable {σ σ' : Store} {π q : Path}
    (hw : consume σ π = some σ') (hc : ¬ Path.Comparable π q) :
    resolve σ' q = resolve σ q := by
  cases hs : π.steps with
  | cons x l =>
    have hw' : write σ π .hole = some σ' := by simpa [consume, hs] using hw
    exact write_incomparable hw' hc
  | nil =>
    have hne : q.root ≠ π.root :=
      fun hroot => hc (Or.inl ⟨hroot.symm, q.steps, by simp [hs]⟩)
    simp only [consume, hs] at hw
    cases hR : σ π.root with
    | none => simp [hR] at hw
    | some R =>
      simp only [hR, Option.some.injEq] at hw
      subst hw
      have hslot : setSlot σ π.root none q.root = σ q.root := by
        simp [setSlot, hne]
      simp only [resolve, hslot]

/-- Survival under a write (P1 step 1). After a well-typed write of a value of type `τ` at `π`,
every path `q` that resolved before, at static type `τq`, still resolves at `τq`, unless `q`
extends `π` by steps containing a variant step (`inl` or `inr`). -/
theorem write_survives {T : StoreTy} {σ σ' : Store} {π q : Path} {v : Val} {τ τq : Ty} {u : Val}
    (hwt : WellTyped T σ) (hπ : pathTy T π = some τ) (hv : HasTy v τ)
    (hw : write σ π v = some σ') (hres : resolve σ q = some u) (hτq : pathTy T q = some τq)
    (hnot : ¬ (q.root = π.root ∧ ∃ s, q.steps = π.steps ++ s ∧ (Step.inl ∈ s ∨ Step.inr ∈ s))) :
    ∃ u', resolve σ' q = some u' ∧ HasTy u' τq := by
  by_cases hc : Path.Comparable π q
  · rcases hc with hpq | hqp
    · obtain ⟨hroot, t, ht⟩ := hpq
      have hvar : ¬ (Step.inl ∈ t ∨ Step.inr ∈ t) := fun h => hnot ⟨hroot.symm, t, ht, h⟩
      have hfs : ∀ x ∈ t, x = .fst ∨ x = .snd := by
        intro x hx
        cases x with
        | fst => exact Or.inl rfl
        | snd => exact Or.inr rfl
        | inl => exact absurd (Or.inl hx) hvar
        | inr => exact absurd (Or.inr hx) hvar
      have e : q = ⟨π.root, π.steps ++ t⟩ := path_eq_append hroot ht
      have hτ' : pathTy T ⟨π.root, π.steps ++ t⟩ = some τq := by rw [← e]; exact hτq
      rw [pathTy_append, hπ] at hτ'
      have hat : Ty.at τ t = some τq := hτ'
      have hvne : v ≠ .hole := hv.ne_hole
      obtain ⟨u', hu'⟩ := get_fst_snd t v τ τq hv hfs hat
      have hq : resolve σ' q = (resolve σ' π).bind (fun x => x.get t) := by
        rw [e]
        simp only [resolve]
        cases hσ : σ' π.root with
        | none => rfl
        | some R => exact get_append π.steps t R
      refine ⟨u', ?_, get_typed t v u' τ τq hv hu' hat⟩
      rw [hq, write_self hw hvne]
      simp [hu']
    · exact write_prefix_typed hwt hπ hv hw hqp hτq
  · exact ⟨u, by rw [write_incomparable hw hc]; exact hres, resolve_wellTyped hwt hres hτq⟩

/-- The corollary used by the kill rules: a path whose static type is not a payload type of
the written type survives the write. -/
theorem write_survives_of_not_payload {T : StoreTy} {σ σ' : Store} {π q : Path} {v : Val}
    {τ τq : Ty} {u : Val}
    (hwt : WellTyped T σ) (hπ : pathTy T π = some τ) (hv : HasTy v τ)
    (hw : write σ π v = some σ') (hres : resolve σ q = some u) (hτq : pathTy T q = some τq)
    (hnp : ¬ Ty.inPayload τq τ) :
    ∃ u', resolve σ' q = some u' ∧ HasTy u' τq := by
  refine write_survives hwt hπ hv hw hres hτq ?_
  rintro ⟨hr, s, hs, hvar⟩
  apply hnp
  refine ⟨s, hvar, ?_⟩
  have e : q = ⟨π.root, π.steps ++ s⟩ := path_eq_append hr.symm hs
  have hτ' : pathTy T ⟨π.root, π.steps ++ s⟩ = some τq := by rw [← e]; exact hτq
  rw [pathTy_append, hπ] at hτ'
  exact hτ'

end Iona
