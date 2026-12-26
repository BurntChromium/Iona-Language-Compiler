import Iona.Core.Alias
import Iona.Core.Frame
import Iona.Store.Lemmas

/-!
Instantiation of callee paths and the concrete form of the callee kill (P1 step 2, part 1).

A callee body names abstract roots. An instantiation `θ` sends each abstract root to a caller
path, and `inst` maps a callee path to the concrete path it denotes. This module proves that
the callee kill `killA` never leaves a surviving reference dangling: if `killA` does not kill
a reference when `w` is written, the concrete image of the reference is not a variant extension
of the concrete image of `w`. The disjointness hypothesis is exactly the declared
disjointness, stated on the images `θ ρ`.

Not included, and still to do: the relational invariant over instantiated stores, the frame
property, and preservation of the invariant under `HasCmd`. Recursion is out of scope, and
callee bodies do not rename caller names.
-/

namespace Iona

/-- Two prefixes of one path are comparable. -/
theorem list_prefix_cases : ∀ (l m t1 t2 : List Step), l ++ t1 = m ++ t2 →
    (∃ r, m = l ++ r) ∨ (∃ r, l = m ++ r)
  | [], m, _, _, _ => Or.inl ⟨m, rfl⟩
  | x :: l, [], _, _, _ => Or.inr ⟨x :: l, rfl⟩
  | x :: l, y :: m, t1, t2, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases list_prefix_cases l m t1 t2 h with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · exact Or.inl ⟨r, rfl⟩
    · exact Or.inr ⟨r, rfl⟩

theorem comparable_of_prefixes {p1 p2 q : Path} (h1 : Path.Prefix p1 q)
    (h2 : Path.Prefix p2 q) : Path.Comparable p1 p2 := by
  obtain ⟨hr1, t1, ht1⟩ := h1
  obtain ⟨hr2, t2, ht2⟩ := h2
  rcases list_prefix_cases p1.steps p2.steps t1 t2 (ht1.symm.trans ht2) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact Or.inl ⟨hr1.trans hr2.symm, r, hr⟩
  · exact Or.inr ⟨hr2.trans hr1.symm, r, hr⟩

theorem prefix_trans {p q r : Path} (h1 : Path.Prefix p q) (h2 : Path.Prefix q r) :
    Path.Prefix p r := by
  obtain ⟨a, s, hs⟩ := h1
  obtain ⟨b, t, ht⟩ := h2
  exact ⟨a.trans b, s ++ t, by rw [ht, hs, List.append_assoc]⟩

/-- The concrete image of an abstract path extends the image of its root. -/
theorem prefix_theta {isAbs : Var → Bool} {θ : Var → Path} {x : Path} (h : isAbs x.root = true) :
    Path.Prefix (θ x.root) (inst isAbs θ x) := by
  unfold inst
  rw [if_pos h]
  exact ⟨rfl, x.steps, rfl⟩

/-- The callee kill is sound on concrete paths. Suppose `killA` does not kill the reference
`q` (with type `t`) when the path `w` (of type `tw`) is written, and the images of declared
disjoint abstract roots are incomparable. Then the concrete image of `q` is not a variant
extension of the concrete image of `w`, so the write leaves it resolvable (`write_survives`). -/
theorem kill_sound {isAbs : Var → Bool} {dis : Var → Var → Bool} {θ : Var → Path} {T : StoreTy}
    {w q : Path} {t tw : Ty}
    (hdis : ∀ a b, a ≠ b → isAbs a = true → isAbs b = true → dis a b = true →
      ¬ Path.Comparable (θ a) (θ b))
    (hmix₁ : isAbs w.root = true → isAbs q.root = false → (inst isAbs θ w).root ≠ q.root)
    (hmix₂ : isAbs q.root = true → isAbs w.root = false → (inst isAbs θ q).root ≠ w.root)
    (hpw : pathTy T (inst isAbs θ w) = some tw) (hpq : pathTy T (inst isAbs θ q) = some t)
    (hk : (strictB w q || (isAbs w.root && isAbs q.root && decide (w.root ≠ q.root) &&
      !dis w.root q.root && Ty.inPayloadB t tw)) = false) :
    ¬ ((inst isAbs θ q).root = (inst isAbs θ w).root ∧ ∃ s,
      (inst isAbs θ q).steps = (inst isAbs θ w).steps ++ s ∧ (Step.inl ∈ s ∨ Step.inr ∈ s)) := by
  rintro ⟨hroot, s, hs, hvar⟩
  have hne : s ≠ [] := by
    rintro rfl
    simp at hvar
  have hlen : 0 < s.length := by
    cases s with
    | nil => exact absurd rfl hne
    | cons _ _ => simp
  by_cases hrw : w.root = q.root
  · -- same root: the concrete extension is a strict extension of the abstract one
    have hq : q.steps = w.steps ++ s := by
      by_cases hA : isAbs w.root = true
      · have hB : isAbs q.root = true := hrw ▸ hA
        simp only [inst, hA, hB, if_true, List.append_assoc] at hs
        rw [hrw] at hs
        exact List.append_cancel_left hs
      · have hA' : isAbs w.root = false := by simpa using hA
        have hB' : isAbs q.root = false := hrw ▸ hA'
        simp only [inst, hA', hB'] at hs
        exact hs
    have hsb : strictB w q = true :=
      (strictB_iff w q).mpr ⟨⟨hrw, s, hq⟩, by rw [hq, List.length_append]; omega⟩
    simp [hsb] at hk
  · by_cases hA : isAbs w.root = true <;> by_cases hB : isAbs q.root = true
    · by_cases hd : dis w.root q.root = true
      · have pw : Path.Prefix (inst isAbs θ w) (inst isAbs θ q) := ⟨hroot.symm, s, hs⟩
        have p1 : Path.Prefix (θ w.root) (inst isAbs θ q) :=
          prefix_trans (prefix_theta hA) pw
        have p2 : Path.Prefix (θ q.root) (inst isAbs θ q) := prefix_theta hB
        exact hdis w.root q.root hrw hA hB hd (comparable_of_prefixes p1 p2)
      · have hd' : dis w.root q.root = false := by simpa using hd
        have he := path_eq_append hroot.symm hs
        rw [he, pathTy_append, hpw] at hpq
        have hat : Ty.at tw s = some t := hpq
        have hip : Ty.inPayloadB t tw = true := (Ty.inPayloadB_iff t tw).mpr ⟨s, hvar, hat⟩
        simp [hA, hB, hrw, hd', hip] at hk
    · have hB' : isAbs q.root = false := by simpa using hB
      have hq : inst isAbs θ q = q := by simp [inst, hB']
      apply hmix₁ hA hB'
      rw [hq] at hroot
      exact hroot.symm
    · have hA' : isAbs w.root = false := by simpa using hA
      have hw : inst isAbs θ w = w := by simp [inst, hA']
      apply hmix₂ hB hA'
      rw [hw] at hroot
      exact hroot
    · have hA' : isAbs w.root = false := by simpa using hA
      have hB' : isAbs q.root = false := by simpa using hB
      have hw : inst isAbs θ w = w := by simp [inst, hA']
      have hq : inst isAbs θ q = q := by simp [inst, hB']
      rw [hw, hq] at hroot
      exact hrw hroot.symm

/-- The callee write kill satisfies `KillSound` for any frame whose declared-disjoint abstract
roots have incomparable instantiations. -/
theorem killA_sound {F : Frame} {dis : Var → Var → Bool}
    (hdis : ∀ a b, a ≠ b → F.isAbs a = true → F.isAbs b = true → dis a b = true →
      ¬ Path.Comparable (F.θ a) (F.θ b)) :
    KillSound F (killA F.isAbs dis) where
  keep := by
    intro w tw Γ z
    cases hΓ : Γ z with
    | none => exact Or.inl (by simp [killA, hΓ])
    | some e =>
      cases e with
      | owned τ => exact Or.inl (by simp [killA, hΓ])
      | gone => exact Or.inl (by simp [killA, hΓ])
      | ref m ps t =>
        by_cases hc : ps.any (fun q => strictB w q || (F.isAbs w.root && F.isAbs q.root &&
            decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) = true
        · have hK : killA F.isAbs dis w tw Γ z = some .gone := by
            simp only [killA, hΓ]
            rw [if_pos hc]
          exact Or.inr ⟨hK, m, ps, t, rfl⟩
        · exact Or.inl (by simp only [killA, hΓ]; rw [if_neg hc])
  survive := by
    intro Γ z m ps t w tw hpre hΓ hKz q hq hpw hpq hRq hRw
    -- a kill that leaves `z` alone kills no origin
    have hany : ps.any (fun q => strictB w q || (F.isAbs w.root && F.isAbs q.root &&
        decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) = false := by
      cases hc : ps.any (fun q => strictB w q || (F.isAbs w.root && F.isAbs q.root &&
          decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) with
      | false => rfl
      | true =>
        have h2 : killA F.isAbs dis w tw Γ z = some .gone := by
          simp only [killA, hΓ]
          rw [if_pos hc]
        rw [h2, hΓ] at hKz
        cases hKz
    have hk : (strictB w q || (F.isAbs w.root && F.isAbs q.root &&
        decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) = false :=
      Bool.eq_false_iff.mpr (List.any_eq_false.mp hany q hq)
    have hmix1 : F.isAbs w.root = true → F.isAbs q.root = false →
        (inst F.isAbs F.θ w).root ≠ q.root := by
      intro hwa hqa e
      rcases hRq with ⟨-, τ₀, hτ⟩ | ⟨hqa', -⟩
      · rcases hRw with ⟨hwa', -⟩ | ⟨-, hT⟩
        · rw [hwa'] at hwa
          cases hwa
        · have hT' : F.T0 q.root ≠ none := by
            rw [← e]
            exact hT
          exact hT' (hpre q.root (by rw [hτ]; simp)).1
      · rw [hqa'] at hqa
        cases hqa
    have hmix2 : F.isAbs q.root = true → F.isAbs w.root = false →
        (inst F.isAbs F.θ q).root ≠ w.root := by
      intro hqa hwa e
      rcases hRw with ⟨-, τ₀, hτ⟩ | ⟨hwa', -⟩
      · rcases hRq with ⟨hqa', -⟩ | ⟨-, hT⟩
        · rw [hqa'] at hqa
          cases hqa
        · have hT' : F.T0 w.root ≠ none := by
            rw [← e]
            exact hT
          exact hT' (hpre w.root (by rw [hτ]; simp)).1
      · rw [hwa'] at hwa
        cases hwa
    exact kill_sound hdis hmix1 hmix2 hpw hpq hk

end Iona
