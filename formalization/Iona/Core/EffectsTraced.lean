import Iona.Core.Effects

/-!
Effects write only traced paths. Each update of `effects σ R c` writes a path that `trace σ R c`
records, so a command's updates stay within its access list.
-/

namespace Iona

/-- A name bound by an update list is bound by one of its updates. -/
theorem exists_bind_of_mem_bindsOf {x : Var} : ∀ (U : List Upd), x ∈ bindsOf U →
    ∃ e, Upd.bind x e ∈ U
  | [], h => by simp [bindsOf] at h
  | Upd.bind y e :: us, h => by
    simp only [bindsOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨e, List.mem_cons_self⟩
    · obtain ⟨e', he'⟩ := exists_bind_of_mem_bindsOf us h
      exact ⟨e', List.mem_cons_of_mem _ he'⟩
  | Upd.slot y o :: us, h => by
    obtain ⟨e', he'⟩ := exists_bind_of_mem_bindsOf us (by simpa [bindsOf] using h)
    exact ⟨e', List.mem_cons_of_mem _ he'⟩
  | Upd.put p v :: us, h => by
    obtain ⟨e', he'⟩ := exists_bind_of_mem_bindsOf us (by simpa [bindsOf] using h)
    exact ⟨e', List.mem_cons_of_mem _ he'⟩

/-- (2) Effects write only traced paths. -/
theorem effects_traced {σ : Store} {R : RefEnv} {c : Cmd} {t : List Access} {U : List Upd}
    (ht : trace σ R c = some t) (hU : effects σ R c = some U) :
    ∀ u ∈ U, Access.write u.path ∈ t := by
  induction c generalizing σ R t U with
  | skip =>
    simp only [trace, Option.some.injEq] at ht
    simp only [effects, Option.some.injEq] at hU
    subst ht
    subst hU
    intro u hu
    simp at hu
  | seq c₁ c₂ ih₁ ih₂ =>
    rcases hE1 : eval σ R c₁ with _ | ⟨σ', R'⟩
    · simp [trace, hE1] at ht
    rcases ht1 : trace σ R c₁ with _ | t1
    · simp [trace, hE1, ht1] at ht
    rcases ht2 : trace σ' R' c₂ with _ | t2
    · simp [trace, hE1, ht1, ht2] at ht
    have ht' : t1 ++ t2 = t := by simpa [trace, hE1, ht1, ht2] using ht
    rcases hU1 : effects σ R c₁ with _ | U1
    · simp [effects, hU1] at hU
    rcases hA : applyAll U1 σ R with _ | ⟨σ'', R''⟩
    · simp [effects, hU1, hA] at hU
    have hE1' : eval σ R c₁ = applyAll U1 σ R := by rw [eval_effects, hU1]; rfl
    rw [hE1', hA] at hE1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hE1)
    rcases hU2 : effects σ'' R'' c₂ with _ | U2
    · simp [effects, hU1, hA, hU2] at hU
    have hU' : U1 ++ U2 = U := by simpa [effects, hU1, hA, hU2] using hU
    intro u hu
    rw [← hU', List.mem_append] at hu
    rw [← ht', List.mem_append]
    rcases hu with hu | hu
    · exact Or.inl (ih₁ ht1 hU1 u hu)
    · exact Or.inr (ih₂ ht2 hU2 u hu)
  | lit x n =>
    simp only [trace, effects, Option.some.injEq] at ht hU
    subst ht; subst hU
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp [Upd.path, loc]
  | move x y =>
    rcases h : σ y with _ | v
    · simp [trace, h] at ht
    · simp only [trace, effects, h, Option.some.injEq] at ht hU
      subst ht; subst hU
      intro u hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl <;> simp [Upd.path, loc]
  | copy x y =>
    rcases h : σ y with _ | v
    · simp [trace, h] at ht
    · simp only [trace, effects, h, Option.some.injEq] at ht hU
      subst ht; subst hU
      intro u hu
      simp only [List.mem_singleton] at hu
      subst hu
      simp [Upd.path, loc]
  | pair x a b =>
    rcases ha : σ a with _ | va <;> rcases hb : σ b with _ | vb
    · simp [trace, ha] at ht
    · simp [trace, ha, hb] at ht
    · simp [trace, ha, hb] at ht
    · simp only [trace, effects, ha, hb, Option.some.injEq] at ht hU
      subst ht; subst hU
      intro u hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> simp [Upd.path, loc]
  | inl x a t =>
    rcases h : σ a with _ | v
    · simp [trace, h] at ht
    · simp only [trace, effects, h, Option.some.injEq] at ht hU
      subst ht; subst hU
      intro u hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl <;> simp [Upd.path, loc]
  | inr x b t =>
    rcases h : σ b with _ | v
    · simp [trace, h] at ht
    · simp only [trace, effects, h, Option.some.injEq] at ht hU
      subst ht; subst hU
      intro u hu
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with rfl | rfl <;> simp [Upd.path, loc]
  | unpair a b x =>
    rcases h : σ x with _ | v
    · simp [trace, h] at ht
    · cases v with
      | pair va vb =>
        simp only [trace, effects, h, Option.some.injEq] at ht hU
        subst ht
        subst hU
        intro u hu
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with rfl | rfl | rfl <;> simp [Upd.path, loc]
      | int n => simp [trace, h] at ht
      | inl w => simp [trace, h] at ht
      | inr w => simp [trace, h] at ht
      | hole => simp [trace, h] at ht
  | case x y c₁ c₂ ih₁ ih₂ =>
    rcases hx : σ x with _ | v
    · simp [trace, hx] at ht
    cases v with
    | inl a =>
      rcases h1 : trace (setSlot (setSlot σ x none) y (some a)) R c₁ with _ | t1
      · simp [trace, hx, h1] at ht
      have ht' : [Access.write (loc x), Access.write (loc y)] ++ t1 = t := by
        simpa [trace, hx, h1] using ht
      rcases h2 : effects (setSlot (setSlot σ x none) y (some a)) R c₁ with _ | U1
      · simp [effects, hx, h2] at hU
      have hU' : Upd.slot x none :: Upd.slot y (some a) :: U1 = U := by
        simpa [effects, hx, h2] using hU
      intro u hu
      rw [← hU'] at hu
      rw [← ht']
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · simp [Upd.path, loc]
      · simp [Upd.path, loc]
      · exact List.mem_append_right _ (ih₁ h1 h2 u hu)
    | inr b =>
      rcases h1 : trace (setSlot (setSlot σ x none) y (some b)) R c₂ with _ | t1
      · simp [trace, hx, h1] at ht
      have ht' : [Access.write (loc x), Access.write (loc y)] ++ t1 = t := by
        simpa [trace, hx, h1] using ht
      rcases h2 : effects (setSlot (setSlot σ x none) y (some b)) R c₂ with _ | U1
      · simp [effects, hx, h2] at hU
      have hU' : Upd.slot x none :: Upd.slot y (some b) :: U1 = U := by
        simpa [effects, hx, h2] using hU
      intro u hu
      rw [← hU'] at hu
      rw [← ht']
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · simp [Upd.path, loc]
      · simp [Upd.path, loc]
      · exact List.mem_append_right _ (ih₂ h1 h2 u hu)
    | int n => simp [trace, hx] at ht
    | pair a b => simp [trace, hx] at ht
    | hole => simp [trace, hx] at ht
  | borrow r m p =>
    simp only [trace, effects, Option.some.injEq] at ht hU
    subst ht
    subst hU
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp [Upd.path, loc]
  | read x r =>
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [trace, hR] at ht
    rcases hp : resolve σ p with _ | u
    · simp [trace, hR, hp] at ht
    simp only [trace, effects, hR, hp, Option.some.injEq] at ht hU
    subst ht
    subst hU
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp [Upd.path, loc]
  | assign r y =>
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [trace, hR] at ht
    rcases hy : σ y with _ | v
    · simp [trace, hR, hy] at ht
    rcases hw : write (setSlot σ y none) p v with _ | σ2
    · simp [trace, hR, hy, hw] at ht
    simp only [trace, effects, hR, hy, hw, Option.some.injEq] at ht hU
    subst ht
    subst hU
    intro u hu
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hu
    rcases hu with rfl | rfl <;> simp [Upd.path, loc]
  | drop x =>
    simp only [trace, effects, Option.some.injEq] at ht hU
    subst ht
    subst hU
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp [Upd.path, loc]
  | matchRef r y c₁ c₂ ih₁ ih₂ =>
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [trace, hR] at ht
    rcases hp : resolve σ p with _ | u
    · simp [trace, hR, hp] at ht
    cases u with
    | inl a =>
      rcases h1 : trace σ (setR R y (some (m, p.ext .inl))) c₁ with _ | t1
      · simp [trace, hR, hp, h1] at ht
      have ht' : [Access.read (loc r), Access.read p, Access.write (loc y)] ++ t1 = t := by
        simpa [trace, hR, hp, h1] using ht
      rcases h2 : effects σ (setR R y (some (m, p.ext .inl))) c₁ with _ | U1
      · simp [effects, hR, hp, h2] at hU
      have hU' : Upd.bind y (some (m, p.ext .inl)) :: U1 = U := by
        simpa [effects, hR, hp, h2] using hU
      intro u hu
      rw [← hU'] at hu
      rw [← ht']
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp [Upd.path, loc]
      · exact List.mem_append_right _ (ih₁ h1 h2 u hu)
    | inr b =>
      rcases h1 : trace σ (setR R y (some (m, p.ext .inr))) c₂ with _ | t1
      · simp [trace, hR, hp, h1] at ht
      have ht' : [Access.read (loc r), Access.read p, Access.write (loc y)] ++ t1 = t := by
        simpa [trace, hR, hp, h1] using ht
      rcases h2 : effects σ (setR R y (some (m, p.ext .inr))) c₂ with _ | U1
      · simp [effects, hR, hp, h2] at hU
      have hU' : Upd.bind y (some (m, p.ext .inr)) :: U1 = U := by
        simpa [effects, hR, hp, h2] using hU
      intro u hu
      rw [← hU'] at hu
      rw [← ht']
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · simp [Upd.path, loc]
      · exact List.mem_append_right _ (ih₂ h1 h2 u hu)
    | int n => simp [trace, hR, hp] at ht
    | pair a b => simp [trace, hR, hp] at ht
    | hole => simp [trace, hR, hp] at ht
  | reborrow r s step =>
    rcases hR : R s with _ | ⟨m, p⟩
    · simp [trace, hR] at ht
    simp only [trace, effects, hR, Option.some.injEq] at ht hU
    subst ht
    subst hU
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp [Upd.path, loc]
  | refcopy r s =>
    rcases hR : R s with _ | e
    · simp [trace, hR] at ht
    simp only [trace, effects, hR, Option.some.injEq] at ht hU
    subst ht
    subst hU
    intro u hu
    simp only [List.mem_singleton] at hu
    subst hu
    simp [Upd.path, loc]
  | call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body ih =>
    rcases hx : σ xa with _ | v
    · simp [trace, hx] at ht
    rcases h1 : R r₁ with _ | ⟨m₁, q₁⟩
    · simp [trace, effects, hx, h1] at ht
    rcases h2 : R r₂ with _ | ⟨m₂, q₂⟩
    · simp [trace, effects, hx, h1, h2] at ht
    rcases hE : effects (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with _ | Ub
    · simp [effects, hx, h1, h2, hE] at hU
    rcases hA : applyAll Ub (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) with _ | ⟨σ', R'⟩
    · simp [effects, hx, h1, h2, hE, hA] at hU
    have hEv : eval (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body = some (σ', R') := by
      rw [eval_effects, hE]
      exact hA
    rcases hT : trace (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with _ | tb
    · simp [trace, hx, h1, h2, hEv, hT] at ht
    have hTb : ∀ u ∈ Ub, Access.write u.path ∈ tb := fun u hu => ih hT hE u hu
    simp only [trace, hx, h1, h2, hEv, hT] at ht
    simp only [effects, hx, h1, h2, hE, hA] at hU
    rcases hσo : σ' out with _ | vr
    · rcases hRo : R' out with _ | e
      · simp [hσo, hRo] at ht
      · simp only [hσo, hRo, Option.some.injEq] at ht hU
        subst ht
        subst hU
        intro u hu
        simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hu
        rcases hu with ((hp | hb) | hr) | hz
        · rcases hp with rfl | rfl | rfl | rfl <;> simp [Upd.path, loc]
        · exact List.mem_append_left _ (List.mem_append_right _ (hTb u hb))
        · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hr
          simp only [List.mem_cons] at hx'
          rcases hx' with rfl | rfl | hx'
          · simp [Upd.path, loc]
          · simp [Upd.path, loc]
          · obtain ⟨e', he'⟩ := exists_bind_of_mem_bindsOf Ub hx'
            exact List.mem_append_left _ (List.mem_append_right _ (hTb (Upd.bind x e') he'))
        · subst hz
          simp [Upd.path, loc]
    · simp only [hσo, Option.some.injEq] at ht hU
      subst ht
      subst hU
      intro u hu
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hu
      rcases hu with ((hp | hb) | hr) | hz
      · rcases hp with rfl | rfl | rfl | rfl <;> simp [Upd.path, loc]
      · exact List.mem_append_left _ (List.mem_append_right _ (hTb u hb))
      · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hr
        simp only [List.mem_cons] at hx'
        rcases hx' with rfl | rfl | hx'
        · simp [Upd.path, loc]
        · simp [Upd.path, loc]
        · obtain ⟨e', he'⟩ := exists_bind_of_mem_bindsOf Ub hx'
          exact List.mem_append_left _ (List.mem_append_right _ (hTb (Upd.bind x e') he'))
      · rcases hz with rfl | rfl <;> simp [Upd.path, loc]

end Iona
