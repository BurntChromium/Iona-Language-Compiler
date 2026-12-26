import Iona.Core.EffectsTraced
import Iona.Store.WriteResolve

/-!
Locality: what a command does depends only on the accesses it performs. Two states that agree on
every access of a trace give the same trace and the same effects (`locality`). Agreement is
preserved by an update that writes a traced path (`agree_apply`).
-/

namespace Iona

/-- Two states agree on everything a trace accesses. -/
def Agree (t : List Access) (σ : Store) (R : RefEnv) (σ' : Store) (R' : RefEnv) : Prop :=
  ∀ a ∈ t, resolve σ a.path = resolve σ' a.path ∧
    (a.path.steps = [] → σ a.path.root = σ' a.path.root ∧ R a.path.root = R' a.path.root)

theorem agree_res {T : List Access} {σ σ' : Store} {R R' : RefEnv}
    (h : Agree T σ R σ' R') {a : Access} (ha : a ∈ T) :
    resolve σ a.path = resolve σ' a.path :=
  (h a ha).1

/-- An access to a local name fixes the name's slot and binding. -/
theorem agree_loc {T : List Access} {σ σ' : Store} {R R' : RefEnv}
    (h : Agree T σ R σ' R') {a : Access} (ha : a ∈ T) {x : Var} (hp : a.path = loc x) :
    σ x = σ' x ∧ R x = R' x := by
  have hs : a.path.steps = [] := by rw [hp]; rfl
  have := (h a ha).2 hs
  rw [hp] at this
  exact this

/-- A slot update keeps agreement, whatever the slot is set to. -/
theorem agree_setSlot {T : List Access} {σ σ' : Store} {R R' : RefEnv}
    (h : Agree T σ R σ' R') (x : Var) (o : Option Val) :
    Agree T (setSlot σ x o) R (setSlot σ' x o) R' := by
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  refine ⟨?_, fun hs => ?_⟩
  · by_cases hr : a.path.root = x
    · unfold resolve
      simp [setSlot, hr]
    · unfold resolve at h1 ⊢
      simpa [setSlot, hr] using h1
  · obtain ⟨e1, e2⟩ := h2 hs
    by_cases hr : a.path.root = x
    · exact ⟨by simp [setSlot, hr], e2⟩
    · simp [setSlot, hr, e1, e2]

/-- A binding update keeps agreement, whatever the name is bound to. -/
theorem agree_bind {T : List Access} {σ σ' : Store} {R R' : RefEnv}
    (h : Agree T σ R σ' R') (x : Var) (e : Option (Mode × Path)) :
    Agree T σ (setR R x e) σ' (setR R' x e) := by
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  refine ⟨h1, fun hs => ?_⟩
  obtain ⟨e1, e2⟩ := h2 hs
  refine ⟨e1, ?_⟩
  by_cases hr : a.path.root = x
  · simp [setR, hr]
  · simp [setR, hr, e2]

/-- A write keeps agreement, when the two stores have the same value at the written root. -/
theorem agree_write {T : List Access} {σ σ' σ₁ σ₁' : Store} {R R' : RefEnv} {p : Path} {v : Val}
    (h : Agree T σ R σ' R') (hw : write σ p v = some σ₁) (hw' : write σ' p v = some σ₁') :
    Agree T σ₁ R σ₁' R' := by
  intro a ha
  obtain ⟨h1, h2⟩ := h a ha
  refine ⟨resolve_write_agree hw hw' h1, fun hs => ?_⟩
  obtain ⟨e1, e2⟩ := h2 hs
  refine ⟨?_, e2⟩
  by_cases hr : a.path.root = p.root
  · obtain ⟨R0, R2, hR0, hS, rfl⟩ := (write_iff _ _ _ _).1 hw
    obtain ⟨R0', R2', hR0', hS', rfl⟩ := (write_iff _ _ _ _).1 hw'
    have k1 : σ a.path.root = σ p.root := by rw [hr]
    have k2 : σ' a.path.root = σ' p.root := by rw [hr]
    have hσ' : σ' p.root = some R0 := by rw [← k2, ← e1, k1, hR0]
    have hR : R0' = R0 := Option.some.inj (hR0'.symm.trans hσ')
    subst hR
    have hR2 : R2' = R2 := Option.some.inj (hS'.symm.trans hS)
    subst hR2
    simp [setSlot, hr]
  · rw [write_slot hw _ hr, write_slot hw' _ hr]
    exact e1

/-- (3) Applying a traced update preserves agreement. -/
theorem agree_apply {t : List Access} {σ σ' σ₁ : Store} {R R' R₁ : RefEnv} {u : Upd}
    (h : Agree t σ R σ' R') (hu : Access.write u.path ∈ t) (ha : u.apply σ R = some (σ₁, R₁)) :
    ∃ σ₁' R₁', u.apply σ' R' = some (σ₁', R₁') ∧ Agree t σ₁ R₁ σ₁' R₁' := by
  cases u with
  | slot x o =>
    rw [Upd.apply_slot_eq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact ⟨setSlot σ' x o, R', Upd.apply_slot_eq.2 ⟨rfl, rfl⟩, agree_setSlot h x o⟩
  | bind x e =>
    rw [Upd.apply_bind_eq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    exact ⟨σ', setR R' x e, Upd.apply_bind_eq.2 ⟨rfl, rfl⟩, agree_bind h x e⟩
  | put p v =>
    rw [Upd.apply_put_eq] at ha
    obtain ⟨hw, rfl⟩ := ha
    have hres : resolve σ p = resolve σ' p := agree_res h hu
    obtain ⟨u0, hu0⟩ := (write_isSome_iff_resolve σ p v).1 ⟨_, hw⟩
    obtain ⟨σ₁', hw'⟩ := (write_isSome_iff_resolve σ' p v).2 ⟨u0, hres.symm.trans hu0⟩
    exact ⟨σ₁', R', Upd.apply_put_eq.2 ⟨hw', rfl⟩, agree_write h hw hw'⟩

/-- (3, folded) Agreement carries through a list of traced updates. -/
theorem agree_applyAll {T : List Access} : ∀ (U : List Upd) {σ σ' σ₁ : Store}
    {R R' R₁ : RefEnv}, (∀ u ∈ U, Access.write u.path ∈ T) → Agree T σ R σ' R' →
    applyAll U σ R = some (σ₁, R₁) → ∃ σ₁' R₁', applyAll U σ' R' = some (σ₁', R₁') ∧
      Agree T σ₁ R₁ σ₁' R₁'
  | [], σ, σ', σ₁, R, R', R₁, _, h, hA => by
    simp only [applyAll, Option.some.injEq, Prod.mk.injEq] at hA
    obtain ⟨rfl, rfl⟩ := hA
    exact ⟨σ', R', rfl, h⟩
  | u :: us, σ, σ', σ₁, R, R', R₁, hw, h, hA => by
    rcases hu : u.apply σ R with _ | ⟨σ2, R2⟩
    · simp [applyAll, hu] at hA
    · have hA' : applyAll us σ2 R2 = some (σ₁, R₁) := by simpa [applyAll, hu] using hA
      obtain ⟨σ1', R1', hu', h1⟩ := agree_apply h (hw u List.mem_cons_self) hu
      obtain ⟨σ₃, R₃, hus, h3⟩ :=
        agree_applyAll us (fun v hv => hw v (List.mem_cons_of_mem _ hv)) h1 hA'
      exact ⟨σ₃, R₃, by simp only [applyAll, hu', Option.bind]; exact hus, h3⟩

/-- Locality, generalised over an access list `T` that contains the command's trace. -/
theorem locality_aux : ∀ (c : Cmd) (σ σ' : Store) (R R' : RefEnv) (t T : List Access),
    trace σ R c = some t → (∀ a ∈ t, a ∈ T) → Agree T σ R σ' R' →
    trace σ' R' c = some t ∧ effects σ' R' c = effects σ R c
  | .skip, σ, σ', R, R', t, T, ht, _, _ => by
    simp only [trace, Option.some.injEq] at ht
    subst ht
    exact ⟨rfl, rfl⟩
  | .seq c₁ c₂, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hE1 : eval σ R c₁ with _ | ⟨σ1, R1⟩
    · simp [trace, hE1] at ht
    rcases ht1 : trace σ R c₁ with _ | t1
    · simp [trace, hE1, ht1] at ht
    rcases ht2 : trace σ1 R1 c₂ with _ | t2
    · simp [trace, hE1, ht1, ht2] at ht
    have ht' : t1 ++ t2 = t := by simpa [trace, hE1, ht1, ht2] using ht
    have hT1 : ∀ a ∈ t1, a ∈ T := fun a ha => hT a (by rw [← ht']; exact List.mem_append_left _ ha)
    have hT2 : ∀ a ∈ t2, a ∈ T := fun a ha => hT a (by rw [← ht']; exact List.mem_append_right _ ha)
    obtain ⟨ht1', hE1'⟩ := locality_aux c₁ σ σ' R R' t1 T ht1 hT1 h
    rcases hU1 : effects σ R c₁ with _ | U1
    · rw [eval_effects, hU1] at hE1
      simp at hE1
    have hA : applyAll U1 σ R = some (σ1, R1) := by
      rw [eval_effects, hU1] at hE1
      exact hE1
    have hw1 : ∀ u ∈ U1, Access.write u.path ∈ T := fun u hu => hT1 _ (effects_traced ht1 hU1 u hu)
    obtain ⟨σ1', R1', hA', h1⟩ := agree_applyAll U1 hw1 h hA
    have hU1' : effects σ' R' c₁ = some U1 := hE1'.trans hU1
    have he1' : eval σ' R' c₁ = some (σ1', R1') := by
      rw [eval_effects, hU1']
      exact hA'
    obtain ⟨ht2', hE2'⟩ := locality_aux c₂ σ1 σ1' R1 R1' t2 T ht2 hT2 h1
    refine ⟨?_, ?_⟩
    · rw [← ht']
      simp only [trace, he1', ht1', ht2', Option.bind, Option.map]
    · simp only [effects, hU1', hA', hU1, hA, hE2']
  | .lit x n, σ, σ', R, R', t, T, ht, _, _ => by
    simp only [trace, Option.some.injEq] at ht
    subst ht
    exact ⟨rfl, rfl⟩
  | .move x y, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hy : σ y with _ | v
    · simp [trace, hy] at ht
    simp only [trace, hy, Option.some.injEq] at ht
    subst ht
    have ky : σ y = σ' y := (agree_loc h (hT (.write (loc y)) (by simp)) (x := y) rfl).1
    have hy' : σ' y = some v := by rw [← ky]; exact hy
    exact ⟨by simp [trace, hy'], by simp [effects, hy, hy']⟩
  | .copy x y, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hy : σ y with _ | v
    · simp [trace, hy] at ht
    simp only [trace, hy, Option.some.injEq] at ht
    subst ht
    have ky : σ y = σ' y := (agree_loc h (hT (.read (loc y)) (by simp)) (x := y) rfl).1
    have hy' : σ' y = some v := by rw [← ky]; exact hy
    exact ⟨by simp [trace, hy'], by simp [effects, hy, hy']⟩
  | .pair x a b, σ, σ', R, R', t, T, ht, hT, h => by
    rcases ha : σ a with _ | va
    · simp [trace, ha] at ht
    rcases hb : σ b with _ | vb
    · simp [trace, ha, hb] at ht
    simp only [trace, ha, hb, Option.some.injEq] at ht
    subst ht
    have ka : σ a = σ' a := (agree_loc h (hT (.write (loc a)) (by simp)) (x := a) rfl).1
    have kb : σ b = σ' b := (agree_loc h (hT (.write (loc b)) (by simp)) (x := b) rfl).1
    have ha' : σ' a = some va := by rw [← ka]; exact ha
    have hb' : σ' b = some vb := by rw [← kb]; exact hb
    exact ⟨by simp [trace, ha', hb'], by simp [effects, ha, hb, ha', hb']⟩
  | .inl x a _, σ, σ', R, R', t, T, ht, hT, h => by
    rcases ha : σ a with _ | va
    · simp [trace, ha] at ht
    simp only [trace, ha, Option.some.injEq] at ht
    subst ht
    have ka : σ a = σ' a := (agree_loc h (hT (.write (loc a)) (by simp)) (x := a) rfl).1
    have ha' : σ' a = some va := by rw [← ka]; exact ha
    exact ⟨by simp [trace, ha'], by simp [effects, ha, ha']⟩
  | .inr x b _, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hb : σ b with _ | vb
    · simp [trace, hb] at ht
    simp only [trace, hb, Option.some.injEq] at ht
    subst ht
    have kb : σ b = σ' b := (agree_loc h (hT (.write (loc b)) (by simp)) (x := b) rfl).1
    have hb' : σ' b = some vb := by rw [← kb]; exact hb
    exact ⟨by simp [trace, hb'], by simp [effects, hb, hb']⟩
  | .unpair a b x, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hx : σ x with _ | v
    · simp [trace, hx] at ht
    cases v with
    | pair va vb =>
      simp only [trace, hx, Option.some.injEq] at ht
      subst ht
      have kx : σ x = σ' x := (agree_loc h (hT (.write (loc x)) (by simp)) (x := x) rfl).1
      have hx' : σ' x = some (.pair va vb) := by rw [← kx]; exact hx
      exact ⟨by simp [trace, hx'], by simp [effects, hx, hx']⟩
    | int n => simp [trace, hx] at ht
    | inl w => simp [trace, hx] at ht
    | inr w => simp [trace, hx] at ht
    | hole => simp [trace, hx] at ht
  | .case x y c₁ c₂, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hx : σ x with _ | v
    · simp [trace, hx] at ht
    cases v with
    | inl a =>
      rcases h1 : trace (setSlot (setSlot σ x none) y (some a)) R c₁ with _ | t1
      · simp [trace, hx, h1] at ht
      have ht' : [Access.write (loc x), Access.write (loc y)] ++ t1 = t := by
        simpa [trace, hx, h1] using ht
      have hT1 : ∀ a ∈ t1, a ∈ T := fun a ha => hT a (by rw [← ht']; exact List.mem_append_right _ ha)
      have kx : σ x = σ' x := (agree_loc h (hT (.write (loc x)) (by rw [← ht']; simp)) (x := x) rfl).1
      have hx' : σ' x = some (.inl a) := by rw [← kx]; exact hx
      obtain ⟨ih1, ih2⟩ := locality_aux c₁ _ _ R R' t1 T h1 hT1
        (agree_setSlot (agree_setSlot h x none) y (some a))
      refine ⟨?_, ?_⟩
      · rw [← ht']
        simp [trace, hx', ih1]
      · simp [effects, hx, hx', ih2]
    | inr b =>
      rcases h1 : trace (setSlot (setSlot σ x none) y (some b)) R c₂ with _ | t1
      · simp [trace, hx, h1] at ht
      have ht' : [Access.write (loc x), Access.write (loc y)] ++ t1 = t := by
        simpa [trace, hx, h1] using ht
      have hT1 : ∀ a ∈ t1, a ∈ T := fun a ha => hT a (by rw [← ht']; exact List.mem_append_right _ ha)
      have kx : σ x = σ' x := (agree_loc h (hT (.write (loc x)) (by rw [← ht']; simp)) (x := x) rfl).1
      have hx' : σ' x = some (.inr b) := by rw [← kx]; exact hx
      obtain ⟨ih1, ih2⟩ := locality_aux c₂ _ _ R R' t1 T h1 hT1
        (agree_setSlot (agree_setSlot h x none) y (some b))
      refine ⟨?_, ?_⟩
      · rw [← ht']
        simp [trace, hx', ih1]
      · simp [effects, hx, hx', ih2]
    | int n => simp [trace, hx] at ht
    | pair a b => simp [trace, hx] at ht
    | hole => simp [trace, hx] at ht
  | .borrow r m p, σ, σ', R, R', t, T, ht, _, _ => by
    simp only [trace, Option.some.injEq] at ht
    subst ht
    exact ⟨rfl, rfl⟩
  | .read x r, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [trace, hR] at ht
    rcases hp : resolve σ p with _ | u
    · simp [trace, hR, hp] at ht
    simp only [trace, hR, hp, Option.some.injEq] at ht
    subst ht
    have kr : R r = R' r := (agree_loc h (hT (.read (loc r)) (by simp)) (x := r) rfl).2
    have kp : resolve σ p = resolve σ' p := agree_res h (hT (.read p) (by simp))
    have hR' : R' r = some (m, p) := by rw [← kr]; exact hR
    have hp' : resolve σ' p = some u := by rw [← kp]; exact hp
    exact ⟨by simp [trace, hR', hp'], by simp [effects, hR, hp, hR', hp']⟩
  | .assign r y, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hR : R r with _ | ⟨m, p⟩
    · simp [trace, hR] at ht
    rcases hy : σ y with _ | v
    · simp [trace, hR, hy] at ht
    rcases hw : write (setSlot σ y none) p v with _ | σ2
    · simp [trace, hR, hy, hw] at ht
    simp only [trace, hR, hy, hw, Option.some.injEq] at ht
    subst ht
    have kr : R r = R' r := (agree_loc h (hT (.read (loc r)) (by simp)) (x := r) rfl).2
    have ky : σ y = σ' y := (agree_loc h (hT (.write (loc y)) (by simp)) (x := y) rfl).1
    have hR' : R' r = some (m, p) := by rw [← kr]; exact hR
    have hy' : σ' y = some v := by rw [← ky]; exact hy
    have kp : resolve (setSlot σ y none) p = resolve (setSlot σ' y none) p :=
      agree_res (agree_setSlot h y none) (hT (.write p) (by simp))
    obtain ⟨u, hu⟩ := (write_isSome_iff_resolve _ p v).1 ⟨_, hw⟩
    have hu' : resolve (setSlot σ' y none) p = some u := by rw [← kp]; exact hu
    obtain ⟨σ2', hw'⟩ := (write_isSome_iff_resolve _ p v).2 ⟨u, hu'⟩
    exact ⟨by simp [trace, hR', hy', hw'], by simp [effects, hR, hy, hw, hR', hy', hw']⟩
  | .drop x, σ, σ', R, R', t, T, ht, _, _ => by
    simp only [trace, Option.some.injEq] at ht
    subst ht
    exact ⟨rfl, rfl⟩
  | .matchRef r y c₁ c₂, σ, σ', R, R', t, T, ht, hT, h => by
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
      have hT1 : ∀ a ∈ t1, a ∈ T := fun a ha => hT a (by rw [← ht']; exact List.mem_append_right _ ha)
      have kr : R r = R' r := (agree_loc h (hT (.read (loc r)) (by rw [← ht']; simp)) (x := r) rfl).2
      have kp : resolve σ p = resolve σ' p := agree_res h (hT (.read p) (by rw [← ht']; simp))
      have hR' : R' r = some (m, p) := by rw [← kr]; exact hR
      have hp' : resolve σ' p = some (.inl a) := by rw [← kp]; exact hp
      obtain ⟨ih1, ih2⟩ := locality_aux c₁ _ _ _ _ t1 T h1 hT1 (agree_bind h y _)
      refine ⟨?_, ?_⟩
      · rw [← ht']
        simp [trace, hR', hp', ih1]
      · simp [effects, hR, hp, hR', hp', ih2]
    | inr b =>
      rcases h1 : trace σ (setR R y (some (m, p.ext .inr))) c₂ with _ | t1
      · simp [trace, hR, hp, h1] at ht
      have ht' : [Access.read (loc r), Access.read p, Access.write (loc y)] ++ t1 = t := by
        simpa [trace, hR, hp, h1] using ht
      have hT1 : ∀ a ∈ t1, a ∈ T := fun a ha => hT a (by rw [← ht']; exact List.mem_append_right _ ha)
      have kr : R r = R' r := (agree_loc h (hT (.read (loc r)) (by rw [← ht']; simp)) (x := r) rfl).2
      have kp : resolve σ p = resolve σ' p := agree_res h (hT (.read p) (by rw [← ht']; simp))
      have hR' : R' r = some (m, p) := by rw [← kr]; exact hR
      have hp' : resolve σ' p = some (.inr b) := by rw [← kp]; exact hp
      obtain ⟨ih1, ih2⟩ := locality_aux c₂ _ _ _ _ t1 T h1 hT1 (agree_bind h y _)
      refine ⟨?_, ?_⟩
      · rw [← ht']
        simp [trace, hR', hp', ih1]
      · simp [effects, hR, hp, hR', hp', ih2]
    | int n => simp [trace, hR, hp] at ht
    | pair a b => simp [trace, hR, hp] at ht
    | hole => simp [trace, hR, hp] at ht
  | .reborrow r s step, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hR : R s with _ | ⟨m, p⟩
    · simp [trace, hR] at ht
    simp only [trace, hR, Option.some.injEq] at ht
    subst ht
    have kr : R s = R' s := (agree_loc h (hT (.read (loc s)) (by simp)) (x := s) rfl).2
    have hR' : R' s = some (m, p) := by rw [← kr]; exact hR
    exact ⟨by simp [trace, hR'], by simp [effects, hR, hR']⟩
  | .refcopy r s, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hR : R s with _ | e
    · simp [trace, hR] at ht
    simp only [trace, hR, Option.some.injEq] at ht
    subst ht
    have kr : R s = R' s := (agree_loc h (hT (.read (loc s)) (by simp)) (x := s) rfl).2
    have hR' : R' s = some e := by rw [← kr]; exact hR
    exact ⟨by simp [trace, hR'], by simp [effects, hR, hR']⟩
  | .call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body, σ, σ', R, R', t, T, ht, hT, h => by
    rcases hx : σ xa with _ | v
    · simp [trace, hx] at ht
    rcases h1 : R r₁ with _ | ⟨m₁, q₁⟩
    · simp [trace, hx, h1] at ht
    rcases h2 : R r₂ with _ | ⟨m₂, q₂⟩
    · simp [trace, hx, h1, h2] at ht
    rcases hT1 : trace (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with _ | tb
    · simp [trace, hx, h1, h2, hT1] at ht
    rcases hEv : eval (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with _ | ⟨σb, Rb⟩
    · simp [trace, hx, h1, h2, hT1, hEv] at ht
    simp only [trace, hx, h1, h2, hT1, hEv] at ht
    have htl : ∃ tl, t = [Access.read (loc r₁), Access.read (loc r₂), Access.write (loc xa),
        Access.write (loc a₁), Access.write (loc a₂), Access.write (loc xp)] ++ tb ++ tl ∧
        (Access.write (loc out) ∈ tl ∨ Access.read (loc out) ∈ tl) := by
      rcases hσo : σb out with _ | vr
      · rcases hRo : Rb out with _ | e
        · simp [hσo, hRo] at ht
        · exact ⟨[Access.read (loc out), Access.write (loc dst)], by
            simp only [hσo, hRo, Option.some.injEq] at ht
            exact ⟨ht.symm, by simp⟩⟩
      · exact ⟨[Access.write (loc out), Access.write (loc dst)], by
          simp only [hσo, Option.some.injEq] at ht
          exact ⟨ht.symm, by simp⟩⟩
    obtain ⟨tl, htl, hotl⟩ := htl
    have hTb : ∀ a ∈ tb, a ∈ T := fun a ha => hT a (by rw [htl]; simp [ha])
    have hoT : Access.write (loc out) ∈ T ∨ Access.read (loc out) ∈ T := by
      rcases hotl with h' | h'
      · exact Or.inl (hT _ (by rw [htl]; simp [h']))
      · exact Or.inr (hT _ (by rw [htl]; simp [h']))
    have kxa : σ xa = σ' xa := (agree_loc h (hT (.write (loc xa)) (by rw [htl]; simp)) (x := xa) rfl).1
    have kr1 : R r₁ = R' r₁ := (agree_loc h (hT (.read (loc r₁)) (by rw [htl]; simp)) (x := r₁) rfl).2
    have kr2 : R r₂ = R' r₂ := (agree_loc h (hT (.read (loc r₂)) (by rw [htl]; simp)) (x := r₂) rfl).2
    have hxa' : σ' xa = some v := by rw [← kxa]; exact hx
    have hr1' : R' r₁ = some (m₁, q₁) := by rw [← kr1]; exact h1
    have hr2' : R' r₂ = some (m₂, q₂) := by rw [← kr2]; exact h2
    have hAg1 : Agree T (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂)))
        (setSlot (setSlot σ' xa none) xp (some v))
        (setR (setR R' a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) :=
      agree_bind (agree_bind (agree_setSlot (agree_setSlot h xa none) xp (some v)) a₁ _) a₂ _
    obtain ⟨hT1', hEfb⟩ := locality_aux body _ _ _ _ tb T hT1 hTb hAg1
    rcases hEf : effects (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body with _ | Ub
    · rw [eval_effects, hEf] at hEv
      simp at hEv
    have hAb : applyAll Ub (setSlot (setSlot σ xa none) xp (some v))
        (setR (setR R a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) = some (σb, Rb) := by
      rw [eval_effects, hEf] at hEv
      exact hEv
    have hEf' : effects (setSlot (setSlot σ' xa none) xp (some v))
        (setR (setR R' a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body = some Ub := hEfb.trans hEf
    obtain ⟨σb', Rb', hAb', hAgb⟩ := agree_applyAll Ub
      (fun u hu => hTb _ (effects_traced hT1 hEf u hu)) hAg1 hAb
    have hEvp : eval (setSlot (setSlot σ' xa none) xp (some v))
        (setR (setR R' a₁ (some (m₁, q₁))) a₂ (some (m₂, q₂))) body = some (σb', Rb') := by
      rw [eval_effects, hEf']
      exact hAb'
    have kout : σb out = σb' out ∧ Rb out = Rb' out := by
      rcases hoT with h' | h'
      · exact agree_loc hAgb h' (x := out) rfl
      · exact agree_loc hAgb h' (x := out) rfl
    have hRL : restoreR R (a₁ :: a₂ :: bindsOf Ub) = restoreR R' (a₁ :: a₂ :: bindsOf Ub) := by
      unfold restoreR
      apply List.map_congr_left
      intro x hx
      have hxT : Access.write (loc x) ∈ T := by
        rcases List.mem_cons.1 hx with h' | hx
        · rw [h']; exact hT _ (by rw [htl]; simp)
        rcases List.mem_cons.1 hx with h' | hx
        · rw [h']; exact hT _ (by rw [htl]; simp)
        obtain ⟨e', he'⟩ := exists_bind_of_mem_bindsOf Ub hx
        exact hTb _ (effects_traced hT1 hEf _ he')
      rw [(agree_loc h hxT (x := x) rfl).2]
    refine ⟨?_, ?_⟩
    · simp only [trace, hxa', hr1', hr2', hT1', hEvp]
      simp only [← kout.1, ← kout.2]
      exact ht
    · simp only [effects, hx, h1, h2, hEf, hAb, hxa', hr1', hr2', hEf', hAb', hRL]
      simp only [← kout.1, ← kout.2]

/-- (4) Locality: what a command does depends only on what it accesses. -/
theorem locality {c : Cmd} {σ σ' : Store} {R R' : RefEnv} {t : List Access}
    (ht : trace σ R c = some t) (h : Agree t σ R σ' R') :
    trace σ' R' c = some t ∧ effects σ' R' c = effects σ R c :=
  locality_aux c σ σ' R R' t t ht (fun _ ha => ha) h

end Iona
