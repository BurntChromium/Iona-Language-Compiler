import Iona.Store.Swap

/-!
Resolution after a write. A write at a path changes the resolution of a path it extends, or of a
path it is a prefix of, only in the way the written value dictates: two stores that resolve a path
alike still resolve it alike after the same write.
-/

namespace Iona

/-- Writing a value at a path leaves the value at every path of the same root `setSlot`-shape.
The root of a path that is set again is the same tree. -/
theorem resolve_setSlot_some (σ : Store) (x : Var) (R2 : Val) (q : Path) (hq : q.root = x) :
    resolve (setSlot σ x (some R2)) q = R2.get q.steps := by
  unfold resolve
  simp [setSlot, hq]

/-- Setting a path to `v` leaves the value there equal to `v`'s own value at the root, whatever the
tree it sits in. -/
theorem set_get_const : ∀ (s : List Step) (R R2 v : Val), R.set s v = some R2 →
    R2.get s = v.get []
  | [], R, R2, v, h => by
    cases R <;> simp [Val.set] at h <;> subst h <;> rfl
  | x :: s, R, R2, v, h => by
    cases R with
    | hole => simp [Val.set] at h
    | int n => cases x <;> simp [Val.set] at h
    | pair a b =>
      cases x with
      | fst =>
        obtain ⟨a', ha', rfl⟩ := set_pair_fst h
        simpa [Val.get] using set_get_const s a a' v ha'
      | snd =>
        obtain ⟨b', hb', rfl⟩ := set_pair_snd h
        simpa [Val.get] using set_get_const s b b' v hb'
      | inl => simp [Val.set] at h
      | inr => simp [Val.set] at h
    | inl a =>
      cases x with
      | inl =>
        obtain ⟨a', ha', rfl⟩ := set_inl h
        simpa [Val.get] using set_get_const s a a' v ha'
      | _ => simp [Val.set] at h
    | inr b =>
      cases x with
      | inr =>
        obtain ⟨b', hb', rfl⟩ := set_inr h
        simpa [Val.get] using set_get_const s b b' v hb'
      | _ => simp [Val.set] at h

/-- Setting a path at a shared prefix: the value reached at the prefix depends on the write only,
not on the tree it was written into. -/
theorem set_get_eq : ∀ (s t : List Step) (R R' R2 R2' v : Val), R.get s = R'.get s →
    R.set (s ++ t) v = some R2 → R'.set (s ++ t) v = some R2' → R2.get s = R2'.get s
  | [], t, R, R', R2, R2', v, hg, h, h' => by
    have hR : R ≠ .hole := by
      rintro rfl
      simp [Val.set] at h
    have hR' : R' ≠ .hole := by
      rintro rfl
      simp [Val.set] at h'
    rw [get_nil_of_ne_hole hR, get_nil_of_ne_hole hR'] at hg
    obtain rfl := Option.some.inj hg
    have h0 : R.set t v = some R2 := h
    have h0' : R.set t v = some R2' := h'
    obtain rfl := Option.some.inj (h0.symm.trans h0')
    rfl
  | x :: s, t, R, R', R2, R2', v, hg, h, h' => by
    rw [List.cons_append] at h h'
    cases R with
    | hole => simp [Val.set] at h
    | int n => cases x <;> simp [Val.set] at h
    | pair a b =>
      cases x with
      | fst =>
        obtain ⟨a2, ha2, rfl⟩ := set_pair_fst h
        cases R' with
        | pair a' b' =>
          obtain ⟨a2', ha2', rfl⟩ := set_pair_fst h'
          exact set_get_eq s t a a' a2 a2' v hg ha2 ha2'
        | hole => simp [Val.set] at h'
        | int n => simp [Val.set] at h'
        | inl c => simp [Val.set] at h'
        | inr c => simp [Val.set] at h'
      | snd =>
        obtain ⟨b2, hb2, rfl⟩ := set_pair_snd h
        cases R' with
        | pair a' b' =>
          obtain ⟨b2', hb2', rfl⟩ := set_pair_snd h'
          exact set_get_eq s t b b' b2 b2' v hg hb2 hb2'
        | hole => simp [Val.set] at h'
        | int n => simp [Val.set] at h'
        | inl c => simp [Val.set] at h'
        | inr c => simp [Val.set] at h'
      | inl => simp [Val.set] at h
      | inr => simp [Val.set] at h
    | inl a =>
      cases x with
      | inl =>
        obtain ⟨a2, ha2, rfl⟩ := set_inl h
        cases R' with
        | inl a' =>
          obtain ⟨a2', ha2', rfl⟩ := set_inl h'
          exact set_get_eq s t a a' a2 a2' v hg ha2 ha2'
        | hole => simp [Val.set] at h'
        | int n => simp [Val.set] at h'
        | pair c d => simp [Val.set] at h'
        | inr c => simp [Val.set] at h'
      | _ => simp [Val.set] at h
    | inr b =>
      cases x with
      | inr =>
        obtain ⟨b2, hb2, rfl⟩ := set_inr h
        cases R' with
        | inr b' =>
          obtain ⟨b2', hb2', rfl⟩ := set_inr h'
          exact set_get_eq s t b b' b2 b2' v hg hb2 hb2'
        | hole => simp [Val.set] at h'
        | int n => simp [Val.set] at h'
        | pair c d => simp [Val.set] at h'
        | inl c => simp [Val.set] at h'
      | _ => simp [Val.set] at h

/-- A write at `p` gives the same resolution at each path that the two stores resolve alike. -/
theorem resolve_write_agree {σ σ' σ₁ σ₁' : Store} {p q : Path} {v : Val}
    (hw : write σ p v = some σ₁) (hw' : write σ' p v = some σ₁')
    (hq : resolve σ q = resolve σ' q) : resolve σ₁ q = resolve σ₁' q := by
  by_cases hc : Path.Comparable p q
  · rcases hc with ⟨hr, t', ht'⟩ | ⟨hr, t', ht'⟩
    · obtain ⟨R0, R2, -, hS, rfl⟩ := (write_iff _ _ _ _).1 hw
      obtain ⟨R0', R2', -, hS', rfl⟩ := (write_iff _ _ _ _).1 hw'
      rw [resolve_setSlot_some _ _ _ _ hr.symm, resolve_setSlot_some _ _ _ _ hr.symm, ht',
        get_append, get_append, set_get_const _ _ _ _ hS, set_get_const _ _ _ _ hS']
    · obtain ⟨R0, R2, hR0, hS, rfl⟩ := (write_iff _ _ _ _).1 hw
      obtain ⟨R0', R2', hR0', hS', rfl⟩ := (write_iff _ _ _ _).1 hw'
      have hg : R0.get q.steps = R0'.get q.steps := by
        unfold resolve at hq
        rw [hr, hR0, hR0'] at hq
        exact hq
      rw [resolve_setSlot_some _ _ _ _ hr, resolve_setSlot_some _ _ _ _ hr]
      rw [ht'] at hS hS'
      exact set_get_eq q.steps t' R0 R0' R2 R2' v hg hS hS'
  · rw [write_incomparable hw hc, write_incomparable hw' hc]
    exact hq

end Iona
