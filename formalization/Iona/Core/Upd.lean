import Iona.Core.Trace
import Iona.Store.Swap

/-!
Single state updates and their commutation. An update is a root slot assignment, a write at a path,
or a `RefEnv` binding. Two updates at incomparable paths commute (`diamond`), and an update leaves
every path incomparable with it unchanged (`apply_resolve`, `apply_slot`, `apply_ref`).
-/

namespace Iona

/-- A state update: a store slot set to an optional value, a write at a path, or a `RefEnv`
binding. -/
inductive Upd where
  | slot (x : Var) (o : Option Val)
  | put (p : Path) (v : Val)
  | bind (x : Var) (e : Option (Mode × Path))

namespace Upd

/-- The path an update touches: a local name for a slot or a binding, the written path for a
write. -/
def path : Upd → Path
  | slot x _ => loc x
  | put p _ => p
  | bind x _ => loc x

/-- Apply an update to a state. A write fails where the path does not resolve. -/
def apply : Upd → Store → RefEnv → Option (Store × RefEnv)
  | slot x o, σ, R => some (setSlot σ x o, R)
  | put p v, σ, R => (write σ p v).map (fun σ' => (σ', R))
  | bind x e, σ, R => some (σ, setR R x e)

theorem apply_slot_eq {x : Var} {o : Option Val} {σ σ' : Store} {R R' : RefEnv} :
    (slot x o).apply σ R = some (σ', R') ↔ setSlot σ x o = σ' ∧ R = R' := by
  simp [apply, eq_comm]

theorem apply_put_eq {p : Path} {v : Val} {σ σ' : Store} {R R' : RefEnv} :
    (put p v).apply σ R = some (σ', R') ↔ write σ p v = some σ' ∧ R = R' := by
  unfold apply
  cases h : write σ p v <;> simp [h, eq_comm]

theorem apply_bind_eq {x : Var} {e : Option (Mode × Path)} {σ σ' : Store} {R R' : RefEnv} :
    (bind x e).apply σ R = some (σ', R') ↔ σ = σ' ∧ setR R x e = R' := by
  simp [apply, eq_comm]

end Upd

/-- Apply a list of updates in order. -/
def applyAll : List Upd → Store → RefEnv → Option (Store × RefEnv)
  | [], σ, R => some (σ, R)
  | u :: us, σ, R => (u.apply σ R).bind (fun s => applyAll us s.1 s.2)

/-- Binding two distinct names commutes. -/
theorem setR_comm (R : RefEnv) {x y : Var} (hxy : x ≠ y) (e f : Option (Mode × Path)) :
    setR (setR R x e) y f = setR (setR R y f) x e := by
  funext z
  unfold setR
  by_cases hzy : z = y <;> by_cases hzx : z = x <;> simp_all

/-- A path is comparable with a local name exactly when it lies in that name's root. -/
theorem comp_loc_iff (x : Var) (p : Path) : Path.Comparable (loc x) p ↔ p.root = x := by
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact h.symm
    · exact h
  · intro h
    exact Or.inl ⟨h.symm, p.steps, by simp [loc]⟩

/-- Two local names are comparable exactly when they are equal. -/
theorem comp_loc_loc (x y : Var) : Path.Comparable (loc x) (loc y) ↔ x = y := by
  rw [comp_loc_iff]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- Two updates at incomparable paths commute: if both succeed from one state, the other order
succeeds from either successor, with the same result. -/
theorem diamond {u v : Upd} (hc : ¬ Path.Comparable u.path v.path) {σ σ1 σ2 : Store}
    {R R1 R2 : RefEnv} (hu : u.apply σ R = some (σ1, R1)) (hv : v.apply σ R = some (σ2, R2)) :
    ∃ σ3 R3, v.apply σ1 R1 = some (σ3, R3) ∧ u.apply σ2 R2 = some (σ3, R3) := by
  cases u with
  | slot x o =>
    cases v with
    | slot y o' =>
      rw [Upd.apply_slot_eq] at hu hv
      have hxy : x ≠ y := fun e => hc (by subst e; exact (comp_loc_loc x x).2 rfl)
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨setSlot (setSlot σ y o') x o, R, ?_, ?_⟩
      · rw [Upd.apply_slot_eq]; exact ⟨setSlot_comm σ hxy o o', rfl⟩
      · rw [Upd.apply_slot_eq]; exact ⟨rfl, rfl⟩
    | put q w =>
      rw [Upd.apply_slot_eq] at hu
      rw [Upd.apply_put_eq] at hv
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨hw, rfl⟩ := hv
      have hq : q.root ≠ x := fun e => hc ((comp_loc_iff x q).2 e)
      refine ⟨setSlot σ2 x o, R, ?_, ?_⟩
      · rw [Upd.apply_put_eq]
        exact ⟨(write_setSlot_iff σ (setSlot σ2 x o) o q w hq).2 ⟨σ2, hw, rfl⟩, rfl⟩
      · rw [Upd.apply_slot_eq]; exact ⟨rfl, rfl⟩
    | bind y f =>
      rw [Upd.apply_slot_eq] at hu
      rw [Upd.apply_bind_eq] at hv
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨setSlot σ x o, setR R y f, ?_, ?_⟩
      · rw [Upd.apply_bind_eq]; exact ⟨rfl, rfl⟩
      · rw [Upd.apply_slot_eq]; exact ⟨rfl, rfl⟩
  | put p w =>
    cases v with
    | slot y o' =>
      rw [Upd.apply_put_eq] at hu
      rw [Upd.apply_slot_eq] at hv
      obtain ⟨hu1, rfl⟩ := hu
      obtain ⟨rfl, rfl⟩ := hv
      have hp : p.root ≠ y := fun e => hc (Or.symm ((comp_loc_iff y p).2 e))
      refine ⟨setSlot σ1 y o', R, ?_, ?_⟩
      · rw [Upd.apply_slot_eq]; exact ⟨rfl, rfl⟩
      · rw [Upd.apply_put_eq]
        exact ⟨(write_setSlot_iff σ (setSlot σ1 y o') o' p w hp).2 ⟨σ1, hu1, rfl⟩, rfl⟩
    | put q w' =>
      rw [Upd.apply_put_eq] at hu hv
      obtain ⟨hu1, rfl⟩ := hu
      obtain ⟨hv1, rfl⟩ := hv
      obtain ⟨u0, hu0⟩ := (write_isSome_iff_resolve σ q w').1 ⟨σ2, hv1⟩
      have hc' : ¬ Path.Comparable p q := hc
      have hr : resolve σ1 q = some u0 := by rw [write_incomparable hu1 hc']; exact hu0
      obtain ⟨σ3, h3⟩ := write_exists w' hr
      obtain ⟨σ2', h2', h2''⟩ := write_write_comm hc' hu1 h3
      have h2c : write σ q w' = some σ2' := h2'
      rw [hv1] at h2c
      obtain rfl := Option.some.inj h2c
      exact ⟨σ3, R, by rw [Upd.apply_put_eq]; exact ⟨h3, rfl⟩,
        by rw [Upd.apply_put_eq]; exact ⟨h2'', rfl⟩⟩
    | bind y f =>
      rw [Upd.apply_put_eq] at hu
      rw [Upd.apply_bind_eq] at hv
      obtain ⟨hu1, rfl⟩ := hu
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨σ1, setR R y f, ?_, ?_⟩
      · rw [Upd.apply_bind_eq]; exact ⟨rfl, rfl⟩
      · rw [Upd.apply_put_eq]; exact ⟨hu1, rfl⟩
  | bind x e =>
    cases v with
    | slot y o' =>
      rw [Upd.apply_bind_eq] at hu
      rw [Upd.apply_slot_eq] at hv
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨rfl, rfl⟩ := hv
      refine ⟨setSlot σ y o', setR R x e, ?_, ?_⟩
      · rw [Upd.apply_slot_eq]; exact ⟨rfl, rfl⟩
      · rw [Upd.apply_bind_eq]; exact ⟨rfl, rfl⟩
    | put q w =>
      rw [Upd.apply_bind_eq] at hu
      rw [Upd.apply_put_eq] at hv
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨hv1, rfl⟩ := hv
      refine ⟨σ2, setR R x e, ?_, ?_⟩
      · rw [Upd.apply_put_eq]; exact ⟨hv1, rfl⟩
      · rw [Upd.apply_bind_eq]; exact ⟨rfl, rfl⟩
    | bind y f =>
      rw [Upd.apply_bind_eq] at hu hv
      obtain ⟨rfl, rfl⟩ := hu
      obtain ⟨rfl, rfl⟩ := hv
      have hxy : x ≠ y := fun e => hc (by subst e; exact (comp_loc_loc x x).2 rfl)
      refine ⟨σ, setR (setR R x e) y f, ?_, ?_⟩
      · rw [Upd.apply_bind_eq]; exact ⟨rfl, rfl⟩
      · rw [Upd.apply_bind_eq]; exact ⟨rfl, (setR_comm R hxy e f).symm⟩

/-- An update leaves the resolution of every path incomparable with it unchanged. -/
theorem apply_resolve {u : Upd} {p : Path} {σ σ' : Store} {R R' : RefEnv}
    (hc : ¬ Path.Comparable u.path p) (h : u.apply σ R = some (σ', R')) :
    resolve σ' p = resolve σ p := by
  cases u with
  | slot x o =>
    rw [Upd.apply_slot_eq] at h
    have hr : p.root ≠ x := fun e => hc ((comp_loc_iff x p).2 e)
    obtain ⟨rfl, -⟩ := h
    unfold resolve
    rw [setSlot_at _ _ _ hr]
  | put q w =>
    rw [Upd.apply_put_eq] at h
    exact write_incomparable h.1 hc
  | bind x e =>
    rw [Upd.apply_bind_eq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

/-- An update leaves the store slot of every local name incomparable with it unchanged. -/
theorem apply_slot_root {u : Upd} {y : Var} {σ σ' : Store} {R R' : RefEnv}
    (hc : ¬ Path.Comparable u.path (loc y)) (h : u.apply σ R = some (σ', R')) :
    σ' y = σ y := by
  cases u with
  | slot x o =>
    rw [Upd.apply_slot_eq] at h
    have hr : y ≠ x := fun e => hc ((comp_loc_loc x y).2 e.symm)
    obtain ⟨rfl, -⟩ := h
    exact setSlot_at _ _ _ hr
  | put q w =>
    rw [Upd.apply_put_eq] at h
    have hr : y ≠ q.root := fun e => hc ((comp_loc_iff y q).2 e.symm |> Or.symm)
    exact write_slot h.1 y hr
  | bind x e =>
    rw [Upd.apply_bind_eq] at h
    obtain ⟨rfl, -⟩ := h
    rfl

/-- An update leaves the binding of every local name incomparable with it unchanged. -/
theorem apply_ref {u : Upd} {r : Var} {σ σ' : Store} {R R' : RefEnv}
    (hc : ¬ Path.Comparable u.path (loc r)) (h : u.apply σ R = some (σ', R')) :
    R' r = R r := by
  cases u with
  | slot x o =>
    rw [Upd.apply_slot_eq] at h
    rw [← h.2]
  | put q w =>
    rw [Upd.apply_put_eq] at h
    rw [← h.2]
  | bind x e =>
    rw [Upd.apply_bind_eq] at h
    obtain ⟨-, rfl⟩ := h
    have hr : r ≠ x := fun e' => hc ((comp_loc_loc x r).2 e'.symm)
    unfold setR
    simp [hr]

/-- Applying one update before a list of updates, when it is incomparable with all of them. -/
theorem diamond_list {u : Upd} : ∀ (vs : List Upd), (∀ v ∈ vs, ¬ Path.Comparable u.path v.path) →
    ∀ {σ σ' σ2 : Store} {R R' R2 : RefEnv},
    u.apply σ R = some (σ', R') → applyAll vs σ R = some (σ2, R2) →
    ∃ σ3 R3, applyAll vs σ' R' = some (σ3, R3) ∧ u.apply σ2 R2 = some (σ3, R3)
  | [], _, σ, σ', σ2, R, R', R2, hu, h => by
    simp only [applyAll, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨σ', R', by simp [applyAll], hu⟩
  | v :: vs, hc, σ, σ', σ2, R, R', R2, hu, h => by
    simp only [applyAll] at h
    rcases hv : v.apply σ R with _ | ⟨σ1, R1⟩
    · simp [hv] at h
    · rw [hv] at h
      simp only [Option.bind_some] at h
      obtain ⟨σ4, R4, h4, hu4⟩ := diamond (hc v (List.mem_cons_self)) hu hv
      obtain ⟨σ5, R5, h5, hu5⟩ := diamond_list vs (fun w hw => hc w (List.mem_cons_of_mem _ hw))
        hu4 h
      exact ⟨σ5, R5, by simp only [applyAll]; rw [h4]; simp only [Option.bind_some]; exact h5, hu5⟩

end Iona
