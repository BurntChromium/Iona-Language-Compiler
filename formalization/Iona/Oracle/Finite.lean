import Iona.Core.Typing

/-!
Finite contexts for the typing oracle. A relation context `Ctx` is a function on all variables;
the oracle works on an association list `FCtx` in which a variable that is not listed is unbound.
`toCtx` is the function a finite context denotes. Every operation the oracle uses on contexts is
given here together with the lemma that it acts on `toCtx` as the relation's operation does:
`put`, `consumeVarF` (the relation's `consumeVar`), `restrictKill` (a row's kill, read back at the
bound variables), and `joinF` (the join of two arms, which the relation leaves existential).
-/

namespace Iona.Oracle

/-- A finite context: a list of bindings. The first binding of a variable is the one that counts. -/
abbrev FCtx := List (Var × Entry)

/-- The entry of a variable in a finite context: its first binding, or `none`. -/
def look : FCtx → Var → Option Entry
  | [], _ => none
  | (y, e) :: Γ, x => if x = y then some e else look Γ x

/-- The relation context a finite context denotes. -/
def toCtx (Γ : FCtx) : Ctx := fun x => look Γ x

theorem look_cons (y : Var) (e : Entry) (Γ : FCtx) (x : Var) :
    look ((y, e) :: Γ) x = if x = y then some e else look Γ x := rfl

theorem look_nil (x : Var) : look [] x = none := rfl

theorem look_none_of_not_mem : ∀ (Γ : FCtx) (x : Var), x ∉ Γ.map Prod.fst → look Γ x = none
  | [], _, _ => rfl
  | (y, e) :: Γ, x, h => by
    have hx : x ≠ y := fun h' => h (by simp [h'])
    rw [look_cons, if_neg hx]
    exact look_none_of_not_mem Γ x (fun h' => h (by simp [h']))

theorem mem_of_look : ∀ (Γ : FCtx) (x : Var) (e : Entry), look Γ x = some e → x ∈ Γ.map Prod.fst
  | [], _, _, h => by simp [look_nil] at h
  | (y, e') :: Γ, x, e, h => by
    rw [look_cons] at h
    by_cases hx : x = y
    · simp [hx]
    · rw [if_neg hx] at h
      simp [mem_of_look Γ x e h]

theorem look_append (A B : FCtx) (x : Var) :
    look (A ++ B) x = (look A x).or (look B x) := by
  induction A with
  | nil => simp [look_nil]
  | cons p A ih =>
    obtain ⟨y, e⟩ := p
    rw [List.cons_append, look_cons, look_cons]
    by_cases hx : x = y
    · simp [hx]
    · simp only [if_neg hx, ih]

/-- Bind `x` to `o` (`none` unbinds it), replacing every earlier binding of `x`. -/
def put (Γ : FCtx) (x : Var) : Option Entry → FCtx
  | none => Γ.filter (fun p => decide (p.1 ≠ x))
  | some e => (x, e) :: Γ.filter (fun p => decide (p.1 ≠ x))

theorem look_filter (x : Var) : ∀ (Γ : FCtx) (z : Var),
    look (Γ.filter (fun p => decide (p.1 ≠ x))) z = if z = x then none else look Γ z
  | [], z => by
    by_cases h : z = x <;> simp [look_nil, h]
  | (y, e) :: Γ, z => by
    by_cases hy : y = x
    · subst hy
      rw [List.filter_cons_of_neg (by simp)]
      rw [look_filter y Γ z, look_cons]
      by_cases hz : z = y <;> simp [hz]
    · rw [List.filter_cons_of_pos (by simpa using hy)]
      rw [look_cons, look_filter x Γ z, look_cons]
      by_cases hz : z = y <;> by_cases hzx : z = x <;> simp_all

theorem toCtx_put (Γ : FCtx) (x : Var) (o : Option Entry) :
    toCtx (put Γ x o) = setC (toCtx Γ) x o := by
  funext z
  cases o with
  | none => simp only [put, toCtx, setC, look_filter]
  | some e =>
    simp only [put, toCtx, setC, look_cons, look_filter]
    by_cases hz : z = x
    · simp [hz]
    · simp [hz]

/-- Apply an entry map to every binding, keeping the variables. -/
def mapE (g : Entry → Entry) (Γ : FCtx) : FCtx := Γ.map (fun p => (p.1, g p.2))

theorem look_mapE (g : Entry → Entry) : ∀ (Γ : FCtx) (z : Var),
    look (mapE g Γ) z = (look Γ z).map g
  | [], z => by simp [mapE, look_nil]
  | (y, e) :: Γ, z => by
    simp only [mapE, List.map_cons] at *
    rw [look_cons, look_cons]
    by_cases hz : z = y
    · simp [hz]
    · simp only [if_neg hz]
      exact look_mapE g Γ z

/-- The write-kill of a consume at `p`, on one entry: a reference comparable with `p` dies. -/
def killEntry (p : Path) : Entry → Entry
  | .ref m ps τ => if ps.any (compB p) then .gone else .ref m ps τ
  | e => e

theorem killC_toCtx (p : Path) (Γ : FCtx) (z : Var) :
    killC p (toCtx Γ) z = (look Γ z).map (killEntry p) := by
  unfold killC toCtx
  cases hz : look Γ z with
  | none => rfl
  | some e =>
    cases e with
    | owned τ => rfl
    | gone => rfl
    | ref m ps τ =>
      simp only [Option.map_some, killEntry]
      by_cases hc : ps.any (compB p) = true <;> simp [hc]

/-- Consume the owner in `y`: `y` becomes `gone` and every reference comparable with it dies. -/
def consumeVarF (Γ : FCtx) (y : Var) : FCtx :=
  mapE (killEntry ⟨y, []⟩) (put Γ y (some .gone))

theorem toCtx_consumeVarF (Γ : FCtx) (y : Var) :
    toCtx (consumeVarF Γ y) = consumeVar (toCtx Γ) y := by
  have h1 : toCtx (put Γ y (some .gone)) = setC (toCtx Γ) y (some .gone) := toCtx_put _ _ _
  unfold consumeVar
  rw [← h1]
  funext z
  simp only [consumeVarF, toCtx, look_mapE]
  rw [killC_toCtx]

/-- The finite form of a row's kill: the kill is evaluated on the denoted context and read back at
the bound variables. Exact when the kill never binds a variable that is unbound (see `toCtx_restrictKill`). -/
def restrictKill (K : Kill) (w : Path) (tw : Ty) (Γ : FCtx) : FCtx :=
  Γ.filterMap (fun p => (K w tw (toCtx Γ) p.1).map (fun e => (p.1, e)))

theorem look_filterMap (V : Var → Option Entry) : ∀ (Γ : FCtx) (z : Var),
    look (Γ.filterMap (fun p => (V p.1).map (fun e => (p.1, e)))) z =
      if z ∈ Γ.map Prod.fst then V z else none
  | [], z => by simp [look_nil]
  | (y, e) :: Γ, z => by
    have ih := look_filterMap V Γ z
    by_cases hz : z = y
    · subst hz
      cases hv : V z with
      | none => simp [hv, ih]
      | some v => simp [hv, look_cons]
    · cases hv : V y with
      | none =>
        simp only [List.filterMap_cons, hv, Option.map_none]
        rw [ih]
        by_cases hm : z ∈ Γ.map Prod.fst <;> simp [hm, hz]
      | some v =>
        simp only [List.filterMap_cons, hv, Option.map_some]
        rw [look_cons, if_neg hz, ih]
        by_cases hm : z ∈ Γ.map Prod.fst <;> simp [hm, hz]

theorem toCtx_restrictKill (K : Kill) (w : Path) (tw : Ty) (Γ : FCtx)
    (hK : ∀ z, toCtx Γ z = none → K w tw (toCtx Γ) z = none) :
    toCtx (restrictKill K w tw Γ) = K w tw (toCtx Γ) := by
  funext z
  unfold restrictKill toCtx
  rw [look_filterMap]
  by_cases hz : z ∈ Γ.map Prod.fst
  · simp [hz]
  · simp only [hz, if_false]
    exact (hK z (look_none_of_not_mem Γ z hz)).symm

/-- Apply a kill once for each path in a list, in order. -/
def killAllF (K : Kill) (ws : List (Path × Ty)) (Γ : FCtx) : FCtx :=
  ws.foldl (fun Γ w => restrictKill K w.1 w.2 Γ) Γ

theorem killAllF_cons (K : Kill) (w : Path × Ty) (ws : List (Path × Ty)) (Γ : FCtx) :
    killAllF K (w :: ws) Γ = killAllF K ws (restrictKill K w.1 w.2 Γ) := rfl

theorem toCtx_killAllF (K : Kill)
    (hK : ∀ (w : Path) (tw : Ty) (Γ : Ctx) (z : Var), Γ z = none → K w tw Γ z = none) :
    ∀ (ws : List (Path × Ty)) (Γ : FCtx), toCtx (killAllF K ws Γ) = killAll K ws (toCtx Γ)
  | [], Γ => rfl
  | w :: ws, Γ => by
    have h := toCtx_killAllF K hK ws (restrictKill K w.1 w.2 Γ)
    have hr := toCtx_restrictKill K w.1 w.2 Γ (fun z hz => hK w.1 w.2 (toCtx Γ) z hz)
    rw [killAllF_cons, h, hr]
    rfl

/-! ### Joins -/

/-- An entry is not an owner (a reference, a consumed slot, or nothing). -/
def nonOwned : Option Entry → Bool
  | some (.owned _) => false
  | _ => true

/-- The join of two arm entries. `some r` is the joined entry `r`; `none` is a conflict: the arms
own different things at one variable. Two references of the same mode and type join to the union
of their origins (the new origins only, so that repeated joins do not grow the lists). Any other
pair of non-owners joins to `gone`. Equal non-references join to themselves. -/
def joinE : Option Entry → Option Entry → Option (Option Entry)
  | some (.ref m ps τ), some (.ref m' ps' τ') =>
      if m = m' ∧ τ = τ' then some (some (.ref m (ps ++ ps'.filter (fun p => decide (p ∉ ps))) τ))
      else some (some .gone)
  | e₁, e₂ =>
      if e₁ = e₂ then some e₁
      else if nonOwned e₁ && nonOwned e₂ then some (some .gone) else none

/-- The variables of a finite context, followed by those of the second one not in the first. -/
def joinKeyList (Γ₁ Γ₂ : FCtx) : List Var :=
  Γ₁.map Prod.fst ++ (Γ₂.map Prod.fst).filter (fun x => decide (x ∉ Γ₁.map Prod.fst))

/-- Add the joined entry `r` of `x` to `out`, if it is bound. -/
def extend (x : Var) (r : Option Entry) (out : FCtx) : FCtx :=
  match r with
  | some e => (x, e) :: out
  | none => out

theorem look_extend_some (x : Var) (e : Entry) (out : FCtx) :
    look (extend x (some e) out) x = some e := by
  simp [extend, look_cons]

theorem look_extend_ne (x : Var) (r : Option Entry) (out : FCtx) (z : Var) (hz : z ≠ x) :
    look (extend x r out) z = look out z := by
  cases r with
  | none => rfl
  | some e => simp [extend, look_cons, hz]

/-- The joined context over a list of variables; `none` if some variable conflicts. -/
def joinKeys (Γ₁ Γ₂ : FCtx) : List Var → Option FCtx
  | [] => some []
  | x :: xs =>
    match joinE (look Γ₁ x) (look Γ₂ x) with
    | none => none
    | some r =>
      match joinKeys Γ₁ Γ₂ xs with
      | none => none
      | some out => some (extend x r out)

/-- The join of two arm contexts. -/
def joinF (Γ₁ Γ₂ : FCtx) : Option FCtx := joinKeys Γ₁ Γ₂ (joinKeyList Γ₁ Γ₂)

theorem joinKeys_spec (Γ₁ Γ₂ : FCtx) : ∀ (ks : List Var) (out : FCtx),
    joinKeys Γ₁ Γ₂ ks = some out →
      (∀ z ∈ ks, joinE (look Γ₁ z) (look Γ₂ z) = some (look out z)) ∧
      (∀ z, z ∉ ks → look out z = none)
  | [], out, h => by
    simp only [joinKeys, Option.some.injEq] at h
    subst h
    exact ⟨fun z hz => absurd hz (List.not_mem_nil), fun z _ => look_nil z⟩
  | x :: xs, out, h => by
    simp only [joinKeys] at h
    split at h
    · simp at h
    · rename_i r hr
      split at h
      · simp at h
      · rename_i out' hs
        have hh := Option.some.inj h
        subst hh
        obtain ⟨ih1, ih2⟩ := joinKeys_spec Γ₁ Γ₂ xs out' hs
        have hx : look (extend x r out') x = r := by
          cases r with
          | some e => exact look_extend_some x e out'
          | none =>
            show look out' x = none
            by_cases hxs : x ∈ xs
            · have h1 := ih1 x hxs
              rw [hr] at h1
              exact (Option.some.inj h1).symm
            · exact ih2 x hxs
        have hrest : ∀ z, z ≠ x → look (extend x r out') z = look out' z :=
          fun z hz => look_extend_ne x r out' z hz
        constructor
        · intro z hz
          rcases List.mem_cons.mp hz with hzx | hz'
          · rw [hzx, hx, hr]
          · by_cases hzx : z = x
            · rw [hzx, hx, hr]
            · rw [hrest z hzx]
              exact ih1 z hz'
        · intro z hz
          have hzx : z ≠ x := by
            intro e
            exact hz (by simp [e])
          have hzxs : z ∉ xs := by
            intro e
            exact hz (by simp [e])
          rw [hrest z hzx]
          exact ih2 z hzxs

/-- The join of two arm contexts is the entry-wise join: wherever the arms are joinable, the joined
context holds the joined entry. -/
theorem joinF_spec {Γ₁ Γ₂ J : FCtx} (h : joinF Γ₁ Γ₂ = some J) :
    ∀ z, joinE (look Γ₁ z) (look Γ₂ z) = some (look J z) := by
  intro z
  obtain ⟨h1, h2⟩ := joinKeys_spec Γ₁ Γ₂ _ J h
  by_cases hz : z ∈ joinKeyList Γ₁ Γ₂
  · exact h1 z hz
  · have hk1 : z ∉ Γ₁.map Prod.fst := fun e => hz (by simp [joinKeyList, e])
    have hk2 : z ∉ Γ₂.map Prod.fst := fun e => hz (by
      simp [joinKeyList, e, hk1])
    rw [look_none_of_not_mem Γ₁ z hk1, look_none_of_not_mem Γ₂ z hk2, h2 z hz]
    rfl

end Iona.Oracle
