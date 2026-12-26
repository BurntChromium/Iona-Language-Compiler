import Iona.Oracle.Check

/-!
Helper lemmas for the soundness proof of the oracle: reading `Except` results, the kill
hypothesis, membership of looked-up entries, and the join and call facts the rules need.
-/

namespace Iona.Oracle

/-- A row's kill never binds a variable that is unbound (it only turns references into `gone`). -/
def KillNone (E : Row) : Prop :=
  ∀ (w : Path) (tw : Ty) (Γ : Ctx) (z : Var), Γ z = none → E.kill w tw Γ z = none

theorem toCtx_look (Γ : FCtx) (x : Var) : toCtx Γ x = look Γ x := rfl

theorem bind_ok {ε α β : Type} {e : Except ε α} {f : α → Except ε β} {y : β}
    (h : (e >>= f) = .ok y) : ∃ a, e = .ok a ∧ f a = .ok y := by
  cases e with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem guardB_ok {b : Bool} {r : Rule} {w : Why} {u : Unit} (h : guardB b r w = .ok u) :
    b = true := by
  unfold guardB at h
  cases b with
  | false => cases h
  | true => rfl

theorem ownedTy_eq : ∀ (e : Option Entry) (τ : Ty), ownedTy e = some τ → e = some (.owned τ)
  | none, _, h => by simp [ownedTy] at h
  | some (.owned τ'), τ, h => by
    have : τ' = τ := by simpa [ownedTy] using h
    subst this
    rfl
  | some (.ref _ _ _), _, h => by simp [ownedTy] at h
  | some .gone, _, h => by simp [ownedTy] at h

theorem ownedOr_ok {e : Option Entry} {r : Rule} {w : Why} {τ : Ty}
    (h : ownedOr e r w = .ok τ) : e = some (.owned τ) := by
  unfold ownedOr at h
  split at h
  · rename_i τ' hτ'
    cases h
    exact ownedTy_eq e _ hτ'
  · cases h

theorem look_mem_entry : ∀ (Γ : FCtx) (x : Var) (e : Entry), look Γ x = some e → (x, e) ∈ Γ
  | [], _, _, h => by simp [look_nil] at h
  | (y, e') :: Γ, x, e, h => by
    rw [look_cons] at h
    by_cases hx : x = y
    · subst hx
      rw [if_pos rfl] at h
      cases h
      exact List.mem_cons_self
    · rw [if_neg hx] at h
      exact List.mem_cons_of_mem _ (look_mem_entry Γ x e h)

/-- A reference-free, owner-free check on a finite context transfers to its denotation. -/
theorem all_entries_owned {Γ : FCtx} {out : Var} (h : ownedOnlyAt out Γ = true) (x : Var)
    (τ : Ty) (hx : toCtx Γ x = some (.owned τ)) : x = out := by
  have hm := look_mem_entry Γ x _ hx
  unfold ownedOnlyAt at h
  rw [List.all_eq_true] at h
  have := h _ hm
  simpa using this

theorem no_entries_owned {Γ : FCtx} (h : noOwned Γ = true) (x : Var) (τ : Ty) :
    toCtx Γ x ≠ some (.owned τ) := by
  intro hx
  have hm := look_mem_entry Γ x _ hx
  unfold noOwned at h
  rw [List.all_eq_true] at h
  have := h _ hm
  simp at this

theorem killA_none (isAbs : Var → Bool) (dis : Var → Var → Bool) (w : Path) (tw : Ty) (Γ : Ctx)
    (z : Var) (h : Γ z = none) : killA isAbs dis w tw Γ z = none := by
  unfold killA
  simp [h]

/-- A kill that never binds an unbound variable, for the callee row of a call. -/
theorem callRow_keeps (Γc : Ctx) (ρ₁ ρ₂ : Var) (dis' : Var → Var → Bool) (W : List (Path × Ty))
    (Rd : List Path) : KillNone (callRow Γc ρ₁ ρ₂ dis' W Rd) := by
  intro w tw Γ z h
  unfold callRow killA
  simp [h]

theorem closed_keeps : KillNone closed := by
  intro w tw Γ z h
  unfold closed killWT killW
  simp [h]

theorem look_map_gone (Γc : FCtx) (z : Var) :
    look (Γc.map (fun p => (p.1, Entry.gone))) z = (look Γc z).map (fun _ => Entry.gone) :=
  look_mapE (fun _ => Entry.gone) Γc z

/-- The callee context denoted by `calleeF`. -/
theorem toCtx_calleeF (Γc : FCtx) (a₁ a₂ xp ρ₁ ρ₂ : Var) (m₁ m₂ : Mode) (t₁ t₂ t : Ty) :
    toCtx (calleeF Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t) =
      calleeCtx (toCtx Γc) a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t := by
  funext z
  rw [toCtx_look]
  unfold calleeF calleeCtx
  rw [look_append, look_map_gone]
  simp only [look_cons, look_nil, toCtx_look]
  by_cases h1 : z = a₁
  · subst h1; simp
  by_cases h2 : z = a₂
  · subst h2; simp [h1]
  by_cases h3 : z = xp
  · subst h3; simp [h1, h2]
  by_cases h4 : z = ρ₁ ∨ z = ρ₂
  · rcases h4 with h4 | h4
    · subst h4; simp [h1, h2, h3]
    · subst h4; simp [h1, h2, h3]
  · have hr1 : z ≠ ρ₁ := fun e => h4 (Or.inl e)
    have hr2 : z ≠ ρ₂ := fun e => h4 (Or.inr e)
    cases hc : look Γc z <;> simp [h1, h2, h3, hr1, hr2]

end Iona.Oracle
