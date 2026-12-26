import Iona.Core.Typing

/-!
Footprints. `names c` is every variable that occurs syntactically in `c`, including a call's
callee-side names and body. `Own Γ S` says every owned entry of `Γ` is a name in `S`; typing
preserves it (`own_preserve`), so an owned local that a command can reach is one it names.
-/

namespace Iona

/-- Every variable occurring syntactically in a command, including the names of a call and its
body. -/
def names : Cmd → List Var
  | .skip => []
  | .seq c₁ c₂ => names c₁ ++ names c₂
  | .lit x _ => [x]
  | .move x y => [x, y]
  | .copy x y => [x, y]
  | .pair x a b => [x, a, b]
  | .inl x a _ => [x, a]
  | .inr x b _ => [x, b]
  | .unpair a b x => [a, b, x]
  | .case x y c₁ c₂ => [x, y] ++ names c₁ ++ names c₂
  | .borrow r _ p => [r, p.root]
  | .read x r => [x, r]
  | .assign r y => [r, y]
  | .drop x => [x]
  | .matchRef r y c₁ c₂ => [r, y] ++ names c₁ ++ names c₂
  | .reborrow r s _ => [r, s]
  | .refcopy r s => [r, s]
  | .call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ _ body =>
    [a₁, a₂, r₁, r₂, xp, xa, out, dst, ρ₁, ρ₂] ++ names body

/-- Every owned entry of `Γ` is a name in `S`. -/
def Own (Γ : Ctx) (S : List Var) : Prop := ∀ z, (∃ τ, Γ z = some (.owned τ)) → z ∈ S

theorem own_of_keep {Γ K : Ctx} {S : List Var} (hk : ∀ z, K z = Γ z ∨ K z = some .gone)
    (hO : Own Γ S) : Own K S := by
  intro z ⟨τ, hz⟩
  rcases hk z with h | h
  · exact hO z ⟨τ, h ▸ hz⟩
  · rw [h] at hz
    cases hz

theorem own_setC_owned {Γ : Ctx} {S : List Var} {x : Var} {τ : Ty} (hO : Own Γ S) (hx : x ∈ S) :
    Own (setC Γ x (some (.owned τ))) S := by
  intro z ⟨τ', hz⟩
  by_cases h : z = x
  · rw [h]
    exact hx
  · rw [setC_ne _ _ h] at hz
    exact hO z ⟨τ', hz⟩

theorem own_setC_nonowned {Γ : Ctx} {S : List Var} {x : Var} {e : Option Entry} (hO : Own Γ S)
    (he : ∀ τ, e ≠ some (.owned τ)) : Own (setC Γ x e) S := by
  intro z ⟨τ', hz⟩
  by_cases h : z = x
  · rw [h, setC_self] at hz
    exact (he τ' hz).elim
  · rw [setC_ne _ _ h] at hz
    exact hO z ⟨τ', hz⟩

theorem consumeVar_keep' (Γ : Ctx) (y z : Var) :
    consumeVar Γ y z = Γ z ∨ consumeVar Γ y z = some .gone := by
  unfold consumeVar
  rcases killC_or ⟨y, []⟩ (setC Γ y (some .gone)) z with h | h
  · by_cases hz : z = y
    · subst hz
      right
      rw [h, setC_self]
    · left
      rw [h, setC_ne _ _ hz]
  · right
    exact h

theorem killAll_keep' {K : Kill} (hk : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
    K w tw Δ z = Δ z ∨ K w tw Δ z = some .gone) :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx) (z : Var),
      killAll K ws Γ z = Γ z ∨ killAll K ws Γ z = some .gone
  | [], Γ, z => Or.inl rfl
  | w :: ws, Γ, z => by
    have ih := killAll_keep' hk ws (K w.1 w.2 Γ) z
    show killAll K ws (K w.1 w.2 Γ) z = Γ z ∨ killAll K ws (K w.1 w.2 Γ) z = some .gone
    rcases ih with h | h
    · rcases hk w.1 w.2 Γ z with h' | h'
      · exact Or.inl (h.trans h')
      · exact Or.inr (h.trans h')
    · exact Or.inr h

theorem own_of_below {Γ' Γ : Ctx} {S : List Var} (hb : Below Γ' Γ) (hO : Own Γ S) : Own Γ' S := by
  intro z ⟨τ, hz⟩
  rcases hb z with h | ⟨h, -⟩ | ⟨m, ps, ps₁, τ', h, -⟩
  · exact hO z ⟨τ, h ▸ hz⟩
  · rw [h] at hz
    cases hz
  · rw [h] at hz
    cases hz

/-- Typing preserves `Own` when every name of the command is in `S`. -/
theorem own_preserve {E : Row} {Γ Γ' : Ctx} {c : Cmd} (h : HasCmd E Γ c Γ')
    (hk : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
      E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone) :
    ∀ (S : List Var), (∀ x ∈ names c, x ∈ S) → Own Γ S → Own Γ' S := by
  induction h with
  | skip Γ => intro S _ hO; exact hO
  | @seq E Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro S hS hO
    have hS1 : ∀ x ∈ names c₁, x ∈ S := fun x hx => hS x (by simp [names, hx])
    have hS2 : ∀ x ∈ names c₂, x ∈ S := fun x hx => hS x (by simp [names, hx])
    exact ih2 hk S hS2 (ih1 hk S hS1 hO)
  | @lit E Γ x n hx =>
    intro S hS hO
    exact own_setC_owned hO (hS x (by simp [names]))
  | @move E Γ x y τ hx hy =>
    intro S hS hO
    refine own_setC_owned (own_of_keep (fun z => consumeVar_keep' Γ y z) hO) (hS x (by simp [names]))
  | @copy E Γ x y τ hx hy hc =>
    intro S hS hO
    exact own_setC_owned hO (hS x (by simp [names]))
  | @pair E Γ x a b τa τb hx ha hb =>
    intro S hS hO
    have h1 := own_of_keep (fun z => consumeVar_keep' Γ a z) hO
    have h2 := own_of_keep (fun z => consumeVar_keep' (consumeVar Γ a) b z) h1
    exact own_setC_owned h2 (hS x (by simp [names]))
  | @inl E Γ x a τa t hx ha =>
    intro S hS hO
    exact own_setC_owned (own_of_keep (fun z => consumeVar_keep' Γ a z) hO) (hS x (by simp [names]))
  | @inr E Γ x b τb s hx hb =>
    intro S hS hO
    exact own_setC_owned (own_of_keep (fun z => consumeVar_keep' Γ b z) hO) (hS x (by simp [names]))
  | @unpair E Γ a b x τa τb hx ha hb hab =>
    intro S hS hO
    have h1 := own_of_keep (fun z => consumeVar_keep' Γ x z) hO
    have h2 := own_setC_owned h1 (hS a (by simp [names]) : a ∈ S) (τ := τa)
    exact own_setC_owned h2 (hS b (by simp [names]))
  | @case E Γ Γ₁ Γ₂ Γ' x y c₁ c₂ a b hx hy h1 h2 hb1 hb2 ih1 ih2 =>
    intro S hS hO
    have hS1 : ∀ z ∈ names c₁, z ∈ S := fun z hz => hS z (by simp [names, hz])
    have hS2 : ∀ z ∈ names c₂, z ∈ S := fun z hz => hS z (by simp [names, hz])
    have hA := own_of_keep (fun z => consumeVar_keep' Γ x z) hO
    have hY := own_setC_owned hA (hS y (by simp [names]) : y ∈ S) (τ := a)
    exact own_of_below hb1 (ih1 hk S hS1 hY)
  | @borrow E Γ r m p τ₀ τ hr hp hat hpl =>
    intro S hS hO
    exact own_setC_nonowned hO (fun τ e => by cases e)
  | @read E Γ x r m P τ hx hr hc hrd =>
    intro S hS hO
    exact own_setC_owned hO (hS x (by simp [names]))
  | @assign E Γ r y P τ hr hy hcr hw =>
    intro S hS hO
    have h1 := own_of_keep (fun z => consumeVar_keep' Γ y z) hO
    exact own_of_keep (fun z => killAll_keep' hk (P.map fun p => (p, τ)) (consumeVar Γ y) z) h1
  | @drop E Γ x τ hx =>
    intro S hS hO
    exact own_of_keep (fun z => consumeVar_keep' Γ x z) hO
  | @matchRef E Γ Γ₁ Γ₂ Γ' r y c₁ c₂ m P a b hr hy h1 h2 hb1 hb2 hΓ' hrd ih1 ih2 =>
    intro S hS hO
    have hS1 : ∀ z ∈ names c₁, z ∈ S := fun z hz => hS z (by simp [names, hz])
    have hA : Own (setC Γ y (some (.ref m (P.map fun p => p.ext .inl) a))) S :=
      own_setC_nonowned hO (fun τ e => by cases e)
    exact own_of_below hb1 (ih1 hk S hS1 hA)
  | @reborrow E Γ r s m P a b τ step hr hs hat =>
    intro S hS hO
    exact own_setC_nonowned hO (fun τ e => by cases e)
  | @refcopy E Γ r s m P τ hr hs =>
    intro S hS hO
    exact own_setC_nonowned hO (fun τ e => by cases e)
  | @call E Γ a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body m₁ m₂ P₁ P₂ t₁ t₂ t Δ' Γ'
      hxa hr1 hr2 hnd hnone hW hR hdis _hbody hret _ihb =>
    intro S hS hO
    have hA := own_of_keep (fun z => consumeVar_keep' Γ xa z) hO
    have hK := own_of_keep (fun z => killAll_keep' hk (callKills ρ₁ P₁ P₂ decl.W) (consumeVar Γ xa) z) hA
    have hd : dst ∈ S := hS dst (by simp [names])
    cases hret with
    | owned h1 h2 h3 => exact own_setC_owned hK hd
    | ref h1 h2 h3 h4 => exact own_setC_nonowned hK (fun τ e => by cases e)

end Iona
