import Iona.Core.Row

/-!
The typing judgment `HasCmd` for commands, with the lemma that non-owned
entries stay non-owned.
-/

namespace Iona

/-- The typing rules: a command takes a context to the context it leaves behind. -/
inductive HasCmd (E : Row) : Ctx → Cmd → Ctx → Prop where
  | skip (Γ : Ctx) : HasCmd E Γ .skip Γ
  | seq {Γ Γ₁ Γ₂ : Ctx} {c₁ c₂ : Cmd} :
      HasCmd E Γ c₁ Γ₁ → HasCmd E Γ₁ c₂ Γ₂ → HasCmd E Γ (.seq c₁ c₂) Γ₂
  | lit {Γ : Ctx} {x : Var} {n : Int} :
      Γ x = none → HasCmd E Γ (.lit x n) (setC Γ x (some (.owned .int)))
  | move {Γ : Ctx} {x y : Var} {τ : Ty} :
      Γ x = none → Γ y = some (.owned τ) →
        HasCmd E Γ (.move x y) (setC (consumeVar Γ y) x (some (.owned τ)))
  | copy {Γ : Ctx} {x y : Var} {τ : Ty} :
      Γ x = none → Γ y = some (.owned τ) → Copyable τ →
        HasCmd E Γ (.copy x y) (setC Γ x (some (.owned τ)))
  | pair {Γ : Ctx} {x a b : Var} {τa τb : Ty} :
      Γ x = none → Γ a = some (.owned τa) → consumeVar Γ a b = some (.owned τb) →
        HasCmd E Γ (.pair x a b) (setC (consumeVar (consumeVar Γ a) b) x (some (.owned (.prod τa τb))))
  | inl {Γ : Ctx} {x a : Var} {τa : Ty} (t : Ty) :
      Γ x = none → Γ a = some (.owned τa) →
        HasCmd E Γ (.inl x a t) (setC (consumeVar Γ a) x (some (.owned (.sum τa t))))
  | inr {Γ : Ctx} {x b : Var} {τb : Ty} (s : Ty) :
      Γ x = none → Γ b = some (.owned τb) →
        HasCmd E Γ (.inr x b s) (setC (consumeVar Γ b) x (some (.owned (.sum s τb))))
  | unpair {Γ : Ctx} {a b x : Var} {τa τb : Ty} :
      Γ x = some (.owned (.prod τa τb)) → Γ a = none → Γ b = none → a ≠ b →
        HasCmd E Γ (.unpair a b x)
          (setC (setC (consumeVar Γ x) a (some (.owned τa))) b (some (.owned τb)))
  | case {Γ Γ₁ Γ₂ : Ctx} {x y : Var} {c₁ c₂ : Cmd} {a b : Ty} :
      Γ x = some (.owned (.sum a b)) → Γ y = none →
      HasCmd E (setC (consumeVar Γ x) y (some (.owned a))) c₁ Γ₁ →
      HasCmd E (setC (consumeVar Γ x) y (some (.owned b))) c₂ Γ₂ → Γ₁ = Γ₂ →
        HasCmd E Γ (.case x y c₁ c₂) Γ₁
  | borrow {Γ : Ctx} {r : Var} {m : Mode} {p : Path} {τ₀ τ : Ty} :
      Γ r = none → Γ p.root = some (.owned τ₀) → Ty.at τ₀ p.steps = some τ →
      plainS p.steps = true → HasCmd E Γ (.borrow r m p) (setC Γ r (some (.ref m p τ)))
  | read {Γ : Ctx} {x r : Var} {m : Mode} {p : Path} {τ : Ty} :
      Γ x = none → Γ r = some (.ref m p τ) → Copyable τ → (hrd : E.canRead p = true := by decide) →
        HasCmd E Γ (.read x r) (setC Γ x (some (.owned τ)))
  | assign {Γ : Ctx} {r y : Var} {p : Path} {τ : Ty} :
      Γ r = some (.ref .edit p τ) → Γ y = some (.owned τ) →
      consumeVar Γ y r = some (.ref .edit p τ) → (hw : E.canWrite p = true := by decide) →
        HasCmd E Γ (.assign r y) (E.kill p τ (consumeVar Γ y))
  | drop {Γ : Ctx} {x : Var} {τ : Ty} :
      Γ x = some (.owned τ) → HasCmd E Γ (.drop x) (consumeVar Γ x)
  | matchRef {Γ Γ₁ Γ₂ : Ctx} {r y : Var} {c₁ c₂ : Cmd} {m : Mode} {p : Path} {a b : Ty} :
      Γ r = some (.ref m p (.sum a b)) → Γ y = none →
      HasCmd E (setC Γ y (some (.ref m (p.ext .inl) a))) c₁ Γ₁ →
      HasCmd E (setC Γ y (some (.ref m (p.ext .inr) b))) c₂ Γ₂ →
      setC Γ₁ y (some .gone) = setC Γ₂ y (some .gone) →
        (hrd : E.canRead p = true := by decide) → HasCmd E Γ (.matchRef r y c₁ c₂) (setC Γ₁ y (some .gone))
  /-- A reference to a record component of a reference to a record: the new reference's path
  extends the old one by a projection, so it is killed by any write above it. -/
  | reborrow {Γ : Ctx} {r s : Var} {m : Mode} {p : Path} {a b τ : Ty} (step : Step) :
      Γ r = none → Γ s = some (.ref m p (.prod a b)) → Ty.at (.prod a b) [step] = some τ →
        HasCmd E Γ (.reborrow r s step) (setC Γ r (some (.ref m (p.ext step) τ)))

/-- Every entry that is not owned stays non-owned under any command, so a reference
entry is never turned into an owner. Used to end a payload reference's scope. -/
theorem hasCmd_keeps {E : Row} {Γ Γ' : Ctx} {c : Cmd}
    (hK : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
      E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone)
    (h : HasCmd E Γ c Γ') :
    ∀ (z : Var) (e : Entry), Γ z = some e → (∀ τ, e ≠ .owned τ) →
      ∃ e', Γ' z = some e' ∧ ∀ τ, e' ≠ .owned τ := by
  induction h with
  | skip Γ => intro z e hz hn; exact ⟨e, hz, hn⟩
  | @seq Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, hz₁, hn₁⟩ := ih1 z e hz hn
    exact ih2 z e₁ hz₁ hn₁
  | @lit Γ x n hx =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @move Γ x y τ hx hy =>
    intro z e hz hn
    obtain ⟨e', h', hn'⟩ := consumeVar_keeps Γ y z hz hn
    exact ⟨e', (setC_ne _ _ (ne_of_some_none hz hx)).trans h', hn'⟩
  | @copy Γ x y τ hx hy hc =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @pair Γ x a b τa τb hx ha hb =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ a z hz hn
    obtain ⟨e₂, h₂, hn₂⟩ := consumeVar_keeps (consumeVar Γ a) b z h₁ hn₁
    exact ⟨e₂, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₂, hn₂⟩
  | @inl Γ x a τa t hx ha =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ a z hz hn
    exact ⟨e₁, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₁, hn₁⟩
  | @inr Γ x b τb s hx hb =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ b z hz hn
    exact ⟨e₁, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₁, hn₁⟩
  | @unpair Γ a b x τa τb hx ha hb hab =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ x z hz hn
    exact ⟨e₁, ((setC_ne _ _ (ne_of_some_none hz hb)).trans
      (setC_ne _ _ (ne_of_some_none hz ha))).trans h₁, hn₁⟩
  | @case Γ Γ₁ Γ₂ x y c₁ c₂ a b hx hy h1 h2 hΓ ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ x z hz hn
    exact ih1 z e₁ ((setC_ne _ _ (ne_of_some_none hz hy)).trans h₁) hn₁
  | @borrow Γ r m p τ₀ τ hr hp hat hpl =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hr)).trans hz, hn⟩
  | @read Γ x r m p τ hx hr hc hrd =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @assign Γ r y p τ hr hy hcr hw =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ y z hz hn
    exact keeps_of_or (hK p τ (consumeVar Γ y) z) h₁ hn₁
  | @drop Γ x τ hx =>
    intro z e hz hn
    exact consumeVar_keeps Γ x z hz hn
  | @matchRef Γ Γ₁ Γ₂ r y c₁ c₂ m p a b hr hy h1 h2 hΓ hrd ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := ih1 z e ((setC_ne _ _ (ne_of_some_none hz hy)).trans hz) hn
    exact ⟨e₁, (setC_ne _ _ (ne_of_some_none hz hy)).trans h₁, hn₁⟩
  | @reborrow Γ r s m p a b τ step hr hs hat =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hr)).trans hz, hn⟩

end Iona
