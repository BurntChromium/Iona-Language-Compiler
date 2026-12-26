import Iona.Core.Row
import Iona.Core.CallEntry
import Iona.Core.Join

/-!
The typing judgment `HasCmd` for commands, with the lemma that non-owned
entries stay non-owned.
-/

namespace Iona

/-- The result step of a call, shared by all calls. The callee's output `out` becomes the caller's
`dst`, with `Γk` the caller's context after the callee's declared writes were killed (the kills
come before `dst` is bound, so they do not affect a returned reference). An owned result is moved.
A reference result must point into a parameter; its path is rebased onto the caller's argument
path, and the callee may own nothing at its end. -/
inductive RetBind (Γk Δ' : Ctx) (out dst ρ₁ ρ₂ : Var) (P₁ P₂ : List Path) : Ctx → Prop
  | owned {tr : Ty} : Δ' out = some (.owned tr) → (∀ x τ, Δ' x = some (.owned τ) → x = out) →
      Γk dst = none → RetBind Γk Δ' out dst ρ₁ ρ₂ P₁ P₂ (setC Γk dst (some (.owned tr)))
  | ref {m : Mode} {qs : List Path} {t : Ty} : Δ' out = some (.ref m qs t) →
      (∀ q ∈ qs, q.root = ρ₁ ∨ q.root = ρ₂) → (∀ x τ, Δ' x ≠ some (.owned τ)) → Γk dst = none →
      RetBind Γk Δ' out dst ρ₁ ρ₂ P₁ P₂ (setC Γk dst (some (.ref m (retOrigins ρ₁ P₁ P₂ qs) t)))

theorem RetBind.dst_none {Γk Δ' : Ctx} {out dst ρ₁ ρ₂ : Var} {P₁ P₂ : List Path} {Γ' : Ctx}
    (h : RetBind Γk Δ' out dst ρ₁ ρ₂ P₁ P₂ Γ') : Γk dst = none := by
  cases h <;> assumption

theorem RetBind.own_out {Γk Δ' : Ctx} {out dst ρ₁ ρ₂ : Var} {P₁ P₂ : List Path} {Γ' : Ctx}
    (h : RetBind Γk Δ' out dst ρ₁ ρ₂ P₁ P₂ Γ') : ∀ x τ, Δ' x = some (.owned τ) → x = out := by
  cases h with
  | @owned tr h1 h2 h3 => exact h2
  | @ref m q t h1 h2 h3 h4 => intro x τ hx; exact absurd hx (h3 x τ)

theorem RetBind.setC_eq {Γk Δ' : Ctx} {out dst ρ₁ ρ₂ : Var} {P₁ P₂ : List Path} {Γ' : Ctx}
    (h : RetBind Γk Δ' out dst ρ₁ ρ₂ P₁ P₂ Γ') : ∃ v, Γ' = setC Γk dst (some v) := by
  cases h <;> exact ⟨_, rfl⟩

/-- The typing rules: a command takes a context to the context it leaves behind. -/
inductive HasCmd : Row → Ctx → Cmd → Ctx → Prop where
  | skip {E : Row} (Γ : Ctx) : HasCmd E Γ .skip Γ
  | seq {E : Row} {Γ Γ₁ Γ₂ : Ctx} {c₁ c₂ : Cmd} :
      HasCmd E Γ c₁ Γ₁ → HasCmd E Γ₁ c₂ Γ₂ → HasCmd E Γ (.seq c₁ c₂) Γ₂
  | lit {E : Row} {Γ : Ctx} {x : Var} {n : Int} :
      Γ x = none → HasCmd E Γ (.lit x n) (setC Γ x (some (.owned .int)))
  | move {E : Row} {Γ : Ctx} {x y : Var} {τ : Ty} :
      Γ x = none → Γ y = some (.owned τ) →
        HasCmd E Γ (.move x y) (setC (consumeVar Γ y) x (some (.owned τ)))
  | copy {E : Row} {Γ : Ctx} {x y : Var} {τ : Ty} :
      Γ x = none → Γ y = some (.owned τ) → Copyable τ →
        HasCmd E Γ (.copy x y) (setC Γ x (some (.owned τ)))
  | pair {E : Row} {Γ : Ctx} {x a b : Var} {τa τb : Ty} :
      Γ x = none → Γ a = some (.owned τa) → consumeVar Γ a b = some (.owned τb) →
        HasCmd E Γ (.pair x a b) (setC (consumeVar (consumeVar Γ a) b) x (some (.owned (.prod τa τb))))
  | inl {E : Row} {Γ : Ctx} {x a : Var} {τa : Ty} (t : Ty) :
      Γ x = none → Γ a = some (.owned τa) →
        HasCmd E Γ (.inl x a t) (setC (consumeVar Γ a) x (some (.owned (.sum τa t))))
  | inr {E : Row} {Γ : Ctx} {x b : Var} {τb : Ty} (s : Ty) :
      Γ x = none → Γ b = some (.owned τb) →
        HasCmd E Γ (.inr x b s) (setC (consumeVar Γ b) x (some (.owned (.sum s τb))))
  | unpair {E : Row} {Γ : Ctx} {a b x : Var} {τa τb : Ty} :
      Γ x = some (.owned (.prod τa τb)) → Γ a = none → Γ b = none → a ≠ b →
        HasCmd E Γ (.unpair a b x)
          (setC (setC (consumeVar Γ x) a (some (.owned τa))) b (some (.owned τb)))
  /-- A case on an owned sum. The arms may leave different contexts; the result `Γ'` is below
  each of them (`Below`): owned entries agree, and an entry the arms disagree on is `gone`. -/
  | case {E : Row} {Γ Γ₁ Γ₂ Γ' : Ctx} {x y : Var} {c₁ c₂ : Cmd} {a b : Ty} :
      Γ x = some (.owned (.sum a b)) → Γ y = none →
      HasCmd E (setC (consumeVar Γ x) y (some (.owned a))) c₁ Γ₁ →
      HasCmd E (setC (consumeVar Γ x) y (some (.owned b))) c₂ Γ₂ →
      Below Γ' Γ₁ → Below Γ' Γ₂ →
        HasCmd E Γ (.case x y c₁ c₂) Γ'
  | borrow {E : Row} {Γ : Ctx} {r : Var} {m : Mode} {p : Path} {τ₀ τ : Ty} :
      Γ r = none → Γ p.root = some (.owned τ₀) → Ty.at τ₀ p.steps = some τ →
      plainS p.steps = true → HasCmd E Γ (.borrow r m p) (setC Γ r (some (.ref m [p] τ)))
  | read {E : Row} {Γ : Ctx} {x r : Var} {m : Mode} {P : List Path} {τ : Ty} :
      Γ x = none → Γ r = some (.ref m P τ) → Copyable τ →
        (hrd : ∀ p ∈ P, E.canRead p = true := by decide) →
        HasCmd E Γ (.read x r) (setC Γ x (some (.owned τ)))
  /-- A write through a reference: it writes at its actual origin, which is one of `P`, so it kills
  the references each origin's write would kill, and needs every origin writable. -/
  | assign {E : Row} {Γ : Ctx} {r y : Var} {P : List Path} {τ : Ty} :
      Γ r = some (.ref .edit P τ) → Γ y = some (.owned τ) →
      consumeVar Γ y r = some (.ref .edit P τ) → (hw : ∀ p ∈ P, E.canWrite p = true := by decide) →
        HasCmd E Γ (.assign r y) (killAll E.kill (P.map fun p => (p, τ)) (consumeVar Γ y))
  | drop {E : Row} {Γ : Ctx} {x : Var} {τ : Ty} :
      Γ x = some (.owned τ) → HasCmd E Γ (.drop x) (consumeVar Γ x)
  /-- A match on a reference to a sum. The payload reference `y` lives in each arm only; the result
  `Γ'` is below each arm and ends `y`, so a reference made in one arm survives only if the other
  arm makes the same one. -/
  | matchRef {E : Row} {Γ Γ₁ Γ₂ Γ' : Ctx} {r y : Var} {c₁ c₂ : Cmd} {m : Mode} {P : List Path}
      {a b : Ty} :
      Γ r = some (.ref m P (.sum a b)) → Γ y = none →
      HasCmd E (setC Γ y (some (.ref m (P.map fun p => p.ext .inl) a))) c₁ Γ₁ →
      HasCmd E (setC Γ y (some (.ref m (P.map fun p => p.ext .inr) b))) c₂ Γ₂ →
      Below Γ' Γ₁ → Below Γ' Γ₂ → Γ' y = some .gone →
        (hrd : ∀ p ∈ P, E.canRead p = true := by decide) → HasCmd E Γ (.matchRef r y c₁ c₂) Γ'
  /-- A reference to a record component of a reference to a record: the new reference's path
  extends the old one by a projection, so it is killed by any write above it. -/
  | reborrow {E : Row} {Γ : Ctx} {r s : Var} {m : Mode} {P : List Path} {a b τ : Ty} (step : Step) :
      Γ r = none → Γ s = some (.ref m P (.prod a b)) → Ty.at (.prod a b) [step] = some τ →
        HasCmd E Γ (.reborrow r s step) (setC Γ r (some (.ref m (P.map fun p => p.ext step) τ)))
  /-- Copying a reference: the new name denotes the same reference, so it has the same mode, path
  and type, and the copy is never an owner. -/
  | refcopy {E : Row} {Γ : Ctx} {r s : Var} {m : Mode} {P : List Path} {τ : Ty} :
      Γ r = none → Γ s = some (.ref m P τ) → HasCmd E Γ (.refcopy r s) (setC Γ r (some (.ref m P τ)))

  /-- A call. The callee's body is checked under `callRow`, the row of its declared writes and
  reads, with its parameters bound as in `calleeCtx`; the body is inline, not recursive. The
  writes of the call are applied to the caller's context as kills, then the result is bound by
  `RetBind`, which lets the result be an owned value or a reference into a parameter. -/
  | call {E : Row} {Γ : Ctx} {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var} {decl : Decl} {body : Cmd}
      {m₁ m₂ : Mode} {P₁ P₂ : List Path} {t₁ t₂ t : Ty} {Δ' Γ' : Ctx} :
      Γ xa = some (.owned t) →
      consumeVar Γ xa r₁ = some (.ref m₁ P₁ t₁) → consumeVar Γ xa r₂ = some (.ref m₂ P₂ t₂) →
      [a₁, a₂, xp, ρ₁, ρ₂, out].Nodup →
      (∀ x ∈ [a₁, a₂, xp, ρ₁, ρ₂, out], consumeVar Γ xa x = none) →
      (∀ w ∈ decl.W, (w.1.root = ρ₁ ∨ w.1.root = ρ₂) ∧
        Ty.at (if w.1.root = ρ₁ then t₁ else t₂) w.1.steps = some w.2 ∧
        ∀ q ∈ argPaths ρ₁ P₁ P₂ w.1, E.canWrite q = true) →
      (∀ w ∈ decl.Rd, (w.root = ρ₁ ∨ w.root = ρ₂) ∧ ∀ q ∈ argPaths ρ₁ P₁ P₂ w, E.canRead q = true) →
      (decl.disj = true → ∀ p ∈ P₁, ∀ p' ∈ P₂,
        ¬ Path.Comparable p p' ∧
        (p.root = p'.root ∨ (∃ τ, consumeVar Γ xa p.root = some (.owned τ)) ∨
          (∃ τ, consumeVar Γ xa p'.root = some (.owned τ)) ∨ E.dis p.root p'.root = true)) →
      HasCmd (callRow (consumeVar Γ xa) ρ₁ ρ₂ (disRel ρ₁ ρ₂ decl.disj) decl.W decl.Rd)
        (calleeCtx (consumeVar Γ xa) a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t) body Δ' →
      RetBind (killAll E.kill (callKills ρ₁ P₁ P₂ decl.W) (consumeVar Γ xa))
        Δ' out dst ρ₁ ρ₂ P₁ P₂ Γ' →
      HasCmd E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ'

/-- Kills keep every non-owned entry non-owned: each step leaves an entry or makes it `gone`. -/
theorem killAll_keeps {K : Kill}
    (hK : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var), K w tw Δ z = Δ z ∨ K w tw Δ z = some .gone) :
    ∀ (ws : List (Path × Ty)) (Γ : Ctx) (z : Var) (e : Entry), Γ z = some e →
      (∀ τ, e ≠ .owned τ) → ∃ e', killAll K ws Γ z = some e' ∧ ∀ τ, e' ≠ .owned τ
  | [], _, _, _, hz, hn => ⟨_, hz, hn⟩
  | w :: ws, Γ, z, e, hz, hn => by
    obtain ⟨e₁, h₁, hn₁⟩ : ∃ e₁, K w.1 w.2 Γ z = some e₁ ∧ ∀ τ, e₁ ≠ .owned τ := by
      rcases hK w.1 w.2 Γ z with h | h
      · exact ⟨e, h.trans hz, hn⟩
      · exact ⟨.gone, h, fun τ h' => by cases h'⟩
    exact killAll_keeps hK ws _ z e₁ h₁ hn₁

/-- Every entry that is not owned stays non-owned under any command, so a reference
entry is never turned into an owner. Used to end a payload reference's scope. -/
theorem hasCmd_keeps {E : Row} {Γ Γ' : Ctx} {c : Cmd}
    (h : HasCmd E Γ c Γ')
    (hK : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
      E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone) :
    ∀ (z : Var) (e : Entry), Γ z = some e → (∀ τ, e ≠ .owned τ) →
      ∃ e', Γ' z = some e' ∧ ∀ τ, e' ≠ .owned τ := by
  induction h with
  | skip Γ => intro z e hz hn; exact ⟨e, hz, hn⟩
  | @seq E Γ Γ₁ Γ₂ c₁ c₂ h1 h2 ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, hz₁, hn₁⟩ := ih1 hK z e hz hn
    exact ih2 hK z e₁ hz₁ hn₁
  | @lit E Γ x n hx =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @move E Γ x y τ hx hy =>
    intro z e hz hn
    obtain ⟨e', h', hn'⟩ := consumeVar_keeps Γ y z hz hn
    exact ⟨e', (setC_ne _ _ (ne_of_some_none hz hx)).trans h', hn'⟩
  | @copy E Γ x y τ hx hy hc =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @pair E Γ x a b τa τb hx ha hb =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ a z hz hn
    obtain ⟨e₂, h₂, hn₂⟩ := consumeVar_keeps (consumeVar Γ a) b z h₁ hn₁
    exact ⟨e₂, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₂, hn₂⟩
  | @inl E Γ x a τa t hx ha =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ a z hz hn
    exact ⟨e₁, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₁, hn₁⟩
  | @inr E Γ x b τb s hx hb =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ b z hz hn
    exact ⟨e₁, (setC_ne _ _ (ne_of_some_none hz hx)).trans h₁, hn₁⟩
  | @unpair E Γ a b x τa τb hx ha hb hab =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ x z hz hn
    exact ⟨e₁, ((setC_ne _ _ (ne_of_some_none hz hb)).trans
      (setC_ne _ _ (ne_of_some_none hz ha))).trans h₁, hn₁⟩
  | @case E Γ Γ₁ Γ₂ Γ' x y c₁ c₂ a b hx hy h1 h2 hb1 hb2 ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ x z hz hn
    obtain ⟨e₂, h₂, hn₂⟩ := ih1 hK z e₁ ((setC_ne _ _ (ne_of_some_none hz hy)).trans h₁) hn₁
    exact below_keeps hb1 h₂ hn₂
  | @borrow E Γ r m p τ₀ τ hr hp hat hpl =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hr)).trans hz, hn⟩
  | @read E Γ x r m P τ hx hr hc hrd =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hx)).trans hz, hn⟩
  | @assign E Γ r y P τ hr hy hcr hw =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ y z hz hn
    exact killAll_keeps hK _ _ z e₁ h₁ hn₁
  | @drop E Γ x τ hx =>
    intro z e hz hn
    exact consumeVar_keeps Γ x z hz hn
  | @matchRef E Γ Γ₁ Γ₂ Γ' r y c₁ c₂ m P a b hr hy h1 h2 hb1 hb2 hΓ' hrd ih1 ih2 =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := ih1 hK z e ((setC_ne _ _ (ne_of_some_none hz hy)).trans hz) hn
    exact below_keeps hb1 h₁ hn₁
  | @reborrow E Γ r s m P a b τ step hr hs hat =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hr)).trans hz, hn⟩
  | @refcopy E Γ r s m P τ hr hs =>
    intro z e hz hn
    exact ⟨e, (setC_ne _ _ (ne_of_some_none hz hr)).trans hz, hn⟩
  | @call E Γ a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body m₁ m₂ P₁ P₂ t₁ t₂ t Δ' Γ'
      hxa hr1 hr2 hnd hnone hW hR hdis hbody hret ihb =>
    intro z e hz hn
    obtain ⟨e₁, h₁, hn₁⟩ := consumeVar_keeps Γ xa z hz hn
    obtain ⟨e₂, h₂, hn₂⟩ := killAll_keeps hK _ _ z e₁ h₁ hn₁
    obtain ⟨v, rfl⟩ := hret.setC_eq
    by_cases hzd : z = dst
    · rw [hzd, hret.dst_none] at h₂
      cases h₂
    · exact ⟨_, (setC_ne _ _ hzd).trans h₂, hn₂⟩

/-- The closed row keeps every entry: a write only turns a reference into `gone`. -/
theorem closed_keeps : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
    closed.kill w tw Δ z = Δ z ∨ closed.kill w tw Δ z = some .gone :=
  fun w _ Δ z => killW_or w Δ z

/-- The `matchRef` rule with a join. The payload entry `y` is non-owned in each arm by
`hasCmd_keeps`, so its join is `gone`; the other variables must satisfy the join `hj`. -/
theorem matchRef_intro {E : Row}
    (hK : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
      E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone)
    {Γ Γ₁ Γ₂ Γ' : Ctx} {r y : Var} {c₁ c₂ : Cmd} {m : Mode} {P : List Path} {a b : Ty}
    (hr : Γ r = some (.ref m P (.sum a b))) (hy : Γ y = none)
    (h1 : HasCmd E (setC Γ y (some (.ref m (P.map fun p => p.ext .inl) a))) c₁ Γ₁)
    (h2 : HasCmd E (setC Γ y (some (.ref m (P.map fun p => p.ext .inr) b))) c₂ Γ₂)
    (hj : ∀ x, x ≠ y → BelowE (Γ' x) (Γ₁ x) ∧ BelowE (Γ' x) (Γ₂ x))
    (hyg : Γ' y = some .gone) (hrd : ∀ p ∈ P, E.canRead p = true := by decide) :
    HasCmd E Γ (.matchRef r y c₁ c₂) Γ' := by
  have b1 : Below Γ' Γ₁ := by
    intro x
    by_cases hx : x = y
    · rw [hx]
      refine Or.inr (Or.inl ⟨hyg, ?_⟩)
      obtain ⟨e', he', hn'⟩ := hasCmd_keeps h1 hK y (.ref m (P.map fun p => p.ext .inl) a)
        (by rw [setC_self]) (fun τ h => by cases h)
      intro τ hτ
      rw [he'] at hτ
      exact hn' τ (Option.some.inj hτ)
    · exact (hj x hx).1
  have b2 : Below Γ' Γ₂ := by
    intro x
    by_cases hx : x = y
    · rw [hx]
      refine Or.inr (Or.inl ⟨hyg, ?_⟩)
      obtain ⟨e', he', hn'⟩ := hasCmd_keeps h2 hK y (.ref m (P.map fun p => p.ext .inr) b)
        (by rw [setC_self]) (fun τ h => by cases h)
      intro τ hτ
      rw [he'] at hτ
      exact hn' τ (Option.some.inj hτ)
    · exact (hj x hx).2
  exact HasCmd.matchRef hr hy h1 h2 b1 b2 hyg hrd

/-- The `matchRef` rule for arms that agree once the payload is ended: the result is the arms'
common context with `y` ended. -/
theorem matchRef_eq {E : Row}
    (hK : ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var),
      E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone)
    {Γ Γ₁ Γ₂ : Ctx} {r y : Var} {c₁ c₂ : Cmd} {m : Mode} {P : List Path} {a b : Ty}
    (hr : Γ r = some (.ref m P (.sum a b))) (hy : Γ y = none)
    (h1 : HasCmd E (setC Γ y (some (.ref m (P.map fun p => p.ext .inl) a))) c₁ Γ₁)
    (h2 : HasCmd E (setC Γ y (some (.ref m (P.map fun p => p.ext .inr) b))) c₂ Γ₂)
    (hΓ : setC Γ₁ y (some .gone) = setC Γ₂ y (some .gone))
    (hrd : ∀ p ∈ P, E.canRead p = true := by decide) :
    HasCmd E Γ (.matchRef r y c₁ c₂) (setC Γ₁ y (some .gone)) :=
  matchRef_intro hK hr hy h1 h2 (belowPair_of_eq hΓ) (setC_self _ _ _) hrd

end Iona
