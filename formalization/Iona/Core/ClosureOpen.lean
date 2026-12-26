import Iona.Core.ClosureWrap
import Iona.Core.ClosureContract
import Iona.Core.Soundness

/-!
Open programs and the abstraction theorem. An open program has holes: each hole is the invocation
of an unknown closure, with the invocation's call shape fixed and its body given by a plug. The
hole rule checks the invocation once, against the contract `ws`: the plugged call must type under
`HasCmd` at the hole's context, with its declared writes in `ws`, and bind `dst` to an owned value.
The hole then continues in `havocCtx`. The abstraction theorem: an open program typed this way is
`HasW` for every plug meeting the hole conditions, so its soundness follows from `hasW_sound`.
-/

namespace Iona

/-- Open programs: a command segment, a closure invocation at hole `k` (the call shape and the
declared signature are fixed; the body is plugged), or a sequence. -/
inductive Open where
  | seg (c : Cmd)
  | hole (a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var) (decl : Decl) (τd : Ty) (k : Nat)
  | seq (a b : Open)

/-- Plug each hole `k` with the closure body `h k`. -/
def Open.plug (h : Nat → Cmd) : Open → Cmd
  | .seg c => c
  | .hole a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl _ k =>
    .call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl (h k)
  | .seq a b => .seq (a.plug h) (b.plug h)

/-- The open-program judgment under the row `E`, the contract `ws` and the plug `h`. A hole
requires that its plugged call types from the hole's context, binds `dst` as an owned `τd`, and
has every declared write in `ws` (for the actual origins of its references). -/
inductive HasOpen (E : Row) (ws : List (Path × Ty)) (h : Nat → Cmd) : Ctx → Open → Ctx → Prop where
  | seg {Γ Γ' : Ctx} {c : Cmd} : HasCmd E Γ c Γ' → HasOpen E ws h Γ (.seg c) Γ'
  | hole {Γ Γo : Ctx} {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var} {decl : Decl} {τd : Ty} {k : Nat} :
      HasCmd E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl (h k)) Γo →
      Γo dst = some (.owned τd) →
      (∀ m₁ P₁ t₁ m₂ P₂ t₂, consumeVar Γ xa r₁ = some (.ref m₁ P₁ t₁) →
        consumeVar Γ xa r₂ = some (.ref m₂ P₂ t₂) → ∀ e ∈ callKills ρ₁ P₁ P₂ decl.W, e ∈ ws) →
      HasOpen E ws h Γ (.hole a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl τd k)
        (havocCtx E.kill ws Γ xa dst τd)
  | seq {Γ Γ₁ Γ₂ : Ctx} {a b : Open} :
      HasOpen E ws h Γ a Γ₁ → HasOpen E ws h Γ₁ b Γ₂ → HasOpen E ws h Γ (.seq a b) Γ₂

/-- Abstraction: an open program's typing gives the wrapper judgment of its plugged command. -/
theorem hasOpen_hasW {E : Row} (hK : KillLocal E.kill) {ws : List (Path × Ty)} {h : Nat → Cmd}
    {Γ Γ' : Ctx} {g : Open} (hg : HasOpen E ws h Γ g Γ') : HasW E Γ (g.plug h) Γ' := by
  induction hg with
  | seg hc => exact HasW.lift hc
  | @hole Γ Γo a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl τd k hc hres hW =>
    exact HasW.weaken (HasW.lift hc) (havoc_below_call hK hc hres hW)
  | seq _ _ ih1 ih2 => exact HasW.seq ih1 ih2

/-- Soundness of an open program under any row with a local kill: the plugged command is
frame-sound from the havocked context. -/
theorem hasOpen_frame_sound {E : Row} (hK : KillLocal E.kill) {ws : List (Path × Ty)}
    {h : Nat → Cmd} {Γ Γ' : Ctx} {g : Open} (hg : HasOpen E ws h Γ g Γ') :
    FrameSound E Γ (g.plug h) Γ' :=
  hasW_sound (hasOpen_hasW hK hg)

/-- Closed soundness of an open program: from any invariant-respecting state, the plugged command
runs and reaches the invariant of the context the open program leaves. -/
theorem hasOpen_eval_sound {ws : List (Path × Ty)} {h : Nat → Cmd} {Γ Γ' : Ctx} {g : Open}
    (hg : HasOpen closed ws h Γ g Γ') :
    ∀ (σ : Store) (R : RefEnv), Inv Frame.closed Γ σ R →
      ∃ σ' R', eval σ R (g.plug h) = some (σ', R') ∧ Inv Frame.closed Γ' σ' R' := by
  intro σ R hI
  obtain ⟨σ', R', e, I, -⟩ := hasOpen_frame_sound ⟨_, killWT_local⟩ hg Frame.closed killWT_sound
    (fun a b _ _ _ hd => by simp [closed] at hd) σ R hI
  exact ⟨σ', R', e, I⟩

end Iona
