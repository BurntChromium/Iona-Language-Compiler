import Iona.Core.Footprint
import Iona.Core.FrameSoundness
import Iona.Core.Trace

/-!
The bound on accesses. `Ok E p a` says the access `a` is allowed by the row `E` at the callee path
`p`: a write needs `p` writable, a read needs `p` readable or writable. `Bnd S F E a` says an access
of a command is either rooted at a name of `S`, or is a row-allowed access at the instantiated
path of an abstract root of the frame `F`. `Own` gives the caller-side root condition used for
the non-abstract case.
-/

namespace Iona

/-- The access `a` is allowed by the row `E` at the callee path `p`. -/
def Ok (E : Row) (p : Path) (a : Access) : Prop :=
  (∀ q, a = .write q → E.canWrite p = true) ∧
    (∀ q, a = .read q → E.canRead p = true ∨ E.canWrite p = true)

/-- An access is bounded: it is rooted at a name of `S`, or it is a row-allowed access at the
concrete image of an abstract root of the frame. -/
def Bnd (S : List Var) (F : Frame) (E : Row) (a : Access) : Prop :=
  a.path.root ∈ S ∨ ∃ p, a.path = F.ι p ∧ F.isAbs p.root = true ∧ Ok E p a

/-- A kill that keeps or ends every entry, from the frame's `KillSound`. -/
theorem kill_keep_of {F : Frame} {K : Kill} (hK : KillSound F K) :
    ∀ (w : Path) (tw : Ty) (Δ : Ctx) (z : Var), K w tw Δ z = Δ z ∨ K w tw Δ z = some .gone :=
  fun w tw Δ z => (hK.keep w tw Δ z).elim Or.inl (fun h => Or.inr h.1)

theorem bnd_of_name {S : List Var} {F : Frame} {E : Row} {x : Var} {a : Access} (hx : x ∈ S)
    (ha : a.path = loc x) : Bnd S F E a :=
  Or.inl (by rw [ha]; exact hx)

/-- An access at the image `F.ι o` of a reference origin `o` that the invariant roots: it is
bounded whenever the origin is allowed by the row. -/
theorem bnd_of_origin {F : Frame} {E : Row} {Γ : Ctx} {S : List Var} {o : Path} {a : Access}
    (hO : Own Γ S) (hR : RootOK F Γ o) (ha : a.path = F.ι o) (hok : Ok E o a) :
    Bnd S F E a := by
  by_cases h : F.isAbs o.root = true
  · exact Or.inr ⟨o, ha, h, hok⟩
  · have hf : F.isAbs o.root = false := by simpa using h
    left
    rcases hR with ⟨-, τ₀, hτ⟩ | ⟨hab, -⟩
    · rw [ha, ι_of_free hf]
      exact hO _ ⟨τ₀, hτ⟩
    · exact absurd hab h

/-- A consumed variable's owned entry is an owned entry of the context before the consume. -/
theorem own_of_consume {Γ : Ctx} {S : List Var} {y z : Var} {τ : Ty} (hO : Own Γ S)
    (h : consumeVar Γ y z = some (.owned τ)) : z ∈ S := by
  rcases consumeVar_keep' Γ y z with h' | h'
  · exact hO z ⟨τ, h'.symm.trans h⟩
  · rw [h'] at h
    cases h

/-- A callee context owns nothing but its owned argument `xp`. -/
theorem own_calleeCtx (Γc : Ctx) (a₁ a₂ xp ρ₁ ρ₂ : Var) (m₁ m₂ : Mode) (t₁ t₂ t : Ty)
    (S : List Var) (hxp : xp ∈ S) :
    Own (calleeCtx Γc a₁ a₂ xp ρ₁ ρ₂ m₁ m₂ t₁ t₂ t) S := by
  intro z ⟨τ, hz⟩
  by_cases h3 : z = xp
  · rw [h3]
    exact hxp
  by_cases h1 : z = a₁
  · simp [calleeCtx, h1] at hz
  by_cases h2 : z = a₂
  · have h1' : ¬ a₂ = a₁ := fun e => h1 (h2.trans e)
    simp [calleeCtx, h2, h1'] at hz
  by_cases h4 : z = ρ₁ ∨ z = ρ₂
  · simp [calleeCtx, h1, h2, h3, h4] at hz
  · cases hc : Γc z <;> simp [calleeCtx, h1, h2, h3, h4, hc] at hz

/-- A read through a reference origin the row can read is allowed. -/
theorem ok_read {E : Row} {o : Path} (h : E.canRead o = true) (a : Access)
    (ha : ∀ q, a ≠ .write q) : Ok E o a :=
  ⟨fun q hq => absurd hq (ha q), fun _ _ => Or.inl h⟩

/-- The row of the `Ok` lemma for a write through a reference origin. -/
theorem ok_write {E : Row} {o : Path} (h : E.canWrite o = true) (a : Access) : Ok E o a :=
  ⟨fun _ _ => h, fun _ _ => Or.inr h⟩

end Iona
