import Iona.Core.FrameSoundness
import Iona.Core.ClosureContract
import Iona.Closure.OneShot

/-!
Hidden roots of a receiving function (roadmap 10f): the many-parameter form of P1a, and the kill
rules for a closure's captured references. A new file; no existing definition or theorem changes.

A function that receives a closure sees only the closure's type. Its captured references are
*hidden roots*: abstract names with no store slot, which may alias the function's own reference
parameters. A held capture is modelled as an ordinary reference entry `ref m [⟨H, ss⟩] t` whose
origin is a hidden root `H`, so the existing write kill (`killA`), call rule (`HasCmd.call`) and
frame soundness (`frame_sound`) apply to it unchanged. The only new ingredient is that the abstract
roots form an arbitrary list `Rs`, visible and hidden alike.

Results:
- `many_root_frame_sound`: a body checked once against any number of abstract roots, with any
  declared disjointness, is frame sound for every instantiation (item 1).
- `alias_kill`, `edit_call_kills_alias`: a write, or a call's declared writes, through one root of
  `Rs` kills a held reference under another root of `Rs` that is not declared disjoint, when the
  reference's type is a payload of the written type. Hidden roots are in `Rs` (items 2 and 3).
- `view_call_kills_nothing`: a call whose declaration writes nothing kills no held reference.
- `captured_killed_not_invocable`: after such a kill, invoking through the capture is untypable.
- `nonpayload_write_keeps`: the kill is type based. A write whose type does not put the capture's
  type in a sum payload leaves the capture alone, which is sound: the capture still resolves.
- `none_closure_untouched`: a closure with no captures holds no origins, so no kill touches it.

The counterexample to "calling a view closure kills nothing" in general is in `ViewCall.lean`.
-/

namespace Iona
namespace HiddenRoots

/-- The abstract roots of a body: its visible reference parameters and the hidden roots of the
captures of the closures it receives, all named in one list. -/
def manyRoots (Rs : List Var) : Var → Bool := fun z => decide (z ∈ Rs)

/-- The row of a body with abstract roots `Rs`: the callee kill over all of them, the declared
disjointness `dis`, and the read and write permissions. -/
def manyRow (Rs : List Var) (dis : Var → Var → Bool) (cw cr : Path → Bool) : Row :=
  ⟨killA (manyRoots Rs) dis, cw, cr, dis⟩

/-- Many-parameter P1a. A body derivation against `manyRow Rs dis cw cr` is frame sound for every
frame whose abstract roots are exactly `Rs` and whose declared-disjoint roots have incomparable
images. The body may call closures with two reference arguments; the call rule is unchanged. -/
theorem many_root_frame_sound {Rs : List Var} {dis : Var → Var → Bool} {cw cr : Path → Bool}
    {Γ Γ' : Ctx} {c : Cmd} (h : HasCmd (manyRow Rs dis cw cr) Γ c Γ') :
    ∀ (F : Frame), F.isAbs = manyRoots Rs →
      (∀ a b, a ≠ b → F.isAbs a = true → F.isAbs b = true → dis a b = true →
        ¬ Path.Comparable (F.θ a) (F.θ b)) →
      ∀ (σ : Store) (R : RefEnv), Inv F Γ σ R →
      ∃ σ' R', eval σ R c = some (σ', R') ∧ Inv F Γ' σ' R' ∧
        (∀ q : Path, F.T0 q.root ≠ none →
          (∀ w, cw w = true → ¬ Path.Comparable (F.ι w) q) →
          resolve σ' q = resolve σ q) ∧
        (∀ (q : Path) (t : Ty), F.T0 q.root ≠ none → pathTy F.T0 q = some t →
          (∃ u, resolve σ q = some u) → (∀ w, cw w = true → ¬ PayExt (F.ι w) q) →
          ∃ u', resolve σ' q = some u' ∧ HasTy u' t) := by
  intro F hF hD σ R hI
  have hK : KillSound F (manyRow Rs dis cw cr).kill := by
    show KillSound F (killA (manyRoots Rs) dis)
    rw [← hF]
    exact killA_sound hD
  exact frame_sound h F hK hD σ R hI

/-! ## The alias kill across all roots, hidden ones included -/

/-- The kill condition of one origin `q`, for a write `w` that aliases it: another root of `Rs`, not
declared disjoint, and the reference's type a payload type of the written type. -/
theorem alias_cond {Rs : List Var} {dis : Var → Var → Bool} {w q : Path} {tw t : Ty}
    (hw : manyRoots Rs w.root = true) (hr : manyRoots Rs q.root = true)
    (hne : w.root ≠ q.root) (hd : dis w.root q.root = false) (hp : Ty.inPayloadB t tw = true) :
    (strictB w q || (manyRoots Rs w.root && manyRoots Rs q.root &&
      decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) = true := by
  rw [hw, hr, hd, hp]
  simp [hne]

/-- A write through a root of `Rs` kills a reference with an origin `q` under another root of `Rs`
that is not declared disjoint, when the reference's type is a payload type of the written type. -/
theorem alias_kill {Rs : List Var} {dis : Var → Var → Bool} {w q : Path} {tw t : Ty}
    {Γ : Ctx} {z : Var} {m : Mode} {ps : List Path}
    (hz : Γ z = some (.ref m ps t)) (hq : q ∈ ps)
    (hw : manyRoots Rs w.root = true) (hr : manyRoots Rs q.root = true)
    (hne : w.root ≠ q.root) (hd : dis w.root q.root = false) (hp : Ty.inPayloadB t tw = true) :
    killA (manyRoots Rs) dis w tw Γ z = some .gone := by
  have hc : ps.any (fun q => strictB w q || (manyRoots Rs w.root && manyRoots Rs q.root &&
      decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) = true :=
    List.any_eq_true.mpr ⟨q, hq, alias_cond hw hr hne hd hp⟩
  simp only [killA, hz]
  exact if_pos hc

/-- The same kill, for a whole list of writes: the reference dies when one of the writes is an
alias kill of it. This is the kill of a call's declared writes, rebased on its arguments. -/
theorem edit_call_kills_alias {Rs : List Var} {dis : Var → Var → Bool} {ws : List (Path × Ty)}
    {w : Path} {tw : Ty} {Γ : Ctx} {z : Var} {m : Mode} {ps : List Path} {t : Ty}
    (hz : Γ z = some (.ref m ps t)) (hwm : (w, tw) ∈ ws) (hq : ∃ q ∈ ps,
      manyRoots Rs w.root = true ∧ manyRoots Rs q.root = true ∧ w.root ≠ q.root ∧
      dis w.root q.root = false ∧ Ty.inPayloadB t tw = true) :
    killAll (killA (manyRoots Rs) dis) ws Γ z = some .gone := by
  obtain ⟨q, hq, hw, hr, hne, hd, hp⟩ := hq
  rw [killAll_ref (killA_local (manyRoots Rs) dis) z m ps t ws Γ hz]
  exact if_pos (List.any_eq_true.mpr ⟨(w, tw), hwm,
    List.any_eq_true.mpr ⟨q, hq, alias_cond hw hr hne hd hp⟩⟩)

/-- A reference whose origins avoid the consumed variable `xa` survives its consumption. -/
theorem consumeVar_ref_avoid {Γ : Ctx} {xa z : Var} {m : Mode} {ps : List Path} {t : Ty}
    (hzx : z ≠ xa) (hz : Γ z = some (.ref m ps t)) (hxa : ∀ q ∈ ps, q.root ≠ xa) :
    consumeVar Γ xa z = some (.ref m ps t) := by
  have hn : ps.any (compB ⟨xa, []⟩) = false := by
    rw [List.any_eq_false]
    intro q hq
    have hr := hxa q hq
    simp [compB, pref, hr, Ne.symm hr]
  simp [consumeVar_ref Γ xa z m ps t hzx hz, hn]

/-- Under a call, the callee's declared writes, rebased on the caller's origins, are the kill list.
A held reference of the caller that one of them aliases dies, unless it is the call's result. The
caller's arguments are the hidden roots of the captures, so this is the kill of an edit closure
whose writes reach a view capture held by the receiving function. -/
theorem call_kills_alias {Rs : List Var} {dis : Var → Var → Bool} {ws : List (Path × Ty)}
    {Γ Γ' Δ' : Ctx} {xa out dst ρ₁ ρ₂ : Var} {P₁ P₂ : List Path} {z : Var}
    {m : Mode} {ps : List Path} {t : Ty}
    (hret : RetBind (killAll (killA (manyRoots Rs) dis) ws (consumeVar Γ xa)) Δ' out dst ρ₁ ρ₂
      P₁ P₂ Γ')
    (hz : Γ z = some (.ref m ps t)) (hzd : z ≠ dst) (hzx : z ≠ xa)
    (hxa : ∀ q ∈ ps, q.root ≠ xa)
    (hwm : ∃ w tw, (w, tw) ∈ ws ∧ ∃ q ∈ ps,
      manyRoots Rs w.root = true ∧ manyRoots Rs q.root = true ∧ w.root ≠ q.root ∧
      dis w.root q.root = false ∧ Ty.inPayloadB t tw = true) :
    Γ' z = some .gone := by
  obtain ⟨v, rfl⟩ := hret.setC_eq
  rw [setC_ne _ _ hzd]
  obtain ⟨w, tw, hm, hq⟩ := hwm
  exact edit_call_kills_alias (consumeVar_ref_avoid hzx hz hxa) hm hq

/-! ## Views, invocation and the none kind -/

/-- A call whose declaration writes nothing kills no held reference: the callee kill of an empty
write list is the identity, so only the consumed argument changes. This is the reading of "calling
a view closure kills nothing" that holds. It needs the declaration to write nothing at all; see
`ViewCall.lean` for a view closure whose other argument writes its place. -/
theorem view_call_kills_nothing {K : Kill} {Γ Γ' Δ' : Ctx} {xa out dst ρ₁ ρ₂ : Var}
    {P₁ P₂ : List Path} {z : Var} {m : Mode} {ps : List Path} {t : Ty}
    (hret : RetBind (killAll K [] (consumeVar Γ xa)) Δ' out dst ρ₁ ρ₂ P₁ P₂ Γ')
    (hz : Γ z = some (.ref m ps t)) (hzd : z ≠ dst) (hzx : z ≠ xa)
    (hxa : ∀ q ∈ ps, q.root ≠ xa) :
    Γ' z = some (.ref m ps t) := by
  obtain ⟨v, rfl⟩ := hret.setC_eq
  rw [setC_ne _ _ hzd]
  exact consumeVar_ref_avoid hzx hz hxa

/-- After a kill that ends a held capture, a call that invokes through the capture is untypable. -/
theorem captured_killed_not_invocable {E : Row} {Γ Γ' : Ctx} {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var}
    {decl : Decl} {body : Cmd} (hg : Γ r₁ = some .gone) :
    ¬ HasCmd E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ' :=
  OneShot.call_ref_gone_rejected hg

/-- Negative, with the write: after a write through a root that aliases a held view capture `c` of
payload type, the capture is gone, and a call that invokes through `c` is untypable. The write is
the one the body performs through its parameter, so this is the spec's "using a held closure after
an aliasing write is not typable". -/
theorem alias_write_blocks_invoke {Rs : List Var} {dis : Var → Var → Bool} {E : Row}
    {Γ Γ' : Ctx} {c a₁ a₂ r₂ xp xa out dst ρ₁ ρ₂ : Var} {decl : Decl} {body : Cmd}
    {w q : Path} {tw t : Ty} {m : Mode} {ps : List Path}
    (hz : Γ c = some (.ref m ps t)) (hq : q ∈ ps)
    (hw : manyRoots Rs w.root = true) (hr : manyRoots Rs q.root = true)
    (hne : w.root ≠ q.root) (hd : dis w.root q.root = false) (hp : Ty.inPayloadB t tw = true) :
    ¬ HasCmd E (killAll (killA (manyRoots Rs) dis) [(w, tw)] Γ)
        (.call a₁ a₂ c r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ' :=
  captured_killed_not_invocable (alias_kill hz hq hw hr hne hd hp)

/-! ## The kill is type based: a non-payload write leaves a capture alone -/

/-- A write whose type does not put a capture's type inside a sum payload, and that does not
strictly extend the capture's origin, leaves the capture alone. The capture still resolves
after such a write: the value at its origin keeps its shape. -/
theorem nonpayload_write_keeps {Rs : List Var} {dis : Var → Var → Bool} {w : Path} {tw t : Ty}
    {Γ : Ctx} {z : Var} {m : Mode} {ps : List Path}
    (hz : Γ z = some (.ref m ps t)) (hs : ∀ q ∈ ps, strictB w q = false)
    (hp : Ty.inPayloadB t tw = false) :
    killA (manyRoots Rs) dis w tw Γ z = Γ z := by
  have key : ∀ q ∈ ps, (strictB w q || (manyRoots Rs w.root && manyRoots Rs q.root &&
      decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) = false := by
    intro q hq
    rw [hs q hq, hp]
    simp
  have hc : ps.any (fun q => strictB w q || (manyRoots Rs w.root && manyRoots Rs q.root &&
      decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) = false :=
    List.any_eq_false.mpr (fun q hq h => absurd (h.symm.trans (key q hq)) (by decide))
  simp only [killA, hz]
  exact if_neg (by rw [hc]; decide)

/-- Design check: a hidden root left out of `Rs` is not an abstract root for the kill, so a write
through another root does not kill a capture on it, even with a payload type. The hidden roots of
the captures must therefore be listed in `Rs`. -/
theorem unlisted_root_not_killed {Rs : List Var} {dis : Var → Var → Bool} {w : Path} {tw t : Ty}
    {Γ : Ctx} {z : Var} {m : Mode} {ps : List Path}
    (hz : Γ z = some (.ref m ps t)) (hH : ∀ x ∈ ps, manyRoots Rs x.root = false)
    (hs : ∀ x ∈ ps, strictB w x = false) :
    killA (manyRoots Rs) dis w tw Γ z = Γ z := by
  have key : ∀ x ∈ ps, (strictB w x || (manyRoots Rs w.root && manyRoots Rs x.root &&
      decide (w.root ≠ x.root) && !dis w.root x.root && Ty.inPayloadB t tw)) = false := by
    intro x hx
    rw [hs x hx, hH x hx]
    simp
  have hc : ps.any (fun q => strictB w q || (manyRoots Rs w.root && manyRoots Rs q.root &&
      decide (w.root ≠ q.root) && !dis w.root q.root && Ty.inPayloadB t tw)) = false :=
    List.any_eq_false.mpr (fun x hx h => absurd (h.symm.trans (key x hx)) (by decide))
  simp only [killA, hz]
  exact if_neg (by rw [hc]; decide)

/-- A closure with no captures holds no references, so no kill changes it. -/
theorem none_closure_untouched {Rs : List Var} {dis : Var → Var → Bool} (ws : List (Path × Ty))
    (Γ : Ctx) (z : Var) (hz : ∀ m ps t, Γ z ≠ some (.ref m ps t)) :
    killAll (killA (manyRoots Rs) dis) ws Γ z = Γ z :=
  killAll_nonref (killA_local (manyRoots Rs) dis) z ws Γ hz

end HiddenRoots
end Iona
