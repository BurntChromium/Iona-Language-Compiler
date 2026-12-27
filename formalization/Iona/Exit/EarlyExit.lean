import Iona.Core.Join

/-!
# Early exit (`?` leaves the function): a labelled block and `exit`, over a reduced calculus

The surface `?` returns the error from the enclosing function from any expression position. The
core has no node for that, and this module checks a candidate construct for it.

## Options considered

1. **Desugar `?` into nested matches.** The rest of the function is copied into each branch that
   can leave early. Rejected: the copies grow with the number of `?`s and with the size of the
   code after them, which breaks the linear-size rule of AGENTS.md.
2. **A status flag, with the rest of the body under `case flag`.** This reuses `case` and so the
   existing `eval` and `HasCmd`. Rejected: the join of `case` (`Below`) needs owned entries to
   agree exactly across the arms. The returning arm has dropped its locals and the running arm
   has not, so the two cannot join, and a new join rule would be needed. That rule is the one
   `exit` needs anyway.
3. **`return` as a command that ends the enclosing call body.** It needs every command to be able
   to stop early, so `eval` returns an outcome and each existing `eval` proof changes. Too large
   for the main development in one step, and no smaller than option 4 in what it proves.
4. **A labelled block `blk d c` and `exit`, chosen.** `exit` ends a path inside the innermost
   block. Its value is written to the block's destination `d` before the exit, as the SIR design
   in `docs/iona-implementation.md` already specifies (`exit` names a labelled block, and the
   regions it leaves hold no owned value). The paths that reach the exit and the paths that reach
   the block's end join with `Below`, the relation `case` already uses. This needs one outcome flag
   in `eval`, and it reuses `Ctx`, `setC`, `Below`, `BelowE`, `Entry`, `Store`, `setSlot`, `HasTy`.

Why this shape: the rest of the function sits after the block once, and an exit from any
position only has to match the state the block's end expects.

## What is modelled, and what is not

The module is a standalone reduced calculus, `XCmd`, not an extension of `Iona.Core.Syntax.Cmd`.
It has owned integers and sums, `move`, `drop`, `case` on a sum, `blk` and `exit`. It has no
references, no calls, no speculation and no strict resources. Within it:

- **Progress and preservation** (`xsound`): a well-typed command runs from every state that
  satisfies `XInv`, and the state it reaches satisfies the context it leaves, on the normal path
  and on the exit path.
- **Exit drops every owned value in scope exactly once** (`blk_sound`, `xeval_leaves_dest`): the
  typing of `exit` requires the context to hold no owned entry except the destination (`XDone`),
  so after the block the store holds the destination and nothing else. A slot is filled exactly
  when its entry is owned, and `drop` and `move` need an owned entry, so no owner is dropped twice.
- **Top-level programs must be wrapped in a block**: `exit` is typed only with an enclosing block,
  since the obligation is set by `blk`.
- **Examples** (`Iona.Exit.Example`): a `?`-like match on a sum, in an arm that is not in tail
  position, with code after it. The error path exits and skips the rest, the success path runs it.

Not established: references (the rules that no reference outlives its root, and the kills that
`consumeVar` performs on the main development), calls and the callee's `RetBind`, speculation, and
host effects. The main development's `eval` and `HasCmd` are unchanged. Integrating the construct
there needs `eval` to return an outcome flag, a `Cmd` constructor for `blk` and `exit`, and the
`Inv`/`killWT` proofs extended to the exit path. Nothing here says that step is free.

Argued, not proven, for the main development: an exit drops each root before it leaves, and
dropping a root kills every reference into it (`consumeVar`, as at a scope end). So a reference
alive across an exit must be rooted in a parameter, as it must be for a normal return. The
destination of a block that returns a reference holds no owned entry, which is the `RetBind.ref`
condition of the main development.

Open: `exit` leaves the innermost block only. That is enough while the only blocks are function
bodies, since `case` already joins its arms. Any further block between a `?` and the function
(a `speculate` region, say) needs labelled exits, and `?` inside `speculate` needs a language
rule that the docs do not give.

The module has no `sorry`; its main theorems depend on `propext` and `Quot.sound` only.
-/

namespace Iona
namespace Exit

/-- Commands of the reduced calculus. `blk d c` is a labelled block whose destination is `d`;
`exit` ends the path inside the innermost enclosing block. `mkInl`/`mkInr` build a sum from an
owned value (named so they do not clash with `Val.inl`/`Val.inr`). -/
inductive XCmd where
  | skip
  | seq (c₁ c₂ : XCmd)
  | lit (x : Var) (n : Int)
  | move (x y : Var)
  | drop (x : Var)
  | mkInl (x a : Var) (t : Ty)
  | mkInr (x b : Var) (s : Ty)
  | case (x y : Var) (c₁ c₂ : XCmd)
  | blk (d : Var) (c : XCmd)
  | exit

/-- Evaluation. The flag says whether the path ended by `exit` (`true`) or fell through (`false`).
A flagged path skips the rest of the sequence; the block resets the flag. -/
def xeval : Store → XCmd → Option (Store × Bool)
  | σ, .skip => some (σ, false)
  | σ, .seq c₁ c₂ =>
    (match xeval σ c₁ with
      | some (σ', false) => xeval σ' c₂
      | some (σ', true) => some (σ', true)
      | none => none)
  | σ, .lit x n => some (setSlot σ x (some (.int n)), false)
  | σ, .move x y =>
    (match σ y with
      | some v => some (setSlot (setSlot σ y none) x (some v), false)
      | none => none)
  | σ, .drop x =>
    (match σ x with
      | some _ => some (setSlot σ x none, false)
      | none => none)
  | σ, .mkInl x a _ =>
    (match σ a with
      | some v => some (setSlot (setSlot σ a none) x (some (.inl v)), false)
      | none => none)
  | σ, .mkInr x b _ =>
    (match σ b with
      | some v => some (setSlot (setSlot σ b none) x (some (.inr v)), false)
      | none => none)
  | σ, .case x y c₁ c₂ =>
    (match σ x with
      | some (.inl v) => xeval (setSlot (setSlot σ x none) y (some v)) c₁
      | some (.inr v) => xeval (setSlot (setSlot σ x none) y (some v)) c₂
      | _ => none)
  | σ, .blk _ c =>
    (match xeval σ c with
      | some (σ', _) => some (σ', false)
      | none => none)
  | σ, .exit => some (σ, true)

/-- A block's destination is owned in `Γ`, and no other entry is owned. -/
def XDone (d : Var) (Γ : Ctx) : Prop :=
  (∃ τ, Γ d = some (.owned τ)) ∧ ∀ z τ, z ≠ d → Γ z ≠ some (.owned τ)

/-- Every path that the output context `o` stands for is above `Γ'`: `Γ'` is below each entry. -/
def XReaches (Γ' : Ctx) (o : Option Ctx) : Prop := ∀ Γf, o = some Γf → Below Γ' Γf

/-- The typing judgment. `Ex` is the obligation on the context at an `exit`, set by the innermost
enclosing block. The output is `none` when no path falls through. -/
inductive HasX : (Ctx → Prop) → Ctx → XCmd → Option Ctx → Prop
  | skip {Ex : Ctx → Prop} {Γ : Ctx} : HasX Ex Γ .skip (some Γ)
  | seq {Ex : Ctx → Prop} {Γ Γ₁ : Ctx} {c₁ c₂ : XCmd} {o : Option Ctx} :
      HasX Ex Γ c₁ (some Γ₁) → HasX Ex Γ₁ c₂ o → HasX Ex Γ (.seq c₁ c₂) o
  /-- The first command never falls through, so the rest is dead and is not typed. -/
  | seqDead {Ex : Ctx → Prop} {Γ : Ctx} {c₁ c₂ : XCmd} :
      HasX Ex Γ c₁ none → HasX Ex Γ (.seq c₁ c₂) none
  | lit {Ex : Ctx → Prop} {Γ : Ctx} {x : Var} {n : Int} :
      Γ x = none → HasX Ex Γ (.lit x n) (some (setC Γ x (some (.owned .int))))
  | move {Ex : Ctx → Prop} {Γ : Ctx} {x y : Var} {τ : Ty} :
      Γ x = none → Γ y = some (.owned τ) →
        HasX Ex Γ (.move x y) (some (setC (setC Γ y (some .gone)) x (some (.owned τ))))
  | drop {Ex : Ctx → Prop} {Γ : Ctx} {x : Var} {τ : Ty} :
      Γ x = some (.owned τ) → HasX Ex Γ (.drop x) (some (setC Γ x (some .gone)))
  | mkInl {Ex : Ctx → Prop} {Γ : Ctx} {x a : Var} {τa : Ty} (t : Ty) :
      Γ x = none → Γ a = some (.owned τa) →
        HasX Ex Γ (.mkInl x a t)
          (some (setC (setC Γ a (some .gone)) x (some (.owned (.sum τa t)))))
  | mkInr {Ex : Ctx → Prop} {Γ : Ctx} {x b : Var} {τb : Ty} (s : Ty) :
      Γ x = none → Γ b = some (.owned τb) →
        HasX Ex Γ (.mkInr x b s)
          (some (setC (setC Γ b (some .gone)) x (some (.owned (.sum s τb)))))
  /-- A match on an owned sum. Each arm's output is below the joined output `o`, and an arm that
  never falls through does not constrain it. -/
  | case {Ex : Ctx → Prop} {Γ : Ctx} {x y : Var} {c₁ c₂ : XCmd} {a b : Ty}
      {o₁ o₂ o : Option Ctx} :
      Γ x = some (.owned (.sum a b)) → Γ y = none →
      HasX Ex (setC (setC Γ x (some .gone)) y (some (.owned a))) c₁ o₁ →
      HasX Ex (setC (setC Γ x (some .gone)) y (some (.owned b))) c₂ o₂ →
      (o = none → o₁ = none ∧ o₂ = none) →
      (∀ Γ', o = some Γ' → XReaches Γ' o₁ ∧ XReaches Γ' o₂) →
      HasX Ex Γ (.case x y c₁ c₂) o
  | exit {Ex : Ctx → Prop} {Γ : Ctx} : Ex Γ → HasX Ex Γ .exit none
  /-- A block with destination `d`. Its body's exits and its fall-through all sit above the
  output `Γ'`, which has only `d` owned. -/
  | blk {Ex : Ctx → Prop} {Γ Γ' : Ctx} {d : Var} {c : XCmd} {o : Option Ctx} :
      Γ d = none → HasX (fun Γe => Below Γ' Γe) Γ c o → XReaches Γ' o → XDone d Γ' →
      HasX Ex Γ (.blk d c) (some Γ')

/-- The store invariant: owned entries are filled with a value of their type, and every other
entry is empty. -/
def XInv (Γ : Ctx) (σ : Store) : Prop :=
  (∀ x τ, Γ x = some (.owned τ) → ∃ v, σ x = some v ∧ HasTy v τ) ∧
  (∀ x, (∀ τ, Γ x ≠ some (.owned τ)) → σ x = none)

theorem xinv_below {Γ' Γ : Ctx} {σ : Store} (hb : Below Γ' Γ) (hI : XInv Γ σ) : XInv Γ' σ := by
  refine ⟨fun x τ h => hI.1 x τ (below_owned hb h), fun x hn => ?_⟩
  rcases hb x with h1 | ⟨h1, hnn⟩ | ⟨m, ps, ps₁, τ, h1, h2, -⟩
  · exact hI.2 x (fun τ h => hn τ (h1.trans h))
  · exact hI.2 x hnn
  · exact hI.2 x (fun τ h => by rw [h2] at h; cases h)

/-- Ending an owned entry empties its slot. -/
theorem xinv_gone {Γ : Ctx} {σ : Store} {x : Var} (hI : XInv Γ σ) :
    XInv (setC Γ x (some .gone)) (setSlot σ x none) := by
  refine ⟨fun y τ' hy => ?_, fun y hn => ?_⟩
  · by_cases hyx : y = x
    · rw [hyx, setC_self] at hy
      cases hy
    · rw [setC_ne _ _ hyx] at hy
      obtain ⟨w, hw, hT⟩ := hI.1 y τ' hy
      exact ⟨w, by rw [setSlot_ne _ _ _ _ hyx]; exact hw, hT⟩
  · by_cases hyx : y = x
    · rw [hyx]
      simp [setSlot]
    · have hn' : ∀ τ, Γ y ≠ some (.owned τ) := fun τ h => hn τ (by rw [setC_ne _ _ hyx]; exact h)
      rw [setSlot_ne _ _ _ _ hyx]
      exact hI.2 y hn'

/-- Binding a fresh entry fills its slot with a value of its type. -/
theorem xinv_bind {Γ : Ctx} {σ : Store} {y : Var} {τ : Ty} {v : Val}
    (hI : XInv Γ σ) (_hy : Γ y = none) (hv : HasTy v τ) :
    XInv (setC Γ y (some (.owned τ))) (setSlot σ y (some v)) := by
  refine ⟨fun z τ' hz => ?_, fun z hn => ?_⟩
  · by_cases hzy : z = y
    · rw [hzy, setC_self] at hz
      cases hz
      exact ⟨v, by rw [hzy]; simp [setSlot], hv⟩
    · rw [setC_ne _ _ hzy] at hz
      obtain ⟨w, hw, hT⟩ := hI.1 z τ' hz
      exact ⟨w, by rw [setSlot_ne _ _ _ _ hzy]; exact hw, hT⟩
  · by_cases hzy : z = y
    · exact absurd (by rw [hzy, setC_self]) (hn τ)
    · have hn' : ∀ τ, Γ z ≠ some (.owned τ) := fun τ h =>
        hn τ (by rw [setC_ne _ _ hzy]; exact h)
      rw [setSlot_ne _ _ _ _ hzy]
      exact hI.2 z hn'

theorem xeval_blk_false {σ σ' : Store} {d : Var} {c : XCmd} {f : Bool}
    (h : xeval σ (.blk d c) = some (σ', f)) : f = false := by
  simp only [xeval] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact h.2.symm
  · cases h

/-- Soundness of the typing judgment: a well-typed command runs from every state satisfying the
invariant of its input context, and the state it reaches satisfies the invariant of the output
context on the fall-through path, or of the `Ex`-context on the exit path. -/
theorem xsound {Ex : Ctx → Prop} {Γ : Ctx} {c : XCmd} {o : Option Ctx}
    (h : HasX Ex Γ c o) : ∀ σ, XInv Γ σ →
    ∃ σ' f, xeval σ c = some (σ', f) ∧
      (f = false → ∃ Γ', o = some Γ' ∧ XInv Γ' σ') ∧
      (f = true → ∃ Γe, Ex Γe ∧ XInv Γe σ') := by
  induction h with
  | skip =>
    intro σ hI
    exact ⟨σ, false, rfl, fun _ => ⟨_, rfl, hI⟩, fun h => by cases h⟩
  | @seq Ex Γ Γ₁ c₁ c₂ o h1 h2 ih1 ih2 =>
    intro σ hI
    obtain ⟨σ₁, f₁, e₁, c1f, c1t⟩ := ih1 σ hI
    cases f₁ with
    | false =>
      obtain ⟨Γa, ha, hIa⟩ := c1f rfl
      cases ha
      obtain ⟨σ₂, f₂, e₂, c2f, c2t⟩ := ih2 σ₁ hIa
      exact ⟨σ₂, f₂, by simp [xeval, e₁, e₂], c2f, c2t⟩
    | true =>
      obtain ⟨Γe, hEx, hIe⟩ := c1t rfl
      exact ⟨σ₁, true, by simp [xeval, e₁], (fun h => by cases h), fun _ => ⟨Γe, hEx, hIe⟩⟩
  | @seqDead Ex Γ c₁ c₂ h1 ih1 =>
    intro σ hI
    obtain ⟨σ₁, f₁, e₁, c1f, c1t⟩ := ih1 σ hI
    cases f₁ with
    | false =>
      obtain ⟨Γa, ha, -⟩ := c1f rfl
      cases ha
    | true =>
      exact ⟨σ₁, true, by simp [xeval, e₁], (fun h => by cases h), c1t⟩
  | @lit Ex Γ x n hx =>
    intro σ hI
    exact ⟨setSlot σ x (some (.int n)), false, rfl,
      fun _ => ⟨_, rfl, xinv_bind hI hx (HasTy.int n)⟩, fun h => by cases h⟩
  | @move Ex Γ x y τ hx hy =>
    intro σ hI
    obtain ⟨v, hv, hT⟩ := hI.1 y τ hy
    have hxy : x ≠ y := by
      rintro rfl
      rw [hx] at hy
      cases hy
    have hI' := xinv_bind (xinv_gone (x := y) hI) (by rw [setC_ne _ _ hxy]; exact hx) hT
    exact ⟨setSlot (setSlot σ y none) x (some v), false, by simp [xeval, hv],
      fun _ => ⟨_, rfl, hI'⟩, fun h => by cases h⟩
  | @drop Ex Γ x τ hx =>
    intro σ hI
    obtain ⟨v, hv, -⟩ := hI.1 x τ hx
    exact ⟨setSlot σ x none, false, by simp [xeval, hv],
      fun _ => ⟨_, rfl, xinv_gone (x := x) hI⟩, fun h => by cases h⟩
  | @mkInl Ex Γ x a τa t hx ha =>
    intro σ hI
    obtain ⟨v, hv, hT⟩ := hI.1 a τa ha
    have hxa : x ≠ a := by
      rintro rfl
      rw [hx] at ha
      cases ha
    have hI1 := xinv_gone (x := a) hI
    have hx1 : setC Γ a (some .gone) x = none := by rw [setC_ne _ _ hxa]; exact hx
    have hTy : HasTy (Val.inl v) (Ty.sum τa t) := HasTy.inl hT
    have hI' := xinv_bind hI1 hx1 hTy
    exact ⟨setSlot (setSlot σ a none) x (some (.inl v)), false, by simp [xeval, hv],
      fun _ => ⟨_, rfl, hI'⟩, fun h => by cases h⟩
  | @mkInr Ex Γ x b τb s hx hb =>
    intro σ hI
    obtain ⟨v, hv, hT⟩ := hI.1 b τb hb
    have hxb : x ≠ b := by
      rintro rfl
      rw [hx] at hb
      cases hb
    have hI1 := xinv_gone (x := b) hI
    have hx1 : setC Γ b (some .gone) x = none := by rw [setC_ne _ _ hxb]; exact hx
    have hTy : HasTy (Val.inr v) (Ty.sum s τb) := HasTy.inr hT
    have hI' := xinv_bind hI1 hx1 hTy
    exact ⟨setSlot (setSlot σ b none) x (some (.inr v)), false, by simp [xeval, hv],
      fun _ => ⟨_, rfl, hI'⟩, fun h => by cases h⟩
  | @case Ex Γ x y c₁ c₂ a b o₁ o₂ o hx hy h1 h2 hN hO ih1 ih2 =>
    intro σ hI
    obtain ⟨v, hv, hT⟩ := hI.1 x _ hx
    have hyx : y ≠ x := by
      rintro rfl
      rw [hx] at hy
      cases hy
    have hI0 := xinv_gone (x := x) hI
    have hy0 : setC Γ x (some .gone) y = none := by rw [setC_ne _ _ hyx]; exact hy
    -- the joined output, once an arm's output is known
    have finish : ∀ (σ₁ : Store) (f₁ : Bool) (oa : Option Ctx),
        (f₁ = false → ∃ Γa, oa = some Γa ∧ XInv Γa σ₁) →
        (o = none → oa = none) →
        (∀ Γ', o = some Γ' → XReaches Γ' oa) →
        f₁ = false → ∃ Γ', o = some Γ' ∧ XInv Γ' σ₁ := by
      intro σ₁ f₁ oa c1f hd hR hf
      obtain ⟨Γa, ha, hIa⟩ := c1f hf
      cases o with
      | none =>
        have h0 := hd rfl
        rw [ha] at h0
        cases h0
      | some Γ'' => exact ⟨Γ'', rfl, xinv_below (hR Γ'' rfl Γa ha) hIa⟩
    cases v with
    | int n => cases hT
    | pair p q => cases hT
    | hole => cases hT
    | inl w =>
      cases hT with
      | inl hw =>
        have hI1 := xinv_bind hI0 hy0 hw
        obtain ⟨σ₁, f₁, e₁, c1f, c1t⟩ := ih1 _ hI1
        refine ⟨σ₁, f₁, by simp [xeval, hv, e₁], fun hf => ?_, c1t⟩
        exact finish σ₁ f₁ o₁ c1f (fun h => (hN h).1) (fun Γ' h => (hO Γ' h).1) hf
    | inr w =>
      cases hT with
      | inr hw =>
        have hI2 := xinv_bind hI0 hy0 hw
        obtain ⟨σ₁, f₁, e₁, c1f, c1t⟩ := ih2 _ hI2
        refine ⟨σ₁, f₁, by simp [xeval, hv, e₁], fun hf => ?_, c1t⟩
        exact finish σ₁ f₁ o₂ c1f (fun h => (hN h).2) (fun Γ' h => (hO Γ' h).2) hf
  | @exit Ex Γ hE =>
    intro σ hI
    exact ⟨σ, true, rfl, (fun h => by cases h), fun _ => ⟨Γ, hE, hI⟩⟩
  | @blk Ex Γ Γ' d c o hd hb hR hDone ih =>
    intro σ hI
    obtain ⟨σ₁, f₁, e₁, c1f, c1t⟩ := ih σ hI
    cases f₁ with
    | false =>
      obtain ⟨Γf, hf, hIf⟩ := c1f rfl
      exact ⟨σ₁, false, by simp [xeval, e₁], fun _ => ⟨Γ', rfl, xinv_below (hR Γf hf) hIf⟩,
        fun h => by cases h⟩
    | true =>
      obtain ⟨Γe, hbe, hIe⟩ := c1t rfl
      exact ⟨σ₁, false, by simp [xeval, e₁], fun _ => ⟨Γ', rfl, xinv_below hbe hIe⟩,
        fun h => by cases h⟩

/-- A closed block (no enclosing block, so `exit` is not in scope outside it) leaves the store
holding its destination and nothing else. Every owned value in scope is dropped or moved into
the destination, exactly once, on both the fall-through and the exit path. -/
theorem blk_sound {Ex : Ctx → Prop} {Γ Γ' : Ctx} {d : Var} {c : XCmd}
    (h : HasX Ex Γ (.blk d c) (some Γ')) {σ : Store} (hI : XInv Γ σ) :
    ∃ σ', xeval σ (.blk d c) = some (σ', false) ∧ XInv Γ' σ' ∧ XDone d Γ' := by
  obtain ⟨σ', f, e, cf, -⟩ := xsound h σ hI
  have hf : f = false := xeval_blk_false e
  obtain ⟨Γ'', hΓ, hI'⟩ := cf hf
  cases hΓ
  cases hf
  refine ⟨σ', e, hI', ?_⟩
  cases h with
  | blk _ _ _ hDone => exact hDone


/-! ## An example: `?` in an arm that is not in tail position -/

namespace Example

/-- A success (`inl`) or an error (`inr`), both carrying an `Int`. -/
def sumII : Ty := .sum .int .int

/-- Variable 0 holds the owned sum. -/
def Γ0 : Ctx := fun x => if x = 0 then some (.owned sumII) else none

/-- The match on variable 0: the success arm drops its payload and falls through; the error arm
moves the payload into the destination (variable 3) and exits the block. -/
def matchCmd : XCmd :=
  .case 0 1 (.seq (.drop 1) .skip) (.seq (.move 3 1) .exit)

/-- The code after the match, which is skipped on the error path: it writes 3 to the
destination. -/
def restCmd : XCmd := .seq (.lit 2 3) (.move 3 2)

/-- The whole function: a block with destination 3. -/
def bodyCmd : XCmd := .seq matchCmd restCmd

def prog : XCmd := .blk 3 bodyCmd

def Γa : Ctx := setC (setC Γ0 0 (some .gone)) 1 (some (.owned .int))
def Γd : Ctx := setC Γa 1 (some .gone)
def Γl : Ctx := setC Γd 2 (some (.owned .int))
def Γm : Ctx := setC (setC Γl 2 (some .gone)) 3 (some (.owned .int))
def Γe : Ctx := setC (setC Γa 1 (some .gone)) 3 (some (.owned .int))

/-- The exit context lies above the block's output: the destination is shared, and every other
entry the output ends is empty or ended in the exit context. -/
theorem Γm_below_Γe : Below Γm Γe := by
  intro x
  simp only [Γm, Γl, Γd, Γa, Γe, Γ0, setC, BelowE]
  by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;> by_cases h2 : x = 2 <;>
    by_cases h3 : x = 3 <;> simp_all

theorem Γm_done : XDone 3 Γm := by
  refine ⟨⟨.int, by simp [Γm, Γl, Γd, Γa, Γ0, setC]⟩, fun z τ hz h => ?_⟩
  by_cases h2 : z = 2 <;> by_cases h1 : z = 1 <;> by_cases h0 : z = 0 <;>
    simp_all [Γm, Γl, Γd, Γa, Γ0, setC]

theorem match_typed : HasX (fun Γe => Below Γm Γe) Γ0 matchCmd (some Γd) :=
  .case (a := .int) (b := .int) (by simp [Γ0, sumII]) (by simp [Γ0, setC])
    (.seq (.drop (τ := .int) (by simp [Γa, Γ0, setC])) .skip)
    (.seq (.move (τ := .int) (by simp [Γa, Γ0, setC]) (by simp [Γa, Γ0, setC])) (.exit Γm_below_Γe))
    (fun h => by cases h)
    (fun Γ' h => by
      cases h
      exact ⟨fun Γf hf => by cases hf; exact below_refl _, fun Γf hf => by cases hf⟩)

theorem body_typed : HasX (fun Γe => Below Γm Γe) Γ0 bodyCmd (some Γm) :=
  .seq match_typed
    (.seq (.lit (n := 3) (by simp [Γd, Γa, Γ0, setC]))
      (.move (τ := .int) (by simp [Γl, Γd, Γa, Γ0, setC]) (by simp [Γl, Γd, Γa, Γ0, setC])))

/-- The program is typed, with output the destination holding an `Int`. -/
theorem prog_typed : HasX (fun _ => False) Γ0 prog (some Γm) :=
  .blk (by simp [Γ0, setC]) body_typed (fun Γf hf => by cases hf; exact below_refl _) Γm_done


/-- Variable 0 holds the success `inl 5`. -/
def σOk : Store := fun x => if x = 0 then some (.inl (.int 5)) else none

/-- Variable 0 holds the error `inr 9`. -/
def σErr : Store := fun x => if x = 0 then some (.inr (.int 9)) else none

/-- On success the rest runs and the destination holds 3. -/
theorem prog_ok : xeval σOk prog = some (fun x => if x = 3 then some (.int 3) else none, false) := by
  simp [prog, bodyCmd, matchCmd, restCmd, xeval, σOk, setSlot]
  funext x
  by_cases h3 : x = 3 <;> by_cases h2 : x = 2 <;> by_cases h1 : x = 1 <;>
    by_cases h0 : x = 0 <;> simp_all [setSlot, σOk, σErr]

/-- On error the exit skips the rest: the destination holds the payload 9, not the 3 that the rest
would write. -/
theorem prog_err : xeval σErr prog = some (fun x => if x = 3 then some (.int 9) else none, false) := by
  simp [prog, bodyCmd, matchCmd, restCmd, xeval, σErr, setSlot]
  funext x
  by_cases h3 : x = 3 <;> by_cases h2 : x = 2 <;> by_cases h1 : x = 1 <;>
    by_cases h0 : x = 0 <;> simp_all [setSlot, σOk, σErr]


/-- Whatever the input store satisfying `Γ0`, the program leaves the store holding the destination
and nothing else, and the destination's context is `Γm`. -/
theorem prog_sound {σ : Store} (hI : XInv Γ0 σ) :
    ∃ σ', xeval σ prog = some (σ', false) ∧ XInv Γm σ' ∧ XDone 3 Γm :=
  blk_sound prog_typed hI

end Example

theorem xeval_leaves_dest {Γ' : Ctx} {d : Var} {σ' : Store} (hI : XInv Γ' σ')
    (hD : XDone d Γ') : ∀ z, z ≠ d → σ' z = none :=
  fun z hz => hI.2 z (fun τ h => hD.2 z τ hz h)

end Exit
end Iona
