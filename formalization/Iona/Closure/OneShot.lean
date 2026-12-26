import Iona.Core.Soundness

/-!
One-shot closures with owned captures (roadmap 10f): a model and soundness results, built on the
existing `HasCmd` judgment, `call` rule and `eval_sound`. No existing definition or theorem is
changed.

A closure is an owned record variable `k` whose type is `recTy` of its owned captures, with side
information in a table `Sig`: its kind, its captures, its code (the callee's names, declared
signature and body) and the caller's names `h₁ h₂` of the references it captured. The side table
is needed: the call rule takes its body inline, so a bare tuple of the same record type would
otherwise be invocable with any body (`ex_plain_rejected` in `OneShotExamples`).

- Creation (`CreateOnce`) moves each captured owner out of the context (`consumeVar`). A reference
  into a captured owner dies with it (`captures_kills_refs`), so a closure that captured such a
  reference is unusable from then on (`created_capture_unusable`).
- Invocation (`InvokeWith`) is the existing `call` rule with the closure's own names, signature and
  body. The captured references are the call's reference arguments, so the invoker chooses only
  the destination. The call consumes the record, so a second invocation is untypable
  (`invoke_twice_rejected`), and a call whose captured reference is gone is untypable
  (`call_ref_gone_rejected`, `captured_ref_gone_blocks`).
- Dropping an uninvoked closure (`CloDrop`) requires every capture to be non-strict
  (`strict_capture_not_dropped`). The generic drop rule does not check this (`generic_drop_accepts_record`).
- Invocation preserves the store invariant (`invoke_preserves_inv`, from `eval_sound`).

Not modelled, stated in the report: a higher-order body checked once, which cannot name the
captured references of a closure it receives (the contract must then use abstract roots; this is
not proven); creation with three or more captures as commands (the `Captures` judgment covers
them, the commands cover zero, one and two); reusable invocation through a copy; strict types
(`Ty` has no capability).
-/


namespace Iona
namespace OneShot

/-- The call kind: a one-shot closure is invoked at most once, a reusable one may be invoked by
copying its record. -/
inductive Kind where
  | once
  | reuse
  deriving DecidableEq, Repr

/-- An owned capture: its type, and whether its capability is strict (must be consumed by its
owner's protocol, so it cannot be dropped). -/
structure OCap where
  ty : Ty
  strict : Bool
  deriving DecidableEq, Repr

/-- The record type of owned captures. One capture is its own type, two form a pair, and the
empty record is `int`, so that creation with `lit`, `move` and `pair` yields exactly these types. -/
def recTy : List Ty → Ty
  | [] => .int
  | [t] => t
  | t :: t' :: ts => .prod t (recTy (t' :: ts))

/-- The type of a closure: its kind, its captured owners (variable and capability), its code (the
declared signature and body, with the callee's names), and the caller's names `h₁ h₂` of the
references it captured. An invocation passes these references itself, so the invoker chooses only
where the result goes. -/
structure CloTy where
  a₁ : Var
  a₂ : Var
  xp : Var
  out : Var
  ρ₁ : Var
  ρ₂ : Var
  h₁ : Var
  h₂ : Var
  kind : Kind
  caps : List (Var × OCap)
  decl : Decl
  body : Cmd

/-- The side table of closures: which owned variables are closure records, and their types. -/
abbrev Sig := Var → Option CloTy

def setS (SG : Sig) (x : Var) (o : Option CloTy) : Sig := fun z => if z = x then o else SG z

/-- The record type of a closure. -/
def CloTy.recordTy (cl : CloTy) : Ty := recTy (cl.caps.map (fun c => c.2.ty))

/-! ## Creation: captured owners move into the closure -/

/-- Consume the captured owners in turn. Each must be owned when it is consumed. -/
inductive Captures : Ctx → List (Var × OCap) → Ctx → Prop
  | nil (Γ : Ctx) : Captures Γ [] Γ
  | cons {Γ Γ' : Ctx} {y : Var} {c : OCap} {cs : List (Var × OCap)} :
      Γ y = some (.owned c.ty) → Captures (consumeVar Γ y) cs Γ' → Captures Γ ((y, c) :: cs) Γ'

/-- Creation of a one-shot closure in the owner `k`. The owner is fresh and is not a captured
variable, each capture is a closure-free owned value, and the captures are moved into the record.
-/
structure CreateOnce (SG : Sig) (Γ : Ctx) (k : Var) (cl : CloTy) (Γ' : Ctx) (SG' : Sig) : Prop where
  fresh : Γ k = none
  once : cl.kind = .once
  notMem : ∀ w ∈ cl.caps, w.1 ≠ k
  noClosure : ∀ w ∈ cl.caps, SG w.1 = none
  moved : ∃ Γ0, Captures Γ cl.caps Γ0 ∧ Γ' = setC Γ0 k (some (.owned cl.recordTy))
  sig : SG' = setS SG k (some cl)

/-- Reusable creation: captures are copied, so the owners stay. Only non-strict captures may be
copied, since a copy of a strict owner is a second obligation to close it. -/
structure CreateReuse (SG : Sig) (Γ : Ctx) (k : Var) (cl : CloTy) (Γ' : Ctx) (SG' : Sig) : Prop where
  fresh : Γ k = none
  reuse : cl.kind = .reuse
  notMem : ∀ w ∈ cl.caps, w.1 ≠ k
  noClosure : ∀ w ∈ cl.caps, SG w.1 = none
  owned : ∀ w ∈ cl.caps, Γ w.1 = some (.owned w.2.ty) ∧ w.2.strict = false
  out : Γ' = setC Γ k (some (.owned cl.recordTy))
  sig : SG' = setS SG k (some cl)

/-- Consuming a variable that is already gone leaves it gone. -/
theorem consumeVar_gone (Γ : Ctx) (y z : Var) (hz : Γ z = some .gone) :
    consumeVar Γ y z = some .gone := by
  by_cases h : z = y
  · subst h
    exact consumeVar_self Γ z
  · rw [consumeVar_ne_eq _ _ _ h]
    unfold killC
    simp [hz]

/-- Captures leave a gone entry gone. -/
theorem captures_keeps_gone {Γ Γ' : Ctx} {cs : List (Var × OCap)} (h : Captures Γ cs Γ')
    {z : Var} (hz : Γ z = some .gone) : Γ' z = some .gone := by
  induction h with
  | nil => exact hz
  | cons _ _ ih => exact ih (consumeVar_gone _ _ _ hz)

/-- Every captured owner is gone after the captures. -/
theorem captures_gone {Γ Γ' : Ctx} {cs : List (Var × OCap)} (h : Captures Γ cs Γ') :
    ∀ y c, (y, c) ∈ cs → Γ' y = some .gone := by
  induction h with
  | nil => intro y c hm; cases hm
  | @cons Γ Γ' y c cs hy hr ih =>
    intro y' c' hm
    rcases List.mem_cons.mp hm with h | h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj h
      exact captures_keeps_gone hr (consumeVar_self Γ _)
    · exact ih y' c' h

/-- A reference into a captured owner dies with the capture: a reference whose origins include
a path comparable with a captured owner is gone after the captures. -/
theorem captures_kills_refs {Γ Γ' : Ctx} {cs : List (Var × OCap)} (h : Captures Γ cs Γ')
    {z : Var} {m : Mode} {ps : List Path} {t : Ty} (hz : Γ z = some (.ref m ps t))
    (hw : ∃ w, w ∈ cs ∧ ps.any (compB ⟨w.1, []⟩) = true) : Γ' z = some .gone := by
  induction h with
  | nil => obtain ⟨w, hm, -⟩ := hw; cases hm
  | @cons Γ Γ' y c cs hy hr ih =>
    have hzy : z ≠ y := by
      intro e
      rw [e, hy] at hz
      cases hz
    by_cases hc : ps.any (compB ⟨y, []⟩) = true
    · have h1 : consumeVar Γ y z = some .gone := by
        rw [consumeVar_ref Γ y z m ps t hzy hz, if_pos hc]
      exact captures_keeps_gone hr h1
    · have h1 : consumeVar Γ y z = some (.ref m ps t) := by
        rw [consumeVar_ref Γ y z m ps t hzy hz, if_neg hc]
      obtain ⟨w, hm, hwc⟩ := hw
      rcases List.mem_cons.mp hm with e | e
      · subst e
        exact absurd hwc hc
      · exact ih h1 ⟨w, e, hwc⟩

/-- Creation moves every captured owner out and kills every reference into one. -/
theorem create_once_moves {SG SG' : Sig} {Γ Γ' : Ctx} {k : Var} {cl : CloTy}
    (h : CreateOnce SG Γ k cl Γ' SG') :
    (∀ y c, (y, c) ∈ cl.caps → Γ' y = some .gone) ∧
    (∀ z m ps t, Γ z = some (.ref m ps t) →
      (∃ w, w ∈ cl.caps ∧ ps.any (compB ⟨w.1, []⟩) = true) → Γ' z = some .gone) := by
  obtain ⟨Γ0, hcap, rfl⟩ := h.moved
  constructor
  · intro y c hm
    rw [setC_ne _ _ (h.notMem (y, c) hm)]
    exact captures_gone hcap y c hm
  · intro z m ps t hz hw
    have hzk : z ≠ k := by
      intro e
      rw [e, h.fresh] at hz
      cases hz
    rw [setC_ne _ _ hzk]
    exact captures_kills_refs hcap hz hw

/-! ## Creation as commands: the existing commands produce the creation contexts -/

/-- With no captures, `lit` makes the record `int`, the record type of the empty capture list. -/
theorem create_zero_is_lit {E : Row} {Γ : Ctx} {k : Var} (hk : Γ k = none) :
    HasCmd E Γ (.lit k 0) (setC Γ k (some (.owned (recTy [])))) :=
  HasCmd.lit hk

/-- With one capture, `move` gives the owner `k` the captured value: `recTy [t] = t`. -/
theorem create_one_is_move {E : Row} {Γ : Ctx} {k y : Var} {c : OCap} (hk : Γ k = none)
    (hy : Γ y = some (.owned c.ty)) :
    HasCmd E Γ (.move k y) (setC (consumeVar Γ y) k (some (.owned (recTy [c.ty])))) :=
  HasCmd.move hk hy

/-- With two captures, `pair` gives the owner the pair: `recTy [a, b] = prod a b`, and the context
it produces is the one `Captures` produces when it consumes the two owners in turn. -/
theorem create_two_is_pair {E : Row} {Γ : Ctx} {k a b : Var} {c d : OCap}
    (hk : Γ k = none) (ha : Γ a = some (.owned c.ty))
    (hb : consumeVar Γ a b = some (.owned d.ty)) :
    HasCmd E Γ (.pair k a b)
      (setC (consumeVar (consumeVar Γ a) b) k (some (.owned (recTy [c.ty, d.ty])))) :=
  HasCmd.pair hk ha hb

/-! ## Invocation -/

/-- Invocation of the closure in `xa`: the existing call rule, with the closure's own signature
and body, and with the record type of `xa` matching the closure's captures. The call consumes
`xa` (the body receives the record at `xp`), which makes the closure one-shot. -/
def InvokeWith (E : Row) (SG : Sig) (Γ : Ctx) (dst xa : Var) (Γ' : Ctx) : Prop :=
  ∃ cl, SG xa = some cl ∧ Γ xa = some (.owned cl.recordTy) ∧
    HasCmd E Γ (.call cl.a₁ cl.a₂ cl.h₁ cl.h₂ cl.xp xa cl.out dst cl.ρ₁ cl.ρ₂ cl.decl cl.body) Γ'

/-- Invocation preserves the store invariant: the closed instance of the call rule's soundness. -/
theorem invoke_preserves_inv {SG : Sig} {Γ Γ' : Ctx} {dst xa : Var}
    (h : InvokeWith closed SG Γ dst xa Γ') :
    ∀ (σ : Store) (R : RefEnv), Inv Frame.closed Γ σ R →
      ∃ σ' R' cl, SG xa = some cl ∧
        eval σ R (.call cl.a₁ cl.a₂ cl.h₁ cl.h₂ cl.xp xa cl.out dst cl.ρ₁ cl.ρ₂ cl.decl cl.body)
          = some (σ', R') ∧
        Inv Frame.closed Γ' σ' R' := by
  obtain ⟨cl, hSG, -, hc⟩ := h
  intro σ R hI
  obtain ⟨σ', R', e, I⟩ := eval_sound hc σ R hI
  exact ⟨σ', R', cl, hSG, e, I⟩

/-- The result step keeps a non-owned entry non-owned: the entry at `z` of the call's output is the
entry of the kill result at `z`, unless `z` is the destination, which is none before the call. -/
theorem retBind_keeps_nonowned {Γk Δ' : Ctx} {out dst ρ₁ ρ₂ : Var} {P₁ P₂ : List Path} {Γ' : Ctx}
    (hret : RetBind Γk Δ' out dst ρ₁ ρ₂ P₁ P₂ Γ') (z : Var)
    (h : ∃ e, Γk z = some e ∧ ∀ τ, e ≠ .owned τ) :
    ∃ e, Γ' z = some e ∧ ∀ τ, e ≠ .owned τ := by
  obtain ⟨e, he, hn⟩ := h
  obtain ⟨v, rfl⟩ := hret.setC_eq
  have hzd : z ≠ dst := by
    rintro rfl
    rw [hret.dst_none] at he
    cases he
  exact ⟨e, (setC_ne _ _ hzd).trans he, hn⟩

/-- The owned argument's entry after the callee's kills is non-owned (it starts gone). -/
theorem killAll_xa_nonowned {K : Kill}
    (hK : ∀ w tw Δ z, K w tw Δ z = Δ z ∨ K w tw Δ z = some .gone)
    (ws : List (Path × Ty)) (Γ : Ctx) (xa : Var) :
    ∃ e, killAll K ws (consumeVar Γ xa) xa = some e ∧ ∀ τ, e ≠ .owned τ :=
  killAll_keeps hK ws (consumeVar Γ xa) xa .gone (consumeVar_self Γ xa) (fun τ h => by cases h)

/-- A call consumes its owned argument: afterwards `xa` is not an owner. This holds for any row
whose kill keeps non-owned entries, which is every row. -/
theorem call_consumes_owner {E : Row}
    (hK : ∀ w tw Δ z, E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone)
    {Γ Γ' : Ctx} {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var} {decl : Decl} {body : Cmd}
    (h : HasCmd E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ') :
    ∃ e, Γ' xa = some e ∧ ∀ τ, e ≠ .owned τ := by
  cases h with
  | call _ _ _ _ _ _ _ _ _ hret =>
    exact retBind_keeps_nonowned hret xa (killAll_xa_nonowned hK _ Γ _)

/-- Invoking a one-shot closure twice is untypable: the first invocation leaves `xa` non-owned. -/
theorem invoke_twice_rejected {E : Row}
    (hK : ∀ w tw Δ z, E.kill w tw Δ z = Δ z ∨ E.kill w tw Δ z = some .gone)
    {Γ Γ1 Γ2 : Ctx} {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var} {decl : Decl} {body : Cmd}
    {b₁ b₂ s₁ s₂ yp oo dd q₁ q₂ : Var} {decl' : Decl} {body' : Cmd}
    (h1 : HasCmd E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ1) :
    ¬ HasCmd E Γ1 (.call b₁ b₂ s₁ s₂ yp xa oo dd q₁ q₂ decl' body') Γ2 := by
  intro h2
  obtain ⟨e, he, hn⟩ := call_consumes_owner hK h1
  cases h2 with
  | call hxa _ _ _ _ _ _ _ _ _ =>
    rw [he] at hxa
    exact hn _ (Option.some.inj hxa)

/-- A call whose reference argument is gone is untypable. -/
theorem call_ref_gone_rejected {E : Row} {Γ Γ' : Ctx} {a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ : Var}
    {decl : Decl} {body : Cmd} (hg : Γ r₁ = some .gone) :
    ¬ HasCmd E Γ (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body) Γ' := by
  intro h
  cases h with
  | call _ hr1 _ _ _ _ _ _ _ _ =>
    rw [consumeVar_gone Γ xa r₁ hg] at hr1
    cases hr1

/-- Invoking a closure whose captured reference is gone is untypable: the call rule needs the
reference alive. This is the rule for a reference captured into a place that was later killed. -/
theorem captured_ref_gone_blocks {E : Row} {SG : Sig} {Γ Γ' : Ctx} {dst xa : Var} {cl : CloTy}
    (hSG : SG xa = some cl) (hg : Γ cl.h₁ = some .gone) :
    ¬ InvokeWith E SG Γ dst xa Γ' := by
  rintro ⟨cl', h1, -, hc⟩
  rw [hSG] at h1
  obtain rfl := Option.some.inj h1
  exact call_ref_gone_rejected hg hc


/-! ## Drop of an uninvoked closure -/

/-- Dropping a closure record consumes its captures, which is allowed only when every capture is
droppable (not strict). -/
def CloDrop (SG : Sig) (Γ : Ctx) (k : Var) (Γ' : Ctx) : Prop :=
  ∃ cl, SG k = some cl ∧ cl.caps.all (fun c => !c.2.strict) = true ∧
    Γ k = some (.owned cl.recordTy) ∧ Γ' = consumeVar Γ k

/-- A closure with a strict capture cannot be dropped uninvoked. -/
theorem strict_capture_not_dropped {SG : Sig} {Γ Γ' : Ctx} {k : Var} {cl : CloTy}
    (hSG : SG k = some cl) (hs : ∃ y c, (y, c) ∈ cl.caps ∧ c.strict = true) :
    ¬ CloDrop SG Γ k Γ' := by
  rintro ⟨cl', h1, h2, -, -⟩
  rw [hSG] at h1
  obtain rfl := Option.some.inj h1
  obtain ⟨y, c, hm, hc⟩ := hs
  have := List.all_eq_true.mp h2 (y, c) hm
  simp [hc] at this

/-- The ordinary drop rule accepts the owner of any closure record, strict captures included: it
inspects only the entry's type, and `Ty` has no capability. A closure's drop therefore needs its
own rule, `CloDrop`; `Ty` needs a capability before the generic rule can be made to refuse it. -/
theorem generic_drop_accepts_record {E : Row} {Γ : Ctx} {k : Var} {cl : CloTy}
    (hk : Γ k = some (.owned cl.recordTy)) :
    HasCmd E Γ (.drop k) (consumeVar Γ k) :=
  HasCmd.drop hk

/-! ## Reusable closures -/

/-- A reusable closure is accepted where a one-shot one is expected: the invocation rule does not
read the kind, so an `InvokeWith` for a reuse closure is the one-shot invocation. -/
theorem reuse_invocable_once {E : Row} {SG : Sig} {Γ Γ' : Ctx} {dst xa : Var} {cl : CloTy}
    (_hk : cl.kind = .reuse) (hSG : SG xa = some cl) (hxa : Γ xa = some (.owned cl.recordTy))
    (hc : HasCmd E Γ (.call cl.a₁ cl.a₂ cl.h₁ cl.h₂ cl.xp xa cl.out dst cl.ρ₁ cl.ρ₂ cl.decl cl.body)
      Γ') :
    InvokeWith E SG Γ dst xa Γ' :=
  ⟨cl, hSG, hxa, hc⟩

/-- Creation then captured-reference kill: if the closure's captured reference `h₁` is a reference
into a captured owner, the move of that owner kills it at creation, and the closure is unusable
from then on. This is the combined form of item (1) and item (2). -/
theorem created_capture_unusable {E : Row} {SG SG' : Sig} {Γ Γ' : Ctx} {k dst : Var}
    {cl : CloTy} {m : Mode} {ps : List Path} {t : Ty} {Γ'' : Ctx}
    (h : CreateOnce SG Γ k cl Γ' SG')
    (hr : Γ cl.h₁ = some (.ref m ps t))
    (hw : ∃ w, w ∈ cl.caps ∧ ps.any (compB ⟨w.1, []⟩) = true) :
    ¬ InvokeWith E SG' Γ' dst k Γ'' := by
  have hsg : SG' k = some cl := by
    rw [h.sig]
    simp [setS]
  exact captured_ref_gone_blocks hsg ((create_once_moves h).2 _ _ _ _ hr hw)

/-- A reusable creation copies its captures, so the owners stay alive: no capture is moved. -/
theorem create_reuse_keeps_owners {SG SG' : Sig} {Γ Γ' : Ctx} {k : Var} {cl : CloTy}
    (h : CreateReuse SG Γ k cl Γ' SG') :
    ∀ y c, (y, c) ∈ cl.caps → Γ' y = Γ y := by
  intro y c hm
  rw [h.out, setC_ne _ _ (h.notMem (y, c) hm)]

/-! ## Findings about the generic rules -/

/-- Every type of the core is copyable: `int`, pairs and sums of copyable types. So the generic
`copy` rule applies to every owned entry, closure records included, and the closure's strictness
is not consulted by it. -/
theorem ty_copyable : ∀ τ : Ty, Copyable τ
  | .int => .int
  | .prod a b => .prod (ty_copyable a) (ty_copyable b)
  | .sum a b => .sum (ty_copyable a) (ty_copyable b)

/-- Finding: the generic `copy` rule duplicates any owned record, including one whose captures are
strict. The closure table is not in `HasCmd`, so no generic rule can refuse this. The fix is a
capability on `Ty` (or the closure's type in the judgment), before strict types exist. -/
theorem copy_of_strict_record_typable {E : Row} {Γ : Ctx} {x k : Var} {cl : CloTy}
    (hx : Γ x = none) (hk : Γ k = some (.owned cl.recordTy)) :
    ∃ Γ', HasCmd E Γ (.copy x k) Γ' :=
  ⟨_, HasCmd.copy hx hk (ty_copyable _)⟩

end OneShot
end Iona
