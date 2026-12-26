import Iona.Core.ClosureOpen
import Iona.Examples.Call

/-!
Closure contract examples. A higher-order body holds data references and invokes an unknown
closure at two holes. The closure body writes its argument through its captured reference, which
is passed to the call twice. The contract `ws` is the captured origin with the type the closure
writes there.

- (a) a captured int and a held data reference into another root: accepted, and a plugged run
  computes the expected values;
- (b) the closure writes a whole sum that holds the held payload reference: reading the held
  reference after the invocation is rejected, and the control without the read is accepted;
- (b') the same as (b) in a callee row, where the sum and the held payload sit in abstract roots
  that are not declared disjoint (the `killA` payload clause);
- (c) the body overwrites the sum that holds the captured payload reference, then invokes: the
  captured reference is dead and the invocation is rejected; the control without the overwrite is
  accepted;
- (c') the same as (c) in a callee row, where the overwritten root is abstract.
-/

namespace Iona

/-- The closure body: write its argument 9 through its captured reference 7, then return 0 in 5. -/
def clBody : Cmd := .seq (.assign 7 9) (.lit 5 0)

/-- The declared signature of a closure that writes an int through its captured reference. -/
def clDeclI : Decl := ⟨[(⟨10, []⟩, .int)], [], false⟩

/-- The declared signature of a closure that writes a sum through its captured reference. -/
def clDeclS : Decl := ⟨[(⟨10, []⟩, .sum .int .int)], [], false⟩

/-- A kill sequence leaves an owned entry owned: the source of every owned entry is owned. -/
theorem killAll_owned_src {K : Kill}
    (hK : ∀ w tw Γ z, K w tw Γ z = Γ z ∨ K w tw Γ z = some .gone)
    (ws : List (Path × Ty)) : ∀ (Γ : Ctx) (z : Var) (τ : Ty),
      killAll K ws Γ z = some (.owned τ) → Γ z = some (.owned τ) := by
  induction ws with
  | nil => intro Γ z τ h; exact h
  | cons w ws ih =>
    intro Γ z τ h
    have h1 := ih (K w.1 w.2 Γ) z τ h
    rcases hK w.1 w.2 Γ z with h2 | h2
    · rw [h2] at h1; exact h1
    · rw [h2] at h1; cases h1

/-- The closure body is well typed on its callee context, for an owned argument of type `τ`. The
output `5` is the only owned entry, so the body's result is owned, which the call rule needs. -/
theorem clBody_typed (Γc : Ctx) (τ : Ty) (dis : Var → Var → Bool)
    (h5 : (killAll (callRow Γc 10 11 dis [(⟨10, []⟩, τ)] []).kill [(⟨10, []⟩, τ)]
      (consumeVar (calleeCtx Γc 7 8 9 10 11 .edit .edit τ τ τ) 9)) 5 = none) :
    ∃ Δ, HasCmd (callRow Γc 10 11 dis [(⟨10, []⟩, τ)] [])
      (calleeCtx Γc 7 8 9 10 11 .edit .edit τ τ τ) clBody Δ := by
  refine ⟨_, .seq (.assign (r := 7) (y := 9) (P := [⟨10, []⟩]) (τ := τ) ?_ ?_ ?_ ?_)
    (.lit (x := 5) (n := 0) h5)⟩
  · simp [calleeCtx]
  · simp [calleeCtx]
  · rw [consumeVar_ref _ 9 7 .edit [⟨10, []⟩] τ (by decide) (by simp [calleeCtx]),
      if_neg (by decide)]
  · intro p hp
    simp only [List.mem_singleton] at hp
    subst hp
    rw [callRow_canWrite_abs (w := ⟨10, []⟩) (Or.inl rfl)]
    simp

/-- The output of the closure body: the result `5` is an owned int, and the only owned entry. -/
theorem clBody_out {Γc : Ctx} {dis : Var → Var → Bool} {τ : Ty} {W : List (Path × Ty)}
    {Rd : List Path} {Δ : Ctx}
    (h : HasCmd (callRow Γc 10 11 dis W Rd) (calleeCtx Γc 7 8 9 10 11 .edit .edit τ τ τ) clBody Δ) :
    Δ 5 = some (.owned .int) ∧ ∀ x σ, Δ x = some (.owned σ) → x = 5 := by
  cases h with
  | seq h1 h2 =>
    cases h1 with
    | assign hr hy hc hw =>
      cases h2 with
      | @lit E Γ x n hx =>
        refine ⟨setC_self _ _ _, fun x' σ hx' => ?_⟩
        by_cases h5 : x' = 5
        · exact h5
        · exfalso
          rw [setC_ne _ _ h5] at hx'
          have h6 := killAll_owned_src (fun w tw Γ z => callRow_kill_or w tw Γ z) _ _ _ _ hx'
          have h7 := consumeVar_owned h6
          exact h7.1 (calleeCtx_owned Γc 7 8 9 10 11 .edit .edit τ τ τ x' σ h7.2)

/-- Two sites that bind the same captured reference twice pass the same origins, so the declared
writes of the invocation are the captured origins with the written types. -/
theorem hole_ws_same {Γ : Ctx} {xa r ρ₁ : Var} {m : Mode} {P : List Path} {t : Ty}
    {W : List (Path × Ty)} {ws : List (Path × Ty)}
    (hP : consumeVar Γ xa r = some (.ref m P t))
    (hall : ∀ e ∈ callKills ρ₁ P P W, e ∈ ws) :
    ∀ m₁ P₁ t₁ m₂ P₂ t₂, consumeVar Γ xa r = some (.ref m₁ P₁ t₁) →
      consumeVar Γ xa r = some (.ref m₂ P₂ t₂) → ∀ e ∈ callKills ρ₁ P₁ P₂ W, e ∈ ws := by
  intro m₁ P₁ t₁ m₂ P₂ t₂ h1 h2
  rw [hP] at h1 h2
  obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj h1)
  obtain ⟨-, rfl, -⟩ := Entry.ref.inj (Option.some.inj h2)
  exact hall

/-- The plugged closure: every hole runs the same body. -/
def clPlug : Nat → Cmd := fun _ => clBody

/-- One invocation of the int-writing closure at hole 0. -/
def clOpenHoleI : Open := .hole 7 8 1 1 9 4 5 6 10 11 clDeclI .int 0

/-! ### (a) A captured int and a held data reference into another root -/

/-- Caller context: captured edit reference 1 to owned int 2; held data reference 3 into the
owned int 14 (another root); arguments 4 and 12; results go to 6 and 13. -/
def clCtxA : Ctx := setC (setC (setC (setC (setC (setC (fun _ => none) 1
  (some (.ref .edit [⟨2, []⟩] .int)))
  2 (some (.owned .int))) 3 (some (.ref .edit [⟨14, []⟩] .int))) 14 (some (.owned .int)))
  4 (some (.owned .int))) 12 (some (.owned .int))

/-- The contract: the closure writes int 2, the captured origin. -/
def clWsA : List (Path × Ty) := [(⟨2, []⟩, .int)]

/-- The context after the first invocation: the contract's kills, and result 6 bound. -/
def clCtxA1 : Ctx := havocCtx closed.kill clWsA clCtxA 4 6 .int

/-- Two invocations, then a read of the held data reference 3. -/
def clOpenA : Open :=
  .seq (.hole 7 8 1 1 9 4 5 6 10 11 clDeclI .int 0)
    (.seq (.hole 7 8 1 1 9 12 5 13 10 11 clDeclI .int 1) (.seg (.read 15 3)))

theorem clA_accepted : ∃ Γ', HasOpen closed clWsA clPlug clCtxA clOpenA Γ' := by
  obtain ⟨Δ0, hB0⟩ := clBody_typed (consumeVar clCtxA 4) .int (disRel 10 11 false) (by decide)
  obtain ⟨h5o0, h5u0⟩ := clBody_out hB0
  obtain ⟨Δ1, hB1⟩ := clBody_typed (consumeVar clCtxA1 12) .int (disRel 10 11 false) (by decide)
  obtain ⟨h5o1, h5u1⟩ := clBody_out hB1
  have hc0 := HasCmd.call (E := closed) (Γ := clCtxA) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 1)
    (xp := 9) (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := clDeclI)
    (body := clBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨2, []⟩])
    (t₁ := .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB0 (RetBind.owned h5o0 h5u0 (by decide))
  have hc1 := HasCmd.call (E := closed) (Γ := clCtxA1) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 1)
    (xp := 9) (xa := 12) (out := 5) (dst := 13) (ρ₁ := 10) (ρ₂ := 11) (decl := clDeclI)
    (body := clBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨2, []⟩])
    (t₁ := .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB1 (RetBind.owned h5o1 h5u1 (by decide))
  exact ⟨_, HasOpen.seq (HasOpen.hole hc0 (by decide)
      (hole_ws_same (Γ := clCtxA) (xa := 4) (r := 1) (ρ₁ := 10) (m := .edit) (P := [⟨2, []⟩])
        (t := .int) (W := clDeclI.W) (ws := clWsA) (by decide) (by decide)))
    (HasOpen.seq (HasOpen.hole hc1 (by decide)
        (hole_ws_same (Γ := clCtxA1) (xa := 12) (r := 1) (ρ₁ := 10) (m := .edit)
          (P := [⟨2, []⟩]) (t := .int) (W := clDeclI.W) (ws := clWsA) (by decide) (by decide)))
      (HasOpen.seg (HasCmd.read (x := 15) (r := 3) (m := .edit) (P := [⟨14, []⟩]) (τ := .int)
        (by decide) (by decide) .int (by decide))))⟩

/-- The plugged run: the closure writes 7 then 8 into slot 2, the held reference reads 42 from 14,
and each invocation leaves 0 in its result slot. -/
def clStoreA : Store := fun z =>
  if z = 2 then some (.int 0) else if z = 4 then some (.int 7)
  else if z = 12 then some (.int 8) else if z = 14 then some (.int 42) else none

def clRefA : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨2, []⟩) else if z = 3 then some (.edit, ⟨14, []⟩) else none

theorem clA_value : (eval clStoreA clRefA (clOpenA.plug clPlug)).map
    (fun p => (p.1 15, p.1 2)) = some (some (.int 42), some (.int 8)) := by
  rfl

/-- Closed soundness of the accepted open program: from any invariant-respecting state, the plugged
program runs and reaches the invariant of its result context. -/
theorem clA_sound : ∃ Γ', ∀ σ R, Inv Frame.closed clCtxA σ R →
    ∃ σ' R', eval σ R (clOpenA.plug clPlug) = some (σ', R') ∧ Inv Frame.closed Γ' σ' R' := by
  obtain ⟨Γ', hg⟩ := clA_accepted
  exact ⟨Γ', hasOpen_eval_sound hg⟩

/-! ### (b) The closure writes the sum that holds the held payload reference (closed) -/

/-- Caller context: captured edit reference 1 to the whole owned sum 2; held payload reference 3
into 2 (its inl); argument 4 is an owned sum. -/
def clCtxB : Ctx := setC (setC (setC (setC (fun _ => none) 1
  (some (.ref .edit [⟨2, []⟩] (.sum .int .int)))) 2 (some (.owned (.sum .int .int))))
  3 (some (.ref .edit [⟨2, [.inl]⟩] .int))) 4 (some (.owned (.sum .int .int)))

/-- The contract: the closure writes the whole sum 2. -/
def clWsB : List (Path × Ty) := [(⟨2, []⟩, .sum .int .int)]

/-- One invocation. -/
def clOpenHole : Open := .hole 7 8 1 1 9 4 5 6 10 11 clDeclS .int 0

/-- One invocation, then a read of the held payload reference 3. -/
def clOpenB : Open := .seq clOpenHole (.seg (.read 15 3))

theorem clB_control : ∃ Γ', HasOpen closed clWsB clPlug clCtxB clOpenHole Γ' := by
  obtain ⟨Δ0, hB0⟩ := clBody_typed (consumeVar clCtxB 4) (.sum .int .int) (disRel 10 11 false)
    (by decide)
  obtain ⟨h5o0, h5u0⟩ := clBody_out hB0
  have hc0 := HasCmd.call (E := closed) (Γ := clCtxB) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 1)
    (xp := 9) (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := clDeclS)
    (body := clBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, []⟩]) (P₂ := [⟨2, []⟩])
    (t₁ := .sum .int .int) (t₂ := .sum .int .int) (t := .sum .int .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB0 (RetBind.owned h5o0 h5u0 (by decide))
  exact ⟨_, HasOpen.hole hc0 (by decide)
    (hole_ws_same (Γ := clCtxB) (xa := 4) (r := 1) (ρ₁ := 10) (m := .edit) (P := [⟨2, []⟩])
      (t := .sum .int .int) (W := clDeclS.W) (ws := clWsB) (by decide) (by decide))⟩

/-- Rejected: after the invocation kills the held payload reference 3, reading it fails. -/
theorem clB_rejected : ¬ ∃ Γ', HasOpen closed clWsB clPlug clCtxB clOpenB Γ' := by
  rintro ⟨Γ', hg⟩
  cases hg with
  | seq h1 h2 =>
    cases h1 with
    | hole _ _ _ =>
      cases h2 with
      | seg hc =>
        cases hc with
        | read _ hr _ _ =>
          have hk : havocCtx closed.kill clWsB clCtxB 4 6 .int 3 = some .gone := by decide
          rw [hk] at hr
          cases hr

/-! ### (b') The same in a callee row: the sum and the held payload in abstract roots 21 and 20 -/

/-- The row of the higher-order body: roots 20 and 21 are abstract, not declared disjoint; the
body may write the captured sum 21 and read the held payload 20.(inl). -/
def clRowB : Row := callRow (fun _ => none) 20 21 (disRel 20 21 false)
  [(⟨21, []⟩, .sum .int .int)] [⟨20, [.inl]⟩]

/-- The callee-row caller context: captured reference 1 to the sum at root 21; held payload
reference 3 into root 20; argument 4. -/
def clCtxBp : Ctx := setC (setC (setC (fun _ => none) 1
  (some (.ref .edit [⟨21, []⟩] (.sum .int .int)))) 3 (some (.ref .edit [⟨20, [.inl]⟩] .int)))
  4 (some (.owned (.sum .int .int)))

def clWsBp : List (Path × Ty) := [(⟨21, []⟩, .sum .int .int)]

theorem clBp_control : ∃ Γ', HasOpen clRowB clWsBp clPlug clCtxBp clOpenHole Γ' := by
  obtain ⟨Δ0, hB0⟩ := clBody_typed (consumeVar clCtxBp 4) (.sum .int .int) (disRel 10 11 false)
    (by decide)
  obtain ⟨h5o0, h5u0⟩ := clBody_out hB0
  have hc0 := HasCmd.call (E := clRowB) (Γ := clCtxBp) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 1)
    (xp := 9) (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := clDeclS)
    (body := clBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨21, []⟩]) (P₂ := [⟨21, []⟩])
    (t₁ := .sum .int .int) (t₂ := .sum .int .int) (t := .sum .int .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB0 (RetBind.owned h5o0 h5u0 (by decide))
  exact ⟨_, HasOpen.hole hc0 (by decide)
    (hole_ws_same (Γ := clCtxBp) (xa := 4) (r := 1) (ρ₁ := 10) (m := .edit) (P := [⟨21, []⟩])
      (t := .sum .int .int) (W := clDeclS.W) (ws := clWsBp) (by decide) (by decide))⟩

/-- Rejected in the callee row: the `killA` payload clause ends the held reference 20.(inl) when the
sum at 21 is written, since the roots are not declared disjoint and the payload types match. -/
theorem clBp_rejected : ¬ ∃ Γ', HasOpen clRowB clWsBp clPlug clCtxBp clOpenB Γ' := by
  rintro ⟨Γ', hg⟩
  cases hg with
  | seq h1 h2 =>
    cases h1 with
    | hole _ _ _ =>
      cases h2 with
      | seg hc =>
        cases hc with
        | read _ hr _ _ =>
          have hk : havocCtx clRowB.kill clWsBp clCtxBp 4 6 .int 3 = some .gone := by decide
          rw [hk] at hr
          cases hr

/-! ### (c) The body overwrites the sum that holds the captured payload reference (closed) -/

/-- Caller context: captured edit reference 1 into the int payload of the sum 2; owned sum 2;
edit reference 15 to the whole sum 2; owned sum 16 to write; argument 4 is an owned int. -/
def clCtxC : Ctx := setC (setC (setC (setC (setC (fun _ => none) 1
  (some (.ref .edit [⟨2, [.inl]⟩] .int))) 2 (some (.owned (.sum .int .int))))
  15 (some (.ref .edit [⟨2, []⟩] (.sum .int .int)))) 16 (some (.owned (.sum .int .int))))
  4 (some (.owned .int))

def clWsC : List (Path × Ty) := [(⟨2, [.inl]⟩, .int)]

/-- The body overwrites the sum 2 through 15, then invokes the closure. -/
def clOpenC : Open := .seq (.seg (.assign 15 16)) clOpenHoleI

theorem clC_control : ∃ Γ', HasOpen closed clWsC clPlug clCtxC clOpenHoleI Γ' := by
  obtain ⟨Δ0, hB0⟩ := clBody_typed (consumeVar clCtxC 4) .int (disRel 10 11 false) (by decide)
  obtain ⟨h5o0, h5u0⟩ := clBody_out hB0
  have hc0 := HasCmd.call (E := closed) (Γ := clCtxC) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 1)
    (xp := 9) (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := clDeclI)
    (body := clBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, [.inl]⟩]) (P₂ := [⟨2, [.inl]⟩])
    (t₁ := .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB0 (RetBind.owned h5o0 h5u0 (by decide))
  exact ⟨_, HasOpen.hole hc0 (by decide)
    (hole_ws_same (Γ := clCtxC) (xa := 4) (r := 1) (ρ₁ := 10) (m := .edit)
      (P := [⟨2, [.inl]⟩]) (t := .int) (W := clDeclI.W) (ws := clWsC) (by decide) (by decide))⟩

/-- Rejected: the overwrite of the sum 2 ends the captured payload reference 1, so the invocation
has no reference to pass. -/
theorem clC_rejected : ¬ ∃ Γ', HasOpen closed clWsC clPlug clCtxC clOpenC Γ' := by
  rintro ⟨Γ', hg⟩
  cases hg with
  | seq h1 h2 =>
    cases h1 with
    | seg hc =>
      cases hc with
      | @assign E Γ r y P τ hr' hy hcr hw =>
        have h15 : clCtxC 15 = some (.ref .edit [⟨2, []⟩] (.sum .int .int)) := by decide
        rw [h15] at hr'
        obtain ⟨-, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hr')
        cases h2 with
        | hole hcall _ _ =>
          cases hcall with
          | call _ hr1 _ _ _ _ _ _ _ _ =>
            have hk : consumeVar (killAll closed.kill [(⟨2, []⟩, .sum .int .int)]
                (consumeVar clCtxC 16)) 4 1 = some .gone := by decide
            exact absurd (hk.symm.trans hr1) (by intro h; cases h)

/-! ### (c') The same in a callee row, where the overwritten root 20 is abstract -/

/-- The row of the higher-order body: the sum at root 20 may be written whole, and its int payload
20.(inl) may be written. -/
def clRowC : Row := callRow (fun _ => none) 20 21 (disRel 20 21 false)
  [(⟨20, []⟩, .sum .int .int), (⟨20, [.inl]⟩, .int)] []

def clCtxCp : Ctx := setC (setC (setC (setC (fun _ => none) 1
  (some (.ref .edit [⟨20, [.inl]⟩] .int))) 15 (some (.ref .edit [⟨20, []⟩] (.sum .int .int))))
  16 (some (.owned (.sum .int .int)))) 4 (some (.owned .int))

def clWsCp : List (Path × Ty) := [(⟨20, [.inl]⟩, .int)]

def clOpenCp : Open := .seq (.seg (.assign 15 16)) clOpenHoleI

theorem clCp_control : ∃ Γ', HasOpen clRowC clWsCp clPlug clCtxCp clOpenHoleI Γ' := by
  obtain ⟨Δ0, hB0⟩ := clBody_typed (consumeVar clCtxCp 4) .int (disRel 10 11 false) (by decide)
  obtain ⟨h5o0, h5u0⟩ := clBody_out hB0
  have hc0 := HasCmd.call (E := clRowC) (Γ := clCtxCp) (a₁ := 7) (a₂ := 8) (r₁ := 1) (r₂ := 1)
    (xp := 9) (xa := 4) (out := 5) (dst := 6) (ρ₁ := 10) (ρ₂ := 11) (decl := clDeclI)
    (body := clBody) (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨20, [.inl]⟩]) (P₂ := [⟨20, [.inl]⟩])
    (t₁ := .int) (t₂ := .int) (t := .int)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun h => absurd h (by decide)) hB0 (RetBind.owned h5o0 h5u0 (by decide))
  exact ⟨_, HasOpen.hole hc0 (by decide)
    (hole_ws_same (Γ := clCtxCp) (xa := 4) (r := 1) (ρ₁ := 10) (m := .edit)
      (P := [⟨20, [.inl]⟩]) (t := .int) (W := clDeclI.W) (ws := clWsCp) (by decide) (by decide))⟩

/-- Rejected in the callee row: the write of the whole sum 20 kills the captured payload
20.(inl), by the strict-prefix clause. -/
theorem clCp_rejected : ¬ ∃ Γ', HasOpen clRowC clWsCp clPlug clCtxCp clOpenCp Γ' := by
  rintro ⟨Γ', hg⟩
  cases hg with
  | seq h1 h2 =>
    cases h1 with
    | seg hc =>
      cases hc with
      | @assign E Γ r y P τ hr' hy hcr hw =>
        have h15 : clCtxCp 15 = some (.ref .edit [⟨20, []⟩] (.sum .int .int)) := by decide
        rw [h15] at hr'
        obtain ⟨-, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hr')
        cases h2 with
        | hole hcall _ _ =>
          cases hcall with
          | call _ hr1 _ _ _ _ _ _ _ _ =>
            have hk : consumeVar (killAll clRowC.kill [(⟨20, []⟩, .sum .int .int)]
                (consumeVar clCtxCp 16)) 4 1 = some .gone := by decide
            exact absurd (hk.symm.trans hr1) (by intro h; cases h)

end Iona
