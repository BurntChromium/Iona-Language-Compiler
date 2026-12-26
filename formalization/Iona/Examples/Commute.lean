import Iona.Core.Commute

/-!
Commutation examples.

- Two calls that write disjoint fields of one pair are `Independent`, and both orders evaluate to
  the same state. The two calls use different callee names, arguments and results. With inline
  bodies and no frames, a callee name bound by both calls is a shared name, so their accesses to it
  conflict: the calls must not share callee names, and the names they bind are disjoint from the
  other call's.
- Two reads of one place commute.
- A write and a read of one place are not `Independent`, and the two orders give different results.

Traces and results are computed by `decide` on concrete stores. `Independent` is checked through a
Boolean test that `compB` decides (`compB_iff`).
-/

namespace Iona

/-- Caller store: slot 2 is the pair `(0, 0)`; slots 4 and 6 hold the call arguments 7 and 8. -/
def cmStore : Store := fun z =>
  if z = 2 then some (.pair (.int 0) (.int 0))
  else if z = 4 then some (.int 7)
  else if z = 6 then some (.int 8)
  else none

/-- Caller references: 1 is an edit reference to the first field of slot 2, 3 to the second. -/
def cmR : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨2, [.fst]⟩)
  else if z = 3 then some (.edit, ⟨2, [.snd]⟩)
  else none

/-- The first call: its body writes its owned parameter 12 through the callee reference 10 (the
first field), then sets the result 13 to 0. Callee names 10, 11, 14, 15 are its own. -/
def call1 : Cmd :=
  .call 10 11 1 3 12 4 13 5 14 15 ⟨[], [], false⟩ (.seq (.assign 10 12) (.lit 13 0))

/-- The second call: the same shape on the second field, with its own names 20 to 25 and its own
argument 6. -/
def call2 : Cmd :=
  .call 20 21 3 1 22 6 23 7 24 25 ⟨[], [], false⟩ (.seq (.assign 20 22) (.lit 23 0))

def tr1 : List Access :=
  [.read (loc 1), .read (loc 3), .write (loc 4), .write (loc 10), .write (loc 11), .write (loc 12),
    .read (loc 10), .write (loc 12), .write ⟨2, [.fst]⟩, .write (loc 13), .write (loc 13),
    .write (loc 5)]

def tr2 : List Access :=
  [.read (loc 3), .read (loc 1), .write (loc 6), .write (loc 20), .write (loc 21), .write (loc 22),
    .read (loc 20), .write (loc 22), .write ⟨2, [.snd]⟩, .write (loc 23), .write (loc 23),
    .write (loc 7)]

/-- Whether an access is a write. -/
def wrB : Access → Bool
  | .write _ => true
  | .read _ => false

/-- A Boolean test for `Independent`: no write of either list overlaps an access of the other. -/
def indepB (t₁ t₂ : List Access) : Bool :=
  t₁.all (fun a => t₂.all (fun b => !(wrB a || wrB b) || !compB a.path b.path))

theorem indepB_sound {t₁ t₂ : List Access} (h : indepB t₁ t₂ = true) : Independent t₁ t₂ := by
  intro a ha b hb hw
  have hw' : (wrB a || wrB b) = true := by
    rcases hw with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> simp [wrB]
  have h2 := h
  simp only [indepB, List.all_eq_true] at h2
  have h3 := h2 a ha b hb
  rw [hw', Bool.not_true, Bool.false_or, Bool.not_eq_true'] at h3
  intro hc
  have hc' : compB a.path b.path = true := (compB_iff _ _).2 hc
  rw [hc'] at h3
  exact Bool.noConfusion h3

/-- Evaluating a command whose trace exists gives a state. -/
theorem eval_of_trace {σ : Store} {R : RefEnv} {c : Cmd} {t : List Access}
    (h : trace σ R c = some t) : ∃ p, eval σ R c = some p := by
  have h2 := trace_isSome_iff c σ R
  rw [h] at h2
  cases he : eval σ R c with
  | none =>
    rw [he] at h2
    simp at h2
  | some p => exact ⟨p, rfl⟩

/-! ## Two calls writing disjoint fields -/

theorem call1_trace : trace cmStore cmR call1 = some tr1 := by decide

theorem call2_trace : trace cmStore cmR call2 = some tr2 := by decide

theorem calls_indep : Independent tr1 tr2 := indepB_sound (by decide)

theorem calls_commute : ∃ s, eval cmStore cmR (.seq call1 call2) = some s ∧
    eval cmStore cmR (.seq call2 call1) = some s := by
  obtain ⟨p1, he1⟩ := eval_of_trace call1_trace
  obtain ⟨p2, he2⟩ := eval_of_trace call2_trace
  obtain ⟨σ1, R1⟩ := p1
  obtain ⟨σ2, R2⟩ := p2
  exact commute call1_trace call2_trace he1 he2 calls_indep

/-- Both orders leave the same contents in the pair: the first field is the first argument and the
second the second argument. -/
theorem calls_state :
    (eval cmStore cmR (.seq call1 call2)).map (fun p => p.1 2) =
        some (some (.pair (.int 7) (.int 8))) ∧
    (eval cmStore cmR (.seq call2 call1)).map (fun p => p.1 2) =
        some (some (.pair (.int 7) (.int 8))) := by
  decide

/-! ## Two reads of one place -/

def rd1 : Cmd := .read 30 1
def rd2 : Cmd := .read 31 1

theorem rd1_trace : trace cmStore cmR rd1 = some [.read (loc 1), .read ⟨2, [.fst]⟩, .write (loc 30)] := by
  decide

theorem rd2_trace : trace cmStore cmR rd2 = some [.read (loc 1), .read ⟨2, [.fst]⟩, .write (loc 31)] := by
  decide

theorem reads_commute : ∃ s, eval cmStore cmR (.seq rd1 rd2) = some s ∧
    eval cmStore cmR (.seq rd2 rd1) = some s := by
  obtain ⟨p1, he1⟩ := eval_of_trace rd1_trace
  obtain ⟨p2, he2⟩ := eval_of_trace rd2_trace
  obtain ⟨σ1, R1⟩ := p1
  obtain ⟨σ2, R2⟩ := p2
  exact commute rd1_trace rd2_trace he1 he2 (indepB_sound (by decide))

theorem reads_state :
    (eval cmStore cmR (.seq rd1 rd2)).map (fun p => (p.1 30, p.1 31)) =
        some (some (.int 0), some (.int 0)) ∧
    (eval cmStore cmR (.seq rd2 rd1)).map (fun p => (p.1 30, p.1 31)) =
        some (some (.int 0), some (.int 0)) := by
  decide

/-! ## A write and a read of one place -/

/-- Write the value of slot 4 (7) into the first field, through reference 1. -/
def wr : Cmd := .assign 1 4

theorem wr_trace : trace cmStore cmR wr = some [.read (loc 1), .write (loc 4), .write ⟨2, [.fst]⟩] := by
  decide

theorem wr_rd_not_indep :
    ¬ Independent [.read (loc 1), .write (loc 4), .write ⟨2, [.fst]⟩]
      [.read (loc 1), .read ⟨2, [.fst]⟩, .write (loc 30)] :=
  fun h => h (.write ⟨2, [.fst]⟩) (by decide) (.read ⟨2, [.fst]⟩) (by decide)
    (Or.inl ⟨_, rfl⟩) (Or.inl ⟨rfl, [], rfl⟩)

/-- Slot 30 receives the first field, which the two orders read on either side of the write. -/
theorem wr_rd_differ :
    (eval cmStore cmR (.seq wr rd1)).map (fun p => p.1 30) = some (some (.int 7)) ∧
    (eval cmStore cmR (.seq rd1 wr)).map (fun p => p.1 30) = some (some (.int 0)) := by
  decide

end Iona
