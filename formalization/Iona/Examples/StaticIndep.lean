import Iona.Core.StaticIndep
import Iona.Examples.Commute

/-!
Static independence examples. Two calls write or read the two fields of one pair through their own
references. The check is computed on their footprints (names and mapped declarations), and the
passing pair also commutes.

Caller context: slot 2 is the pair. References 1 and 6 are edit references to the first field, 3
and 7 to the second. Owned arguments are 4 and 8; the callee roots of call 1 are 14 and 15, of call
2 are 24 and 25.
-/

namespace Iona

/-- Caller context of the two calls. -/
def spCtx : Ctx :=
  (setC (setC (setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, [.fst]⟩] .int))) 2 (some (.owned (.prod .int .int)))) 3 (some (.ref .edit [⟨2, [.snd]⟩] .int))) 4 (some (.owned .int))) 6 (some (.ref .edit [⟨2, [.fst]⟩] .int))) 7 (some (.ref .edit [⟨2, [.snd]⟩] .int))) 8 (some (.owned .int)))

/-- Caller store: the pair is `(0, 0)`; the arguments are 7 (slot 4) and 8 (slot 8). -/
def spStore : Store := fun z =>
  if z = 2 then some (.pair (.int 0) (.int 0))
  else if z = 4 then some (.int 7)
  else if z = 8 then some (.int 8)
  else none

/-- Caller references, as in `spCtx`. -/
def spR : RefEnv := fun z =>
  if z = 1 then some (.edit, ⟨2, [.fst]⟩)
  else if z = 3 then some (.edit, ⟨2, [.snd]⟩)
  else if z = 6 then some (.edit, ⟨2, [.fst]⟩)
  else if z = 7 then some (.edit, ⟨2, [.snd]⟩)
  else none

/-- Call 1 writes the first field through its declared root 14. -/
def spDecl1 : Decl := ⟨[(⟨14, []⟩, .int)], [], false⟩

/-- Call 2 writes the second field through its declared root 25. -/
def spDecl2 : Decl := ⟨[(⟨25, []⟩, .int)], [], false⟩

/-- Call 2 reads the second field through its declared root 25 (the passing control). -/
def spDecl2RdSnd : Decl := ⟨[], [⟨25, []⟩], false⟩

/-- Call 2 reads the first field through its declared root 24 (the rejected case). -/
def spDecl2RdFst : Decl := ⟨[], [⟨24, []⟩], false⟩

def spC1 : Cmd := .call 10 11 1 3 12 4 13 5 14 15 spDecl1 (.seq (.assign 10 12) (.lit 13 0))

def spC2 : Cmd := .call 20 21 6 7 22 8 23 9 24 25 spDecl2 (.seq (.assign 21 22) (.lit 23 0))

def spC2RdSnd : Cmd := .call 20 21 6 7 22 8 23 9 24 25 spDecl2RdSnd (.lit 23 0)

def spC2RdFst : Cmd := .call 20 21 6 7 22 8 23 9 24 25 spDecl2RdFst (.lit 23 0)

/-! ## The check on the examples -/

/-- The passing pair: call 1 writes the first field, call 2 the second. -/
theorem spCheck_pass : staticIndep spCtx spC1 spC2 = true := by decide

/-- The control: call 2 reads the second field instead; the check still passes. -/
theorem spCheck_control : staticIndep spCtx spC1 spC2RdSnd = true := by decide

/-- The rejected case: call 2 reads the first field, which call 1 writes. -/
theorem spCheck_reject : staticIndep spCtx spC1 spC2RdFst = false := by decide

/-! ## The passing pair commutes -/

def spTr1 : List Access :=
  [.read (loc 1), .read (loc 3), .write (loc 4), .write (loc 10), .write (loc 11),
    .write (loc 12), .read (loc 10), .write (loc 12), .write ⟨2, [.fst]⟩, .write (loc 13),
    .write (loc 13), .write (loc 5)]

def spTr2 : List Access :=
  [.read (loc 6), .read (loc 7), .write (loc 8), .write (loc 20), .write (loc 21),
    .write (loc 22), .read (loc 21), .write (loc 22), .write ⟨2, [.snd]⟩, .write (loc 23),
    .write (loc 23), .write (loc 9)]

theorem spC1_trace : trace spStore spR spC1 = some spTr1 := by decide

theorem spC2_trace : trace spStore spR spC2 = some spTr2 := by decide

theorem spTr_indep : Independent spTr1 spTr2 := indepB_sound (by decide)

theorem spC_commute : ∃ s, eval spStore spR (.seq spC1 spC2) = some s ∧
    eval spStore spR (.seq spC2 spC1) = some s := by
  obtain ⟨p1, he1⟩ := eval_of_trace spC1_trace
  obtain ⟨p2, he2⟩ := eval_of_trace spC2_trace
  obtain ⟨σ1, R1⟩ := p1
  obtain ⟨σ2, R2⟩ := p2
  exact commute spC1_trace spC2_trace he1 he2 spTr_indep

end Iona
