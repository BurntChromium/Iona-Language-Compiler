import Iona.Core.Context

/-!
Effect rows: the write-kill of a body together with the paths it may write and the paths it
may read. `HasCmd` is indexed by one row, so a callee body is checked against its declared
row. The closed row allows everything and uses the closed kill.
-/

namespace Iona

/-- A callee's declared effect: how a write invalidates references, and which paths the body
may write and read. -/
structure Row where
  kill : Kill
  canWrite : Path → Bool
  canRead : Path → Bool

/-- The row of a closed program: the closed kill, and every path may be read and written. -/
def closed : Row := ⟨killWT, fun _ => true, fun _ => true⟩

/-- A row with the given kill and no restriction on reads or writes. -/
def Row.allow (K : Kill) : Row := ⟨K, fun _ => true, fun _ => true⟩

@[simp] theorem closed_kill : closed.kill = killWT := rfl

@[simp] theorem allow_kill (K : Kill) : (Row.allow K).kill = K := rfl

end Iona
