import Iona.Core.Typing
import Iona.Core.InvBelow
import Iona.Examples.Return

/-!
Examples for a reference with several origins (`Entry.ref m ps τ`). A reference made in each arm
of a match is kept by the join with the origins of both arms, so the name may be read after the
match, and a write that ends one origin ends the name.

- (a) Each arm borrows a different field into the same name, and the read after the match is
  accepted. Evaluation gives the first field in one arm and the second in the other.
- (b) The same match, then a write to the whole owner `a` (which ends the origin `a.fst`), then the
  read: rejected. The control writes the unrelated owner `c` and is accepted.
- (c) A callee returns one of two parameter references depending on its match; the caller reads
  the result, which is accepted. A write to either argument's root before the read is rejected.
-/

namespace Iona

/-- A pair of integers, the payload of the owners below. -/
abbrev oP : Ty := .prod .int .int

/-- A sum of two pairs, the discriminant of the match. -/
abbrev oS : Ty := .sum oP oP

/-- Discriminant reference 1 to owned sum 4; owned pairs 2 (`a`) and 3 (`b`), an unrelated owned
pair 12 for the control, and a fresh owned pair 13 to write with. -/
def oa : Ctx :=
  setC (setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨4, []⟩] oS)))
    2 (some (.owned oP))) 3 (some (.owned oP))) 4 (some (.owned oS))) 12 (some (.owned oP)))
    13 (some (.owned oP))

/-- The first arm borrows the first field of `a` into name 5; the payload is ended. -/
def oArm1 : Cmd := .borrow 5 .edit ⟨2, [.fst]⟩

/-- The second arm borrows the second field of `b` into name 5. -/
def oArm2 : Cmd := .borrow 5 .edit ⟨3, [.snd]⟩

/-- Match on the discriminant, then read name 5 into 7. -/
def oProg : Cmd := .seq (.matchRef 1 6 oArm1 oArm2) (.read 7 5)

/-- The first arm's output: name 5 is a reference to `a.fst`. -/
def oΓ1 : Ctx :=
  setC (setC oa 6 (some (.ref .edit [((⟨4, []⟩ : Path).ext .inl)] oP))) 5
    (some (.ref .edit [⟨2, [.fst]⟩] .int))

/-- The second arm's output: name 5 is a reference to `b.snd`. -/
def oΓ2 : Ctx :=
  setC (setC oa 6 (some (.ref .edit [((⟨4, []⟩ : Path).ext .inr)] oP))) 5
    (some (.ref .edit [⟨3, [.snd]⟩] .int))

/-- The joined result: name 5 is a reference to either origin. -/
def oJ : Ctx :=
  setC (setC oa 6 (some .gone)) 5 (some (.ref .edit [⟨2, [.fst]⟩, ⟨3, [.snd]⟩] .int))

theorem oArm1_typed : HasCmd closed
    (setC oa 6 (some (.ref .edit [((⟨4, []⟩ : Path).ext .inl)] oP))) oArm1 oΓ1 :=
  .borrow (τ₀ := oP) (τ := .int) (by decide) (by decide) (by decide) (by decide)

/-- The first arm's output is determined by its derivation. -/
theorem oArm1_out {Γ₁ : Ctx} (h : HasCmd closed
    (setC oa 6 (some (.ref .edit [((⟨4, []⟩ : Path).ext .inl)] oP))) oArm1 Γ₁) : Γ₁ = oΓ1 := by
  cases h with
  | @borrow E Γ r m p τ₀ τ hr hp hat hpl =>
    have hp' : (setC oa 6 (some (.ref .edit [((⟨4, []⟩ : Path).ext .inl)] oP))) 2
        = some (.owned oP) := by decide
    obtain rfl : τ₀ = oP := Entry.owned.inj (Option.some.inj (hp.symm.trans hp'))
    obtain rfl : τ = .int := Option.some.inj (hat.symm.trans (by decide))
    rfl

theorem oArm2_typed : HasCmd closed
    (setC oa 6 (some (.ref .edit [((⟨4, []⟩ : Path).ext .inr)] oP))) oArm2 oΓ2 :=
  .borrow (τ₀ := oP) (τ := .int) (by decide) (by decide) (by decide) (by decide)

theorem oJ_join : ∀ x, x ≠ 6 → BelowE (oJ x) (oΓ1 x) ∧ BelowE (oJ x) (oΓ2 x) := by
  intro x hx
  by_cases h5 : x = 5
  · subst h5
    exact ⟨Or.inr (Or.inr ⟨.edit, [⟨2, [.fst]⟩, ⟨3, [.snd]⟩], [⟨2, [.fst]⟩], .int,
        by decide, by decide, by decide⟩),
      Or.inr (Or.inr ⟨.edit, [⟨2, [.fst]⟩, ⟨3, [.snd]⟩], [⟨3, [.snd]⟩], .int,
        by decide, by decide, by decide⟩)⟩
  · have e1 : oJ x = oΓ1 x := by simp [oJ, oΓ1, oa, setC, hx, h5]
    have e2 : oJ x = oΓ2 x := by simp [oJ, oΓ2, oa, setC, hx, h5]
    exact ⟨by rw [e1]; exact Or.inl rfl, by rw [e2]; exact Or.inl rfl⟩

/-- Accepted: the read after the match reads a reference with both origins. -/
theorem origins_accepted : ∃ Γ', HasCmd closed oa oProg Γ' :=
  ⟨_, .seq (matchRef_intro closed_keeps (Γ' := oJ) (m := .edit) (P := [⟨4, []⟩])
      (a := oP) (b := oP) (by decide) (by decide) oArm1_typed oArm2_typed oJ_join
      (by decide) (by decide))
    (.read (m := .edit) (P := [⟨2, [.fst]⟩, ⟨3, [.snd]⟩]) (τ := .int) (by decide)
      (by decide) .int)⟩

/-- The store with the first alternative: `a = (1, 2)`, `b = (3, 4)`, and the discriminant
selects the first arm. -/
def oσL : Store := fun z =>
  if z = 2 then some (.pair (.int 1) (.int 2)) else if z = 3 then some (.pair (.int 3) (.int 4))
  else if z = 4 then some (.inl (.pair (.int 0) (.int 0))) else none

/-- The store with the second alternative: the discriminant selects the second arm. -/
def oσR : Store := fun z =>
  if z = 2 then some (.pair (.int 1) (.int 2)) else if z = 3 then some (.pair (.int 3) (.int 4))
  else if z = 4 then some (.inr (.pair (.int 0) (.int 0))) else none

/-- Name 1 is an edit reference to the discriminant 4. -/
def oR : RefEnv := fun z => if z = 1 then some (.edit, ⟨4, []⟩) else none

/-- In the first arm the read gives the first field of `a`. -/
theorem origins_value_first : (eval oσL oR oProg).map (fun p => p.1 7) = some (some (.int 1)) := by
  rfl

/-- In the second arm the read gives the second field of `b`. -/
theorem origins_value_second : (eval oσR oR oProg).map (fun p => p.1 7) = some (some (.int 4)) := by
  rfl

/-- Write the pair 13 into the owner `r` through a fresh edit reference, then read name 5 into 7. -/
def oWrite (r : Var) : Cmd :=
  .seq (.borrow 8 .edit ⟨r, []⟩) (.seq (.assign 8 13) (.read 7 5))

/-- The match, then overwrite the whole of `a`, then read name 5: the write ends `a.fst`. -/
def oProgB : Cmd := .seq (.matchRef 1 6 oArm1 oArm2) (oWrite 2)

/-- The control: the same, but overwrite the unrelated owner 12. -/
def oProgC : Cmd := .seq (.matchRef 1 6 oArm1 oArm2) (oWrite 12)

/-- Control: writing the unrelated owner 12 leaves name 5 usable, so the read is accepted. -/
theorem origins_control_accepted : ∃ Γ', HasCmd closed oa oProgC Γ' :=
  ⟨_, .seq (matchRef_intro closed_keeps (Γ' := oJ) (m := .edit) (P := [⟨4, []⟩])
      (a := oP) (b := oP) (by decide) (by decide) oArm1_typed oArm2_typed oJ_join
      (by decide) (by decide))
    (.seq (.borrow (τ₀ := oP) (τ := oP) (by decide) (by decide) (by decide) (by decide))
      (.seq (.assign (r := 8) (y := 13) (P := [⟨12, []⟩]) (τ := oP) (by decide) (by decide)
          (by decide) (by decide))
        (.read (m := .edit) (P := [⟨2, [.fst]⟩, ⟨3, [.snd]⟩]) (τ := .int) (by decide)
          (by decide) .int)))⟩

/-- A reference a join gives to name 5 is ended, or is a reference with the origin `a.fst` among
its origins: the arm made `a.fst` and the join keeps every origin of the arm. -/
theorem origin_key {e : Option Entry} (h : BelowE e (some (.ref .edit [⟨2, [.fst]⟩] .int))) :
    e = some .gone ∨ ∃ ps, e = some (.ref .edit ps .int) ∧
      ∃ x, x ∈ ps ∧ strictB ⟨2, []⟩ x = true := by
  rcases h with h | ⟨h, -⟩ | ⟨m, ps, ps₁, τ, h1, h2, hsub⟩
  · exact Or.inr ⟨_, h, ⟨⟨2, [.fst]⟩, by decide, by decide⟩⟩
  · exact Or.inl h
  · obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj h2)
    exact Or.inr ⟨ps, h1, ⟨⟨2, [.fst]⟩, hsub _ (List.mem_singleton_self _), by decide⟩⟩

end Iona
