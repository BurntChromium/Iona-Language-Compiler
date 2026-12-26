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
  read: rejected. The control writes the unrelated owner 12 and is accepted.
- (c) A callee returns one of two parameter references, borrowing `2.fst` and `5.fst`; the caller
  reads the result, which is accepted. Writing the whole owner 2 or the whole owner 5 before the
  read is rejected. The control writes the unrelated owner 16 and is accepted.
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

/-- A joined entry that is below a reference to `[q]` is `gone`, or a reference whose origins
contain `q`. -/
theorem belowE_ref_mem {e : Option Entry} {q : Path} {τ : Ty}
    (h : BelowE e (some (.ref .edit [q] τ))) :
    e = some .gone ∨ ∃ ps, e = some (.ref .edit ps τ) ∧ q ∈ ps := by
  rcases h with h | ⟨h, -⟩ | ⟨m, ps, ps₁, τ', h, h₁, hsub⟩
  · subst h
    exact Or.inr ⟨[q], rfl, List.mem_singleton_self q⟩
  · exact Or.inl h
  · obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj h₁)
    exact Or.inr ⟨ps, h, hsub q (List.mem_singleton_self q)⟩

/-- Below the first arm, name 5 is `gone` or a reference that contains `a.fst`. -/
theorem join_origin5 {G : Ctx} (h1 : Below G oΓ1) :
    G 5 = some .gone ∨ ∃ ps, G 5 = some (.ref .edit ps .int) ∧ (⟨2, [.fst]⟩ : Path) ∈ ps := by
  have e5 : oΓ1 5 = some (.ref .edit [⟨2, [.fst]⟩] .int) := by decide
  have h := h1 5
  rw [e5] at h
  exact belowE_ref_mem h

/-- The consume of owner 13 leaves name 5 either `gone` or as it was. -/
theorem consume5 (G : Ctx) (X : Entry) :
    consumeVar (setC G 8 (some X)) 13 5 = some .gone ∨
      consumeVar (setC G 8 (some X)) 13 5 = G 5 := by
  simp only [consumeVar, killC, setC, show (5 : Var) ≠ 13 from by decide,
    show (5 : Var) ≠ 8 from by decide, if_false]
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inr rfl

/-- A write at `a` kills name 5 when name 5 is `gone` or holds a reference containing `a.fst`. -/
theorem kill_write5 (C G : Ctx) (hC : C 5 = some .gone ∨ C 5 = G 5)
    (hG : G 5 = some .gone ∨ ∃ ps, G 5 = some (.ref .edit ps .int) ∧ (⟨2, [.fst]⟩ : Path) ∈ ps) :
    killW ⟨2, []⟩ C 5 = some .gone := by
  rcases hC with hC | hC
  · simp [killW, hC]
  · rcases hG with hG | ⟨ps, hG, hm⟩
    · simp [killW, hC, hG]
    · simp only [killW, hC, hG]
      rw [if_pos (List.any_eq_true.mpr ⟨⟨2, [.fst]⟩, hm, by decide⟩)]

/-- Rejected: after the match, overwriting the whole of `a` ends the origin `a.fst` of name 5, so
the read of name 5 is ill-typed. -/
theorem origins_write_a_rejected : ¬ ∃ Γ', HasCmd closed oa oProgB Γ' := by
  rintro ⟨Γ', h⟩
  unfold oProgB at h
  cases h with
  | seq hm hr =>
    cases hm with
    | matchRef hr0 hy h1 h2 hb1 hb2 hyg hrd =>
      have hr0' : oa 1 = some (.ref .edit [⟨4, []⟩] (.sum oP oP)) := by decide
      obtain ⟨rfl, rfl, hS⟩ := Entry.ref.inj (Option.some.inj (hr0.symm.trans hr0'))
      obtain ⟨rfl, rfl⟩ := Ty.sum.inj hS
      rw [oArm1_out h1] at hb1
      have j := join_origin5 hb1
      unfold oWrite at hr
      cases hr with
      | seq hl hr1 =>
        cases hl with
        | borrow hr8 hp8 hat8 hpl8 =>
          cases hr1 with
          | seq hl2 hr2 =>
            cases hl2 with
            | @assign E Γ r y P τ hr8' hy13 hcw hw =>
              simp [setC] at hr8'
              obtain ⟨rfl, rfl⟩ := hr8'
              cases hr2 with
              | read hx7 hr5r hc hrd =>
                simp only [killAll, List.map_cons, List.map_nil, List.foldl_cons,
                  List.foldl_nil, closed, killWT] at hr5r
                rw [kill_write5 _ _ (consume5 _ _) j] at hr5r
                cases hr5r

/-! (c) A callee returns one of two parameter references. The caller's two arguments borrow
`2.fst` and `5.fst`, so the result's origins are both fields and a write to either owner ends it. -/

abbrev cS : Ty := .sum .int .int
abbrev cP : Ty := .prod cS cS

/-- Owners 2 and 5 are pairs of sums, 4 is the value argument. Owners 9 and 12 are pairs to write
into 2 and 5, and 16 is an unrelated integer owner for the control. Refs 1 and 3 borrow `2.fst`
and `5.fst`. -/
def cCtx : Ctx :=
  setC (setC (setC (setC (setC (setC (setC (setC (fun _ => none) 1 (some (.ref .edit [⟨2, [.fst]⟩] cS)))
    2 (some (.owned cP))) 3 (some (.ref .edit [⟨5, [.fst]⟩] cS))) 4 (some (.owned .int)))
    5 (some (.owned cP))) 9 (some (.owned cP))) 12 (some (.owned cP))) 16 (some (.owned .int))

def cCall : Cmd := .call 7 13 1 3 10 4 6 8 30 31 declSumRd matchBad

/-- The call's output: slot 8 is a reference to either argument's field. -/
def cAfter : Ctx :=
  setC (consumeVar cCtx 4) 8 (some (.ref .edit [⟨2, [.fst]⟩, ⟨5, [.fst]⟩] cS))

def cGetCtx : Ctx := calleeCtx (consumeVar cCtx 4) 7 13 10 30 31 .edit .edit cS cS .int
def cRow : Row := callRow (consumeVar cCtx 4) 30 31 (disRel 30 31 false) [] [⟨30, []⟩]
def cMid : Ctx := consumeVar cGetCtx 10
def cArm1 : Ctx :=
  setC (setC cMid 11 (some (.ref .edit [((⟨30, []⟩ : Path).ext .inl)] .int))) 6
    (some (.ref .edit [⟨30, []⟩] cS))
def cArm2 : Ctx :=
  setC (setC cMid 11 (some (.ref .edit [((⟨30, []⟩ : Path).ext .inr)] .int))) 6
    (some (.ref .edit [⟨31, []⟩] cS))
def cΔ : Ctx :=
  setC (setC cMid 6 (some (.ref .edit [⟨30, []⟩, ⟨31, []⟩] cS))) 11 (some .gone)

theorem cJoin : ∀ x, x ≠ 11 → BelowE (cΔ x) (cArm1 x) ∧ BelowE (cΔ x) (cArm2 x) := by
  intro x hx
  by_cases h6 : x = 6
  · subst h6
    exact ⟨Or.inr (Or.inr ⟨.edit, [⟨30, []⟩, ⟨31, []⟩], [⟨30, []⟩], cS,
        by decide, by decide, by decide⟩),
      Or.inr (Or.inr ⟨.edit, [⟨30, []⟩, ⟨31, []⟩], [⟨31, []⟩], cS,
        by decide, by decide, by decide⟩)⟩
  · have e1 : cΔ x = cArm1 x := by simp [cΔ, cArm1, setC, h6, hx]
    have e2 : cΔ x = cArm2 x := by simp [cΔ, cArm2, setC, h6, hx]
    exact ⟨by rw [e1]; exact Or.inl rfl, by rw [e2]; exact Or.inl rfl⟩

theorem cBody : HasCmd cRow cGetCtx matchBad cΔ :=
  .seq (.drop (x := 10) (τ := .int) (by decide))
    (matchRef_intro (E := cRow)
      (fun w tw Δ z => killA_or (fun z => decide (z = 30 ∨ z = 31)) (disRel 30 31 false) w tw Δ z)
      (Γ₁ := cArm1) (Γ₂ := cArm2) (r := 7) (y := 11) (m := .edit) (P := [⟨30, []⟩])
      (a := .int) (b := .int) (by decide) (by decide)
      (.refcopy (r := 6) (s := 7) (m := .edit) (P := [⟨30, []⟩]) (τ := cS) (by decide) (by decide))
      (.refcopy (r := 6) (s := 13) (m := .edit) (P := [⟨31, []⟩]) (τ := cS) (by decide) (by decide))
      cJoin (by decide) (by decide))

theorem cNoown : ∀ x τ, cΔ x ≠ some (.owned τ) := by
  intro x τ hx'
  unfold cΔ at hx'
  by_cases hx11 : x = 11
  · subst hx11
    rw [setC_self] at hx'
    cases hx'
  · rw [setC_ne _ _ hx11] at hx'
    by_cases hx6 : x = 6
    · subst hx6
      rw [setC_self] at hx'
      cases hx'
    · rw [setC_ne _ _ hx6] at hx'
      have h10 := consumeVar_owned hx'
      exact h10.1 (calleeCtx_owned (consumeVar cCtx 4) 7 13 10 30 31 .edit .edit
        cS cS .int x τ h10.2)

/-- The caller's call derivation: its output is `cAfter`. -/
theorem cCall_out : HasCmd closed cCtx cCall cAfter := by
  have h6 : cΔ 6 = some (.ref .edit [⟨30, []⟩, ⟨31, []⟩] cS) := by decide
  exact .call (E := closed) (Γ := cCtx) (a₁ := 7) (a₂ := 13) (r₁ := 1) (r₂ := 3) (xp := 10)
    (xa := 4) (out := 6) (dst := 8) (ρ₁ := 30) (ρ₂ := 31) (decl := declSumRd) (body := matchBad)
    (m₁ := .edit) (m₂ := .edit) (P₁ := [⟨2, [.fst]⟩]) (P₂ := [⟨5, [.fst]⟩]) (t₁ := cS) (t₂ := cS)
    (t := .int) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun h => absurd h (by decide)) cBody
    (RetBind.ref h6 (by decide) cNoown (by decide))

/-- Accepted: the result of the call is read. -/
theorem c_accepted : ∃ Γ', HasCmd closed cCtx (.seq cCall (.read 11 8)) Γ' :=
  ⟨_, .seq cCall_out (.read (x := 11) (r := 8) (m := .edit) (P := [⟨2, [.fst]⟩, ⟨5, [.fst]⟩])
    (τ := cS) (by decide) (by decide) (Copyable.sum Copyable.int Copyable.int) (by decide))⟩

theorem cBody_out {Δ : Ctx} (h : HasCmd cRow cGetCtx matchBad Δ) :
    Δ 6 = some .gone ∨ ∃ ps, Δ 6 = some (.ref .edit ps cS) ∧
      (⟨30, []⟩ : Path) ∈ ps ∧ (⟨31, []⟩ : Path) ∈ ps := by
  cases h with
  | seq hd hm =>
    cases hd with
    | drop _ =>
      cases hm with
      | matchRef _ _ hc1 hc2 hb1 hb2 _ _ =>
        cases hc1 with
        | @refcopy _ _ _ _ m P τ _ hs =>
          have hs7 : consumeVar cGetCtx 10 7 = some (.ref .edit [⟨30, []⟩] cS) := by decide
          simp only [setC, show (7 : Var) ≠ 11 by decide, if_false] at hs
          rw [hs7] at hs
          obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hs)
          cases hc2 with
          | @refcopy _ _ _ _ m' P' τ' _ hs2 =>
            have hs13 : consumeVar cGetCtx 10 13 = some (.ref .edit [⟨31, []⟩] cS) := by decide
            simp only [setC, show (13 : Var) ≠ 11 by decide, if_false] at hs2
            rw [hs13] at hs2
            obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hs2)
            have k1 := hb1 6
            have k2 := hb2 6
            rw [setC_self] at k1 k2
            rcases belowE_ref_mem k1 with g1 | ⟨ps, e1, m1⟩
            · exact Or.inl g1
            · rcases belowE_ref_mem k2 with g2 | ⟨ps', e2, m2⟩
              · rw [e1] at g2
                cases g2
              · have hps : ps = ps' := by simpa using e1.symm.trans e2
                subst hps
                exact Or.inr ⟨ps, e1, m1, m2⟩

/-- A kill of a name whose entry is `gone`, or unchanged from a context where it is strictly
below the written path. -/
theorem kill_gone (C G : Ctx) (z : Var) (p : Path) (hC : C z = some .gone ∨ C z = G z)
    (hG : G z = some .gone ∨ ∃ m ps t, G z = some (.ref m ps t) ∧ ∃ q ∈ ps, strictB p q = true) :
    killW p C z = some .gone := by
  rcases hC with hC | hC
  · simp [killW, hC]
  · rcases hG with hG | ⟨m, ps, t, hG, q, hq, hs⟩
    · simp [killW, hC, hG]
    · simp only [killW, hC, hG]
      rw [if_pos (List.any_eq_true.mpr ⟨q, hq, hs⟩)]

/-- Consuming owner `y` leaves any other name `z` either `gone` or as it was. -/
theorem consume_or (G : Ctx) (X : Entry) (y r z : Var) (hy : z ≠ y) (hr : z ≠ r) :
    consumeVar (setC G r (some X)) y z = some .gone ∨
      consumeVar (setC G r (some X)) y z = G z := by
  simp only [consumeVar, killC, setC, hy, hr, if_false]
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inr rfl

/-- Borrow owner `p`-rooted origin, then assign from `y`: name `z`, strictly below `p` in its
origins, is `gone` afterwards. -/
theorem write_kills (G : Ctx) (X : Entry) (y r z : Var) (p : Path) (τ : Ty) (hy : z ≠ y)
    (hr : z ≠ r)
    (hG : G z = some .gone ∨ ∃ m ps t, G z = some (.ref m ps t) ∧ ∃ q ∈ ps, strictB p q = true) :
    killAll closed.kill ([p].map fun q => (q, τ)) (consumeVar (setC G r (some X)) y) z =
      some .gone :=
  kill_gone _ G z p (consume_or G X y r z hy hr) hG

/-- Rejected: the callee's result is a reference to `2.fst` and `5.fst`; writing the whole owner
`2` (through a fresh borrow, assigned from owner 9) ends it, so the read is ill-typed. -/
def cWrA : Cmd := .seq (.borrow 18 .edit ⟨2, []⟩) (.seq (.assign 18 9) (.read 11 8))

/-- Rejected: the same, writing the whole owner `5` (assigned from owner 12). -/
def cWrB : Cmd := .seq (.borrow 18 .edit ⟨5, []⟩) (.seq (.assign 18 12) (.read 11 8))

/-- Control: the same shape, writing the unrelated owner 16, so the read is accepted. -/
def cCtl : Cmd := .seq (.lit 19 0) (.seq (.borrow 18 .edit ⟨16, []⟩)
  (.seq (.assign 18 19) (.read 11 8)))

theorem c_control_accepted : ∃ Γ', HasCmd closed cCtx (.seq cCall cCtl) Γ' :=
  ⟨_, .seq cCall_out (.seq (.lit (x := 19) (n := 0) (by decide))
    (.seq (.borrow (τ₀ := .int) (τ := .int) (by decide) (by decide) (by decide) (by decide))
      (.seq (.assign (r := 18) (y := 19) (P := [⟨16, []⟩]) (τ := .int) (by decide) (by decide)
          (by decide) (by decide))
        (.read (x := 11) (r := 8) (m := .edit) (P := [⟨2, [.fst]⟩, ⟨5, [.fst]⟩]) (τ := cS)
          (by decide) (by decide) (Copyable.sum Copyable.int Copyable.int) (by decide)))))⟩

theorem c_reject_a : ¬ ∃ Γ', HasCmd closed cCtx (.seq cCall cWrA) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hc hr =>
    cases hc with
    | call hx hr1 hr2 hnd hnone hW hR hdis hb hret =>
      have e1 : consumeVar cCtx 4 1 = some (.ref .edit [⟨2, [.fst]⟩] cS) := by decide
      have e2 : consumeVar cCtx 4 3 = some (.ref .edit [⟨5, [.fst]⟩] cS) := by decide
      rw [e1] at hr1
      rw [e2] at hr2
      obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hr1)
      obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hr2)
      have e4 : cCtx 4 = some (.owned .int) := by decide
      rw [e4] at hx
      obtain rfl := Entry.owned.inj (Option.some.inj hx)
      rcases cBody_out hb with g | ⟨ps, hΔ, m30, m31⟩
      · cases hret with
        | owned h1 _ _ => rw [g] at h1; cases h1
        | @ref m qs t h1 hq hn hd => rw [g] at h1; cases h1
      · cases hret with
        | owned h1 _ _ => rw [hΔ] at h1; cases h1
        | @ref m qs t h1 hq hn hd =>
          obtain ⟨rfl, hpq, rfl⟩ := Entry.ref.inj (Option.some.inj (hΔ.symm.trans h1))
          have m30' : (⟨30, []⟩ : Path) ∈ qs := hpq ▸ m30
          have mem := argPath_mem_retOrigins (ρ₁ := 30) (P₁ := [⟨2, [.fst]⟩])
            (P₂ := [⟨5, [.fst]⟩]) (p₁ := ⟨2, [.fst]⟩) (p₂ := ⟨5, [.fst]⟩) (q := ⟨30, []⟩)
            (List.mem_singleton_self _) (List.mem_singleton_self _) m30'
          simp only [argPath] at mem
          cases hr with
          | seq hb1 hrest =>
            cases hb1 with
            | borrow _ _ _ _ =>
              cases hrest with
              | seq ha hread =>
                cases ha with
                | assign hr18 hy9 hc9 hw =>
                  rw [setC_self] at hr18
                  obtain ⟨-, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hr18)
                  cases hread with
                  | read hx8 hr8 hc8 hrd8 =>
                    rw [write_kills _ _ 9 18 8 ⟨2, []⟩ _ (by decide) (by decide) ?hG] at hr8
                    · cases hr8
                    · exact Or.inr ⟨.edit, retOrigins 30 [⟨2, [.fst]⟩] [⟨5, [.fst]⟩] qs, cS,
                        by simp [setC], ⟨2, [.fst]⟩, mem, by decide⟩

theorem c_reject_b : ¬ ∃ Γ', HasCmd closed cCtx (.seq cCall cWrB) Γ' := by
  rintro ⟨Γ', h⟩
  cases h with
  | seq hc hr =>
    cases hc with
    | call hx hr1 hr2 hnd hnone hW hR hdis hb hret =>
      have e1 : consumeVar cCtx 4 1 = some (.ref .edit [⟨2, [.fst]⟩] cS) := by decide
      have e2 : consumeVar cCtx 4 3 = some (.ref .edit [⟨5, [.fst]⟩] cS) := by decide
      rw [e1] at hr1
      rw [e2] at hr2
      obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hr1)
      obtain ⟨rfl, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hr2)
      have e4 : cCtx 4 = some (.owned .int) := by decide
      rw [e4] at hx
      obtain rfl := Entry.owned.inj (Option.some.inj hx)
      rcases cBody_out hb with g | ⟨ps, hΔ, m30, m31⟩
      · cases hret with
        | owned h1 _ _ => rw [g] at h1; cases h1
        | @ref m qs t h1 hq hn hd => rw [g] at h1; cases h1
      · cases hret with
        | owned h1 _ _ => rw [hΔ] at h1; cases h1
        | @ref m qs t h1 hq hn hd =>
          obtain ⟨rfl, hpq, rfl⟩ := Entry.ref.inj (Option.some.inj (hΔ.symm.trans h1))
          have m31' : (⟨31, []⟩ : Path) ∈ qs := hpq ▸ m31
          have mem := argPath_mem_retOrigins (ρ₁ := 30) (P₁ := [⟨2, [.fst]⟩])
            (P₂ := [⟨5, [.fst]⟩]) (p₁ := ⟨2, [.fst]⟩) (p₂ := ⟨5, [.fst]⟩) (q := ⟨31, []⟩)
            (List.mem_singleton_self _) (List.mem_singleton_self _) m31'
          simp only [argPath] at mem
          cases hr with
          | seq hb1 hrest =>
            cases hb1 with
            | borrow _ _ _ _ =>
              cases hrest with
              | seq ha hread =>
                cases ha with
                | assign hr18 hy9 hc9 hw =>
                  rw [setC_self] at hr18
                  obtain ⟨-, rfl, rfl⟩ := Entry.ref.inj (Option.some.inj hr18)
                  cases hread with
                  | read hx8 hr8 hc8 hrd8 =>
                    rw [write_kills _ _ 12 18 8 ⟨5, []⟩ _ (by decide) (by decide) ?hG] at hr8
                    · cases hr8
                    · exact Or.inr ⟨.edit, retOrigins 30 [⟨2, [.fst]⟩] [⟨5, [.fst]⟩] qs, cS,
                        by simp [setC], ⟨5, [.fst]⟩, mem, by decide⟩

end Iona
