import Iona.Buffer.CoreLemmas

/-!
Preservation and progress for the buffer core (roadmap 7a): a well-typed command runs from every
state that satisfies `Inv`, and the state it reaches satisfies `Inv` of the typed output.
-/

namespace Iona.BufCore

open Iona.Buffer

theorem killBy_some {K : Origin → Prop} {Γ : BCtx} {z : Var} {e : BEntry}
    (h : Γ z = some e) (hn : ∀ t, e ≠ .owned t) :
    ∃ e', killBy K Γ z = some e' ∧ ∀ t, e' ≠ .owned t := by
  unfold killBy
  rw [h]
  cases hO : entryOrigin e with
  | none => exact ⟨e, by simp [hO], hn⟩
  | some q =>
    by_cases hK : K q
    · exact ⟨.gone, by simp [hO, hK], fun t ht => by cases ht⟩
    · exact ⟨e, by simp [hO, hK], hn⟩

theorem origOf_none {Γ : BCtx} {y : Var} (h : Γ y = none) : origOf Γ y = none := by
  simp [origOf, h]

theorem reset_live {SP : SplitTab} {x : Var} {q : Origin} (hq : q.1 ≠ x)
    (hl : live (SP q.1) q.2 = true) : live (resetSP x SP q.1) q.2 = true := by
  simp only [resetSP, if_neg hq]
  exact hl

/-- Typing keeps a non-owned entry non-owned (it may be killed, which makes it `gone`). -/
theorem typ_nonowned {s s' : BSt} {c : BCmd} (h : Typ s c s') :
    ∀ z e, s.Γ z = some e → (∀ t, e ≠ .owned t) →
      ∃ e', s'.Γ z = some e' ∧ ∀ t, e' ≠ .owned t := by
  induction h with
  | skip s => intro z e he hn; exact ⟨e, he, hn⟩
  | seq h1 _ h2 ih1 ih2 =>
    intro z e he hn
    obtain ⟨e₁, he₁, hn₁⟩ := ih1 z e he hn
    exact ih2 z e₁ he₁ hn₁
  | @lit s x n hx =>
    intro z e he hn
    have hzx : z ≠ x := by rintro rfl; rw [hx] at he; cases he
    exact ⟨e, by show setE s.Γ x _ z = _; rw [setE_ne hzx]; exact he, hn⟩
  | @newBuf s x n hx =>
    intro z e he hn
    have hzx : z ≠ x := by rintro rfl; rw [hx] at he; cases he
    exact ⟨e, by show setE s.Γ x _ z = _; rw [setE_ne hzx]; exact he, hn⟩
  | @borrow s r x m hr hx =>
    intro z e he hn
    have hzr : z ≠ r := by rintro rfl; rw [hr] at he; cases he
    exact ⟨e, by show setE s.Γ r _ z = _; rw [setE_ne hzr]; exact he, hn⟩
  | @split s r l rr m o k hr hl hrr hne =>
    intro z e he hn
    have hzl : z ≠ l := by rintro rfl; rw [hl] at he; cases he
    have hzr : z ≠ rr := by rintro rfl; rw [hrr] at he; cases he
    obtain ⟨e', hk, hn'⟩ := killBy_some (K := fun q => q.1 = o.1 ∧ below o.2 q.2) he hn
    refine ⟨e', ?_, hn'⟩
    show setE (setE (killBy _ s.Γ) l _) rr _ z = _
    rw [setE_ne hzr, setE_ne hzl]
    exact hk
  | @elemOpt s y r m o k hy hr =>
    intro z e he hn
    have hzy : z ≠ y := by rintro rfl; rw [hy] at he; cases he
    exact ⟨e, by show setE s.Γ y _ z = _; rw [setE_ne hzy]; exact he, hn⟩
  | @matchOpt s s₁ s₂ y z c₁ c₂ m o hy hz h1 h2 hw hz2 hsp hnx ih1 ih2 =>
    intro w e he hn
    by_cases hwz : w = z
    · rw [hwz, hz] at he
      cases he
    · -- the arm binds `z` and keeps every other entry
      have he₁ : ∃ e₁, (setE (setE s.Γ y (some .gone)) z (some (.ref m o .elem))) w = some e₁ ∧
          ∀ t, e₁ ≠ .owned t := by
        by_cases hwy' : w = y
        · have hyz : y ≠ z := by rintro rfl; rw [hy] at hz; cases hz
          exact ⟨.gone, by rw [hwy']; simp [setE, hyz], fun t ht => by cases ht⟩
        · exact ⟨e, by rw [setE_ne hwz, setE_ne hwy']; exact he, hn⟩
      obtain ⟨e₁, he₁, hn₁⟩ := he₁
      obtain ⟨e', he', hn'⟩ := ih1 w e₁ he₁ hn₁
      exact ⟨e', by show setE s₁.Γ z none w = _; rw [setE_ne hwz]; exact he', hn'⟩
  | @read s x r m o hx hr =>
    intro z e he hn
    have hzx : z ≠ x := by rintro rfl; rw [hx] at he; cases he
    exact ⟨e, by show setE s.Γ x _ z = _; rw [setE_ne hzx]; exact he, hn⟩
  | @assign s r n o hr => intro z e he hn; exact ⟨e, he, hn⟩
  | @drop s x t hx =>
    intro z e he hn
    have hzx : z ≠ x := by
      rintro rfl
      rw [hx] at he
      cases he
      exact hn t rfl
    obtain ⟨e', hk, hn'⟩ := killBy_some (K := fun q => q.1 = x) he hn
    refine ⟨e', ?_, hn'⟩
    show setE (killRoot x s.Γ) x _ z = _
    rw [setE_ne hzx]
    exact hk
  | @resize s x n hx =>
    intro z e he hn
    have hzx : z ≠ x := by
      rintro rfl
      rw [hx] at he
      cases he
      exact hn .buf rfl
    obtain ⟨e', hk, hn'⟩ := killBy_some (K := fun q => q.1 = x) he hn
    exact ⟨e', hk, hn'⟩


/-- Progress and preservation for the buffer core: a well-typed command runs from every state that
satisfies the invariant, and the state it reaches satisfies the invariant of its typed output. -/
theorem core_sound {s : BSt} {c : BCmd} {s' : BSt} (h : Typ s c s') :
    ∀ (σ : BStore) (R : REnv), Inv s σ R → ∃ σ' R', bev c σ R = some (σ', R') ∧ Inv s' σ' R' := by
  induction h with
  | skip s => intro σ R hI; exact ⟨σ, R, rfl, hI⟩
  | seq h1 _ h2 ih1 ih2 =>
    intro σ R hI
    obtain ⟨σ₁, R₁, e₁, I₁⟩ := ih1 σ R hI
    obtain ⟨σ₂, R₂, e₂, I₂⟩ := ih2 σ₁ R₁ I₁
    exact ⟨σ₂, R₂, by simp [bev, e₁, e₂], I₂⟩
  | @lit s x n hx =>
    intro σ R hI
    exact ⟨setS σ x (some (.int n)), R, rfl, inv_add_owned hI hx rfl (fun _ _ => rfl)⟩
  | @newBuf s x n hx =>
    intro σ R hI
    exact ⟨setS σ x (some (.buf (List.replicate n 0))), R, rfl,
      inv_add_owned hI hx rfl (fun y hy => by simp only [resetSP, if_neg hy])⟩
  | @borrow s r x m hr hx =>
    intro σ R hI
    obtain ⟨v, hv, ht⟩ := hI.1 x _ hx
    cases v with
    | int n => simp [tyOf] at ht
    | buf xs =>
      have hC : Conform s σ m (x, []) .slice ⟨m, x, 0, xs.length⟩ := by
        unfold Conform
        exact ⟨rfl, rfl, live_nil _, ⟨xs, hv, Nat.zero_le _, Nat.le_refl _⟩,
          fun h => by cases h⟩
      refine ⟨σ, setR R r (some (.ref ⟨m, x, 0, xs.length⟩)), by simp [bev, hv], ?_⟩
      refine inv_add_ref hI hr hC ?_
      intro z o' a _ _ hap _
      simp [apart_nil_left] at hap
  | @split s r l rr m o k hr hl hrr hne =>
    intro σ R hI
    obtain ⟨r0, hR, hC0⟩ := hI.2.2.1 r m o .slice hr
    obtain ⟨m0, x0, lo, hi⟩ := r0
    obtain ⟨hm0, hx0, hlive, ⟨xs, hxs, hlh0, hhl0⟩, -⟩ := hC0
    have hlh : lo ≤ hi := hlh0
    have hhl : hi ≤ xs.length := hhl0
    have hRr : runRef R r = some ⟨m0, x0, lo, hi⟩ := by simp [runRef, hR]
    have hm1 : min k (hi - lo) ≤ hi - lo := Nat.min_le_right _ _
    have hmid : lo + min k (hi - lo) ≤ hi := by omega
    have hlo_mid : lo ≤ lo + min k (hi - lo) := Nat.le_add_right _ _
    have hbev : bev (.split r l rr k) σ R = some (σ,
        setR (setR R l (some (.ref ⟨m0, x0, lo, lo + min k (hi - lo)⟩)))
          rr (some (.ref ⟨m0, x0, lo + min k (hi - lo), hi⟩))) := by
      simp [bev, hR]
    -- step 1: kill the parts of an earlier split of this place
    have hSPk : ∀ q : Origin, ¬ (fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) q →
        live (s.SP q.1) q.2 = true → live (splitSP o s.nxt s.SP q.1) q.2 = true := by
      intro q hK hl
      simp only [splitSP]
      by_cases hq : q.1 = o.1
      · rw [if_pos hq]
        apply split_keeps hl
        intro s' r' heq
        exact hK ⟨hq, s', r', heq⟩
      · rw [if_neg hq]
        exact hl
    have I₁ := inv_kill (K := fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) (σ' := σ)
      (SP' := splitSP o s.nxt s.SP) hI hSPk (fun _ _ => rfl)
      (fun z t hz => hI.1 z t hz) (fun z v hv => hI.2.1 z v hv)
    -- step 2: the left side
    have hkl : killBy (fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) s.Γ l = none :=
      killBy_none hl
    have hCl : Conform ⟨killBy (fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) s.Γ,
        splitSP o s.nxt s.SP, s.nxt⟩ σ m (o.1, o.2 ++ [⟨s.nxt, false⟩]) .slice
        ⟨m0, x0, lo, lo + min k (hi - lo)⟩ := by
      unfold Conform
      refine ⟨hm0, hx0, ?_, ⟨xs, hxs, hlo_mid, Nat.le_trans hmid hhl⟩,
        fun h => by cases h⟩
      simp only [splitSP, if_pos rfl]
      exact split_live hlive false
    have hPl : ∀ z o' a, origOf (killBy (fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) s.Γ) z =
        some o' → o'.1 = o.1 → apart (o.2 ++ [⟨s.nxt, false⟩]) o'.2 = true →
        runRef R z = some a → Disj ⟨m0, x0, lo, lo + min k (hi - lo)⟩ a := by
      intro z o' a hz hroot hap ha
      obtain ⟨hz0, hnK⟩ := origOf_killBy hz
      have hb : ¬ below o.2 o'.2 := fun hb => hnK ⟨hroot, hb⟩
      have hap' : apart o.2 o'.2 = true := apart_of_child o.2 o'.2 ⟨s.nxt, false⟩ hap hb
      have hP1 := hI.2.2.2.2 r z o o' _ a (origOf_ref hr) hz0 hroot.symm hap' hRr ha
      exact disj_sub hP1 (Nat.le_refl _) hmid
    have I₂ := inv_add_ref (r := l) (m := m) (o := (o.1, o.2 ++ [⟨s.nxt, false⟩]))
      (k := .slice) (rr := ⟨m0, x0, lo, lo + min k (hi - lo)⟩) I₁ hkl hCl hPl
    -- step 3: the right side
    have hkr' : killBy (fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) s.Γ rr = none :=
      killBy_none hrr
    have hkr : setE (killBy (fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) s.Γ) l
        (some (.ref m (o.1, o.2 ++ [⟨s.nxt, false⟩]) .slice)) rr = none := by
      rw [setE_ne (Ne.symm hne)]
      exact hkr'
    have hCr : Conform ⟨setE (killBy (fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) s.Γ) l
        (some (.ref m (o.1, o.2 ++ [⟨s.nxt, false⟩]) .slice)),
        splitSP o s.nxt s.SP, s.nxt⟩ σ m (o.1, o.2 ++ [⟨s.nxt, true⟩]) .slice
        ⟨m0, x0, lo + min k (hi - lo), hi⟩ := by
      unfold Conform
      refine ⟨hm0, hx0, ?_, ⟨xs, hxs, hmid, hhl⟩,
        fun h => by cases h⟩
      simp only [splitSP, if_pos rfl]
      exact split_live hlive true
    have hPr : ∀ z o' a, origOf (setE (killBy (fun q : Origin => q.1 = o.1 ∧ below o.2 q.2) s.Γ) l
        (some (.ref m (o.1, o.2 ++ [⟨s.nxt, false⟩]) .slice))) z = some o' → o'.1 = o.1 →
        apart (o.2 ++ [⟨s.nxt, true⟩]) o'.2 = true →
        runRef (setR R l (some (.ref ⟨m0, x0, lo, lo + min k (hi - lo)⟩))) z = some a →
        Disj ⟨m0, x0, lo + min k (hi - lo), hi⟩ a := by
      intro z o' a hz hroot hap ha
      by_cases hzl : z = l
      · rw [hzl, origOf_setE_ref] at hz
        cases hz
        rw [hzl, runRef_setR_self] at ha
        cases ha
        unfold Disj
        exact Or.inr (Nat.le_refl _)
      · rw [origOf_setE_ne hzl] at hz
        have hzr : z ≠ rr := by
          rintro rfl
          rw [origOf_none hkr'] at hz
          cases hz
        obtain ⟨hz0, hnK⟩ := origOf_killBy hz
        have hb : ¬ below o.2 o'.2 := fun hb => hnK ⟨hroot, hb⟩
        have hap' : apart o.2 o'.2 = true := apart_of_child o.2 o'.2 ⟨s.nxt, true⟩ hap hb
        rw [runRef_setR_ne hzl] at ha
        have hP1 := hI.2.2.2.2 r z o o' _ a (origOf_ref hr) hz0 hroot.symm hap' hRr ha
        exact disj_sub hP1 hlo_mid (Nat.le_refl _)
    have I₃ := inv_add_ref (r := rr) (m := m) (o := (o.1, o.2 ++ [⟨s.nxt, true⟩]))
      (k := .slice) (rr := ⟨m0, x0, lo + min k (hi - lo), hi⟩) I₂ hkr hCr hPr
    exact ⟨σ, _, hbev, I₃⟩
  | @elemOpt s y r m o k hy hr =>
    intro σ R hI
    obtain ⟨r0, hR, hC0⟩ := hI.2.2.1 r m o .slice hr
    obtain ⟨m0, x0, lo, hi⟩ := r0
    obtain ⟨hm0, hx0, hlive, ⟨xs, hxs, hlh, hhl⟩, -⟩ := hC0
    have hRr : runRef R r = some ⟨m0, x0, lo, hi⟩ := by simp [runRef, hR]
    have hbev : bev (.elemOpt y r k) σ R = some (σ, setR R y (some (.opt
        (if lo + k < hi then some ⟨m0, x0, lo + k, lo + k + 1⟩ else none)))) := by
      simp [bev, hR]
    have hW : ∀ rr : RRef, (if lo + k < hi then some (⟨m0, x0, lo + k, lo + k + 1⟩ : RRef)
        else none) = some rr → Conform s σ m o .elem rr := by
      intro rr hrr
      by_cases hk : lo + k < hi
      · rw [if_pos hk] at hrr
        simp only [Option.some.injEq] at hrr
        subst hrr
        unfold Conform
        exact ⟨hm0, hx0, hlive, ⟨xs, hxs, Nat.le_succ _, Nat.le_trans hk hhl⟩,
          fun _ => rfl⟩
      · simp [hk] at hrr
    refine ⟨σ, _, hbev, ?_⟩
    refine inv_add_sum hI hy ⟨xs, hxs⟩ hW ?_
    intro z o' a hz hroot hap ha rr hrr
    have hP1 := hI.2.2.2.2 r z o o' _ a (origOf_ref hr) hz hroot.symm hap hRr ha
    by_cases hk : lo + k < hi
    · rw [if_pos hk] at hrr
      simp only [Option.some.injEq] at hrr
      subst hrr
      exact disj_sub hP1 (Nat.le_add_right lo k) hk
    · simp [hk] at hrr
  | @matchOpt s s₁ s₂ y z c₁ c₂ m o hy hz h1 h2 hw hz2 hsp hnx ih1 ih2 =>
    intro σ R hI
    obtain ⟨w, hwR, hroot, hW⟩ := hI.2.2.2.1 y m o hy
    have hyz : y ≠ z := by
      rintro rfl
      rw [hy] at hz
      cases hz
    cases w with
    | none =>
      have I₀ := inv_mark_sum hI hy
      obtain ⟨σ', R', e, I'⟩ := ih2 σ (setR R y none) I₀
      refine ⟨σ', R', by simp [bev, hwR, e], ?_⟩
      have hs : (⟨setE s₁.Γ z none, s₁.SP, s₁.nxt⟩ : BSt) = s₂ := by
        obtain ⟨Γ₂, SP₂, n₂⟩ := s₂
        have hz2' : Γ₂ z = none := hz2
        have hw' : ∀ w', w' ≠ z → s₁.Γ w' = Γ₂ w' := hw
        have hsp' : s₁.SP = SP₂ := hsp
        have hnx' : s₁.nxt = n₂ := hnx
        simp only [BSt.mk.injEq]
        refine ⟨?_, hsp', hnx'⟩
        funext w'
        by_cases hwz : w' = z
        · rw [hwz, setE_self, hz2']
        · rw [setE_ne hwz]
          exact hw' w' hwz
      rw [hs]
      exact I'
    | some rr =>
      have I₀ := inv_mark_sum hI hy
      have hzS : setE s.Γ y (some .gone) z = none := by
        rw [setE_ne (Ne.symm hyz)]
        exact hz
      have hCrr : Conform s σ m o .elem rr := hW rr rfl
      have I₁ := inv_add_ref I₀ hzS hCrr (by
        intro z' o' a hz' hroot hap ha
        have hz'y : z' ≠ y := by
          rintro rfl
          simp [origOf, setE, entryOrigin] at hz'
        rw [origOf_setE_ne hz'y] at hz'
        rw [runRef_setR_ne hz'y] at ha
        have hRy : runRef R y = some rr := by simp [runRef, hwR]
        exact hI.2.2.2.2 y z' o o' rr a (origOf_sum hy) hz' hroot.symm hap hRy ha)
      obtain ⟨σ', R', e, I'⟩ := ih1 σ (setR (setR R y none) z (some (.ref rr))) I₁
      refine ⟨σ', R', by simp [bev, hwR, e], ?_⟩
      obtain ⟨e', he', hne'⟩ := typ_nonowned h1 z (.ref m o .elem) setE_self
        (fun t h => by cases h)
      have hnz : ∀ t, s₁.Γ z ≠ some (.owned t) := fun t ht =>
        hne' t (Option.some.inj (he'.symm.trans ht))
      exact inv_clear I' hnz
  | @read s x r m o hx hr =>
    intro σ R hI
    obtain ⟨r0, hR, hC0⟩ := hI.2.2.1 r m o .elem hr
    obtain ⟨m0, x0, lo, hi⟩ := r0
    obtain ⟨hm0, hx0, hlive, ⟨xs, hxs, hlh, hhl⟩, hel⟩ := hC0
    have hx0' : x0 = o.1 := hx0
    have hhi : hi = lo + 1 := hel rfl
    have hlt : lo < xs.length := by dsimp only at hhl; omega
    have hxs0 : σ x0 = some (.buf xs) := by rw [hx0']; exact hxs
    have hget : xs[lo]? = some (xs[lo]) := List.getElem?_eq_getElem hlt
    have hbev : bev (.read x r) σ R = some (setS σ x (some (.int (xs[lo]))), R) := by
      simp [bev, hR, hxs0, hget]
    exact ⟨_, R, hbev, inv_add_owned hI hx rfl (fun _ _ => rfl)⟩
  | @assign s r n o hr =>
    intro σ R hI
    obtain ⟨r0, hR, hC0⟩ := hI.2.2.1 r .edit o .elem hr
    obtain ⟨m0, x0, lo, hi⟩ := r0
    obtain ⟨hm0, hx0, hlive, ⟨xs, hxs, hlh, hhl⟩, hel⟩ := hC0
    have hx0' : x0 = o.1 := hx0
    have hhi : hi = lo + 1 := hel rfl
    have hlt : lo < xs.length := by dsimp only at hhl; omega
    have hxs0 : σ x0 = some (.buf xs) := by rw [hx0']; exact hxs
    have hm : m0 = .edit := hm0
    have hbev : bev (.assign r n) σ R = some (setS σ x0 (some (.buf (xs.set lo n))), R) := by
      simp [bev, hR, hm, hxs0, hlt]
    refine ⟨_, R, hbev, ?_⟩
    rw [hx0']
    exact inv_setbuf hI hxs List.length_set
  | @drop s x t hx =>
    intro σ R hI
    obtain ⟨v, hv, _⟩ := hI.1 x t hx
    have hbev : bev (.drop x) σ R = some (setS σ x none, R) := by simp [bev, hv]
    refine ⟨setS σ x none, R, hbev, ?_⟩
    have I₁ := inv_kill (K := fun q : Origin => q.1 = x) (σ' := σ) (SP' := resetSP x s.SP) hI
      (fun q hq hl => reset_live hq hl) (fun _ _ => rfl)
      (fun z t' hz => hI.1 z t' hz) (fun z v' hv' => hI.2.1 z v' hv')
    exact inv_remove I₁ (killBy_owned hx) (fun y o h => (origOf_killBy h).2)
  | @resize s x n hx =>
    intro σ R hI
    obtain ⟨v, hv, ht⟩ := hI.1 x .buf hx
    have hvb : ∃ xs, v = .buf xs := by
      cases v with
      | int i => simp [tyOf] at ht
      | buf xs => exact ⟨xs, rfl⟩
    obtain ⟨xs, rfl⟩ := hvb
    have hbev : bev (.resize x n) σ R = some (setS σ x (some (.buf (List.replicate n 0))), R) := by
      simp [bev, hv]
    refine ⟨setS σ x (some (.buf (List.replicate n 0))), R, hbev, ?_⟩
    exact inv_kill (K := fun q : Origin => q.1 = x) (σ' := setS σ x (some (.buf (List.replicate n 0))))
      (SP' := resetSP x s.SP) hI (fun q hq hl => reset_live hq hl)
      (fun q hq => setS_ne hq)
      (fun z t' hz => by
        by_cases hzx : z = x
        · rw [hzx, hx] at hz
          simp only [Option.some.injEq, BEntry.owned.injEq] at hz
          subst hz
          exact ⟨.buf (List.replicate n 0), by rw [hzx, setS_self], rfl⟩
        · obtain ⟨v', hv', ht'⟩ := hI.1 z t' hz
          exact ⟨v', by rw [setS_ne hzx]; exact hv', ht'⟩)
      (fun z v' hv' => by
        by_cases hzx : z = x
        · exact ⟨.buf, by rw [hzx]; exact hx⟩
        · rw [setS_ne hzx] at hv'
          exact hI.2.1 z v' hv')

end Iona.BufCore
