import Iona.Core.CallFootprint
import Iona.Core.Commute

/-!
Static independence of two calls. A Boolean check reads only each call's names and its declared
writes and reads mapped through `argPaths`; it implies `Independent` of their traces (Theorem 3).
The check never inspects a body beyond `names`.
-/

namespace Iona

/-- The caller paths a call's declared writes reach. -/
def mapW (Γ : Ctx) (xa r₁ r₂ ρ₁ : Var) (decl : Decl) : List Path :=
  decl.W.flatMap (fun w => argPaths ρ₁ (refOrigins Γ xa r₁) (refOrigins Γ xa r₂) w.1)

/-- The caller paths a call's declared reads reach. -/
def mapR (Γ : Ctx) (xa r₁ r₂ ρ₁ : Var) (decl : Decl) : List Path :=
  decl.Rd.flatMap (fun w => argPaths ρ₁ (refOrigins Γ xa r₁) (refOrigins Γ xa r₂) w)

/-- The footprint data of a call: its names, its mapped declared writes and its mapped declared
reads. Other commands have none. -/
def footprintOf (Γ : Ctx) : Cmd → Option (List Var × List Path × List Path)
  | .call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body =>
      some (names (.call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body),
        mapW Γ xa r₁ r₂ ρ₁ decl, mapR Γ xa r₁ r₂ ρ₁ decl)
  | _ => none

/-- The Boolean check on two footprints. Names are disjoint, no mapped path of one call has a root
named by the other, and no declared write of one call is comparable with an access of the other. -/
def staticIndepB (N₁ N₂ : List Var) (W₁ R₁ W₂ R₂ : List Path) : Bool :=
  N₁.all (fun x => !N₂.contains x) &&
  (W₁ ++ R₁).all (fun w => !N₂.contains w.root) &&
  (W₂ ++ R₂).all (fun w => !N₁.contains w.root) &&
  W₁.all (fun w => (W₂ ++ R₂).all (fun p => !compB w p)) &&
  R₁.all (fun p => W₂.all (fun w => !compB p w))

/-- The check on two commands, from their footprints; false unless both are calls. -/
def staticIndep (Γ : Ctx) (c₁ c₂ : Cmd) : Bool :=
  match footprintOf Γ c₁, footprintOf Γ c₂ with
  | some (N₁, W₁, R₁), some (N₂, W₂, R₂) => staticIndepB N₁ N₂ W₁ R₁ W₂ R₂
  | _, _ => false

theorem comparable_root {p q : Path} (h : Path.Comparable p q) : p.root = q.root := by
  rcases h with h | h
  · exact h.1
  · exact h.1.symm

/-- Soundness of the check, on the footprints of the two traces. -/
theorem indep_of_check {N₁ N₂ : List Var} {W₁ R₁ W₂ R₂ : List Path} {t₁ t₂ : List Access}
    (hA : ∀ a ∈ t₁, a.path.root ∈ N₁ ∨ a.path ∈ W₁ ∨ (a.path ∈ R₁ ∧ ∃ q, a = .read q))
    (hB : ∀ b ∈ t₂, b.path.root ∈ N₂ ∨ b.path ∈ W₂ ∨ (b.path ∈ R₂ ∧ ∃ q, b = .read q))
    (hchk : staticIndepB N₁ N₂ W₁ R₁ W₂ R₂ = true) : Independent t₁ t₂ := by
  intro a ha b hb hw
  have hc := hchk
  simp only [staticIndepB, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    List.mem_append] at hc
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
  have hn : ∀ x ∈ N₁, x ∉ N₂ := fun x hx hx2 => by
    have hc2 : N₂.contains x = true := by simpa using hx2
    have := h1 x hx
    rw [hc2] at this
    cases this
  have hnw : ∀ w ∈ W₁ ++ R₁, w.root ∉ N₂ := fun w hw' hw2 => by
    have hc2 : N₂.contains w.root = true := by simpa using hw2
    have := h2 w (by simpa using hw')
    rw [hc2] at this
    cases this
  have hnw2 : ∀ w ∈ W₂ ++ R₂, w.root ∉ N₁ := fun w hw' hw2 => by
    have hc2 : N₁.contains w.root = true := by simpa using hw2
    have := h3 w (by simpa using hw')
    rw [hc2] at this
    cases this
  have hcW : ∀ w ∈ W₁, ∀ p ∈ W₂ ++ R₂, ¬ Path.Comparable w p := fun w hw' p hp hc' => by
    have hf : compB w p = false := by simpa using h4 w hw' p (by simpa using hp)
    have := (compB_iff w p).2 hc'
    rw [hf] at this
    exact Bool.noConfusion this
  have hcR : ∀ p ∈ R₁, ∀ w ∈ W₂, ¬ Path.Comparable p w := fun p hp w hw' hc' => by
    have hf : compB p w = false := by simpa using h5 p hp w hw'
    have := (compB_iff p w).2 hc'
    rw [hf] at this
    exact Bool.noConfusion this
  intro hcmp
  have hr : a.path.root = b.path.root := comparable_root hcmp
  rcases hA a ha with ha1 | ha1 | ⟨haR, haR'⟩ <;>
    rcases hB b hb with hb1 | hb1 | ⟨hbR, hbR'⟩
  · exact hn _ ha1 (by rw [hr]; exact hb1)
  · exact hnw2 _ (List.mem_append_left _ hb1) (by rw [← hr]; exact ha1)
  · exact hnw2 _ (List.mem_append_right _ hbR) (by rw [← hr]; exact ha1)
  · exact hnw _ (List.mem_append_left _ ha1) (by rw [hr]; exact hb1)
  · exact hcW _ ha1 _ (List.mem_append_left _ hb1) hcmp
  · exact hcW _ ha1 _ (List.mem_append_right _ hbR) hcmp
  · exact hnw _ (List.mem_append_right _ haR) (by rw [hr]; exact hb1)
  · exact hcR _ haR _ hb1 hcmp
  · obtain ⟨qa, hqa⟩ := haR'
    obtain ⟨qb, hqb⟩ := hbR'
    rcases hw with ⟨q, hq⟩ | ⟨q, hq⟩
    · rw [hqa] at hq
      cases hq
    · rw [hqb] at hq
      cases hq

/-- A footprint's declared-write and declared-read parts, as the check reads them. -/
theorem fp_form {N : List Var} {Γ : Ctx} {xa r₁ r₂ ρ₁ : Var} {decl : Decl} {a : Access}
    (h : a.path.root ∈ N ∨
      (∃ w ∈ decl.W, a.path ∈ argPaths ρ₁ (refOrigins Γ xa r₁) (refOrigins Γ xa r₂) w.1) ∨
      (∃ w ∈ decl.Rd, ∃ q, a = .read q ∧
        q ∈ argPaths ρ₁ (refOrigins Γ xa r₁) (refOrigins Γ xa r₂) w)) :
    a.path.root ∈ N ∨ a.path ∈ mapW Γ xa r₁ r₂ ρ₁ decl ∨
      (a.path ∈ mapR Γ xa r₁ r₂ ρ₁ decl ∧ ∃ q, a = .read q) := by
  rcases h with h | ⟨w, hw, hm⟩ | ⟨w, hw, q, rfl, hm⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (List.mem_flatMap.2 ⟨w, hw, hm⟩))
  · exact Or.inr (Or.inr ⟨List.mem_flatMap.2 ⟨w, hw, hm⟩, q, rfl⟩)

/-- A command with footprint data is a call. -/
theorem footprintOf_call {Γ : Ctx} {c : Cmd} {N : List Var} {W R : List Path}
    (h : footprintOf Γ c = some (N, W, R)) :
    ∃ a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body,
      c = .call a₁ a₂ r₁ r₂ xp xa out dst ρ₁ ρ₂ decl body := by
  cases c <;> first
    | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    | simp [footprintOf] at h

/-- Theorem 3. Two calls typed from one context, whose traces start from one state satisfying
`Inv`, are `Independent` when the Boolean check on their footprints holds. -/
theorem static_indep {E : Row} {Γ Γ₁ Γ₂ : Ctx} {c₁ c₂ : Cmd}
    (h₁ : HasCmd E Γ c₁ Γ₁) (h₂ : HasCmd E Γ c₂ Γ₂)
    (F : Frame) (hC : ∀ x, F.isAbs x = false) (hK : KillSound F E.kill)
    (hD : ∀ a b, a ≠ b → F.isAbs a = true → F.isAbs b = true → E.dis a b = true →
      ¬ Path.Comparable (F.θ a) (F.θ b))
    (σ : Store) (R : RefEnv) (hI : Inv F Γ σ R)
    (t₁ t₂ : List Access) (ht₁ : trace σ R c₁ = some t₁) (ht₂ : trace σ R c₂ = some t₂)
    (hchk : staticIndep Γ c₁ c₂ = true) : Independent t₁ t₂ := by
  unfold staticIndep at hchk
  rcases hf₁ : footprintOf Γ c₁ with _ | ⟨N₁, W₁, R₁⟩ <;>
    rcases hf₂ : footprintOf Γ c₂ with _ | ⟨N₂, W₂, R₂⟩ <;>
    simp only [hf₁, hf₂, Bool.false_eq_true] at hchk
  obtain ⟨a₁, a₂, r₁, r₂, xp, xa, out, dst, ρ₁, ρ₂, decl, body, rfl⟩ := footprintOf_call hf₁
  obtain ⟨b₁, b₂, s₁, s₂, yp, ya, out', dst', σ₁, σ₂, decl', body', rfl⟩ := footprintOf_call hf₂
  simp only [footprintOf, Option.some.injEq, Prod.mk.injEq] at hf₁ hf₂
  obtain ⟨rfl, rfl, rfl⟩ := hf₁
  obtain ⟨rfl, rfl, rfl⟩ := hf₂
  exact indep_of_check
    (fun a ha => fp_form (call_footprint h₁ F hC hK hD σ R hI t₁ ht₁ a ha))
    (fun b hb => fp_form (call_footprint h₂ F hC hK hD σ R hI t₂ ht₂ b hb)) hchk

end Iona
