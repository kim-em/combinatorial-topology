module

public import Diagram.Internal.Eval.Interchange

/-!
# Diagram.Internal.Eval.Order — events of one height in any order

`evalSeq_swap`: two consecutive events whose blocks are disjoint, the second to the right of the
first's target block, commute. The first event's change of length moves the second one's offset.
This is `evalSeq_interchange` with the word cut at the two events' offsets (`split_of_evOK`).
-/

@[expose] public section

namespace Diagram.Internal.Eval

open Diagram.Core CategoryTheory

universe w v u

variable {P : CheckedPres}

/-! ## Cutting a word at a typed event -/

/-- A typed event cuts its word into prefix, source block and suffix. -/
theorem split_of_evOK {a b : Nat} {w : Word} {k i : Nat} {s t : Diag 1}
    (h : evOK P a b w (k, i)) (hst : bd2 P .cell i = some (s, t)) :
    w = w.take k ++ s.cospans ++ w.drop (k + s.cospans.length) ∧ (w.take k).length = k := by
  obtain ⟨s', t', x, y, hst', -, -, -, -, htake, -, hk⟩ := h
  rw [hst] at hst'
  obtain ⟨rfl, rfl⟩ : s = s' ∧ t = t' := by simpa using hst'
  refine ⟨?_, by simp; omega⟩
  conv_lhs => rw [← List.take_append_drop k w, ← List.take_append_drop s.cospans.length (w.drop k)]
  rw [htake, List.drop_drop, List.append_assoc]

/-- The data of a typed event: end points of its prefix and block, and its typed suffix. -/
theorem evOK_data {a b : Nat} {w : Word} {k i : Nat} {s t : Diag 1}
    (h : evOK P a b w (k, i)) (hst : bd2 P .cell i = some (s, t)) :
    ∃ x y, wEnd P a (w.take k) = some x ∧ s.src.gen.id = x ∧ wEnd P x s.cospans = some y ∧
      wEnd P x t.cospans = some y ∧ wEnd P y (w.drop (k + s.cospans.length)) = some b := by
  obtain ⟨s', t', x, y, hst', hx, hsx, hs, ht, -, hv, -⟩ := h
  rw [hst] at hst'
  obtain ⟨rfl, rfl⟩ : s = s' ∧ t = t' := by simpa using hst'
  exact ⟨x, y, hx, hsx, hs, ht, hv⟩

theorem evApply_eq {w : Word} {k i : Nat} {s t : Diag 1} (hst : bd2 P .cell i = some (s, t)) :
    evApply P w (k, i) = w.take k ++ t.cospans ++ w.drop (k + s.cospans.length) := by
  simp [evApply, hst]

theorem cut_right {α : Type} {k : Nat} {A R S D : List α}
    (hsplit : A ++ R = (A ++ R).take k ++ S ++ D) (hk : A.length ≤ k) :
    ∃ M, (A ++ R).take k = A ++ M ∧ R = M ++ S ++ D := by
  refine ⟨((A ++ R).take k).drop A.length, ?_, ?_⟩
  · conv_lhs => rw [← List.take_append_drop A.length ((A ++ R).take k)]
    rw [List.take_take, Nat.min_eq_left hk, List.take_left]
  · have e : A ++ R = A ++ (((A ++ R).take k).drop A.length ++ S ++ D) := by
      conv_lhs => rw [hsplit]
      conv_lhs => rw [← List.take_append_drop A.length ((A ++ R).take k)]
      rw [List.take_take, Nat.min_eq_left hk, List.take_left]
      simp only [List.append_assoc]
    exact List.append_cancel_left e

/-- **Two consecutive disjoint events, cut out of their word.** If `e` then `f` is typed on
`w` and `f` lies to the right of `e`'s target block, then `w` is `U s₁ M s₂ V` with `e` at `|U|`
and `f` at `|U| + |t₁| + |M|`, and all five parts are typed. -/
theorem swap_split {a b : Nat} {w : Word} {k₁ i₁ k₂ i₂ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
    (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
    (hk : k₁ + t₁.cospans.length ≤ k₂) (h : seqOK P a b w [(k₁, i₁), (k₂, i₂)]) :
    ∃ U M V x y z t, w = U ++ s₁.cospans ++ M ++ s₂.cospans ++ V ∧ k₁ = U.length ∧
      k₂ = U.length + t₁.cospans.length + M.length ∧ wEnd P a U = some x ∧
      s₁.src.gen.id = x ∧ wEnd P x s₁.cospans = some y ∧ wEnd P x t₁.cospans = some y ∧
      wEnd P y M = some z ∧ s₂.src.gen.id = z ∧ wEnd P z s₂.cospans = some t ∧
      wEnd P z t₂.cospans = some t ∧ wEnd P t V = some b := by
  obtain ⟨hw, hU⟩ := split_of_evOK h.1 hst₁
  obtain ⟨x, y, hx, hsx, hs, ht, -⟩ := evOK_data h.1 hst₁
  have h2 := h.2.1
  rw [evApply_eq hst₁] at h2
  set U := w.take k₁
  set R := w.drop (k₁ + s₁.cospans.length)
  obtain ⟨hw', hk₂⟩ := split_of_evOK h2 hst₂
  obtain ⟨z, t, hz, hsz, hs₂, ht₂, hv⟩ := evOK_data h2 hst₂
  obtain ⟨M, hTM, hR⟩ := cut_right (A := U ++ t₁.cospans) hw' (by simp [hU]; omega)
  obtain ⟨V, hV⟩ : ∃ V, (U ++ t₁.cospans ++ R).drop (k₂ + s₂.cospans.length) = V := ⟨_, rfl⟩
  rw [hV] at hR hv
  have hUt : wEnd P a (U ++ t₁.cospans) = some y := by rw [wEnd_append_of P _ hx]; exact ht
  refine ⟨U, M, V, x, y, z, t, ?_, hU.symm, ?_, hx, hsx, hs, ht, ?_, hsz, hs₂, ht₂, hv⟩
  · rw [hw, hR]; simp only [List.append_assoc]
  · have := congrArg List.length hTM
    rw [hk₂] at this; simp only [List.length_append] at this; omega
  · rw [hTM, wEnd_append_of P _ hUt] at hz
    exact hz

section Swap

variable {a b : Nat} {w : Word} {k₁ i₁ k₂ i₂ k₃ : Nat} {s₁ t₁ s₂ t₂ : Diag 1}
  (hst₁ : bd2 P .cell i₁ = some (s₁, t₁)) (hst₂ : bd2 P .cell i₂ = some (s₂, t₂))
  (hk : k₁ + t₁.cospans.length ≤ k₂) (hk₃ : k₃ + t₁.cospans.length = k₂ + s₁.cospans.length)
  (h₁ : seqOK P a b w [(k₁, i₁), (k₂, i₂)])
include hst₁ hst₂ hk hk₃ h₁

/-- The swapped order is typed. -/
theorem swap_ok : seqOK P a b w [(k₃, i₂), (k₁, i₁)] := by
  obtain ⟨U, M, V, x, y, z, t, rfl, rfl, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ :=
    swap_split hst₁ hst₂ hk h₁
  obtain rfl : k₃ = U.length + s₁.cospans.length + M.length := by omega
  exact Gens2.interchange_ok₂ hst₁ hst₂ hU hsx₁ hs₁ ht₁ hM hsx₂ hs₂ ht₂ hV

/-- Both orders end at the same word. -/
theorem swap_tgt :
    seqApply P w [(k₁, i₁), (k₂, i₂)] = seqApply P w [(k₃, i₂), (k₁, i₁)] := by
  obtain ⟨U, M, V, x, y, z, t, rfl, rfl, rfl, -⟩ := swap_split hst₁ hst₂ hk h₁
  obtain rfl : k₃ = U.length + s₁.cospans.length + M.length := by omega
  exact Gens2.interchange_tgt hst₁ hst₂

/-- **Two consecutive disjoint events commute.** -/
theorem Gens2.evalSeq_swap {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
    (G : Gens2 P B) (h₂ : seqOK P a b w [(k₃, i₂), (k₁, i₁)]) :
    G.evalSeq a b w _ h₁ ≫ eqToHom (G.evalW_congr (swap_tgt hst₁ hst₂ hk hk₃ h₁) _ _) =
      G.evalSeq a b w _ h₂ := by
  obtain ⟨U, M, V, x, y, z, t, rfl, rfl, rfl, hU, hsx₁, hs₁, ht₁, hM, hsx₂, hs₂, ht₂, hV⟩ :=
    swap_split hst₁ hst₂ hk h₁
  obtain rfl : k₃ = U.length + s₁.cospans.length + M.length := by omega
  exact G.evalSeq_interchange hst₁ hst₂ hU hsx₁ hs₁ ht₁ hM hsx₂ hs₂ ht₂ hV h₁ h₂

end Swap

end Diagram.Internal.Eval
