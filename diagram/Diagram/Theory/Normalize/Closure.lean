module

public import Diagram.Core.Normalize.Closure
public import Mathlib.Data.List.Count
public import Mathlib.Order.Basic

/-!
# Diagram.Theory.Normalize.Closure — correctness of the forward closure

Specification of `Diagram.Core.Normalize.forwardClosure` (Lean/Std code) for a
graph on the nodes `0 … n-1`, `n = m.length`:

* `forwardClosure_length`, `le_forwardClosure`: the result is a family on the same
  nodes containing `m`;
* `forwardClosure_closed`: it is closed under every edge whose target is a node;
* `forwardClosure_least`: it is contained in every closed family containing `m`
  ("every feasible family contains the closure").

Termination is by fuel `m.count false`: `count_false_closeStep_lt` shows a round
that changes the marks strictly decreases the number of unmarked nodes.
-/

@[expose] public section

namespace Diagram.Theory.Normalize

open Diagram.Core.Normalize

theorem length_closeStep (edges : List (ℕ × ℕ)) (m : List Bool) :
    (closeStep edges m).length = m.length := by simp [closeStep]

theorem mark_closeStep (edges : List (ℕ × ℕ)) (m : List Bool) (i : ℕ) :
    mark (closeStep edges m) i =
      (decide (i < m.length) && (mark m i || edges.any fun e => e.2 == i && mark m e.1)) := by
  unfold mark closeStep
  by_cases h : i < m.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem h,
      Option.map_some, Option.getD_some, h, decide_true, Bool.true_and]
    rfl
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, h, decide_false, Bool.false_and]
    rw [List.getElem?_eq_none (by omega)]; rfl

theorem mark_lt {m : List Bool} {i : ℕ} (h : mark m i = true) : i < m.length := by
  unfold mark at h
  by_contra hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h
  simp at h

theorem le_closeStep (edges : List (ℕ × ℕ)) {m : List Bool} {i : ℕ} (h : mark m i = true) :
    mark (closeStep edges m) i = true := by
  rw [mark_closeStep]; simp [h, mark_lt h]

/-- Pointwise inclusion of equal-length mark lists that are not equal drops the
number of unmarked nodes. -/
theorem count_false_lt : ∀ (l₁ l₂ : List Bool), l₁.length = l₂.length →
    (∀ i, mark l₁ i = true → mark l₂ i = true) → l₁ ≠ l₂ → l₂.count false < l₁.count false
  | [], [], _, _, h => absurd rfl h
  | a :: l₁, b :: l₂, hl, hle, hne => by
    have hle' : ∀ i, mark l₁ i = true → mark l₂ i = true := fun i h => hle (i + 1) h
    have hab : a = true → b = true := fun h => hle 0 h
    have hcount : l₂.count false ≤ l₁.count false := by
      by_cases e : l₁ = l₂
      · subst e; exact Nat.le_refl _
      · exact Nat.le_of_lt (count_false_lt l₁ l₂ (by simpa using hl) hle' e)
    simp only [List.count_cons]
    by_cases e : l₁ = l₂
    · subst e
      have : a ≠ b := fun h => hne (h ▸ rfl)
      cases a <;> cases b <;> simp_all
    · have := count_false_lt l₁ l₂ (by simpa using hl) hle' e
      cases a <;> cases b <;> simp_all
      omega

theorem count_false_closeStep_lt (edges : List (ℕ × ℕ)) {m : List Bool}
    (h : closeStep edges m ≠ m) : (closeStep edges m).count false < m.count false :=
  count_false_lt _ _ (length_closeStep edges m).symm (fun _ hi => le_closeStep edges hi) (Ne.symm h)

theorem count_false_eq_zero {m : List Bool} (h : m.count false = 0) {i : ℕ} (hi : i < m.length) :
    mark m i = true := by
  unfold mark
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  by_contra hf
  simp only [Bool.not_eq_true] at hf
  have : false ∈ m := hf ▸ List.getElem_mem hi
  have := List.count_pos_iff.mpr this
  omega

section
variable (edges : List (ℕ × ℕ))

theorem closeFuel_length : ∀ (fuel : ℕ) (m : List Bool), (closeFuel edges fuel m).length = m.length
  | 0, _ => rfl
  | fuel + 1, m => by
    simp only [closeFuel]
    split
    · rfl
    · rw [closeFuel_length fuel, length_closeStep]

theorem le_closeFuel : ∀ (fuel : ℕ) (m : List Bool) (i : ℕ), mark m i = true →
    mark (closeFuel edges fuel m) i = true
  | 0, _, _, h => h
  | fuel + 1, m, i, h => by
    simp only [closeFuel]
    split
    · exact h
    · exact le_closeFuel fuel _ i (le_closeStep edges h)

theorem closeFuel_closed : ∀ (fuel : ℕ) (m : List Bool), m.count false ≤ fuel →
    ∀ e ∈ edges, e.2 < m.length → mark (closeFuel edges fuel m) e.1 = true →
      mark (closeFuel edges fuel m) e.2 = true
  | 0, m, hf, e, _, he2, _ => count_false_eq_zero (m := m) (by omega) he2
  | fuel + 1, m, hf, e, he, he2, h1 => by
    simp only [closeFuel] at h1 ⊢
    split at h1
    · rename_i hfix
      simp only [hfix, ↓reduceIte]
      have hfix' : closeStep edges m = m := beq_iff_eq.mp hfix
      rw [← hfix', mark_closeStep]
      simp only [he2, decide_true, Bool.true_and, Bool.or_eq_true, List.any_eq_true,
        Bool.and_eq_true, beq_iff_eq]
      exact Or.inr ⟨e, he, rfl, h1⟩
    · rename_i hfix
      simp only [hfix, ↓reduceIte, Bool.false_eq_true]
      have hne : closeStep edges m ≠ m := fun h => hfix (beq_iff_eq.mpr h)
      have := count_false_closeStep_lt edges hne
      exact closeFuel_closed fuel _ (by omega) e he (by rw [length_closeStep]; exact he2) h1

theorem closeFuel_least (S : ℕ → Bool) (hS : ∀ e ∈ edges, S e.1 = true → S e.2 = true) :
    ∀ (fuel : ℕ) (m : List Bool), (∀ i, mark m i = true → S i = true) →
      ∀ i, mark (closeFuel edges fuel m) i = true → S i = true
  | 0, _, hm, i, h => hm i h
  | fuel + 1, m, hm, i, h => by
    simp only [closeFuel] at h
    split at h
    · exact hm i h
    · refine closeFuel_least S hS fuel _ (fun i hi => ?_) i h
      rw [mark_closeStep] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true,
        beq_iff_eq] at hi
      rcases hi with ⟨-, hi | ⟨e, he, rfl, h1⟩⟩
      · exact hm i hi
      · exact hS e he (hm _ h1)

end

/-! ## The closure -/

theorem forwardClosure_length (edges : List (ℕ × ℕ)) (m : List Bool) :
    (forwardClosure edges m).length = m.length := closeFuel_length edges _ m

theorem le_forwardClosure (edges : List (ℕ × ℕ)) {m : List Bool} {i : ℕ} (h : mark m i = true) :
    mark (forwardClosure edges m) i = true := le_closeFuel edges _ m i h

theorem forwardClosure_closed (edges : List (ℕ × ℕ)) (m : List Bool) {e : ℕ × ℕ} (he : e ∈ edges)
    (he2 : e.2 < m.length) (h : mark (forwardClosure edges m) e.1 = true) :
    mark (forwardClosure edges m) e.2 = true :=
  closeFuel_closed edges _ m (Nat.le_refl _) e he he2 h

/-- **Every feasible family contains the closure.** -/
theorem forwardClosure_least (edges : List (ℕ × ℕ)) (m : List Bool) (S : ℕ → Bool)
    (hm : ∀ i, mark m i = true → S i = true) (hS : ∀ e ∈ edges, S e.1 = true → S e.2 = true)
    {i : ℕ} (h : mark (forwardClosure edges m) i = true) : S i = true :=
  closeFuel_least edges S hS _ m hm i h

end Diagram.Theory.Normalize
