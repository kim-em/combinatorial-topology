module

public import Diagram.Theory.Shape.Level
public import Mathlib.Order.Bounds.Basic

/-!
# Diagram.Theory.Contract.Lub — the base case for thin labels (K4)

For a poset of labels (`Level.ofPreorder`, RV's thin labels) the colimit of a connected
diagram is the least upper bound of its objects: legs are unique and every square commutes.
This file proves that, decides least upper bounds over a finite universe, and identifies the
homotopy-rs base case (`colimit_base`: a unique generator of maximal dimension) as a least
upper bound in RV's label order `l ≤ l' ↔ l = l' ∨ dim l < dim l'`.

* `lub?` searches a finite universe; `lub?_sound` (some ⇒ `IsLUB`) and `lub?_none` (none ⇒ no
  least upper bound) both assume the universe is complete.  Existence and detection are
  separate theorems.
* `ThinCocone`, `ThinColimit`: cocones and colimits of a finite diagram (objects and
  arrows) in `Level.ofPreorder P`, with the legs and the factorisation as morphisms of that
  level.  `thinColimit_of_isLUB`: a least upper bound of the objects is a colimit.
* `RVLab`: generators of a dimension, ordered as in RV.  `isLUB_unique_max`: an element of
  maximal dimension, unique at that dimension, is the least upper bound.  When two distinct
  elements share the maximal dimension, every upper bound lies strictly above that dimension
  (`two_max_upper`); whether a least one exists depends on the rest of the signature, so this
  is reported as unsupported, never as "no colimit".
-/

@[expose] public section

namespace Diagram.Theory.Contract

open Diagram.Theory.Shape

/-! ## Least upper bounds over a finite universe -/

section Lub

variable {P : Type} [PartialOrder P] [DecidableLE P]

/-- `u` bounds every element of `S`. -/
def upperB (S : List P) (u : P) : Bool := S.all fun x => decide (x ≤ u)

/-- Search the universe for a least upper bound of `S`. -/
def lub? (univ S : List P) : Option P :=
  univ.find? fun u => upperB S u && univ.all fun v => !upperB S v || decide (u ≤ v)

theorem upperB_iff {S : List P} {u : P} : upperB S u = true ↔ u ∈ upperBounds {x | x ∈ S} := by
  simp [upperB, upperBounds]

/-- **Existence.** -/
theorem lub?_sound {univ S : List P} {u : P} (hU : ∀ x, x ∈ univ) (h : lub? univ S = some u) :
    IsLUB {x | x ∈ S} u := by
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at hp
  refine ⟨upperB_iff.mp hp.1, fun v hv => ?_⟩
  rcases hp.2 v (hU v) with h' | h'
  · exact absurd (upperB_iff.mpr hv) (by simp [h'])
  · exact h'

/-- **Detection.** -/
theorem lub?_none {univ S : List P} (hU : ∀ x, x ∈ univ) (h : lub? univ S = none) :
    ¬ ∃ u, IsLUB {x | x ∈ S} u := by
  rintro ⟨u, hu⟩
  have := List.find?_eq_none.mp h u (hU u)
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, not_and, not_forall] at this
  obtain ⟨v, -, hv⟩ := this (upperB_iff.mpr hu.1)
  simp only [not_or, Bool.not_eq_false] at hv
  exact hv.2 (hu.2 (upperB_iff.mp hv.1))

end Lub

/-! ## Colimits in a thin level -/

section Thin

variable {P : Type} [Preorder P]

/-- A finite diagram in `Level.ofPreorder P`: objects and arrows (as morphisms of the level). -/
structure ThinDiag (P : Type) where
  obj : List P
  arr : List (Nat × Nat)

/-- A cocone with apex `u`: one leg per object, a valid morphism `objᵢ → u`, and every arrow
commutes with the legs. -/
def ThinCocone (D : ThinDiag P) (u : P) (leg : Nat → P × P) : Prop :=
  (∀ i < D.obj.length, ∃ x, D.obj[i]? = some x ∧ leg i = (x, u) ∧
    (Level.ofPreorder P).MorOK (leg i)) ∧
  ∀ e ∈ D.arr, ∀ x y, D.obj[e.1]? = some x → D.obj[e.2]? = some y →
    (Level.ofPreorder P).comp (x, y) (leg e.2) = leg e.1

/-- A colimit: a cocone through which every cocone factors by a unique valid morphism. -/
def ThinColimit (D : ThinDiag P) (u : P) (leg : Nat → P × P) : Prop :=
  ThinCocone D u leg ∧ ∀ v leg', ThinCocone D v leg' →
    ∃ k : P × P, (Level.ofPreorder P).MorOK k ∧ k.1 = u ∧ k.2 = v ∧
      (∀ i < D.obj.length, (Level.ofPreorder P).comp (leg i) k = leg' i) ∧
      ∀ k' : P × P, k'.1 = u → k'.2 = v → k' = k

/-- The canonical legs into `u`. -/
def thinLegs (D : ThinDiag P) (u : P) (i : Nat) : P × P := ((D.obj[i]?).getD u, u)

/-- **A least upper bound of the objects is a colimit.** -/
theorem thinColimit_of_isLUB (D : ThinDiag P) {u : P}
    (hu : IsLUB {x | x ∈ D.obj} u) : ThinColimit D u (thinLegs D u) := by
  have legs_ok : ThinCocone D u (thinLegs D u) := by
    refine ⟨fun i hi => ?_, fun e _ x y hx hy => ?_⟩
    · refine ⟨D.obj[i], List.getElem?_eq_getElem hi, by simp [thinLegs, hi], ?_⟩
      exact hu.1 (by simp [thinLegs, hi])
    · simp [thinLegs, Level.ofPreorder, hx, hy]
  refine ⟨legs_ok, fun v leg' hv => ?_⟩
  -- `v` is an upper bound: read it off the legs
  have hvub : v ∈ upperBounds {x | x ∈ D.obj} := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨x', hx', hleg, hok⟩ := hv.1 i hi
    rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx'
    subst hx'
    simpa [Level.ofPreorder, hleg] using hok
  refine ⟨(u, v), hu.2 hvub, rfl, rfl, fun i hi => ?_, fun k' h1 h2 => Prod.ext h1 h2⟩
  obtain ⟨x', hx', hleg, -⟩ := hv.1 i hi
  rw [hleg]
  rw [List.getElem?_eq_getElem hi, Option.some.injEq] at hx'
  simp [Level.ofPreorder, thinLegs, hi, hx']

end Thin

/-! ## RV's label order on generators -/

/-- Generators of a dimension, ordered as RV's labels: `l ≤ l'` iff `l = l'` or
`dim l < dim l'`. -/
structure RVLab where
  name : Nat
  dim : Nat
  deriving DecidableEq, Repr

instance : PartialOrder RVLab where
  le a b := a = b ∨ a.dim < b.dim
  le_refl a := .inl rfl
  le_trans _ _ _ := by
    rintro (rfl | h₁) (rfl | h₂)
    · exact .inl rfl
    · exact .inr h₂
    · exact .inr h₁
    · exact .inr (Nat.lt_trans h₁ h₂)
  le_antisymm _ _ := by
    rintro (h | h₁) (h' | h₂)
    · exact h
    · exact h
    · exact h'.symm
    · exact absurd (Nat.lt_trans h₁ h₂) (Nat.lt_irrefl _)

theorem RVLab.le_iff {a b : RVLab} : a ≤ b ↔ a = b ∨ a.dim < b.dim := Iff.rfl

instance : DecidableLE RVLab := fun _ _ => decidable_of_iff _ RVLab.le_iff.symm

/-- **The homotopy-rs base case is a least upper bound**: an element of maximal dimension,
unique at that dimension. -/
theorem isLUB_unique_max {S : List RVLab} {g : RVLab} (hg : g ∈ S)
    (hmax : ∀ x ∈ S, x.dim ≤ g.dim) (huniq : ∀ x ∈ S, x.dim = g.dim → x = g) :
    IsLUB {x | x ∈ S} g := by
  refine ⟨fun x hx => ?_, fun v hv => hv hg⟩
  by_cases h : x.dim = g.dim
  · exact .inl (huniq x hx h)
  · exact .inr (Nat.lt_of_le_of_ne (hmax x hx) h)

/-- Two distinct elements of maximal dimension: every upper bound lies strictly above. -/
theorem two_max_upper {S : List RVLab} {g g' : RVLab} (hg : g ∈ S) (hg' : g' ∈ S)
    (hne : g ≠ g') (hd : g.dim = g'.dim) {v : RVLab} (hv : v ∈ upperBounds {x | x ∈ S}) :
    g.dim < v.dim := by
  rcases hv hg with rfl | h
  · rcases hv hg' with h' | h'
    · exact absurd h'.symm hne
    · omega
  · exact h

end Diagram.Theory.Contract
