module

public import TauCeti.AlgebraicTopology.SimplicialComplex.OrderComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.Sphere.Contractible
public import Mathlib.Data.Fintype.WithTopBot

/-!
# Thin shellable posets: the unaugmented diamond condition is too weak

Björner (*Posets, regular CW complexes and Bruhat order*, Europ. J. Combin. 5 (1984), Prop. 4.5)
proves that the order complex of a finite poset `P` is a PL sphere when it is pure and shellable
and the *augmented* poset `P̂ = P ⊔ {0̂, 1̂}` is thin: every interval of rank two, including those
with an endpoint `0̂` or `1̂`, has four elements.

Douglas, *Framed combinatorial topology* (AMS version), Prop 3.3.19 cites this, with purity,
shellability and thinness as in Terms 3.3.20–3.3.22. Term 3.3.22 asks for diamonds only for
length-two chains inside `P` itself. With that reading Prop 3.3.19 is false at the ends: the
two-element chain `0 < 1` is pure of dimension `1`, shellable with its single facet and vacuously
thin, but its order complex realizes to an interval, which is contractible and so is not the
circle (`Tests.fin_two_counterexample`). The one-point poset is a counterexample in dimension `0`
(`Tests.fin_one_counterexample`). The augmented condition rules the first out
(`Tests.not_isThin_fin_two`).

The definitions `IsShelling`, `IsShellable`, `IsThin` and `IsThinInterior` are those of the
RegularCellComplexes roadmap draft (`docs/roadmap-drafts/RegularCellComplexes/Suggested.lean`),
whose checks `isThinInterior_fin_two` and `not_isThin_fin_two` are proved here. Purity is Tau
Ceti's `PreAbstractSimplicialComplex.IsPure`, order complexes and realizations are Tau Ceti's.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace FCT.Geometry

open TauCeti.AbstractSimplicialComplex (orderComplex)
open AbstractSimplicialComplex (Realization mem_toPreAbstractSimplicialComplex)
open TauCeti.AbstractSimplicialComplex (mem_top_iff)
open PreAbstractSimplicialComplex (IsPure)

section Shelling

variable {ι : Type*} [DecidableEq ι]

/-- A **shelling** of a complex pure of dimension `d`: an injective enumeration of its facets
(faces with `d + 1` vertices, which contain every face) such that each facet meets the union of the
earlier ones in a union of its own ridges. -/
def IsShelling (K : PreAbstractSimplicialComplex ι) (d : ℕ) {t : ℕ} (F : Fin t → Finset ι) :
    Prop :=
  Function.Injective F ∧ (∀ j, F j ∈ K ∧ (F j).card = d + 1) ∧ (∀ σ ∈ K, ∃ j, σ ⊆ F j) ∧
    ∀ i j, i < j → ∃ k < j, F i ∩ F j ⊆ F k ∩ F j ∧ (F k ∩ F j).card = d

/-- A complex is **shellable** in dimension `d` when it has a shelling. -/
def IsShellable (K : PreAbstractSimplicialComplex ι) (d : ℕ) : Prop :=
  ∃ (t : ℕ) (F : Fin t → Finset ι), IsShelling K d F

end Shelling

/-- Björner's thinness: every interval of rank two has exactly four elements. Applied to the
augmented poset `WithBot (WithTop P)`, the intervals with an endpoint `⊥` or `⊤` count. -/
def IsThin (Q : Type*) [PartialOrder Q] : Prop :=
  ∀ x z : Q, (∃ y, x ⋖ y ∧ y ⋖ z) → Nat.card (Icc x z) = 4

/-- Internal diamonds only: the rank-two intervals of `P` itself have four elements. This is the
unaugmented condition of the AMS version's Term 3.3.22; it says nothing at the end ranks. -/
def IsThinInterior (P : Type*) [PartialOrder P] : Prop :=
  ∀ x z : P, (∃ y, x ⋖ y ∧ y ⋖ z) → Nat.card (Icc x z) = 4

/-- The order complex of a finite linear order is the full simplex, a cone on any element, so its
realization is contractible. -/
theorem contractibleSpace_realization_orderComplex (P : Type*) [LinearOrder P] (v : P) :
    ContractibleSpace (Realization (orderComplex P)) := by
  classical
  refine AbstractSimplicialComplex.contractibleSpace_realization_of_isCone (v := v) ⟨?_, ?_⟩
  · simp [mem_toPreAbstractSimplicialComplex, mem_top_iff]
  · intro σ _
    simp [mem_toPreAbstractSimplicialComplex, mem_top_iff]

/-- The realization of the order complex of a nonempty finite linear order is homeomorphic to no
sphere, of any dimension. -/
theorem isEmpty_homeomorph_sphere (P : Type*) [LinearOrder P] [Nonempty P]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    IsEmpty (Realization (orderComplex P) ≃ₜ sphere (0 : E) 1) := by
  have := contractibleSpace_realization_orderComplex P (Classical.arbitrary P)
  exact ⟨fun h => (TauCeti.isEmpty_homotopyEquiv_sphere_of_contractibleSpace _ E).false
    h.toHomotopyEquiv⟩

namespace Tests

/-- The two-element chain is thin in the interior: it has no chain of length two. -/
theorem isThinInterior_fin_two : IsThinInterior (Fin 2) := by
  rintro x z ⟨y, hxy, hyz⟩
  have h1 := hxy.lt
  have h2 := hyz.lt
  omega

/-- The augmented two-element chain is not thin: `[⊥, 1]` has three elements. -/
theorem not_isThin_fin_two : ¬ IsThin (WithBot (WithTop (Fin 2))) := by
  intro h
  have := h ⊥ ((1 : Fin 2) : WithTop (Fin 2)) ⟨((0 : Fin 2) : WithTop (Fin 2)),
    ⟨by decide, fun c => by revert c; decide⟩, ⟨by decide, fun c => by revert c; decide⟩⟩
  rw [Nat.card_eq_fintype_card, ← Set.toFinset_card] at this
  revert this
  decide

/-- The order complex of the two-element chain is pure of dimension `1`. -/
theorem isPure_fin_two : IsPure (orderComplex (Fin 2)).1 1 := by
  refine PreAbstractSimplicialComplex.isPure_iff.mpr fun σ _ => ?_
  refine ⟨Finset.univ, ?_, Finset.subset_univ σ, by simp⟩
  simp [mem_toPreAbstractSimplicialComplex, mem_top_iff]

/-- The order complex of the two-element chain is shellable in dimension `1`, by its one facet. -/
theorem isShellable_fin_two : IsShellable (orderComplex (Fin 2)).1 1 := by
  refine ⟨1, fun _ => Finset.univ, fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨?_, by simp⟩,
    fun σ _ => ⟨0, Finset.subset_univ σ⟩, fun i j hij => absurd hij (by omega)⟩
  simp [mem_toPreAbstractSimplicialComplex, mem_top_iff]

/-- **AMS Prop 3.3.19 with Term 3.3.22's thinness is false.** The two-element chain is pure of
dimension `1`, shellable and thin in the sense of Term 3.3.22, but its realization, an interval,
is not homeomorphic to the circle. -/
theorem fin_two_counterexample :
    IsPure (orderComplex (Fin 2)).1 1 ∧ IsShellable (orderComplex (Fin 2)).1 1 ∧
      IsThinInterior (Fin 2) ∧
      IsEmpty (Realization (orderComplex (Fin 2)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  ⟨isPure_fin_two, isShellable_fin_two, isThinInterior_fin_two, isEmpty_homeomorph_sphere _ _⟩

/-- **The dimension-`0` counterexample.** The one-point poset is pure of dimension `0`, shellable
and vacuously thin, but its realization, a point, is not the zero-sphere (two points). -/
theorem fin_one_counterexample :
    IsPure (orderComplex (Fin 1)).1 0 ∧ IsShellable (orderComplex (Fin 1)).1 0 ∧
      IsThinInterior (Fin 1) ∧
      IsEmpty (Realization (orderComplex (Fin 1)) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  refine ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun σ _ =>
    ⟨Finset.univ, ?_, Finset.subset_univ σ, by simp⟩, ⟨1, fun _ => Finset.univ,
    fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨?_, by simp⟩,
    fun σ _ => ⟨0, Finset.subset_univ σ⟩, fun i j hij => absurd hij (by omega)⟩,
    fun x z ⟨y, hxy, _⟩ => absurd hxy.lt (by simp [Subsingleton.elim x y]),
    isEmpty_homeomorph_sphere _ _⟩ <;>
  simp [mem_toPreAbstractSimplicialComplex, mem_top_iff]

end Tests

end FCT.Geometry
