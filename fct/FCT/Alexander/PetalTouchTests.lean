module

public import FCT.Alexander.PetalTouch

/-!
# Tests for the touching caps

Checks for `FCT.Alexander.PetalTouch`: the cube boundary from the rim-touch reduction, the
petal-free relaxed pieces with touching caps at every vertex from the touching rim case, the empty
relaxed cap family, no petal at all for a sphere inside a surface with no caps, and a point of a
disk in the closure of the rest of the disk.
-/

open Set Metric

namespace FCT.Geometry.AlexanderTests

/-- The cube boundary from the rim-touch reduction. -/
example (h : AlexanderSaddleRimTouchReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRimTouchReduction h ⟨PLHomeo.refl _⟩

/-- The rim-touch reduction gives the rim-cap reduction. -/
example (h : AlexanderSaddleRimTouchReduction) : AlexanderSaddleRimCapReduction :=
  alexanderSaddleRimCapReduction_of_rimTouchReduction h

/-- **The touching pieces from the touching rim case** at every vertex of a triangulated PL
sphere, for a height injective on the vertices. -/
example (h : RimTouchFillingZero) {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ}
    (hp : p ∈ K₀.vertices) : ∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ :=
  exists_petalThinTouchFreeAt_of_rimTouchFilling h hK₀f hK₀ hℓ hinj hp

/-- The touching pieces from the touching core. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {δ : ℝ} (hδ : 0 < δ)
    (hc : PetalThinTouchCoreAt K₀ ℓ p δ) : ∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ :=
  exists_petalThinTouchFreeAt_of_touchCore hK₀f hK₀ hℓ hinj hp ⟨δ, hδ, hc⟩

/-- The empty family is a relaxed cap family, with pairwise disjoint caps. -/
example (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (p : Fin 3 → ℝ) (S : Set (Fin 3 → ℝ)) :
    IsPetalCapFamily ℓ H p S ∅ ∧ ¬ ¬ (∅ : Set (Set (Fin 3 → ℝ))).PairwiseDisjoint id :=
  ⟨(IsCapFamily.empty ℓ H S).isPetalCapFamily p, fun h => h pairwiseDisjoint_empty⟩

/-- **No petal at all** for a petal-free sphere inside a triangulated surface (no caps). -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices)
    (hoff : ∀ v ∈ K.vertices, v ≠ p → v 0 ≠ p 0) {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) (hSK : S ⊆ K.space)
    (hpet : petalCount S (levelCaps ∅ heightZero p) heightZero p = 0) :
    {C ∈ componentsIn (vertexLevelRest S (levelCaps ∅ heightZero p) heightZero p) |
      p ∈ closure C} = ∅ :=
  petals_eq_empty_of_petalCap hKf hKS hpK (ℓ := heightZero) hoff
    (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo)
    φ.isPolyhedralSet_of_diskBoundary.2.isClosed
    ((IsCapFamily.empty heightZero ∅ S).isPetalCapFamily p) (fun _ hx => Or.inl (hSK hx)) hpet

/-- A point of the closed disk is in the closure of the rest of the disk. -/
example {q : Fin 2 → ℝ} (hq : q ∈ closedDisk 2) : q ∈ closure (closedDisk 2 \ {q}) :=
  (PLHomeo.refl (closedDisk 2)).mem_closure_sdiff_singleton_of_closedDisk hq

end FCT.Geometry.AlexanderTests
