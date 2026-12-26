module

public import FCT.Alexander.PetalBox

/-!
# Tests for box excision at a point of a PL sphere

Checks for `FCT.Alexander.PetalBox`: the cube cut at a point of the cube boundary, box excision
for either side of the cut, the nested petals from the excised nested petals, and the cube
boundary from the petal-box reduction.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- Small cubes about a point of the cube boundary cut it as a cone over a link that cuts the
small cube boundary into two disks. -/
example {x : Fin 3 → ℝ} (hx : x ∈ diskBoundary 3) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      diskBoundary 3 ∩ closedBall x δ =
          insert x (convexJoin ℝ {x} (diskBoundary 3 ∩ sphere x δ)) ∧
        HasDiskCut (sphere x δ) (diskBoundary 3 ∩ sphere x δ) :=
  (PLHomeo.refl _).eventually_boxCut hx

/-- Box excision for PL spheres works for either side of the cut. -/
example {S D₁ D₂ B : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (S ∩ sphere x δ)))
    (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (h₁ : chartRim d₁ = S ∩ sphere x δ) (h₂ : chartRim d₂ = S ∩ sphere x δ)
    (hU : D₁ ∪ D₂ = sphere x δ) (hI : D₁ ∩ D₂ = S ∩ sphere x δ)
    (hB : IsPLBallFilling 3 ((S \ ball x δ) ∪ D₂) B) : ∃ B', IsPLBallFilling 3 S B' :=
  φ.exists_isPLBallFilling_of_boxCut hx hδ hcone d₂ d₁ h₂ h₁ (by rw [union_comm]; exact hU)
    (by rw [inter_comm]; exact hI) hB

/-- The excised spheres are PL spheres. -/
example {S D : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) {x : Fin 3 → ℝ}
    (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (S ∩ sphere x δ)))
    (dd : PLHomeo D (closedDisk 2)) (hD : D ⊆ sphere x δ) (hdd : chartRim dd = S ∩ sphere x δ) :
    Nonempty (PLHomeo ((S \ ball x δ) ∪ D) (diskBoundary 3)) :=
  φ.nonempty_plHomeo_boxCut hx hδ hcone dd hD hdd

/-- The nested petals from the excised nested petals. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} (h : PetalNestBoxAt K₀ ℓ p δ) : PetalNestedAt K₀ ℓ p δ :=
  petalNestedAt_of_petalNestBoxAt h

/-- The excised nested petals hold once Alexander's theorem does. -/
example (hB : BallFilling 3) {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {δ : ℝ} : PetalNestBoxAt K₀ ℓ p δ :=
  petalNestBoxAt_of_ballFilling hB

/-- The cube boundary from the petal-box reduction. -/
example (h : AlexanderSaddlePetalBoxReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddlePetalBoxReduction h ⟨PLHomeo.refl _⟩

/-- The petal-box reduction from `StackPinchThinFilling`, the touching rim case and the excised
nested petals. -/
example (hS : StackPinchThinFilling) (hT : RimTouchFillingZero)
    (hN : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalNestBoxAt K₀ ℓ p δ) : AlexanderSaddlePetalBoxReduction :=
  ⟨rimDiskFillingZero_of_stackRunThinFilling (stackRunThinFilling_of_stackPinchThinFilling hS),
    hT, hN⟩

end FCT.Geometry.AlexanderTests
