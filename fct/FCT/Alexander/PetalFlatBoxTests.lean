module

public import FCT.Alexander.PetalFlatBox

/-!
# Tests for flat-box excision at a vertex

Checks for `FCT.Alexander.PetalFlatBox`: the affine box cut at a point of the cube boundary, affine
box excision for either side of the cut, flat box charts, the nested petals from the flat-box
nested petals, and the cube boundary from the petal flat-box reduction.
-/

open Set Metric Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- Small affine boxes about a point of the cube boundary cut it as a cone over a link that cuts
the box boundary into two disks. -/
example (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) {x : Fin 3 → ℝ} (hx : x ∈ diskBoundary 3) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      diskBoundary 3 ∩ f ⁻¹' closedBall (f x) δ =
          insert x (convexJoin ℝ {x} (diskBoundary 3 ∩ f ⁻¹' sphere (f x) δ)) ∧
        HasDiskCut (f ⁻¹' sphere (f x) δ) (diskBoundary 3 ∩ f ⁻¹' sphere (f x) δ) :=
  (PLHomeo.refl _).eventually_affineBoxCut f hx

/-- Affine box excision for PL spheres works for either side of the cut. -/
example {S D₁ D₂ B : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) {x : Fin 3 → ℝ} (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ f ⁻¹' closedBall (f x) δ =
      insert x (convexJoin ℝ {x} (S ∩ f ⁻¹' sphere (f x) δ)))
    (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (h₁ : chartRim d₁ = S ∩ f ⁻¹' sphere (f x) δ) (h₂ : chartRim d₂ = S ∩ f ⁻¹' sphere (f x) δ)
    (hU : D₁ ∪ D₂ = f ⁻¹' sphere (f x) δ) (hI : D₁ ∩ D₂ = S ∩ f ⁻¹' sphere (f x) δ)
    (hB : IsPLBallFilling 3 ((S \ f ⁻¹' ball (f x) δ) ∪ D₂) B) : ∃ B', IsPLBallFilling 3 S B' :=
  φ.exists_isPLBallFilling_of_affineBoxCut f hx hδ hcone d₂ d₁ h₂ h₁
    (by rw [union_comm]; exact hU) (by rw [inter_comm]; exact hI) hB

/-- The affine excised spheres are PL spheres. -/
example {S D : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    (f : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) {x : Fin 3 → ℝ} (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : S ∩ f ⁻¹' closedBall (f x) δ =
      insert x (convexJoin ℝ {x} (S ∩ f ⁻¹' sphere (f x) δ)))
    (dd : PLHomeo D (closedDisk 2)) (hD : D ⊆ f ⁻¹' sphere (f x) δ)
    (hdd : chartRim dd = S ∩ f ⁻¹' sphere (f x) δ) :
    Nonempty (PLHomeo ((S \ f ⁻¹' ball (f x) δ) ∪ D) (diskBoundary 3)) :=
  φ.nonempty_plHomeo_affineBoxCut f hx hδ hcone dd hD hdd

/-- The sup-norm cube is the box of the identity chart. -/
example {S : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ} {δ : ℝ} :
    S ∩ (ContinuousAffineEquiv.refl ℝ (Fin 3 → ℝ)) ⁻¹'
        closedBall ((ContinuousAffineEquiv.refl ℝ (Fin 3 → ℝ)) x) δ = S ∩ closedBall x δ :=
  rfl

/-- Flat box charts exist for the empty complex and any nonzero height. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (p : Fin 3 → ℝ) :
    ∃ e, IsFlatBoxChart (⊥ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) ℓ p e :=
  exists_isFlatBoxChart (by simp [Geometry.SimplicialComplex.faces_bot]) hℓ
    (fun σ hσ => by simp [Geometry.SimplicialComplex.faces_bot] at hσ)

/-- The nested petals from the flat-box nested petals. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} (hKf : K₀.faces.Finite) (hℓ : ℓ ≠ 0)
    (h : PetalNestFlatBoxAt K₀ ℓ p δ) : PetalNestedAt K₀ ℓ p δ :=
  petalNestedAt_of_petalNestFlatBoxAt hKf hℓ h

/-- The flat-box nested petals hold once Alexander's theorem does. -/
example (hB : BallFilling 3) {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {δ : ℝ} : PetalNestFlatBoxAt K₀ ℓ p δ :=
  petalNestFlatBoxAt_of_ballFilling hB

/-- The cube boundary from the petal flat-box reduction. -/
example (h : AlexanderSaddlePetalFlatBoxReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddlePetalFlatBoxReduction h ⟨PLHomeo.refl _⟩

/-- The petal flat-box reduction from `StackPinchThinFilling`, the touching rim case and the
flat-box nested petals. -/
example (hS : StackPinchThinFilling) (hT : RimTouchFillingZero)
    (hN : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalNestFlatBoxAt K₀ ℓ p δ) : AlexanderSaddlePetalFlatBoxReduction :=
  ⟨rimDiskFillingZero_of_stackRunThinFilling (stackRunThinFilling_of_stackPinchThinFilling hS),
    hT, hN⟩

end FCT.Geometry.AlexanderTests
