module

public import FCT.Geometry.CommonSubdivision

/-!
# Homeomorphisms of realisations from linear embeddings with one image

Let `P` and `Q` be finite posets and `φ : (P → ℝ) → V`, `ψ : (Q → ℝ) → V` continuous linear maps
into a finite-dimensional space that are injective on barycentric coordinates and have the same
image there.  Then `ψ⁻¹ ∘ φ` is a homeomorphism `|Δ P| ≅ |Δ Q|` that is bi-PL in ambient
barycentric coordinates (`OrdReal.linearHomeo`).  Continuity of `ψ⁻¹` holds because `ψ` is a
closed embedding of the compact realisation, and piecewise linearity because the inverse of an
injective PL map of a compact polyhedron is PL (Tau Ceti
`isPiecewiseAffineOn_image_of_leftInvOn`, through `isPLHomeo_of_isPLOnCells`).

This is the comparison step of the affine lift through a closed 1-truss layer (Wei,
`lift_affine`, statement only): there `φ` and `ψ` are the embeddings by base weight and fibre
height, and the images are computed fibrewise.  Cell-carrying is then a question about images of
dual cells: `H x = y` exactly when `ψ (coords y) = φ (coords x)` (`OrdReal.linearHomeo_eq_iff`).

## Main declarations

* `OrdReal.linearHomeo φ ψ hφ hψ him : |Δ P| ≃ₜ |Δ Q|`, with
  `OrdReal.linearHomeo_spec` (`ψ (coords (H x)) = φ (coords x)`), `OrdReal.linearHomeo_eq_iff`
  and **`OrdReal.isPLHomeo_linearHomeo`**.
* `OrdReal.carriesCells_linearHomeo`: a cell criterion in terms of the two embeddings.

Only `TauCeti` is imported (with the sibling `FCT.Geometry.CommonSubdivision`): this file is
written to move to Tau Ceti unchanged.
-/

@[expose] public section

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry.OrdReal

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q] [Fintype P] [Fintype Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (φ : (P → ℝ) →L[ℝ] V) (ψ : (Q → ℝ) →L[ℝ] V)

omit [Fintype P] in
lemma continuous_coords : Continuous (coords : OrdReal P → P → ℝ) :=
  AbstractSimplicialComplex.continuous_realization_coe _

/-- A continuous map injective on the compact realisation of a finite poset is a closed
embedding. -/
lemma isClosedEmbedding_comp_coords (hψ : Function.Injective (ψ ∘ coords)) :
    IsClosedEmbedding (ψ ∘ coords : OrdReal Q → V) :=
  (ψ.continuous.comp continuous_coords).isClosedEmbedding hψ

variable {φ ψ}

/-- The point of `|Δ Q|` with the same image as a point of `|Δ P|`. -/
noncomputable def linearHomeoFun (him : range (φ ∘ coords) = range (ψ ∘ coords))
    (x : OrdReal P) : OrdReal Q :=
  (show φ (coords x) ∈ range (ψ ∘ coords) from him ▸ mem_range_self x).choose

omit [Fintype P] [Fintype Q] in
lemma linearHomeoFun_spec (him : range (φ ∘ coords) = range (ψ ∘ coords)) (x : OrdReal P) :
    ψ (coords (linearHomeoFun him x)) = φ (coords x) :=
  (show φ (coords x) ∈ range (ψ ∘ coords) from him ▸ mem_range_self x).choose_spec

/-- **The homeomorphism `ψ⁻¹ ∘ φ`** of realisations, for continuous linear maps injective on
barycentric coordinates with one image. -/
noncomputable def linearHomeo (hφ : Function.Injective (φ ∘ coords))
    (hψ : Function.Injective (ψ ∘ coords)) (him : range (φ ∘ coords) = range (ψ ∘ coords)) :
    OrdReal P ≃ₜ OrdReal Q :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (linearHomeoFun him)
      ⟨fun x x' h => hφ (by
          change φ (coords x) = φ (coords x')
          rw [← linearHomeoFun_spec him x, ← linearHomeoFun_spec him x', h]),
        fun y => by
          obtain ⟨x, hx⟩ : ψ (coords y) ∈ range (φ ∘ coords) := him ▸ mem_range_self y
          exact ⟨x, hψ ((linearHomeoFun_spec him x).trans hx)⟩⟩)
    ((isClosedEmbedding_comp_coords ψ hψ).isEmbedding.continuous_iff.2 (by
      change Continuous fun x => ψ (coords (linearHomeoFun him x))
      simp only [linearHomeoFun_spec]
      exact φ.continuous.comp continuous_coords))

variable (hφ : Function.Injective (φ ∘ coords)) (hψ : Function.Injective (ψ ∘ coords))
  (him : range (φ ∘ coords) = range (ψ ∘ coords))

lemma linearHomeo_spec (x : OrdReal P) : ψ (coords (linearHomeo hφ hψ him x)) = φ (coords x) :=
  linearHomeoFun_spec him x

/-- `H x = y` exactly when `x` and `y` have one image. -/
lemma linearHomeo_eq_iff {x : OrdReal P} {y : OrdReal Q} :
    linearHomeo hφ hψ him x = y ↔ ψ (coords y) = φ (coords x) :=
  ⟨fun h => h ▸ linearHomeo_spec hφ hψ him x,
    fun h => hψ ((linearHomeo_spec hφ hψ him x).trans h.symm)⟩

/-- **`ψ⁻¹ ∘ φ` is bi-PL.** -/
theorem isPLHomeo_linearHomeo [FiniteDimensional ℝ V] : IsPLHomeo (linearHomeo hφ hψ him) := by
  classical
  refine isPLHomeo_of_isPLOnCells _ ?_
  -- A left inverse of `ψ` on the coordinate polyhedron of `Δ Q`.
  let g : V → Q → ℝ := Function.extend (ψ ∘ coords) coords 0
  have hg (y : OrdReal Q) : g (ψ (coords y)) = coords y := hψ.extend_apply _ _ y
  have hsp : (coordComplex Q).space = range coords := space_coordComplex Q
  have hleft : LeftInvOn g ψ (coordComplex Q).space := by
    rw [hsp]
    rintro _ ⟨y, rfl⟩
    exact hg y
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn
    (finite_faces_coordComplex Q)
    (TauCeti.isPLOn_continuousAffineMap ψ.toContinuousAffineMap _) hleft
  refine ⟨g ∘ φ, hpa.isPLOn.comp
    (TauCeti.isPLOn_continuousAffineMap φ.toContinuousAffineMap _) ?_, fun x _ => ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    refine ⟨coords (linearHomeo hφ hψ him x), hsp ▸ mem_range_self _, ?_⟩
    exact linearHomeo_spec hφ hψ him x
  · change g (φ (coords x)) = _
    rw [← linearHomeo_spec hφ hψ him x, hg]

/-- **Cell criterion.**  If every pair of points with one image has least vertices related by
`f`, then `ψ⁻¹ ∘ φ` carries cells along `f`. -/
lemma carriesCells_linearHomeo {f : P → Q}
    (hf : ∀ (x : OrdReal P) (y : OrdReal Q), ψ (coords y) = φ (coords x) →
      leastVertex y = f (leastVertex x)) :
    CarriesCells f (linearHomeo hφ hψ him) :=
  fun x => hf x _ (linearHomeo_spec hφ hψ him x)

end FCT.Geometry.OrdReal
