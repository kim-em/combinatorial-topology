module

public import FCT.Alexander.WalledLevelCover

/-!
# Tests for strip complexes, sheet selection and covering complexes

Checks for `FCT.Alexander.StripComplex`, `FCT.Alexander.SheetSelect` and
`FCT.Alexander.WalledLevelCover`: a concrete strip and its complex without vertices in the band;
covering complexes give transverse ones and Alexander's theorem; the two outer sides of the face
levels need no hypothesis beyond the thin piece.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open Set FCT.Geometry Metric

/-- The unit square of the plane `x 2 = 0` is a strip of the slab `0 ≤ x 0 ≤ 1`. -/
example : IsSlabStrip (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) 0 1 ![0, 0, 0] ![0, 1, 0]
    ![1, 1, 0] ![1, 0, 0] :=
  ⟨by simp, by simp, by simp, by simp, fun h => by simpa using congrFun h 1,
    ⟨1, one_pos, by ext i; fin_cases i <;> simp⟩⟩

/-- One strip is triangulated without vertices in the band `[1/4, 3/4]`. -/
example : ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
    K.space = convexHull ℝ ({![0, 0, 0], ![0, 1, 0], ![1, 1, 0], ![1, 0, 0]} :
      Set (Fin 3 → ℝ)) ∧
    (∀ v ∈ K.vertices, v 0 ∉ Icc (1 / 4 : ℝ) (3 / 4)) ∧ ∀ s ∈ K.faces, s.card ≤ 3 := by
  classical
  obtain ⟨K, hKf, hK, hKv, hKd⟩ := exists_simplicialComplex_of_slabStrips_band
    (ℓ := (LinearMap.proj 0 : (Fin 3 → ℝ) →ₗ[ℝ] ℝ)) (ι := Unit) (t₁ := 0) (t₂ := 1)
    (s₁ := 1 / 4) (s₂ := 3 / 4) (by norm_num) (by norm_num) (by norm_num)
    (a := fun _ => ![0, 0, 0]) (b := fun _ => ![0, 1, 0]) (c := fun _ => ![1, 1, 0])
    (d := fun _ => ![1, 0, 0])
    (fun _ => ⟨by simp, by simp, by simp, by simp, fun h => by simpa using congrFun h 1,
      ⟨1, one_pos, by ext i; fin_cases i <;> simp⟩⟩)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
  exact ⟨K, hKf, by rw [hK, iUnion_const], fun v hv => by simpa using hKv v hv, hKd⟩

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {X₀ : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- A PL sphere covered near the levels has transverse complexes there. -/
example (hX₀ : Nonempty (PLHomeo X₀ (diskBoundary 3))) (h : WalledLevelCoverAt ℓ X₀ R) :
    WalledLevelTransverseAt ℓ X₀ R :=
  walledLevelTransverseAt_of_cover (isLocallyPlanar_of_homeomorph_diskBoundary hX₀.some.homeo)
    hX₀.some.isPolyhedralSet_of_diskBoundary.2.isClosed h

/-- The same for the inner slabs. -/
example (hX₀ : Nonempty (PLHomeo X₀ (diskBoundary 3))) (h : WalledSlabCoverAt ℓ X₀ R) :
    WalledSlabTransverseAt ℓ X₀ R :=
  walledSlabTransverseAt_of_cover (isLocallyPlanar_of_homeomorph_diskBoundary hX₀.some.homeo)
    hX₀.some.isPolyhedralSet_of_diskBoundary.2.isClosed h

/-- A complex of dimension at most two containing a PL sphere on an open slab is cut down to one
agreeing with it there, without new vertices. -/
example (hX₀ : Nonempty (PLHomeo X₀ (diskBoundary 3)))
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 3) {s₁ s₂ : ℝ}
    (hcov : X₀ ∩ {x | ℓ x ∈ Ioo s₁ s₂} ⊆ K.space) :
    ∃ K' : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K'.faces.Finite ∧
      K'.vertices ⊆ K.vertices ∧
      K'.space ∩ {x | ℓ x ∈ Ioo s₁ s₂} = X₀ ∩ {x | ℓ x ∈ Ioo s₁ s₂} :=
  exists_inter_eq_of_cover (isLocallyPlanar_of_homeomorph_diskBoundary hX₀.some.homeo)
    hX₀.some.isPolyhedralSet_of_diskBoundary.2.isClosed hKf hdim hcov

/-- Alexander's theorem from the walled saddle reduction with covering complexes. -/
example (h : AlexanderSaddleWalledCoverReduction) : BallFilling 3 :=
  ballFilling_three_of_saddleWalledCoverReduction h

/-- The covering reduction follows from Alexander's theorem through the transverse one: the steps
with covering complexes give those with transverse complexes. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {δ : ℝ}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (h : PetalWalledCoverStepsOffAt K₀ ℓ p δ) : PetalWalledTransverseStepsOffAt K₀ ℓ p δ :=
  h.petalWalledTransverseStepsOffAt hK₀f hK₀

end FCT.Geometry.AlexanderTests
