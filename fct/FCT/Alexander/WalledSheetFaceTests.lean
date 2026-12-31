module

public import FCT.Alexander.WalledSheetFace

/-!
# Tests for the sheet wall off the face levels

Checks for `FCT.Alexander.WalledSheetFace`: the new entry Props hold once Alexander's theorem does,
the walled saddle reduction with the sheet wall off the faces is equivalent to Alexander's theorem,
a walled piece for a wall is one for every larger wall, and the planar steps for the sheet wall
give those for the sheet wall off the faces.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open Set FCT.Geometry Filter Topology

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- The entry Prop with the sheet wall off the faces from Alexander's theorem. -/
example (hB : BallFilling 3) : PetalWalledBlockedOffAt K₀ ℓ p δ :=
  petalWalledBlockedOffAt_of_ballFilling hB

/-- The walled saddle reduction with the sheet wall off the faces is equivalent to Alexander's
theorem. -/
example : AlexanderSaddleWalledOffReduction ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_saddleWalledOffReduction, alexanderSaddleWalledOffReduction_of_ballFilling⟩

/-- Every walled piece is a walled piece for the wall `univ`. -/
example (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) :
    IsWalledPieceInput K₀ ℓ p δ H a b U univ R X 𝓔 :=
  hI.mono_wall (subset_univ W)

/-- The planar steps with the sheet wall give the walled steps with the sheet wall off the faces,
hence the blocked walled pieces for it. -/
example (hK₀f : K₀.faces.Finite) (hℓ : ℓ ≠ 0) (h : PetalWalledPlanarStepsInAt K₀ ℓ p δ) :
    PetalWalledBlockedOffAt K₀ ℓ p δ :=
  petalWalledBlockedOffAt_of_steps hK₀f hℓ (h.petalWalledPlanarStepsOffAt.petalWalledStepsOffAt hℓ)

/-- The complexes of the inner slabs for the wall `univ` serve every wall. -/
example (h : WalledSlabComplexAt ℓ univ R) : WalledSlabComplexAt ℓ W R :=
  h.mono_wall (subset_univ W)

end FCT.Geometry.AlexanderTests
