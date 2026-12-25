module

public import FCT.Alexander.WalledSheet

/-!
# Tests for the sheet wall of the walled induction

Checks for `FCT.Alexander.WalledSheet`: the original walled pieces are recovered from pieces with
the box `univ` and a larger wall; with the box `univ` a piece lies in its wall off its caps; the new
entry Props hold once Alexander's theorem does, and the walled saddle reduction with the sheet wall
gives Alexander's theorem back.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open Set FCT.Geometry Filter Topology

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- A walled piece for the box `univ` and the wall `W` is one for any box and the wall `W`. -/
example (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔) :
    IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 :=
  hI.of_cover fun _ hx => (hI.subset_wall_of_univ hx).elim (fun h => Or.inl (Or.inr h)) Or.inr

/-- A walled piece is a walled piece for the box `univ` and the wall `X`. -/
example (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) :
    IsWalledPieceInput K₀ ℓ p δ H a b univ X R X 𝓔 :=
  hI.of_cover fun _ hx => Or.inl (Or.inr hx)

/-- The entry Prop with the sheet wall from Alexander's theorem. -/
example (hB : BallFilling 3) : PetalWalledBlockedInAt K₀ ℓ p δ :=
  petalWalledBlockedInAt_of_ballFilling hB

/-- The walled saddle reduction with the sheet wall is equivalent to Alexander's theorem. -/
example : AlexanderSaddleWalledInReduction ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_saddleWalledInReduction, alexanderSaddleWalledInReduction_of_ballFilling⟩

end FCT.Geometry.AlexanderTests
