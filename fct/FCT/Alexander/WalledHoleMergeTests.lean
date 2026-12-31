module

public import FCT.Alexander.WalledHoleMerge

/-!
# Tests for hole compressions followed by merges

Checks for `FCT.Alexander.WalledHoleMerge`: the contact fields of a cap merge are a merge
contact; hole merge data give a lexicographic reduction, so the narrowed steps for pieces with
curves give `WalledCurveStepAt`; and `WalledBlockedAt` is recovered from the steps without hole
disks, with the base pieces and the steps for pieces with curves from Alexander's theorem.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open FCT.Geometry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- The contact of a cap merge is a merge contact, and a merge contact recovers the merge. -/
example {H : Finset ℝ} {S E₁ E₂ : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hm : IsCapMerge ℓ H S 𝓔 E₁ E₂) : IsCapMerge ℓ H S 𝓔 E₁ E₂ :=
  (show IsMergeContact E₁ E₂ from ⟨hm.preconnected, hm.nontrivial, hm.ne_left, hm.ne_right⟩)
    |>.isCapMerge hm.family hm.mem_left hm.mem_right hm.ne

/-- Hole merge data of a piece with curves give its lexicographic reduction, so the fourth step
of `WalledCurveStepAt` holds. -/
example (hℓ : ℓ ≠ 0) {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (h : WalledHoleMergeData ℓ R X 𝓔 N) :
    WalledRegionData ℓ R X 𝓔 N ∨ WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 N ∨
      WalledLexReduction K₀ ℓ p δ a b U W R X 𝓔 N :=
  Or.inr (Or.inr (Or.inr (h.walledLexReduction hℓ hI hN)))

/-- The narrowed steps give `WalledCurveStepAt`. -/
example (hℓ : ℓ ≠ 0) (h : WalledCurveHoleStepAt K₀ ℓ p δ U W R) :
    WalledCurveStepAt K₀ ℓ p δ U W R :=
  h.walledCurveStepAt hℓ

/-- **`WalledBlockedAt` without hole disks** (`walledBlockedAt_of_holeMerge_steps`), with the
steps for pieces without curves as a hypothesis. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hB : BallFilling 3)
    (hnc : WalledNoCurveStepAt K₀ ℓ p δ U W R) : WalledBlockedAt K₀ ℓ p δ U W R :=
  walledBlockedAt_of_holeMerge_steps hℓ hK₀f
    (fun H a b X 𝓔 N hI _ _ _ => Or.inr (Or.inr (Or.inr fun _ => by
      obtain ⟨φ⟩ := hI.sphere
      exact hB ⟨φ⟩)))
    hnc (fun H a b X 𝓔 hI _ _ _ => by
      obtain ⟨φ⟩ := hI.sphere
      exact hB ⟨φ⟩)

/-- Every walled piece without curves bounds a ball, given the steps for such pieces and the base
pieces (`exists_isPLBallFilling_of_walled_noCurve_steps`). -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hnc : WalledNoCurveStepAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R ∅) : ∃ B, IsPLBallFilling 3 X B :=
  exists_isPLBallFilling_of_walled_noCurve_steps hℓ hK₀f hnc hbase hI hN

end FCT.Geometry.AlexanderTests
