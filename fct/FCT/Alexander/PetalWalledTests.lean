module

public import FCT.Alexander.PetalWalled

/-!
# Tests for walled pieces

Checks for `FCT.Alexander.PetalWalled`: chart independence of planar rims, walled cap families
from cap families and relaxed cap families, empty walled level data, the walled induction from
Alexander's theorem and from the blocked pieces, and the base pieces off the level of the vertex.
-/

open Set

namespace FCT.Geometry.AlexanderTests

/-- Two charts of a planar disk have the same rim. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {E : Set (Fin 3 → ℝ)} {r : ℝ}
    (hE : E ⊆ {x | ℓ x = r}) (Ψ Ψ' : PLHomeo E (closedDisk 2)) : chartRim Ψ = chartRim Ψ' :=
  chartRim_eq_of_level hℓ hE Ψ Ψ'

/-- The empty family is a walled cap family. -/
example (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (S : Set (Fin 3 → ℝ)) :
    IsWalledCapFamily ℓ H S ∅ :=
  ⟨finite_empty, fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _),
    fun _ h => absurd h (notMem_empty _), pairwise_empty _⟩

/-- Cap families and relaxed cap families are walled. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {H : Finset ℝ} {p : Fin 3 → ℝ}
    {S : Set (Fin 3 → ℝ)} {𝓔 𝓔' : Set (Set (Fin 3 → ℝ))} (h : IsCapFamily ℓ H S 𝓔)
    (h' : IsPetalCapFamily ℓ H p S 𝓔') :
    IsWalledCapFamily ℓ H S 𝓔 ∧ IsWalledCapFamily ℓ H S 𝓔' :=
  ⟨h.isWalledCapFamily, h'.isWalledCapFamily hℓ⟩

/-- A set missing the levels has empty walled level data. -/
example (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (h : ∀ r ∈ R, X ∩ {x | ℓ x = r} = ∅) : IsWalledLevelData X ∅ ℓ R ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _), fun _ h => absurd h (Finset.notMem_empty _),
    by simp, fun _ h => absurd h (Finset.notMem_empty _),
    fun _ h => absurd h (Finset.notMem_empty _), fun r hr => by rw [h r hr]; exact empty_subset _⟩

/-- The walled induction: every walled piece with walled level data bounds a ball, given the
blocked pieces; in particular given Alexander's theorem. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ a b : ℝ} {H R : Finset ℝ} {U W X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (hB : BallFilling 3) : ∃ B, IsPLBallFilling 3 X B :=
  exists_isPLBallFilling_of_walled hℓ (walledBlockedAt_of_ballFilling hB) hI hN

/-- With no curves left, a walled piece is blocked, so the blocked Prop alone fills it. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ a b : ℝ} {H R : Finset ℝ} {U W X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hbl : WalledBlockedAt K₀ ℓ p δ U W R)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅) :
    ∃ B, IsPLBallFilling 3 X B :=
  hbl H a b X 𝓔 ∅ hI hN (fun _ h => absurd h (Finset.notMem_empty _))
    fun _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)

/-- A PL circle in a level bounds a planar disk of the level with that rim. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {C : Set (Fin 3 → ℝ)}
    (φ : PLHomeo C (diskBoundary 2)) {r : ℝ} (hC : C ⊆ {x | ℓ x = r}) :
    ∃ D, C ⊆ D ∧ D ⊆ {x | ℓ x = r} ∧ ∃ Ψ : PLHomeo D (closedDisk 2), chartRim Ψ = C :=
  φ.exists_disk_of_level hℓ hC

/-- In a blocked walled piece, the innermost disk of a level with a curve contains a cap. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ a b : ℝ} {H R : Finset ℝ} {U W X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    {r : ℝ} (hr : r ∈ R) (hne : ∃ C ∈ N, C ⊆ {x | ℓ x = r})
    (hbl : ∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) :
    ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ ∃ C₀ ∈ N, ¬ E ⊆ C₀ := by
  obtain ⟨C₀, hC₀, -, -, -, -, -, E, hE, hEl, -, hEC⟩ :=
    hN.exists_innermost_cap hℓ hI.caps hr hne fun C hC => hbl C hC r hr
  exact ⟨E, hE, hEl, C₀, hC₀, hEC⟩

/-- A sphere missing the level of `p` has `thinPieceCount = 0`. -/
example {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hsub : ∀ E ∈ 𝓔, E ⊆ S) (h : S ∩ {x | ℓ x = ℓ p} = ∅) :
    thinPieceCount S 𝓔 ℓ p = 0 :=
  thinPieceCount_eq_zero_of_inter_level_eq_empty hsub h

end FCT.Geometry.AlexanderTests
