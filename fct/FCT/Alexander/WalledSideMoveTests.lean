module

public import FCT.Alexander.WalledSideMove

/-!
# Tests for one-sided caps of walled pieces

Checks for `FCT.Alexander.WalledSideMove`: a connected set of a closed half-space in its boundary
plane lies in that plane; the walled flat move of `FCT.Alexander.WalledFlatMove` is the special
case of `exists_walled_flatMove_of_side` with isolated caps; and level data without curves stay
without curves when curves inside a cap are dropped.
-/

open Set Filter Topology

namespace FCT.Geometry.AlexanderTests

/-- The closed upper half-space leaves its boundary plane upwards, so a preconnected subset of the
half-space at height zero meeting the plane lies in it. -/
example {T : Set (Fin 3 → ℝ)} (hT : IsPreconnected T) (hTX : T ⊆ {x | 0 ≤ x 0})
    (hTl : ∀ x ∈ T, heightZero x = 0) (hne : (T ∩ {x | x 0 = 0}).Nonempty) :
    T ⊆ {x | x 0 = 0} := by
  refine subset_of_side_of_level (X := {x | 0 ≤ x 0}) (ℓ' := heightZero) (c := 0)
    (isClosed_eq (continuous_apply 0) continuous_const) (fun y hy => ?_) hT hTX hTl
    (fun y hy => by simpa [heightZero_apply] using hy) hne
  refine Filter.Eventually.of_forall fun x hx hxE => ?_
  have hy0 : y 0 = 0 := hy
  have hx0 : 0 ≤ x 0 := hx
  have hx0' : x 0 ≠ 0 := hxE
  simp only [heightZero_apply, hy0]
  exact lt_of_le_of_ne hx0 (Ne.symm hx0')

/-- The walled flat move with isolated caps (`exists_walled_flatMove`) follows from the move
without the isolation hypotheses. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ}
    (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r})
    (_hisoE : ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ ⊆ {x | ℓ x = r} → Disjoint E E₂)
    (_hisoN : ∀ C ∈ N, Disjoint E C) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ'or : ℓ' = ℓ ∨ ℓ' = -ℓ)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x)
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hXK : X ⊆ K.space ∪ ⋃₀ 𝓔) {η : ℝ} (hη : 0 < η)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x) :
    ∃ (r' : ℝ) (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ)))
      (N' : Finset (Set (Fin 3 → ℝ))),
      0 < |r' - r| ∧ |r' - r| < η ∧ r' ∉ H ∧ X' ⊆ X ∪ {x | ℓ x = r'} ∧
      IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
      IsWalledLevelData X' 𝓔' ℓ R N' ∧ N' ⊆ N ∧
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) :=
  exists_walled_flatMove_of_side hℓ hK₀f hI hN hE𝓔 hr hEl hℓ'or hside hKf hXK hη hKv hKl

open scoped Classical in
/-- Dropping the curves inside a cap from level data without curves gives level data without
curves. -/
example {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {R : Finset ℝ} (hN : IsWalledLevelData X 𝓔 ℓ R ∅) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔)
    {r : ℝ} (hEl : E ⊆ {x | ℓ x = r}) :
    IsWalledLevelData X 𝓔 ℓ R ((∅ : Finset (Set (Fin 3 → ℝ))).filter fun C => Disjoint E C) :=
  hN.filter_disjoint hE𝓔 hEl fun C hC => absurd hC (Finset.notMem_empty C)

end FCT.Geometry.AlexanderTests
