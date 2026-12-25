module

public import FCT.Alexander.WalledSlabFlat

/-!
# Tests for the flat moves with complexes near the level only

Checks for `FCT.Alexander.WalledSlabFlat`: the flat move with a global complex is a special case of
the one with a complex on one side; the one-sided complexes and the transverse ones pass to smaller
walls; and the walled steps with one-sided (or transverse) complexes give the blocked walled pieces
and Alexander's theorem.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open Set FCT.Geometry Filter Topology

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- A complex covering the whole piece covers it in the slab: the flat move with a complex on one
side applies with the hypotheses of `exists_walled_flatMove`, for the side `ℓ' = ℓ`. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)}
    (hE𝓔 : E ∈ 𝓔) {r : ℝ} (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r})
    (hisoE : ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ ⊆ {x | ℓ x = r} → Disjoint E E₂)
    (hisoN : ∀ C ∈ N, Disjoint E C) (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ y < ℓ x)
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
  exists_walled_flatMove_of_slab hℓ hK₀f hI hN hE𝓔 hr hEl hisoE hisoN (Or.inl rfl) hside
    (fun x hx => hx) hKf hη (fun x hx _ => hXK hx) hKv fun x hx hx' => by
      have h1 : 0 < ℓ x - r := sub_pos.2 hx'.1
      exact hKl x hx (by rw [abs_of_pos h1]; exact h1)
        (by rw [abs_of_pos h1]; linarith [hx'.2])

/-- The one-sided complexes for the wall `univ` serve every wall. -/
example (h : WalledLevelComplexAt ℓ univ R) : WalledLevelComplexAt ℓ W R :=
  h.mono_wall (subset_univ W)

/-- Transverse complexes of a locally planar set give the one-sided complexes and the complexes of
the inner slabs for every wall inside it. -/
example {X₀ : Set (Fin 3 → ℝ)} (hX₀ : IsLocallyPlanar X₀) (hW : W ⊆ X₀)
    (hT : WalledLevelTransverseAt ℓ X₀ R) (hS : WalledSlabTransverseAt ℓ X₀ R) :
    WalledLevelComplexAt ℓ W R ∧ WalledSlabComplexAt ℓ W R :=
  ⟨walledLevelComplexAt_of_transverse hX₀ hW hT, walledSlabComplexAt_of_transverse hX₀ hW hS⟩

/-- The walled steps with one-sided complexes give the blocked walled pieces with the sheet wall
off the faces. -/
example (hK₀f : K₀.faces.Finite) (hℓ : ℓ ≠ 0) (h : PetalWalledLevelStepsOffAt K₀ ℓ p δ) :
    PetalWalledBlockedOffAt K₀ ℓ p δ :=
  petalWalledBlockedOffAt_of_levelSteps hK₀f hℓ h

/-- Alexander's theorem from the walled saddle reductions with one-sided or transverse
complexes. -/
example (h : AlexanderSaddleWalledLevelReduction ∨ AlexanderSaddleWalledTransverseReduction) :
    BallFilling 3 :=
  h.elim ballFilling_three_of_saddleWalledLevelReduction
    ballFilling_three_of_saddleWalledTransverseReduction

end FCT.Geometry.AlexanderTests
