module

public import FCT.Alexander.ThinOffLevel
public import FCT.Alexander.SaddlePiece

/-!
# The relaxed petal induction at the saddle vertices

The bridge between the relaxed petal induction (`FCT.Alexander.PetalRelax`,
`FCT.Alexander.ThinOffLevel`) and the saddle reduction of `FCT.Alexander.SaddlePiece`. At local
extrema the thin piece is discharged (`alexanderThinPieceAt_of_localMax`,
`alexanderThinPieceAt_of_localMin`, `FCT.Alexander.ExtremalPiece`). At saddle vertices,
Alexander's theorem now follows from three Props, each for its own radius: the core
`ThinPieceCoreAt` of `FCT.Alexander.SaddlePiece`, the petal-free relaxed thin pieces whose caps
touch at `p` (`PetalThinTouchFreeAt`), and the blocked relaxed thin pieces (`PetalThinBlockedAt`).
The level-cap step `ThinPieceLevelCapStepAt` is not used.

* `IsPetalThinInput.mono`, `PetalThinTouchFreeAt.mono`, **`PetalThinBlockedAt.mono`**: the Props
  pass to smaller radii (the inductive hypothesis of the blocked Prop only concerns the fixed slab).
* **`petalThinFreeAt_of_petalFree_of_touchFree`**: a relaxed thin piece with pairwise disjoint caps
  is a thin piece of `AlexanderThinPieceAt`.
* **`AlexanderSaddleRelaxReduction`**, `alexanderThinOffLevelCase_of_saddleRelaxReduction`,
  **`ballFilling_three_of_saddleRelaxReduction`**, `alexanderSaddleRelaxReduction_iff`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ δ' : ℝ}

/-- A relaxed thin-piece input for a radius is one for every larger radius. -/
theorem IsPetalThinInput.mono {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hI : IsPetalThinInput K₀ ℓ p δ' H a b c d S 𝓔) (h : δ' ≤ δ) :
    IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 :=
  { hI with le_a := by linarith [hI.le_a], b_le := by linarith [hI.b_le] }

/-- **The petal-free relaxed thin pieces with touching caps**: petal-free relaxed thin pieces in
which two caps meet (necessarily in `p`, both at the level of `p`). -/
def PetalThinTouchFreeAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔, IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 → ¬ 𝓔.PairwiseDisjoint id →
    petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0 → ∃ B, IsPLBallFilling 3 S B

theorem PetalThinTouchFreeAt.mono (hf : PetalThinTouchFreeAt K₀ ℓ p δ) (h : δ' ≤ δ) :
    PetalThinTouchFreeAt K₀ ℓ p δ' :=
  fun H a b c d S 𝓔 hI hnd hpet => hf H a b c d S 𝓔 (hI.mono h) hnd hpet

/-- The blocked Prop for a radius gives it for any smaller radius. -/
theorem PetalThinBlockedAt.mono (hs : PetalThinBlockedAt K₀ ℓ p δ) (h : δ' ≤ δ) :
    PetalThinBlockedAt K₀ ℓ p δ' :=
  fun H a b c d S 𝓔 L P hI hD hP hcap hfr ih => hs H a b c d S 𝓔 L P (hI.mono h) hD hP hcap hfr
    fun H' c' d' S' 𝓔' L' P' hI' hD' hlt =>
      ih H' c' d' S' 𝓔' L' P' { hI' with le_a := hI.le_a, b_le := hI.b_le } hD' hlt

/-- **The petal-free relaxed thin pieces** from the petal-free thin pieces and those with touching
caps: a relaxed cap family with pairwise disjoint caps is a cap family. -/
theorem petalThinFreeAt_of_petalFree_of_touchFree (hf : ThinPiecePetalFreeAt K₀ ℓ p δ)
    (ht : PetalThinTouchFreeAt K₀ ℓ p δ) : PetalThinFreeAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 hI hpet
  by_cases hd : 𝓔.PairwiseDisjoint id
  · exact hf H a b c d S 𝓔 ⟨hI.heights, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hI.c_lt,
      hI.lt_d, hI.off, hI.sphere, hI.slab, ⟨hI.caps.finite, hI.caps.subset, hI.caps.level,
      hI.caps.disk, hd⟩, hI.cover⟩ hpet
  · exact ht H a b c d S 𝓔 hI hd hpet

/-- **At one vertex, from the three relaxed Props**, each for its own radius, to the thin pieces
without caps at the vertex level. -/
theorem exists_alexanderThinOffLevelAt_of_relax (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0) (hpK : p ∈ K₀.vertices)
    (hfree : ∃ δ > 0, ThinPiecePetalFreeAt K₀ ℓ p δ)
    (htouch : ∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ)
    (hblock : ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ) :
    ∃ δ > 0, AlexanderThinOffLevelAt K₀ ℓ p δ := by
  obtain ⟨δ₁, hδ₁, hf⟩ := hfree
  obtain ⟨δ₂, hδ₂, ht⟩ := htouch
  obtain ⟨δ₃, hδ₃, hb⟩ := hblock
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃,
    alexanderThinOffLevelAt_of_petalThin hKf hK₀ hℓ hpK ?_ (hb.mono (min_le_right _ _))⟩
  exact petalThinFreeAt_of_petalFree_of_touchFree
    (hf.mono ((min_le_left _ _).trans (min_le_left _ _)))
    (ht.mono ((min_le_left _ _).trans (min_le_right _ _)))

/-- **The relaxed reduction at the saddle vertices**: at every vertex with a neighbour below and a
neighbour above, the core of the thin piece (`ThinPieceCoreAt`), the petal-free relaxed thin pieces
with touching caps and the blocked relaxed thin pieces bound balls, each for some radius. -/
def AlexanderSaddleRelaxReduction : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
      (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
      (∃ δ > 0, ThinPieceCoreAt K₀ ℓ p δ) ∧ (∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ) ∧
        ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ

/-- **The thin pieces without caps at the vertex level from the relaxed saddle reduction**: local
extrema are unconditional, saddles go through `exists_thinPiecePetalFreeAt_of_core` and the
relaxed petal induction. -/
theorem alexanderThinOffLevelCase_of_saddleRelaxReduction (h : AlexanderSaddleRelaxReduction) :
    AlexanderThinOffLevelCase := by
  intro K₀ hK₀f hK₀ ℓ hℓ hinj p hp
  have hoff : ∀ {δ}, AlexanderThinPieceAt K₀ ℓ p δ → AlexanderThinOffLevelAt K₀ ℓ p δ :=
    alexanderThinOffLevelAt_of_thinPieceAt
  by_cases hmax : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < ℓ p
  · obtain ⟨δ, hδ, hT⟩ := alexanderThinPieceAt_of_localMax hK₀f hK₀ hℓ hp hmax
    exact ⟨δ, hδ, hoff hT⟩
  by_cases hmin : ∀ σ ∈ K₀.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ p < ℓ v
  · obtain ⟨δ, hδ, hT⟩ := alexanderThinPieceAt_of_localMin hK₀f hK₀ hℓ hp hmin
    exact ⟨δ, hδ, hoff hT⟩
  push Not at hmax hmin
  obtain ⟨σ, hσ, hpσ, v, hv, hvp, hle⟩ := hmax
  obtain ⟨τ, hτ, hpτ, w, hw, hwp, hle'⟩ := hmin
  have hvK : v ∈ K₀.vertices := K₀.down_closed hσ (Finset.singleton_subset_iff.2 hv) (by simp)
  have hwK : w ∈ K₀.vertices := K₀.down_closed hτ (Finset.singleton_subset_iff.2 hw) (by simp)
  have hv' : ℓ p < ℓ v := lt_of_le_of_ne hle fun he => hvp (hinj hvK hp he.symm)
  have hw' : ℓ w < ℓ p := lt_of_le_of_ne hle' fun he => hwp (hinj hwK hp he)
  obtain ⟨hcore, htouch, hblock⟩ :=
    h K₀ hK₀f hK₀ ℓ hℓ hinj p hp ⟨τ, hτ, hpτ, w, hw, hw'⟩ ⟨σ, hσ, hpσ, v, hv, hv'⟩
  exact exists_alexanderThinOffLevelAt_of_relax hK₀f hK₀ hℓ hp
    (exists_thinPiecePetalFreeAt_of_core hK₀f hK₀ hℓ hinj hp hcore) htouch hblock

/-- **Alexander's theorem from the relaxed reduction at the saddle vertices.** -/
theorem ballFilling_three_of_saddleRelaxReduction (h : AlexanderSaddleRelaxReduction) :
    BallFilling 3 :=
  ballFilling_three_of_thinOffLevelCase (alexanderThinOffLevelCase_of_saddleRelaxReduction h)

/-- The relaxed reduction at the saddle vertices is equivalent to Alexander's theorem. -/
theorem alexanderSaddleRelaxReduction_iff : AlexanderSaddleRelaxReduction ↔ BallFilling 3 := by
  refine ⟨ballFilling_three_of_saddleRelaxReduction, fun hB K₀ _ _ ℓ _ _ p _ _ _ => ?_⟩
  exact ⟨⟨1, one_pos, fun _ _ _ _ _ S _ hI _ _ _ => hB hI.sphere⟩,
    ⟨1, one_pos, fun _ _ _ _ _ S _ hI _ _ => hB hI.sphere⟩,
    ⟨1, one_pos, fun _ _ _ _ _ S _ _ _ hI _ _ _ _ _ => hB hI.sphere⟩⟩

end FCT.Geometry
