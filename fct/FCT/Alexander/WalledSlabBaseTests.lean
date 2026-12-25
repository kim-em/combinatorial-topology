module

public import FCT.Alexander.WalledSlabBase

/-!
# Tests for holes meeting the piece in their rims and the localized base pieces

Checks for `FCT.Alexander.WalledHoleRim` and `FCT.Alexander.WalledSlabBase`: rim points of a disk
are limits of points off the rim; the planar cases give the case analyses and `WalledBlockedAt`
with base pieces from Alexander's theorem; without levels the slab complexes are vacuous; an empty
height off the vertex heights can be added to a walled piece; the outer and inner base pieces and
the localized base pieces with box `univ`; the planar steps give the steps with the sheet wall.
-/

@[expose] public section

namespace FCT.Geometry.AlexanderTests

open Set FCT.Geometry Metric

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- Every ball around a point of a disk contains points of the disk off its rim. -/
example {D : Set (Fin 3 → ℝ)} (Ψ : PLHomeo D (closedDisk 2)) {x : Fin 3 → ℝ} (hx : x ∈ D) :
    ∃ y ∈ D, y ∉ chartRim Ψ ∧ y ∈ ball x 1 :=
  exists_mem_ball_sdiff_chartRim Ψ hx one_pos

/-- A disk at a level meeting a piece only in its rim meets its caps in rims. -/
example (hℓ : ℓ ≠ 0) {H : Finset ℝ} {X D : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hf : IsWalledCapFamily ℓ H X 𝓔) (Ψ : PLHomeo D (closedDisk 2)) {r : ℝ}
    (hD : D ⊆ {x | ℓ x = r}) (hDX : D ∩ X ⊆ chartRim Ψ) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (Ψ' : PLHomeo E (closedDisk 2)) : D ∩ E ⊆ chartRim Ψ ∧ chartRim Ψ ∩ E ⊆ chartRim Ψ' :=
  ⟨(hf.hole_of_inter_subset hℓ Ψ hD hDX).1 E hE, (hf.hole_of_inter_subset hℓ Ψ hD hDX).2 E hE Ψ'⟩

/-- **`WalledBlockedAt` from the planar cases** and the complexes of the flat moves, with the base
pieces from Alexander's theorem. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hB : BallFilling 3)
    (hK : WalledIsolatedCapComplexAt K₀ ℓ p δ U W R)
    (hstep : WalledInnermostPlanarAt K₀ ℓ p δ U W R) (hnc : WalledNoCurvePlanarAt K₀ ℓ p δ U W R) :
    WalledBlockedAt K₀ ℓ p δ U W R :=
  walledBlockedAt_of_planar hℓ hK₀f hK hstep hnc fun _ _ _ _ _ hI _ _ _ => hB hI.sphere

/-- Without levels, the slab complexes are vacuous. -/
example : WalledSlabComplexAt ℓ W ∅ := fun r₁ hr₁ => by simp at hr₁

/-- An empty height off the vertex heights is added to the heights and levels of a walled piece
without curves. -/
example {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    {c : ℝ} (hc : ∀ v ∈ K₀.vertices, ℓ v ≠ c) (hXc : X ∩ {x | ℓ x = c} = ∅) :
    IsWalledLevelData X 𝓔 ℓ (insert c R) ∅ :=
  (hI.insert_level hN hc hXc).2

/-- **An outer piece with pairwise disjoint caps** above a level of `R` above `p`, with the wall in
`K₀.space`, bounds a ball, with no induction hypothesis. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ K₀.space R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R ∅) (hd : 𝓔.PairwiseDisjoint id) {r₀ : ℝ} (hr₀ : r₀ ∈ R)
    (hpr : ℓ p < r₀) (hX : ∀ r ∈ R, X ⊆ {x | r ≤ ℓ x}) : ∃ B, IsPLBallFilling 3 X B :=
  hI.exists_isPLBallFilling_of_above hℓ hK₀f hK₀ hN (.disjoint hI.caps hd)
    (fun _ hx => Or.inl hx) hr₀ hpr hX

/-- The localized base pieces with box `univ` and wall `K₀.space`, from merge chains and slab
complexes. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hlo : ∃ r ∈ R, r < ℓ p) (hhi : ∃ r ∈ R, ℓ p < r)
    (hch : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ K₀.space R X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ R ∅ →
      (∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ h ∈ H, IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = h}})
    (hcx : WalledSlabComplexAt ℓ K₀.space R) : WalledSlabBaseAt K₀ ℓ p δ univ K₀.space R :=
  walledSlabBaseAt_of_mergeChain hℓ hK₀f hK₀ (fun _ hx => Or.inl hx) hlo hhi hch hcx

/-- The planar steps give the steps with the sheet wall, hence the blocked walled pieces. -/
example (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite) (h : PetalWalledPlanarStepsInAt K₀ ℓ p δ) :
    PetalWalledBlockedInAt K₀ ℓ p δ :=
  petalWalledBlockedInAt_of_steps hK₀f hℓ (h.petalWalledStepsInAt hℓ)

end FCT.Geometry.AlexanderTests
