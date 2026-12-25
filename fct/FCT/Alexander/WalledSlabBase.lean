module

public import FCT.Alexander.WalledHoleRim
public import FCT.Alexander.WalledChainLevels
public import FCT.Alexander.WalledSheet

/-!
# The localized base pieces of the walled induction with box `univ`

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the base
pieces of the inner induction of the blocked walled pieces (`WalledSlabBaseAt`,
`FCT.Alexander.WalledHole`; W3 brief §45c finding 1, §47b, §47c finding 4). With the box `univ`
(`FCT.Alexander.WalledSheet`) a walled piece lies in its wall off its caps
(`IsWalledPieceInput.subset_wall_of_univ`).

* **Extra empty levels** (`IsWalledPieceInput.insert_level`): a height that is no vertex height
  and at which the piece is empty can be added to `H` and `R`.
* **The outer base pieces need no outer induction hypothesis**
  (`IsWalledPieceInput.exists_isPLBallFilling_of_above`, `..._of_below`; W3 brief §47b). A walled
  piece without curves above all levels of `R`, whose wall lies in `K₀.space` or below some level
  of `R`, and whose caps form a merge chain, bounds a ball: merged to pairwise disjoint caps, it
  lies in `[r₀, c]` for a level `r₀ ∈ R` above `p` and a height `c` above the piece and below `b`
  that is no vertex height; there `K₀` itself has no vertex in the open slab (`unique`) or on the
  end levels (`heights`), is locally planar (a PL sphere), and covers the piece off its caps (the
  wall points off `K₀.space` lie at the level `r₀`, in the caps), so the closed-slab theorem
  (`IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab`) applies. Below all levels the same.
* **The inner base pieces** (`IsWalledPieceInput.exists_isPLBallFilling_of_inner`): between two
  consecutive levels of `R`, a piece-independent complex without vertices in the closed slab,
  locally planar in the open slab and containing the wall there (`WalledSlabComplexAt`) covers the
  piece off its caps, and the closed-slab theorem for merge chains applies.
* **The localized base pieces** (`walledSlabBaseAt_of_mergeChain`): `WalledSlabBaseAt` with box
  `univ` from the slab complexes and merge chains of the caps at each height of the localized pieces
  (combined by `isMergeChain_of_levels`), and for the sheet wall of the entry
  (`walledSlabBaseAt_sheetWall`).
* **The planar steps with the sheet wall** (`PetalWalledPlanarStepsInAt`,
  `PetalWalledPlanarStepsInAt.petalWalledStepsInAt`): `PetalWalledStepsInAt` from the complexes of
  the flat moves, the planar cases of `FCT.Alexander.WalledHoleRim` and the localized base pieces.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

section Base

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **An extra empty level.** A height `c` that is no vertex height of `K₀` and at which the piece
is empty can be added to the heights and to the levels of a walled piece without curves. -/
theorem IsWalledPieceInput.insert_level (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R ∅) {c : ℝ} (hc : ∀ v ∈ K₀.vertices, ℓ v ≠ c)
    (hXc : X ∩ {x | ℓ x = c} = ∅) :
    IsWalledPieceInput K₀ ℓ p δ (insert c H) a b U W (insert c R) X 𝓔 ∧
      IsWalledLevelData X 𝓔 ℓ (insert c R) ∅ := by
  classical
  refine ⟨⟨fun h hh hne v hv => ?_, Finset.insert_subset_insert c hI.levels, hI.le_a, hI.b_le,
    hI.a_lt, hI.lt_b, hI.unique, hI.sphere, hI.slab,
    hI.caps.mono_heights (Finset.subset_insert c H), hI.cover⟩,
    ⟨hN.circle, fun C hC => absurd hC (Finset.notMem_empty C), hN.pairwiseDisjoint, hN.subset,
      hN.rim, fun r hr x hx => ?_⟩⟩
  · rcases Finset.mem_insert.1 hh with rfl | hh
    · exact hc v hv
    · exact hI.heights h hh hne v hv
  · rcases Finset.mem_insert.1 hr with rfl | hr
    · rw [hXc] at hx
      exact hx.elim
    · exact hN.slice r hr hx

/-- A walled piece without curves meets a level of `R` it does not cross only in caps. -/
theorem IsWalledLevelData.mem_sUnion_of_level (hN : IsWalledLevelData X 𝓔 ℓ R ∅) {x : Fin 3 → ℝ}
    (hx : x ∈ X) {r : ℝ} (hr : r ∈ R) (hxr : ℓ x = r) : x ∈ ⋃₀ 𝓔 := by
  rcases hN.slice r hr ⟨hx, Set.mem_ofPred_eq.mpr hxr⟩ with h | h
  · obtain ⟨E, ⟨hE, -⟩, hxE⟩ := h
    exact ⟨E, hE, hxE⟩
  · simp at h

/-- **The outer base pieces above the levels.** Let `X` be a walled piece without curves, with box
`univ`, whose caps form a merge chain, lying above all levels of `R`, and whose wall lies in
`K₀.space` or below some level of `R`. If some level `r₀ ∈ R` lies above `p`, then `X` bounds a
ball: `K₀` itself is the complex of the closed-slab theorem on `[r₀, c]`, for a height `c` above
`X` and below `b` that is no vertex height. -/
theorem IsWalledPieceInput.exists_isPLBallFilling_of_above (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    (hch : IsMergeChain ℓ H X 𝓔) (hW : ∀ x ∈ W, x ∈ K₀.space ∨ ∃ r ∈ R, ℓ x ≤ r) {r₀ : ℝ}
    (hr₀ : r₀ ∈ R) (hpr : ℓ p < r₀) (hX : ∀ r ∈ R, X ⊆ {x | r ≤ ℓ x}) :
    ∃ B, IsPLBallFilling 3 X B := by
  classical
  obtain ⟨𝓔', hI', hN', hpd, -, -⟩ :=
    hch.exists_pairwiseDisjoint hℓ hI hN fun C hC => absurd hC (Finset.notMem_empty C)
  have hcov : X ⊆ K₀.space ∪ ⋃₀ 𝓔' := by
    intro x hx
    rcases hI'.subset_wall_of_univ hx with hxW | hxE
    · rcases hW x hxW with hK | ⟨r, hr, hxr⟩
      · exact Or.inl hK
      · exact Or.inr (hN'.mem_sUnion_of_level hx hr
          (le_antisymm hxr (Set.mem_ofPred_eq.mp (hX r hr hx))))
    · exact Or.inr hxE
  obtain ⟨φ⟩ := hI.sphere
  obtain ⟨x₀, hx₀, hmax⟩ := (φ.isCompact (isCompact_sphere 0 1)).exists_isMaxOn
    φ.nonempty_of_diskBoundary_three ℓ.continuous.continuousOn
  have hx₀b : ℓ x₀ < b := (Set.mem_ofPred_eq.mp (hI.slab hx₀)).2
  obtain ⟨c, ⟨hc₀, hcb⟩, hcv⟩ :=
    ((Set.Ioo_infinite hx₀b).sdiff ((finite_vertices_of_finite hK₀f).image ℓ)).nonempty
  have hcv' : ∀ v ∈ K₀.vertices, ℓ v ≠ c := fun v hv h => hcv ⟨v, hv, h⟩
  have hle : ∀ x ∈ X, ℓ x ≤ ℓ x₀ := fun x hx => isMaxOn_iff.1 hmax x hx
  have hXc : X ∩ {x | ℓ x = c} = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have := hle x hx.1
    have := Set.mem_ofPred_eq.mp hx.2
    linarith
  obtain ⟨hI'', hN''⟩ := hI'.insert_level hN' hcv' hXc
  have hXs : X ⊆ {x | r₀ ≤ ℓ x ∧ ℓ x ≤ c} := fun x hx =>
    Set.mem_ofPred_eq.mpr ⟨Set.mem_ofPred_eq.mp (hX r₀ hr₀ hx), (hle x hx).trans hc₀.le⟩
  refine hI''.exists_isPLBallFilling_of_closedSlab hℓ hN'' (Finset.mem_insert_of_mem hr₀)
    (Finset.mem_insert_self c R) hXs hpd hK₀f (fun v hv hvI => ?_) (fun v hv hvr => ?_)
    (fun x hx _ => (isLocallyPlanar_of_homeomorph_diskBoundary hK₀.some.homeo).isLocallyPlanarAt
      hx) hcov
  · have hvp := hI.unique v hv ⟨hI.a_lt.trans (hpr.trans hvI.1), hvI.2.trans hcb⟩
    subst hvp
    exact (lt_irrefl _ (hpr.trans hvI.1)).elim
  · rcases hvr with h | h
    · exact (hI.heights r₀ (hI.levels hr₀) hpr.ne' v hv h).elim
    · exact (hcv' v hv h).elim

/-- **The outer base pieces below the levels**: the mirror of
`IsWalledPieceInput.exists_isPLBallFilling_of_above`, on `[c, r₀]` for a level `r₀ ∈ R` below `p`.
-/
theorem IsWalledPieceInput.exists_isPLBallFilling_of_below (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    (hch : IsMergeChain ℓ H X 𝓔) (hW : ∀ x ∈ W, x ∈ K₀.space ∨ ∃ r ∈ R, r ≤ ℓ x) {r₀ : ℝ}
    (hr₀ : r₀ ∈ R) (hpr : r₀ < ℓ p) (hX : ∀ r ∈ R, X ⊆ {x | ℓ x ≤ r}) :
    ∃ B, IsPLBallFilling 3 X B := by
  classical
  obtain ⟨𝓔', hI', hN', hpd, -, -⟩ :=
    hch.exists_pairwiseDisjoint hℓ hI hN fun C hC => absurd hC (Finset.notMem_empty C)
  have hcov : X ⊆ K₀.space ∪ ⋃₀ 𝓔' := by
    intro x hx
    rcases hI'.subset_wall_of_univ hx with hxW | hxE
    · rcases hW x hxW with hK | ⟨r, hr, hxr⟩
      · exact Or.inl hK
      · exact Or.inr (hN'.mem_sUnion_of_level hx hr
          (le_antisymm (Set.mem_ofPred_eq.mp (hX r hr hx)) hxr))
    · exact Or.inr hxE
  obtain ⟨φ⟩ := hI.sphere
  obtain ⟨x₀, hx₀, hmin⟩ := (φ.isCompact (isCompact_sphere 0 1)).exists_isMinOn
    φ.nonempty_of_diskBoundary_three ℓ.continuous.continuousOn
  have hx₀a : a < ℓ x₀ := (Set.mem_ofPred_eq.mp (hI.slab hx₀)).1
  obtain ⟨c, ⟨hac, hc₀⟩, hcv⟩ :=
    ((Set.Ioo_infinite hx₀a).sdiff ((finite_vertices_of_finite hK₀f).image ℓ)).nonempty
  have hcv' : ∀ v ∈ K₀.vertices, ℓ v ≠ c := fun v hv h => hcv ⟨v, hv, h⟩
  have hge : ∀ x ∈ X, ℓ x₀ ≤ ℓ x := fun x hx => isMinOn_iff.1 hmin x hx
  have hXc : X ∩ {x | ℓ x = c} = ∅ := eq_empty_of_forall_notMem fun x hx => by
    have := hge x hx.1
    have := Set.mem_ofPred_eq.mp hx.2
    linarith
  obtain ⟨hI'', hN''⟩ := hI'.insert_level hN' hcv' hXc
  have hXs : X ⊆ {x | c ≤ ℓ x ∧ ℓ x ≤ r₀} := fun x hx =>
    Set.mem_ofPred_eq.mpr ⟨hc₀.le.trans (hge x hx), Set.mem_ofPred_eq.mp (hX r₀ hr₀ hx)⟩
  refine hI''.exists_isPLBallFilling_of_closedSlab hℓ hN'' (Finset.mem_insert_self c R)
    (Finset.mem_insert_of_mem hr₀) hXs hpd hK₀f (fun v hv hvI => ?_) (fun v hv hvr => ?_)
    (fun x hx _ => (isLocallyPlanar_of_homeomorph_diskBoundary hK₀.some.homeo).isLocallyPlanarAt
      hx) hcov
  · have hvp := hI.unique v hv ⟨hac.trans hvI.1, (hvI.2.trans hpr).trans hI.lt_b⟩
    subst hvp
    exact (lt_irrefl _ (hvI.2.trans hpr)).elim
  · rcases hvr with h | h
    · exact (hcv' v hv h).elim
    · exact (hI.heights r₀ (hI.levels hr₀) hpr.ne v hv h).elim

/-- **The complexes of the inner slabs** (from the entry): for two consecutive levels `r₁ < r₂`
of `R`, a finite complex without vertices in `[r₁, r₂]`, locally planar in the open slab, whose
space contains the wall in the open slab. It does not depend on the piece. -/
def WalledSlabComplexAt (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (W : Set (Fin 3 → ℝ)) (R : Finset ℝ) : Prop :=
  ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ < r₂ → (∀ r ∈ R, r ≤ r₁ ∨ r₂ ≤ r) →
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
      (∀ v ∈ K.vertices, ℓ v ∉ Icc r₁ r₂) ∧
      (∀ x ∈ K.space, ℓ x ∈ Ioo r₁ r₂ → IsLocallyPlanarAt K.space x) ∧
      W ∩ {x | ℓ x ∈ Ioo r₁ r₂} ⊆ K.space

/-- **The inner base pieces.** A walled piece without curves, with box `univ`, whose caps form a
merge chain, lying between two levels `r₁ ≤ r₂` of `R`, bounds a ball given a finite complex
without vertices in `[r₁, r₂]`, locally planar in the open slab and containing the wall there: the
piece lies in its wall off its caps, and its points at the end levels lie in caps
(`IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab_of_mergeChain`). -/
theorem IsWalledPieceInput.exists_isPLBallFilling_of_inner (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    (hch : IsMergeChain ℓ H X 𝓔) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hr : r₁ ≤ r₂)
    (hX : X ⊆ {x | r₁ ≤ ℓ x ∧ ℓ x ≤ r₂}) {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc r₁ r₂)
    (hKl : ∀ x ∈ K.space, ℓ x ∈ Ioo r₁ r₂ → IsLocallyPlanarAt K.space x)
    (hWK : W ∩ {x | ℓ x ∈ Ioo r₁ r₂} ⊆ K.space) : ∃ B, IsPLBallFilling 3 X B := by
  have hcov : X ⊆ K.space ∪ ⋃₀ 𝓔 := by
    intro x hx
    rcases hI.subset_wall_of_univ hx with hxW | hxE
    · obtain ⟨h₁, h₂⟩ := Set.mem_ofPred_eq.mp (hX hx)
      rcases h₁.lt_or_eq with h₁ | h₁
      · rcases h₂.lt_or_eq with h₂ | h₂
        · exact Or.inl (hWK ⟨hxW, Set.mem_ofPred_eq.mpr ⟨h₁, h₂⟩⟩)
        · exact Or.inr (hN.mem_sUnion_of_level hx hr₂ h₂)
      · exact Or.inr (hN.mem_sUnion_of_level hx hr₁ h₁.symm)
    · exact Or.inr hxE
  refine hI.exists_isPLBallFilling_of_closedSlab_of_mergeChain hℓ hN hch hr₁ hr₂ hX hKf
    (fun v hv' h => hv v hv' (Ioo_subset_Icc_self h)) (fun v hv' h => ?_) hKl hcov
  rcases h with h | h
  · exact (hv v hv' ⟨h.ge, h ▸ hr⟩).elim
  · exact (hv v hv' ⟨h ▸ hr, h.le⟩).elim

/-- **The localized base pieces with box `univ`.** Let the wall lie in `K₀.space` or between the
extreme levels of `R`, with levels of `R` below and above `p`. Given the complexes of the inner
slabs and, for every localized walled piece without curves, merge chains of its caps at each
height, the localized base pieces bound balls: outer pieces by `exists_isPLBallFilling_of_above`
and `..._of_below`, inner ones by `exists_isPLBallFilling_of_inner` (a piece in one level is
impossible, `PLHomeo.not_subset_biUnion_level`). -/
theorem walledSlabBaseAt_of_mergeChain (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hW : ∀ x ∈ W, x ∈ K₀.space ∨ ((∃ r ∈ R, r ≤ ℓ x) ∧ ∃ r ∈ R, ℓ x ≤ r))
    (hlo : ∃ r ∈ R, r < ℓ p) (hhi : ∃ r ∈ R, ℓ p < r)
    (hch : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ R ∅ →
      (∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ h ∈ H, IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = h}})
    (hcx : WalledSlabComplexAt ℓ W R) : WalledSlabBaseAt K₀ ℓ p δ univ W R := by
  intro H a b X 𝓔 hI hN hc hloc
  have hmc : IsMergeChain ℓ H X 𝓔 := isMergeChain_of_levels hℓ hI.caps (hch H a b X 𝓔 hI hN hc)
  rcases hloc with h | h | ⟨r₁, hr₁, r₂, hr₂, hX, hR⟩
  · obtain ⟨r₀, hr₀, hpr⟩ := hlo
    exact hI.exists_isPLBallFilling_of_below hℓ hK₀f hK₀ hN hmc
      (fun x hx => (hW x hx).imp_right fun h => h.1) hr₀ hpr h
  · obtain ⟨r₀, hr₀, hpr⟩ := hhi
    exact hI.exists_isPLBallFilling_of_above hℓ hK₀f hK₀ hN hmc
      (fun x hx => (hW x hx).imp_right fun h => h.2) hr₀ hpr h
  · obtain ⟨φ⟩ := hI.sphere
    obtain ⟨x, hx⟩ := φ.nonempty_of_diskBoundary_three
    have hxr := Set.mem_ofPred_eq.mp (hX hx)
    rcases (hxr.1.trans hxr.2).lt_or_eq with hlt | heq
    · obtain ⟨K, hKf, hv, hKl, hWK⟩ := hcx r₁ hr₁ r₂ hr₂ hlt hR
      exact hI.exists_isPLBallFilling_of_inner hℓ hN hmc hr₁ hr₂ hlt.le hX hKf hv hKl hWK
    · refine (φ.not_subset_biUnion_level hℓ {r₁} fun y hy => ?_).elim
      have hyr := Set.mem_ofPred_eq.mp (hX hy)
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact Set.mem_ofPred_eq.mpr (le_antisymm (heq ▸ hyr.2) hyr.1)

/-- **The localized base pieces for the sheet wall of the entry**
(`walledSlabBaseAt_of_mergeChain`): the sheet wall `((S ∩ K₀.space) \ e⁻¹' ball (e p) ρ) ∪ D₁` of a
cut `D₁` of the box boundary lies in `K₀.space` or within `ρ` of the height of `p`. -/
theorem walledSlabBaseAt_sheetWall (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) {S D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ)
    (hch : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ
        (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} ∅ →
      (∀ r ∈ ({ℓ p - ρ, ℓ p, ℓ p + ρ} : Finset ℝ),
        IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ h ∈ H, IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = h}})
    (hcx : WalledSlabComplexAt ℓ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
      {ℓ p - ρ, ℓ p, ℓ p + ρ}) :
    WalledSlabBaseAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
      {ℓ p - ρ, ℓ p, ℓ p + ρ} := by
  refine walledSlabBaseAt_of_mergeChain hℓ hK₀f hK₀ (fun x hx => ?_)
    ⟨ℓ p - ρ, by simp, by linarith⟩ ⟨ℓ p + ρ, by simp, by linarith⟩ hch hcx
  rcases hx with hx | hx
  · exact Or.inl hx.1.2
  · have hb := abs_le.1 (abs_sub_le_of_mem_box he
      (sphere_subset_closedBall (hD₁ hx) : x ∈ e ⁻¹' closedBall (e p) ρ))
    exact Or.inr ⟨⟨ℓ p - ρ, by simp, by linarith [hb.1]⟩, ⟨ℓ p + ρ, by simp, by linarith [hb.2]⟩⟩

end Base

/-! ### The planar steps with the sheet wall -/

section Entry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The planar walled steps of the nested petals with the sheet wall** (named Prop). As
`PetalWalledStepsInAt`, with the case analyses split into the complexes of the flat moves
(`WalledIsolatedCapComplexAt`) and the planar cases (`WalledInnermostPlanarAt`,
`WalledNoCurvePlanarAt`), at the box `univ`, the sheet wall and the three levels. -/
def PetalWalledPlanarStepsInAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ e, IsGenericFlatBoxChart K₀ ℓ p e → ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) →
      ∀ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
        (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
        WalledIsolatedCapComplexAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledInnermostPlanarAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurvePlanarAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabBaseAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- The planar walled steps give the walled steps with the sheet wall
(`WalledInnermostPlanarAt.walledInnermostStepAt`, `WalledNoCurvePlanarAt.walledNoCurveCaseAt`). -/
theorem PetalWalledPlanarStepsInAt.petalWalledStepsInAt (hℓ : ℓ ≠ 0)
    (h : PetalWalledPlanarStepsInAt K₀ ℓ p δ) : PetalWalledStepsInAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 L P hI hD e he =>
    (h H a b c d S 𝓔 L P hI hD e he).mono fun _ hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII => by
      obtain ⟨hK, hs, hnc, hbase⟩ := hρ hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII
      exact ⟨hs.walledInnermostStepAt hℓ hK, hnc.walledNoCurveCaseAt hℓ hK, hbase⟩

end Entry

end FCT.Geometry
