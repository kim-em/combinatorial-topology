module

public import FCT.Alexander.WalledCapSide

/-!
# Hole disks meeting the piece in their rims, and the planar cases at an innermost disk

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the inner
induction of the blocked walled pieces (`FCT.Alexander.WalledCapSide`; W3 brief §47c, finding 3).

* **A disk meeting the piece only in its rim meets the caps only in rims**
  (`IsWalledCapFamily.hole_of_inter_subset`). If a planar disk `D` at a level meets the walled
  piece `X` only in its rim, then `D` meets every cap in its own rim, and its rim meets every cap
  in the rim of the cap: a point of the rim of `D` inside a cap has, near it, points of `D` off the
  rim of `D` (`exists_mem_ball_sdiff_chartRim`), which lie in the cap and hence in `X`. So the four
  conditions of a hole compression (`exists_walled_hole_step`) reduce to `D ∩ X ⊆ rim D` and
  `rim D ⊆ X` (`walledHoleStepData_of_inter_subset`).
* **Holes from region decompositions** (`inter_subset_chartRim_of_region`): a region of a
  decomposition of an innermost disk `D₀` (as in `WalledRegionData`) which is not a cap and misses
  the curve `C₀` meets `X` only in its rim.
* **The cases at an innermost disk without the complexes.** The complexes `K` of the flat moves
  are separated from the planar case analysis (`WalledIsolatedCapComplexAt`): the entry's choice
  among the cases is `WalledInnermostPlanarAt` (region data, or an isolated cap, an arc merge or a
  hole meeting `X` in its rim inside an innermost disk) and `WalledNoCurvePlanarAt` (for pieces
  without curves). With the complexes they give `WalledInnermostStepAt` and `WalledNoCurveCaseAt`
  (`WalledInnermostPlanarAt.walledInnermostStepAt`, `WalledNoCurvePlanarAt.walledNoCurveCaseAt`),
  hence `WalledBlockedAt` with the localized base pieces (`walledBlockedAt_of_planar`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Metric

namespace FCT.Geometry

/-! ### Holes meeting the piece in their rims -/

section Rim

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {X : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {D : Set (Fin 3 → ℝ)} {r : ℝ}

/-- **Rim points are limits of points off the rim**: every ball around a point of a disk contains
points of the disk off its rim (`subset_closure_chartInterior`). -/
theorem exists_mem_ball_sdiff_chartRim (Ψ : PLHomeo D (closedDisk 2)) {x : Fin 3 → ℝ}
    (hx : x ∈ D) {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ D, y ∉ chartRim Ψ ∧ y ∈ ball x ε := by
  obtain ⟨y, ⟨hyD, hyB⟩, hxy⟩ := Metric.mem_closure_iff.1 (subset_closure_chartInterior Ψ hx) ε hε
  exact ⟨y, hyD, fun ⟨_, h⟩ => hyB h, mem_ball.2 (by rwa [dist_comm])⟩

/-- **A disk meeting the piece only in its rim meets the caps only in rims.** Let `D` be a planar
disk at a level `r` meeting `X` only in its rim. Then `D` meets every cap of a walled family of `X`
in its own rim, and its rim meets every cap in the rim of the cap: a rim point of `D` inside a cap
has, near it, points of `D` off its rim in the cap (`exists_ball_inter_level_subset`), hence in
`X`. -/
theorem IsWalledCapFamily.hole_of_inter_subset (hℓ : ℓ ≠ 0) (hf : IsWalledCapFamily ℓ H X 𝓔)
    (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r}) (hDX : D ∩ X ⊆ chartRim Ψ) :
    (∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ) ∧
      ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ' := by
  refine ⟨fun E hE x hx => hDX ⟨hx.1, hf.subset E hE hx.2⟩, fun E hE Ψ' x hx => ?_⟩
  by_contra hxr
  obtain ⟨h, -, hEh⟩ := hf.level E hE
  have hxD : x ∈ D := chartRim_subset Ψ hx.1
  have hhr : h = r :=
    (Set.mem_ofPred_eq.mp (hEh hx.2)).symm.trans (Set.mem_ofPred_eq.mp (hD hxD))
  subst hhr
  obtain ⟨ε, hε, hball⟩ := exists_ball_inter_level_subset hℓ Ψ' hEh hx.2 hxr
  obtain ⟨y, hyD, hyr, hyb⟩ := exists_mem_ball_sdiff_chartRim Ψ hxD hε
  exact hyr (hDX ⟨hyD, hf.subset E hE (hball ⟨hyb, hD hyD⟩)⟩)

/-- **Holes from region decompositions.** Let `D₀` be an innermost disk of a curve `C₀` (points of
`D₀ ∩ X` off `C₀` lie in caps inside `D₀`), and `𝓡` regions pairwise meeting in their rims, among
them every cap inside `D₀`. A region inside `D₀` which is not a cap and misses `C₀` meets `X` only
in its rim. -/
theorem inter_subset_chartRim_of_region (hf : IsWalledCapFamily ℓ H X 𝓔)
    {C₀ D₀ : Set (Fin 3 → ℝ)}
    (hinn : ∀ x ∈ D₀ ∩ X, x ∉ C₀ → ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ x ∈ E ∧ E ⊆ D₀)
    {𝓡 : Set (Set (Fin 3 → ℝ))}
    (h𝓡pw : 𝓡.Pairwise fun R₁ R₂ => ∀ (Ψ₁ : PLHomeo R₁ (closedDisk 2))
      (Ψ₂ : PLHomeo R₂ (closedDisk 2)), R₁ ∩ R₂ ⊆ chartRim Ψ₁ ∩ chartRim Ψ₂)
    (hcap : ∀ E ∈ 𝓔, E ⊆ D₀ → E ∈ 𝓡) (hD𝓡 : D ∈ 𝓡) (hD₀ : D ⊆ D₀) (hD𝓔 : D ∉ 𝓔)
    (hC₀D : Disjoint C₀ D) (Ψ : PLHomeo D (closedDisk 2)) : D ∩ X ⊆ chartRim Ψ := by
  rintro x ⟨hxD, hxX⟩
  obtain ⟨E, hE, -, hxE, hED⟩ := hinn x ⟨hD₀ hxD, hxX⟩ (Set.disjoint_right.1 hC₀D hxD)
  have hne : D ≠ E := fun h => hD𝓔 (h ▸ hE)
  exact (h𝓡pw hD𝓡 (hcap E hE hED) hne Ψ (hf.disk E hE).some ⟨hxD, hxE⟩).1

variable {R : Finset ℝ} {N : Finset (Set (Fin 3 → ℝ))}

/-- **Hole step data from a hole meeting the piece in its rim.** A planar disk `D` at a level of
`R`, with rim in `X`, meeting `X` only in its rim and missing the curves, with two caps `E₀`, `E₁`
in contact as in `WalledHoleStepData` whose common points miss the curves, gives hole step data
(`IsWalledCapFamily.hole_of_inter_subset`). -/
theorem walledHoleStepData_of_inter_subset (hℓ : ℓ ≠ 0) (hf : IsWalledCapFamily ℓ H X 𝓔)
    (hr : r ∈ R) (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r})
    (hCX : chartRim Ψ ⊆ X) (hDX : D ∩ X ⊆ chartRim Ψ) (hND : ∀ C ∈ N, Disjoint C D)
    {E₀ E₁ : Set (Fin 3 → ℝ)} (hE₀ : E₀ ∈ 𝓔) (hE₁ : E₁ ∈ 𝓔) (hne : E₀ ≠ E₁)
    (hl : E₀ ∪ E₁ ⊆ {x | ℓ x = r}) (h₀ : IsMergeContact D E₀)
    (h₁ : IsMergeContact D E₁ ∨ ∃ z ∈ E₀ ∩ E₁, z ∉ D) (h₀₁ : IsMergeContact (D ∪ E₀) E₁)
    (hN₀₁ : ∀ C ∈ N, Disjoint C (E₀ ∩ E₁)) : WalledHoleStepData ℓ R X 𝓔 N := by
  obtain ⟨hcap, hrim⟩ := hf.hole_of_inter_subset hℓ Ψ hD hDX
  have hN' : ∀ C ∈ N, Disjoint C ((D ∪ E₀) ∩ E₁) := fun C hC => by
    rw [union_inter_distrib_right]
    exact ((hND C hC).mono_right inter_subset_left).union_right (hN₀₁ C hC)
  rcases h₁ with h₁ | hmeet
  · exact Or.inl ⟨r, hr, D, Ψ, hD, hCX, hcap, hrim, hND, E₀, hE₀, E₁, hE₁, hne, hl, h₀, h₁, h₀₁,
      hN'⟩
  · exact Or.inr ⟨r, hr, D, Ψ, hD, hCX, hcap, hrim, hND, E₀, hE₀, E₁, hE₁, hne, hl, h₀, hmeet,
      h₀₁, hN'⟩

end Rim

/-! ### The planar cases at an innermost disk -/

section Planar

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **The complexes of the flat moves** (from the entry). For every walled piece with walled level
data and every cap at a level `r ∈ R` missing the other caps at `r` and the curves, a finite
complex `K` with `X ⊆ |K| ∪ caps`, whose vertices within some `η > 0` of `r` lie at `r` and off
the cap, locally planar within `η` of `r` off the level (the complex of
`exists_walled_flatMove_of_side`). -/
def WalledIsolatedCapComplexAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → ∀ E ∈ 𝓔, ∀ r ∈ R, E ⊆ {x | ℓ x = r} →
    (∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') → (∀ C ∈ N, Disjoint C E) →
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧ X ⊆ K.space ∪ ⋃₀ 𝓔 ∧
      ∃ η : ℝ, 0 < η ∧ (∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E) ∧
        ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x

/-- **The planar cases at an innermost disk** (from the entry). Every blocked walled piece with
curves has region data of an innermost curve (case (a)), or a curve `C₀ ∈ N` at a level `r ∈ R`
bounding a planar disk `D₀` that the other curves miss, with inside `D₀`, away from `C₀`,
* (b) a cap missing the other caps at `r`;
* (c) two caps merging along an arc; or
* (d) a planar disk with rim in `X` meeting `X` only in its rim (a hole), with two caps `E₀`, `E₁`
  (`E₁` in `D₀`) for the merges as in `WalledInnermostCaseData`.

Unlike `WalledInnermostStepAt`, no complex is asked for in (b), and the hole of (d) is asked to meet
`X` only in its rim instead of meeting the caps in rims (`IsWalledCapFamily.hole_of_inter_subset`).
-/
def WalledInnermostPlanarAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → N.Nonempty →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    WalledRegionData ℓ R X 𝓔 N ∨
      ∃ C₀ ∈ N, ∃ r ∈ R, ∃ (D₀ : Set (Fin 3 → ℝ)) (Ψ₀ : PLHomeo D₀ (closedDisk 2)),
        D₀ ⊆ {x | ℓ x = r} ∧ chartRim Ψ₀ = C₀ ∧ (∀ C ∈ N, C ≠ C₀ → Disjoint C D₀) ∧
        ((∃ E ∈ 𝓔, E ⊆ D₀ ∧ Disjoint C₀ E ∧
            ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') ∨
          (∃ E₁ E₂ : Set (Fin 3 → ℝ), E₁ ∪ E₂ ⊆ D₀ ∧ IsCapMerge ℓ H X 𝓔 E₁ E₂ ∧
            Disjoint C₀ (E₁ ∩ E₂)) ∨
          ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ D₀ ∧ Disjoint C₀ D ∧
            chartRim Ψ ⊆ X ∧ D ∩ X ⊆ chartRim Ψ ∧
            ∃ E₀ ∈ 𝓔, ∃ E₁ ∈ 𝓔, E₀ ≠ E₁ ∧ E₀ ∪ E₁ ⊆ {x | ℓ x = r} ∧ E₁ ⊆ D₀ ∧
              IsMergeContact D E₀ ∧ (IsMergeContact D E₁ ∨ ∃ z ∈ E₀ ∩ E₁, z ∉ D) ∧
              IsMergeContact (D ∪ E₀) E₁ ∧ Disjoint C₀ (E₀ ∩ E₁))

/-- **The planar cases for pieces without curves** (from the entry). Every walled piece with level
data `∅` that some level of `R` disconnects off its caps has a cap at a level `r ∈ R` missing the
other caps at `r`, merge data, or a hole at a level of `R` meeting `X` only in its rim with two
caps for the merges. -/
def WalledNoCurvePlanarAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    (∃ r ∈ R, ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    (∃ E ∈ 𝓔, ∃ r ∈ R, E ⊆ {x | ℓ x = r} ∧
      ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') ∨
      WalledMergeData ℓ H R X 𝓔 ∅ ∨
      ∃ r ∈ R, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ {x | ℓ x = r} ∧
        chartRim Ψ ⊆ X ∧ D ∩ X ⊆ chartRim Ψ ∧
        ∃ E₀ ∈ 𝓔, ∃ E₁ ∈ 𝓔, E₀ ≠ E₁ ∧ E₀ ∪ E₁ ⊆ {x | ℓ x = r} ∧ IsMergeContact D E₀ ∧
          (IsMergeContact D E₁ ∨ ∃ z ∈ E₀ ∩ E₁, z ∉ D) ∧ IsMergeContact (D ∪ E₀) E₁

/-- **The planar cases at an innermost disk give the case analysis** once the complexes of the
flat moves exist: (b) gets its complex from `WalledIsolatedCapComplexAt` (the curves miss the cap:
`C₀` by hypothesis, the others because they miss `D₀`), and the hole of (d) meets the caps in rims
(`IsWalledCapFamily.hole_of_inter_subset`). -/
theorem WalledInnermostPlanarAt.walledInnermostStepAt (hℓ : ℓ ≠ 0)
    (hK : WalledIsolatedCapComplexAt K₀ ℓ p δ U W R) (h : WalledInnermostPlanarAt K₀ ℓ p δ U W R) :
    WalledInnermostStepAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 N hI hN hne hblk
  rcases h H a b X 𝓔 N hI hN hne hblk with hreg | ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, hcase⟩
  · exact Or.inl hreg
  refine Or.inr ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, ?_⟩
  rcases hcase with ⟨E, hE, hED, hC₀E, hiso⟩ | hmerge |
    ⟨D, Ψ, hDD, hC₀D, hCX, hDX, E₀, hE₀, E₁, hE₁, hne', hl, hE₁D, h₀, h₁, h₀₁, hC₀₁⟩
  · have hNE : ∀ C ∈ N, Disjoint C E := fun C hC => by
      by_cases hCC : C = C₀
      · exact hCC ▸ hC₀E
      · exact (hND C hC hCC).mono_right hED
    exact Or.inl ⟨E, hE, hED, hC₀E, hiso, hK H a b X 𝓔 N hI hN E hE r hr (hED.trans hD₀) hiso hNE⟩
  · exact Or.inr (Or.inl hmerge)
  · obtain ⟨hcap, hrim⟩ := hI.caps.hole_of_inter_subset hℓ Ψ (hDD.trans hD₀) hDX
    refine Or.inr (Or.inr ⟨D, Ψ, hDD, hC₀D, hCX, hcap, hrim, E₀, hE₀, E₁, hE₁, hne', hl, hE₁D,
      h₀, h₁, h₀₁, ?_⟩)
    rw [union_inter_distrib_right]
    exact (hC₀D.mono_right inter_subset_left).union_right hC₀₁

/-- **The planar cases for pieces without curves give their cases** once the complexes of the flat
moves exist (`walledHoleStepData_of_inter_subset` for the hole). -/
theorem WalledNoCurvePlanarAt.walledNoCurveCaseAt (hℓ : ℓ ≠ 0)
    (hK : WalledIsolatedCapComplexAt K₀ ℓ p δ U W R) (h : WalledNoCurvePlanarAt K₀ ℓ p δ U W R) :
    WalledNoCurveCaseAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 hI hN hc
  have hN0 : ∀ C ∈ (∅ : Finset (Set (Fin 3 → ℝ))), Disjoint C ∅ := fun C hC =>
    absurd hC (Finset.notMem_empty C)
  rcases h H a b X 𝓔 hI hN hc with ⟨E, hE, r, hr, hEl, hiso⟩ | hmerge |
    ⟨r, hr, D, Ψ, hD, hCX, hDX, E₀, hE₀, E₁, hE₁, hne, hl, h₀, h₁, h₀₁⟩
  · have hNE : ∀ C ∈ (∅ : Finset (Set (Fin 3 → ℝ))), Disjoint C E := fun C hC =>
      absurd hC (Finset.notMem_empty C)
    exact Or.inl ⟨E, hE, r, hr, hEl, hiso, hNE, hK H a b X 𝓔 ∅ hI hN E hE r hr hEl hiso hNE⟩
  · exact Or.inr (Or.inl hmerge)
  · exact Or.inr (Or.inr (walledHoleStepData_of_inter_subset hℓ hI.caps hr Ψ hD hCX hDX
      (fun C hC => absurd hC (Finset.notMem_empty C)) hE₀ hE₁ hne hl h₀ h₁ h₀₁
      (fun C hC => absurd hC (Finset.notMem_empty C))))

/-- **`WalledBlockedAt` from the planar cases**, the complexes of the flat moves and the localized
base pieces (`walledBlockedAt_of_innermost_steps`). -/
theorem walledBlockedAt_of_planar (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK : WalledIsolatedCapComplexAt K₀ ℓ p δ U W R)
    (hstep : WalledInnermostPlanarAt K₀ ℓ p δ U W R) (hnc : WalledNoCurvePlanarAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) :
    WalledBlockedAt K₀ ℓ p δ U W R :=
  walledBlockedAt_of_innermost_steps hℓ hK₀f (hstep.walledInnermostStepAt hℓ hK)
    (hnc.walledNoCurveCaseAt hℓ hK) hbase

end Planar

end FCT.Geometry
