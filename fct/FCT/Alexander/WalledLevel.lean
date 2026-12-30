module

public import FCT.Alexander.Crosscut

/-!
# Walled level data at the faces of the flat box

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10).
The excised sphere `X = (S \ e⁻¹' ball (e p) ρ) ∪ D₁` (flat box chart `e`, wall disk `D₁` of the
box boundary containing the link `S ∩ e⁻¹' sphere (e p) ρ`) meets the levels `ℓ p ± ρ` of the
top and bottom faces in the slice of `S` and the trace of the wall; this file records the level
data there.

* **Planar squares** (`isPLBallFilling_closedBall_two`): a sup-norm square of `ℝ²` fills its
  boundary.
* **The faces of the box** (`preimage_closedBall_inter_level`, `PLHomeo.boxFace`,
  `chartRim_boxFace`): a level `{ℓ = r}` with `|r - ℓ p| ≤ ρ` cuts the box in a planar PL disk of
  the level, the square of radius `ρ` in the plane coordinates `chartTail e`, with rim its
  boundary square.
* **The cone at the faces** (`cone_inter_level_subset`): if `S` is the cone from `p` over its
  link inside the box, then at the levels `ℓ p ± ρ` it meets the box only in the link.
* **The excised sphere at the faces** (`excised_inter_level`): `X ∩ {ℓ = ℓ p ± ρ}` is the slice of
  `S` together with the trace of the wall.
* **Walled level data** (`isWalledLevelData_excised_level`): the slice polygons of `S` at
  `ℓ p ± ρ` are walled level data of `X` for any cap family covering the trace of the wall and
  meeting the polygons only in rims (the mixed caps, `PLHomeo.exists_level_regions_of_crosscuts`).
  Level data at disjoint sets of levels combine (`IsWalledLevelData.union`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Planar squares -/

/-- **A sup-norm square of the plane fills its boundary.** -/
theorem isPLBallFilling_closedBall_two (z : Fin 2 → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPLBallFilling 2 (sphere z ρ) (closedBall z ρ) := by
  set c : (Fin 2 → ℝ) ≃ᴬ[ℝ] (Fin 2 → ℝ) :=
    (ContinuousAffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (-z)).trans
      (LinearEquiv.smulOfNeZero ℝ (Fin 2 → ℝ) ρ⁻¹
        (inv_ne_zero hρ.ne')).toContinuousLinearEquiv.toContinuousAffineEquiv with hc
  have hca : ∀ y, c y = ρ⁻¹ • (y - z) := fun y => by
    change ρ⁻¹ • (-z + y) = ρ⁻¹ • (y - z)
    rw [neg_add_eq_sub]
  have hB : c '' closedBall z ρ = closedDisk 2 := by
    refine image_eq_of_forall_mem_iff _ fun y => ?_
    rw [hca, closedDisk, mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_le_iff₀ hρ, mul_one]
  have hS : c '' sphere z ρ = diskBoundary 2 := by
    refine image_eq_of_forall_mem_iff _ fun y => ?_
    rw [hca, diskBoundary, mem_sphere_zero_iff_norm, mem_sphere, dist_eq_norm, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_one₀ hρ.ne', eq_comm]
  have h := (isPLBallFilling_closedDisk 2).image c.symm
  rw [← hS, ← hB, image_image, image_image] at h
  have hid : (fun y => c.symm (c y)) = id := funext fun y => c.symm_apply_apply y
  rwa [hid, image_id, image_id] at h

/-! ### The faces of the box -/

section Face

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ r : ℝ}

/-- **The trace of the box on a level** through it: in the plane coordinates, the square of
radius `ρ` about the centre. -/
theorem preimage_closedBall_inter_level (he : ∀ x, e x 0 = ℓ x) (hr : |r - ℓ p| ≤ ρ) :
    e ⁻¹' closedBall (e p) ρ ∩ {x | ℓ x = r} =
      {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans hr
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_closedBall, mem_ofPred_eq, dist_eq_norm,
    chartTail_apply]
  rw [pi_norm_le_iff_of_nonneg hρ, pi_norm_le_iff_of_nonneg hρ, Fin.forall_fin_succ]
  constructor
  · rintro ⟨⟨-, h⟩, hx⟩
    exact ⟨hx, fun j => h j⟩
  · rintro ⟨hx, h⟩
    refine ⟨⟨?_, fun j => h j⟩, hx⟩
    rw [Pi.sub_apply, he, he, hx, Real.norm_eq_abs]
    exact hr

/-- **The faces of the box are planar PL disks of their levels**: the chart of the square in the
plane coordinates, lifted to the level. -/
noncomputable def PLHomeo.boxFace (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (r : ℝ) :
    PLHomeo {x | ℓ x = r ∧ chartTail e x ∈ closedBall (chartTail e p) ρ} (closedDisk 2) :=
  PLHomeo.levelLift he r (isPLBallFilling_closedBall_two (chartTail e p) hρ).2.choose

/-- The rim of a face of the box is its boundary square. -/
theorem chartRim_boxFace (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (r : ℝ) :
    chartRim (PLHomeo.boxFace (p := p) he hρ r) =
      {x | ℓ x = r ∧ chartTail e x ∈ sphere (chartTail e p) ρ} := by
  have hspec := (isPLBallFilling_closedBall_two (chartTail e p) hρ).2.choose_spec
  ext x
  constructor
  · rintro ⟨hx, hb⟩
    refine ⟨hx.1, ?_⟩
    exact (hspec ⟨chartTail e x, hx.2⟩).1 hb
  · rintro ⟨hx, hs⟩
    refine ⟨⟨hx, sphere_subset_closedBall hs⟩, ?_⟩
    exact (hspec ⟨chartTail e x, sphere_subset_closedBall hs⟩).2 hs

/-! ### The cone and the excised sphere at the faces -/

/-- **The cone at the faces of the box**: if `S` is the cone from `p` over its link inside the
box, then at a level `r` with `|r - ℓ p| = ρ` it meets the box only in the link. -/
theorem cone_inter_level_subset (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) {S : Set (Fin 3 → ℝ)}
    (hcone : S ∩ e ⁻¹' closedBall (e p) ρ =
      insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' sphere (e p) ρ)))
    (hr : |r - ℓ p| = ρ) :
    S ∩ e ⁻¹' closedBall (e p) ρ ∩ {x | ℓ x = r} ⊆ S ∩ e ⁻¹' sphere (e p) ρ := by
  rintro x ⟨hxSB, hxr⟩
  rw [hcone] at hxSB
  rcases hxSB with rfl | hx
  · exfalso
    have : r - ℓ x = 0 := by rw [show ℓ x = r from hxr]; ring
    rw [this, abs_zero] at hr
    exact hρ.ne hr
  · rw [convexJoin_singleton_left] at hx
    obtain ⟨z, hzT, hxz⟩ := mem_iUnion₂.1 hx
    rw [segment_eq_image] at hxz
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hxz
    have hd : |ℓ z - ℓ p| ≤ ρ := by
      have h := dist_le_pi_dist (e z) (e p) 0
      rw [show dist (e z) (e p) = ρ from hzT.2, Real.dist_eq, he, he] at h
      exact h
    have hxr' : r - ℓ p = θ * (ℓ z - ℓ p) := by
      rw [← show ℓ ((1 - θ) • p + θ • z) = r from hxr, map_add, map_smul, map_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    have key : 1 * ρ ≤ θ * ρ := by
      calc 1 * ρ = |r - ℓ p| := by rw [hr, one_mul]
        _ = θ * |ℓ z - ℓ p| := by rw [hxr', abs_mul, abs_of_nonneg h0]
        _ ≤ θ * ρ := mul_le_mul_of_nonneg_left hd h0
    have hθ : θ = 1 := le_antisymm h1 (le_of_mul_le_mul_right key hρ)
    subst hθ
    simpa using hzT

/-- **The excised sphere at the faces of the box**: at a level `r` with `|r - ℓ p| = ρ`, the
excised sphere meets the level in the slice of `S` and the trace of the wall. -/
theorem excised_inter_level (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) {S D₁ : Set (Fin 3 → ℝ)}
    (hcone : S ∩ e ⁻¹' closedBall (e p) ρ =
      insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' sphere (e p) ρ)))
    (hSD : S ∩ e ⁻¹' sphere (e p) ρ ⊆ D₁) (hr : |r - ℓ p| = ρ) :
    ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) ∩ {x | ℓ x = r} =
      (S ∩ {x | ℓ x = r}) ∪ (D₁ ∩ {x | ℓ x = r}) := by
  refine Subset.antisymm (fun x ⟨hx, hxr⟩ => ?_) (union_subset ?_ ?_)
  · rcases hx with hx | hx
    · exact Or.inl ⟨hx.1, hxr⟩
    · exact Or.inr ⟨hx, hxr⟩
  · rintro x ⟨hxS, hxr⟩
    refine ⟨?_, hxr⟩
    by_cases hxb : x ∈ e ⁻¹' ball (e p) ρ
    · exact Or.inr (hSD (cone_inter_level_subset he hρ hcone hr
        ⟨⟨hxS, ball_subset_closedBall hxb⟩, hxr⟩))
    · exact Or.inl ⟨hxS, hxb⟩
  · exact fun x ⟨hx, hxr⟩ => ⟨Or.inr hx, hxr⟩

end Face

/-! ### Walled level data at the faces -/

section LevelData

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **Walled level data at the faces of the box.** At a level `r` with `|r - ℓ p| = ρ`, finitely
many pairwise disjoint PL circles of the level covering the slice of `S` are walled level data of
the excised sphere at `{r}`, for every cap family covering the trace of the wall at `r` and
meeting the circles only in rims. -/
theorem isWalledLevelData_excised_level {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    {ρ r : ℝ} (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) {S D₁ : Set (Fin 3 → ℝ)}
    (hcone : S ∩ e ⁻¹' closedBall (e p) ρ =
      insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' sphere (e p) ρ)))
    (hSD : S ∩ e ⁻¹' sphere (e p) ρ ⊆ D₁) (hr : |r - ℓ p| = ρ)
    {N : Finset (Set (Fin 3 → ℝ))} (hNc : ∀ C ∈ N, Nonempty (PLHomeo C (diskBoundary 2)))
    (hNl : ∀ C ∈ N, C ⊆ {x | ℓ x = r}) (hNd : (N : Set (Set (Fin 3 → ℝ))).Pairwise Disjoint)
    (hNS : ⋃₀ (N : Set (Set (Fin 3 → ℝ))) = S ∩ {x | ℓ x = r})
    (hrim : ∀ C ∈ N, ∀ E ∈ 𝓔, ∀ Ψ : PLHomeo E (closedDisk 2), C ∩ E ⊆ chartRim Ψ)
    (hcov : D₁ ∩ {x | ℓ x = r} ⊆ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}) :
    IsWalledLevelData ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔 ℓ {r} N := by
  have hX := excised_inter_level he hρ hcone hSD hr
  refine ⟨hNc, fun C hC => ⟨r, Finset.mem_singleton_self r, hNl C hC⟩, hNd, fun C hC x hx => ?_,
    hrim, fun r' hr' => ?_⟩
  · have hxS : x ∈ S ∩ {x | ℓ x = r} := hNS ▸ mem_sUnion_of_mem hx hC
    have : x ∈ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) ∩ {x | ℓ x = r} := hX ▸ Or.inl hxS
    exact this.1
  · rw [Finset.mem_singleton.1 hr', hX]
    refine union_subset (fun x hx => Or.inr ?_) (fun x hx => Or.inl (hcov hx))
    rw [← hNS] at hx
    exact hx

/-- **Walled level data at disjoint sets of levels combine.** -/
theorem IsWalledLevelData.union {R₁ R₂ : Finset ℝ} {N₁ N₂ : Finset (Set (Fin 3 → ℝ))}
    [DecidableEq (Set (Fin 3 → ℝ))] (h₁ : IsWalledLevelData X 𝓔 ℓ R₁ N₁)
    (h₂ : IsWalledLevelData X 𝓔 ℓ R₂ N₂) (hR : Disjoint R₁ R₂) :
    IsWalledLevelData X 𝓔 ℓ (R₁ ∪ R₂) (N₁ ∪ N₂) := by
  classical
  have hmem : ∀ {C}, C ∈ N₁ ∪ N₂ → C ∈ N₁ ∨ C ∈ N₂ := fun h => Finset.mem_union.1 h
  have hcross : ∀ C₁ ∈ N₁, ∀ C₂ ∈ N₂, Disjoint C₁ C₂ := by
    intro C₁ hC₁ C₂ hC₂
    obtain ⟨r₁, hr₁, hC₁r⟩ := h₁.level C₁ hC₁
    obtain ⟨r₂, hr₂, hC₂r⟩ := h₂.level C₂ hC₂
    have hne : r₁ ≠ r₂ := fun h => Finset.disjoint_left.1 hR hr₁ (h ▸ hr₂)
    exact Set.disjoint_left.2 fun x hx hx' => hne ((hC₁r hx).symm.trans (hC₂r hx'))
  refine ⟨fun C hC => ?_, fun C hC => ?_, fun C hC C' hC' hne => ?_, fun C hC => ?_,
    fun C hC => ?_, fun r hr => ?_⟩
  · rcases hmem hC with h | h
    · exact h₁.circle C h
    · exact h₂.circle C h
  · rcases hmem hC with h | h
    · obtain ⟨r, hr, h'⟩ := h₁.level C h
      exact ⟨r, Finset.mem_union_left _ hr, h'⟩
    · obtain ⟨r, hr, h'⟩ := h₂.level C h
      exact ⟨r, Finset.mem_union_right _ hr, h'⟩
  · rcases hmem hC with h | h <;> rcases hmem hC' with h' | h'
    · exact h₁.pairwiseDisjoint h h' hne
    · exact hcross C h C' h'
    · exact (hcross C' h' C h).symm
    · exact h₂.pairwiseDisjoint h h' hne
  · rcases hmem hC with h | h
    · exact h₁.subset C h
    · exact h₂.subset C h
  · rcases hmem hC with h | h
    · exact h₁.rim C h
    · exact h₂.rim C h
  · have hsub : ∀ {N : Finset (Set (Fin 3 → ℝ))}, N ⊆ N₁ ∪ N₂ →
        ⋃₀ (N : Set (Set (Fin 3 → ℝ))) ⊆ ⋃₀ ((N₁ ∪ N₂ : Finset _) : Set (Set (Fin 3 → ℝ))) :=
      fun hN => sUnion_mono (Finset.coe_subset.2 hN)
    rcases Finset.mem_union.1 hr with hr | hr
    · exact (h₁.slice r hr).trans (union_subset_union_right _ (hsub Finset.subset_union_left))
    · exact (h₂.slice r hr).trans (union_subset_union_right _ (hsub Finset.subset_union_right))

end LevelData

end FCT.Geometry
