module

public import FCT.Alexander.SlabStack
public import FCT.Alexander.ConeNbhd

/-!
# Local extrema of a triangulated surface: the slab component is a cone

A vertex model of the base case of the height induction of the native Alexander theorem (PLAN
§5.2 W3, step 10; Hatcher, *Notes on basic 3-manifold topology*, Lemma 1.2, the local maximum
and minimum pictures), read directly from the triangulation. Let `K` be a finite geometric
simplicial complex with locally planar space (for instance a triangulated PL sphere), `ℓ` a
linear height and `p` a vertex all of whose neighbours lie strictly below the level `c < ℓ p`.

* **The star above the level** (`starAbove`): the parts above `c` of the faces at `p`. It is the
  cone from `p` over its level-`c` slice (`starAbove_subset_insert`,
  `convexJoin_subset_starAbove`, `starAbove_eq_convexJoin`), and it is disjoint from the slab
  part of the faces missing `p` (`disjoint_starAbove_slabAway`), because a common face of a face
  at `p` and a face missing `p` has all its vertices below `c`.
* **The component** (`connectedComponentIn_slab_eq_starAbove`): for every `d ≥ ℓ p`, the
  component of `p` in the slab part `|K| ∩ {c ≤ ℓ ≤ d}` is the star above `c` (the clopen
  argument, no local planarity needed).
* **The level-`c` slice of the star is one circle** (`isPreconnected_starSlice`,
  `exists_isSimplePolygon_starSlice`): by local planarity at `p`, a punctured planar
  neighbourhood of `p` in `|K|` is preconnected, and the radial projection from `p` onto the
  level `c` maps it onto the slice; if `c` is not a vertex height the slice polygons of the
  level (`IsLocallyPlanar.exists_slice_polygons`) are preconnected and disjoint, so the slice is
  exactly one of them.
* **The cone bounds a ball** (`exists_isPLBallFilling_cone_of_max`,
  `exists_isPLBallFilling_cone_of_min`, in `ℝ³`): the component, capped by any planar disk of the
  level with the slice polygon as its rim, bounds the cone from `p` over the disk
  (`isPLBallFilling_convexJoin_of_level`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology Metric

namespace FCT.Geometry

variable {m : ℕ}

/-! ### The star above a level and the faces away from the vertex -/

section Star

variable (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (ℓ : (Fin m → ℝ) →L[ℝ] ℝ)
  (p : Fin m → ℝ) (c d : ℝ)

/-- The parts above the level `c` of the faces of `K` containing `p`. -/
def starAbove : Set (Fin m → ℝ) :=
  ⋃ σ ∈ {σ | σ ∈ K.faces ∧ p ∈ σ}, convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ {x | c ≤ ℓ x}

/-- The slab parts `c ≤ ℓ ≤ d` of the faces of `K` missing `p`. -/
def slabAway : Set (Fin m → ℝ) :=
  ⋃ σ ∈ {σ | σ ∈ K.faces ∧ p ∉ σ}, convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ {x | ℓ x ∈ Icc c d}

/-- The level-`c` slice of the star above `c`. -/
def starSlice : Set (Fin m → ℝ) := starAbove K ℓ p c ∩ {x | ℓ x = c}

end Star

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ}
  {p : Fin m → ℝ} {c d : ℝ}

theorem mem_starAbove_iff {x : Fin m → ℝ} : x ∈ starAbove K ℓ p c ↔
    ∃ σ ∈ K.faces, p ∈ σ ∧ x ∈ convexHull ℝ (σ : Set (Fin m → ℝ)) ∧ c ≤ ℓ x := by
  simp only [starAbove, mem_iUnion₂, mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨σ, ⟨hσ, hp⟩, hx, hc⟩
    exact ⟨σ, hσ, hp, hx, hc⟩
  · rintro ⟨σ, hσ, hp, hx, hc⟩
    exact ⟨σ, ⟨hσ, hp⟩, hx, hc⟩

theorem mem_slabAway_iff {x : Fin m → ℝ} : x ∈ slabAway K ℓ p c d ↔
    ∃ σ ∈ K.faces, p ∉ σ ∧ x ∈ convexHull ℝ (σ : Set (Fin m → ℝ)) ∧ ℓ x ∈ Icc c d := by
  simp only [slabAway, mem_iUnion₂, mem_inter_iff, exists_prop]
  constructor
  · rintro ⟨σ, ⟨hσ, hp⟩, hx, hc⟩
    exact ⟨σ, hσ, hp, hx, hc⟩
  · rintro ⟨σ, hσ, hp, hx, hc⟩
    exact ⟨σ, ⟨hσ, hp⟩, hx, hc⟩

theorem isClosed_starAbove (hKf : K.faces.Finite) : IsClosed (starAbove K ℓ p c) :=
  (hKf.subset fun σ h => (show σ ∈ K.faces ∧ p ∈ σ from h).1).isClosed_biUnion fun σ _ =>
    (σ.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).inter (isClosed_le continuous_const ℓ.continuous)

theorem isClosed_slabAway (hKf : K.faces.Finite) : IsClosed (slabAway K ℓ p c d) :=
  (hKf.subset fun σ h => (show σ ∈ K.faces ∧ p ∉ σ from h).1).isClosed_biUnion fun σ _ =>
    (σ.finite_toSet.isClosed_convexHull (𝕜 := ℝ)).inter (isClosed_Icc.preimage ℓ.continuous)

theorem starAbove_subset_space : starAbove K ℓ p c ⊆ K.space := fun _ hx => by
  obtain ⟨σ, hσ, -, hx, -⟩ := mem_starAbove_iff.1 hx
  exact Geometry.SimplicialComplex.convexHull_subset_space hσ hx

theorem mem_starAbove_self (hp : p ∈ K.vertices) (hc : c ≤ ℓ p) : p ∈ starAbove K ℓ p c :=
  mem_starAbove_iff.2 ⟨{p}, hp, Finset.mem_singleton_self p,
    subset_convexHull ℝ _ (by simp), hc⟩

/-- The star above a level is star-shaped from `p`, hence preconnected. -/
theorem isPreconnected_starAbove (hc : c ≤ ℓ p) : IsPreconnected (starAbove K ℓ p c) := by
  refine isPreconnected_of_forall p fun y hy => ⟨segment ℝ p y, ?_, left_mem_segment ℝ p y,
    right_mem_segment ℝ p y, (convex_segment p y).isPreconnected⟩
  obtain ⟨σ, hσ, hpσ, hyσ, hcy⟩ := mem_starAbove_iff.1 hy
  intro z hz
  refine mem_starAbove_iff.2 ⟨σ, hσ, hpσ,
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hpσ) hyσ hz, ?_⟩
  exact (convex_halfSpace_ge ℓ.isLinear c).segment_subset hc hcy hz

section Max

variable (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < c) (hc : c < ℓ p)
include hlow hc

/-- Points of faces at `p` lie weakly below `p`. -/
theorem apply_le_of_mem_convexHull {σ : Finset (Fin m → ℝ)} (hσ : σ ∈ K.faces) (hpσ : p ∈ σ)
    {x : Fin m → ℝ} (hx : x ∈ convexHull ℝ (σ : Set (Fin m → ℝ))) : ℓ x ≤ ℓ p := by
  obtain ⟨v, hv, hxv⟩ := exists_le_apply_of_mem_convexHull (ℓ := ℓ) hx
  by_cases hvp : v = p
  · exact hvp ▸ hxv
  · exact hxv.trans (hlow σ hσ hpσ v hv hvp).le |>.trans hc.le

/-- **Every point of the star above `c` other than `p` lies on a segment from `p` to the
level-`c` slice of its face.** -/
theorem exists_of_mem_starAbove {σ : Finset (Fin m → ℝ)} (hσ : σ ∈ K.faces) (hpσ : p ∈ σ)
    {x : Fin m → ℝ} (hx : x ∈ convexHull ℝ (σ : Set (Fin m → ℝ))) (hcx : c ≤ ℓ x) (hxp : x ≠ p) :
    ∃ y ∈ convexHull ℝ (σ : Set (Fin m → ℝ)), ℓ y = c ∧
      ∃ s ∈ Icc (0 : ℝ) 1, x = (1 - s) • p + s • y := by
  classical
  have hne : (σ.erase p).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hσp : σ = {p} := by
      rw [← Finset.insert_erase hpσ, h]; rfl
    rw [hσp, Finset.coe_singleton, convexHull_singleton] at hx
    exact hxp hx
  have hσeq : (σ : Set (Fin m → ℝ)) = insert p ((σ.erase p : Finset _) : Set (Fin m → ℝ)) := by
    rw [← Finset.coe_insert, Finset.insert_erase hpσ]
  rw [hσeq, convexHull_insert (Finset.coe_nonempty.2 hne)] at hx
  obtain ⟨z, hz, s, hs, rfl⟩ := mem_convexJoin_singleton_iff.1 hx
  have hzc : ℓ z < c := by
    obtain ⟨v, hv, hzv⟩ := exists_le_apply_of_mem_convexHull (ℓ := ℓ) hz
    obtain ⟨hvp, hvσ⟩ := Finset.mem_erase.1 hv
    exact hzv.trans_lt (hlow σ hσ hpσ v hvσ hvp)
  have hzσ : z ∈ convexHull ℝ (σ : Set (Fin m → ℝ)) :=
    convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset p σ)) hz
  have hℓx : ℓ ((1 - s) • p + s • z) = (1 - s) * ℓ p + s * ℓ z := by
    simp only [map_add, map_smul, smul_eq_mul]
  have hpos : 0 < ℓ p - ℓ z := by linarith
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, s₀ = (ℓ p - c) / (ℓ p - ℓ z) := ⟨_, rfl⟩
  have hs₀p : 0 < s₀ := hs₀ ▸ div_pos (by linarith) hpos
  have hs₀1 : s₀ ≤ 1 := hs₀ ▸ (div_le_one₀ hpos).2 (by linarith)
  have hss₀ : s ≤ s₀ := by
    rw [hs₀, le_div_iff₀ hpos]
    rw [hℓx] at hcx
    nlinarith
  have hs₀e : s₀ * (ℓ p - ℓ z) = ℓ p - c := by rw [hs₀]; field_simp
  refine ⟨(1 - s₀) • p + s₀ • z, ?_, ?_, s / s₀, ⟨div_nonneg hs.1 hs₀p.le,
    (div_le_one₀ hs₀p).2 hss₀⟩, ?_⟩
  · exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hpσ) hzσ
      ⟨1 - s₀, s₀, by linarith, hs₀p.le, by ring, rfl⟩
  · simp only [map_add, map_smul, smul_eq_mul]
    linear_combination -hs₀e
  · obtain ⟨s', hs'⟩ : ∃ s', s' = s / s₀ := ⟨_, rfl⟩
    have h1 : s' * s₀ = s := by rw [hs']; field_simp
    rw [← hs', ← h1]
    module

/-- **The star above `c` is the cone from `p` over its level-`c` slice** (up to the apex). -/
theorem starAbove_subset_insert :
    starAbove K ℓ p c ⊆ insert p (convexJoin ℝ {p} (starSlice K ℓ p c)) := by
  intro x hx
  by_cases hxp : x = p
  · exact Or.inl hxp
  refine Or.inr ?_
  obtain ⟨σ, hσ, hpσ, hxσ, hcx⟩ := mem_starAbove_iff.1 hx
  obtain ⟨y, hyσ, hyc, s, hs, rfl⟩ := exists_of_mem_starAbove hlow hc hσ hpσ hxσ hcx hxp
  exact mem_convexJoin_singleton_iff.2
    ⟨y, ⟨mem_starAbove_iff.2 ⟨σ, hσ, hpσ, hyσ, hyc.ge⟩, hyc⟩, s, hs, rfl⟩

omit hlow in
theorem convexJoin_subset_starAbove :
    convexJoin ℝ {p} (starSlice K ℓ p c) ⊆ starAbove K ℓ p c := by
  intro y hy
  obtain ⟨x, ⟨hxS, hxc⟩, s, hs, rfl⟩ := mem_convexJoin_singleton_iff.1 hy
  obtain ⟨σ, hσ, hpσ, hxσ, -⟩ := mem_starAbove_iff.1 hxS
  refine mem_starAbove_iff.2 ⟨σ, hσ, hpσ, (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ hpσ) hxσ ⟨1 - s, s, by linarith [hs.2], hs.1, by ring, rfl⟩, ?_⟩
  have hxc' : ℓ x = c := hxc
  simp only [map_add, map_smul, smul_eq_mul, hxc']
  nlinarith [hs.2]

theorem starAbove_eq_convexJoin (hX : (starSlice K ℓ p c).Nonempty) :
    starAbove K ℓ p c = convexJoin ℝ {p} (starSlice K ℓ p c) := by
  refine Subset.antisymm (fun x hx => ?_) (convexJoin_subset_starAbove hc)
  rcases starAbove_subset_insert hlow hc hx with rfl | h
  · obtain ⟨y, hy⟩ := hX
    exact mem_convexJoin_singleton_iff.2 ⟨y, hy, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
  · exact h

omit hc in
/-- **The star above `c` misses the slab parts of the faces away from `p`.** -/
theorem disjoint_starAbove_slabAway : Disjoint (starAbove K ℓ p c) (slabAway K ℓ p c d) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  obtain ⟨σ, hσ, hpσ, hxσ, hcx⟩ := mem_starAbove_iff.1 hx
  obtain ⟨τ, hτ, hpτ, hxτ, -⟩ := mem_slabAway_iff.1 hx'
  have hxi : x ∈ convexHull ℝ ((σ : Set (Fin m → ℝ)) ∩ τ) := by
    rw [← Geometry.SimplicialComplex.convexHull_inter_convexHull hσ hτ]
    exact ⟨hxσ, hxτ⟩
  obtain ⟨v, hv, hxv⟩ := exists_le_apply_of_mem_convexHull (ℓ := ℓ) hxi
  have hvp : v ≠ p := fun h => hpτ (h ▸ hv.2)
  linarith [hlow σ hσ hpσ v hv.1 hvp]

/-- **The slab part of `|K|` splits into the star above `c` and the faces away from `p`.** -/
theorem space_inter_slab_eq_starAbove_union (hd : ℓ p ≤ d) :
    K.space ∩ {y | ℓ y ∈ Icc c d} = starAbove K ℓ p c ∪ slabAway K ℓ p c d := by
  ext x
  constructor
  · rintro ⟨hxK, hxcd⟩
    obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hxK
    by_cases hpσ : p ∈ σ
    · exact Or.inl (mem_starAbove_iff.2 ⟨σ, hσ, hpσ, hxσ, hxcd.1⟩)
    · exact Or.inr (mem_slabAway_iff.2 ⟨σ, hσ, hpσ, hxσ, hxcd⟩)
  · rintro (hx | hx)
    · obtain ⟨σ, hσ, hpσ, hxσ, hcx⟩ := mem_starAbove_iff.1 hx
      exact ⟨Geometry.SimplicialComplex.convexHull_subset_space hσ hxσ,
        hcx, (apply_le_of_mem_convexHull hlow hc hσ hpσ hxσ).trans hd⟩
    · obtain ⟨σ, hσ, -, hxσ, hxcd⟩ := mem_slabAway_iff.1 hx
      exact ⟨Geometry.SimplicialComplex.convexHull_subset_space hσ hxσ, hxcd⟩

/-- **The component of a local maximum `p` in a slab `c ≤ ℓ ≤ d` (with no neighbour of `p`
in it) is the star of `p` above `c`.** -/
theorem connectedComponentIn_slab_eq_starAbove (hKf : K.faces.Finite) (hp : p ∈ K.vertices)
    (hd : ℓ p ≤ d) :
    connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p = starAbove K ℓ p c := by
  have hpS := mem_starAbove_self (K := K) (ℓ := ℓ) hp hc.le
  rw [space_inter_slab_eq_starAbove_union hlow hc hd]
  refine Subset.antisymm ?_ ((isPreconnected_starAbove hc.le).subset_connectedComponentIn hpS
    subset_union_left)
  refine subset_left_of_isPreconnected (isClosed_starAbove hKf) (isClosed_slabAway hKf)
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) ?_
    (mem_connectedComponentIn (Or.inl hpS)) hpS
  rw [(disjoint_starAbove_slabAway (d := d) hlow).inter_eq, inter_empty]

/-! ### The slice of the star is preconnected -/

omit hlow hc in
/-- A punctured ball of the plane is preconnected. -/
theorem isPreconnected_ball_sdiff_singleton (z : Fin 2 → ℝ) (ρ : ℝ) :
    IsPreconnected (ball z ρ \ {z}) := by
  have hrank : 1 < Module.rank ℝ (Fin 2 → ℝ) := by
    rw [rank_fin_fun]; norm_num
  have heq : ball z ρ \ {z} =
      (fun q : ℝ × (Fin 2 → ℝ) => z + q.1 • q.2) '' (Ioo 0 ρ ×ˢ sphere 0 1) := by
    ext y
    constructor
    · rintro ⟨hy, hyz⟩
      have hpos : 0 < ‖y - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hyz)
      refine ⟨(‖y - z‖, ‖y - z‖⁻¹ • (y - z)), ⟨⟨hpos, ?_⟩, ?_⟩, ?_⟩
      · rw [← dist_eq_norm]; exact hy
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
      · simp only
        rw [smul_inv_smul₀ hpos.ne']
        abel
    · rintro ⟨⟨s, u⟩, ⟨⟨hs0, hsρ⟩, hu⟩, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hu
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one,
          Real.norm_eq_abs, abs_of_pos hs0]
        exact hsρ
      · intro h
        have h' : s • u = 0 := by
          have := congrArg (· - z) h
          simpa using this
        rcases smul_eq_zero.1 h' with h0 | h0
        · exact hs0.ne' h0
        · rw [h0, norm_zero] at hu; exact zero_ne_one hu
  rw [heq]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere hrank 0 1)).image _
    (Continuous.continuousOn (by fun_prop))

/-- The radial projection from `p` onto the level `c`. -/
noncomputable def levelProj (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (c : ℝ) (p y : Fin m → ℝ) : Fin m → ℝ :=
  p + ((ℓ p - c) / (ℓ p - ℓ y)) • (y - p)

omit hlow hc in
theorem continuousOn_levelProj :
    ContinuousOn (levelProj ℓ c p) {y | ℓ y ≠ ℓ p} := by
  have h1 : ContinuousOn (fun y => (ℓ p - c) / (ℓ p - ℓ y)) {y | ℓ y ≠ ℓ p} :=
    continuousOn_const.div (continuousOn_const.sub ℓ.continuous.continuousOn)
      fun y hy => sub_ne_zero.2 (Ne.symm hy)
  have h2 : ContinuousOn (fun y : Fin m → ℝ => y - p) {y | ℓ y ≠ ℓ p} :=
    (continuous_id.sub continuous_const).continuousOn
  exact continuousOn_const.add (h1.smul h2)

omit hlow in
theorem levelProj_lineMap {x : Fin m → ℝ} (hx : ℓ x = c) {s : ℝ} (hs : s ≠ 0) :
    levelProj ℓ c p ((1 - s) • p + s • x) = x := by
  have hne : ℓ p - c ≠ 0 := sub_ne_zero.2 hc.ne'
  have hℓ : ℓ p - ℓ ((1 - s) • p + s • x) = s * (ℓ p - c) := by
    simp only [map_add, map_smul, smul_eq_mul, hx]; ring
  rw [levelProj, hℓ, div_mul_eq_div_div_swap, div_self hne,
    show (1 - s) • p + s • x - p = s • (x - p) by module, smul_smul, one_div,
    inv_mul_cancel₀ hs, one_smul, add_sub_cancel]

omit hlow in
theorem ne_of_mem_starSlice {x : Fin m → ℝ} (hx : x ∈ starSlice K ℓ p c) : x ≠ p := by
  rintro rfl
  exact hc.ne hx.2.symm

/-- Points of the star other than `p` lie strictly below `p` and project into the slice. -/
theorem levelProj_mem_starSlice {y : Fin m → ℝ} (hy : y ∈ starAbove K ℓ p c) (hyp : y ≠ p) :
    ℓ y ≠ ℓ p ∧ levelProj ℓ c p y ∈ starSlice K ℓ p c := by
  rcases starAbove_subset_insert hlow hc hy with h | h
  · exact absurd h hyp
  obtain ⟨x, hx, s, hs, rfl⟩ := mem_convexJoin_singleton_iff.1 h
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hyp (by simp)
  have hxc : ℓ x = c := hx.2
  refine ⟨fun h => ?_, by rw [levelProj_lineMap hc hxc hs0]; exact hx⟩
  simp only [map_add, map_smul, smul_eq_mul, hxc] at h
  have : s * (ℓ p - c) = 0 := by linarith
  rcases mul_eq_zero.1 this with h1 | h1
  · exact hs0 h1
  · exact hc.ne' (sub_eq_zero.1 h1)

/-- **The level-`c` slice of the star of a local maximum is preconnected and nonempty**: a
punctured planar neighbourhood of `p` in `|K|` is preconnected and the radial projection from `p`
maps it onto the slice. -/
theorem isPreconnected_starSlice (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
    (hp : p ∈ K.vertices) :
    IsPreconnected (starSlice K ℓ p c) ∧ (starSlice K ℓ p c).Nonempty := by
  have hpK : p ∈ K.space := Geometry.SimplicialComplex.vertices_subset_space hp
  obtain ⟨W, hWo, hpW, χ, ψ, hχ, hψ, hU, hψχ⟩ := hS p hpK
  -- the faces missing `p` stay away from `p`
  set R := ⋃ σ ∈ {σ | σ ∈ K.faces ∧ p ∉ σ}, convexHull ℝ (σ : Set (Fin m → ℝ)) with hR
  have hRc : IsClosed R :=
    (hKf.subset fun σ h => (show σ ∈ K.faces ∧ p ∉ σ from h).1).isClosed_biUnion fun σ _ =>
    σ.finite_toSet.isClosed_convexHull (𝕜 := ℝ)
  have hpR : p ∉ R := by
    rw [hR, mem_iUnion₂]
    rintro ⟨σ, ⟨hσ, hpσ⟩, h⟩
    exact hpσ ((Geometry.SimplicialComplex.vertex_mem_convexHull_iff hp hσ).1 h)
  set O := Rᶜ ∩ {y | c < ℓ y} with hO
  have hOo : IsOpen O := hRc.isOpen_compl.inter (isOpen_lt continuous_const ℓ.continuous)
  have hSO : ∀ y ∈ K.space, y ∈ O → y ∈ starAbove K ℓ p c := by
    intro y hyK hyO
    obtain ⟨σ, hσ, hyσ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hyK
    by_cases hpσ : p ∈ σ
    · exact mem_starAbove_iff.2 ⟨σ, hσ, hpσ, hyσ, hyO.2.le⟩
    · exact absurd (mem_iUnion₂.2 ⟨σ, ⟨hσ, hpσ⟩, hyσ⟩) hyO.1
  -- a ball of the chart around `χ p` carried into `O`
  have hVo : IsOpen (χ '' (K.space ∩ W) ∩ ψ ⁻¹' O) := hψ.isOpen_inter_preimage hU hOo
  have hχp : χ p ∈ χ '' (K.space ∩ W) ∩ ψ ⁻¹' O :=
    ⟨mem_image_of_mem χ ⟨hpK, hpW⟩, by
      change ψ (χ p) ∈ O
      rw [hψχ p ⟨hpK, hpW⟩]
      exact ⟨hpR, hc⟩⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hVo (χ p) hχp
  set N := ψ '' (ball (χ p) ρ \ {χ p}) with hN
  have hNsub : ∀ y ∈ N, y ∈ starAbove K ℓ p c ∧ y ≠ p := by
    rintro _ ⟨z, ⟨hz, hzp⟩, rfl⟩
    obtain ⟨⟨w, hw, rfl⟩, hwO⟩ := hball hz
    have hψw : ψ (χ w) = w := hψχ w hw
    rw [mem_preimage, hψw] at hwO
    rw [hψw]
    refine ⟨hSO w hw.1 hwO, fun h => hzp ?_⟩
    rw [h]
    rfl
  have hNc : IsPreconnected N :=
    (isPreconnected_ball_sdiff_singleton (χ p) ρ).image ψ (hψ.mono fun z hz => (hball hz.1).1)
  have hπN : levelProj ℓ c p '' N = starSlice K ℓ p c := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hyS, hyp⟩ := hNsub y hy
      exact (levelProj_mem_starSlice hlow hc hyS hyp).2
    · -- points of the segment from `p` to `x` close to `p` lie in `N`
      have hxp := ne_of_mem_starSlice hc hx
      set g : ℝ → Fin m → ℝ := fun s => (1 - s) • p + s • x with hg
      have hgc : Continuous g := by rw [hg]; fun_prop
      have hg0 : g 0 = p := by simp [hg]
      have hgS : ∀ s ∈ Icc (0 : ℝ) 1, g s ∈ K.space := fun s hs =>
        starAbove_subset_space (convexJoin_subset_starAbove hc
          (mem_convexJoin_singleton_iff.2 ⟨x, hx, s, hs, rfl⟩))
      have hgt : Tendsto g (𝓝[>] 0) (𝓝[K.space ∩ W] p) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · exact (hg0 ▸ hgc.tendsto 0).mono_left nhdsWithin_le_nhds
        · have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
          have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ∈ W :=
            ((hg0 ▸ hgc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (hWo.mem_nhds hpW)
          filter_upwards [h1, h2] with s hs hsW
          exact ⟨hgS s (Ioo_subset_Icc_self hs), hsW⟩
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), χ (g s) ∈ ball (χ p) ρ :=
        ((hχ p ⟨hpK, hpW⟩).tendsto.comp hgt).eventually (ball_mem_nhds _ hρ)
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
      have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), g s ∈ K.space ∩ W := tendsto_nhdsWithin_iff.1 hgt |>.2
      obtain ⟨s, hs, hsχ, hsW⟩ := (h1.and (hev.and h2)).exists
      have hψg : ψ (χ (g s)) = g s := hψχ _ hsW
      have hgp : g s ≠ p := by
        intro h
        have : s • (x - p) = 0 := by
          have e : g s - p = s • (x - p) := by simp only [hg]; module
          rw [← e, h, sub_self]
        rcases smul_eq_zero.1 this with h0 | h0
        · exact hs.1.ne' h0
        · exact hxp (sub_eq_zero.1 h0)
      refine ⟨g s, ⟨χ (g s), ⟨hsχ, fun h => hgp ?_⟩, hψg⟩, levelProj_lineMap hc hx.2 hs.1.ne'⟩
      rw [← hψg, mem_singleton_iff.1 h, hψχ p ⟨hpK, hpW⟩]
  refine ⟨hπN ▸ hNc.image _ (continuousOn_levelProj.mono fun y hy =>
    (levelProj_mem_starSlice hlow hc (hNsub y hy).1 (hNsub y hy).2).1), ?_⟩
  rw [← hπN]
  obtain ⟨u, hu⟩ : (sphere (0 : Fin 2 → ℝ) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
  have hmem : χ p + (ρ / 2) • u ∈ ball (χ p) ρ \ {χ p} := by
    rw [mem_sphere_zero_iff_norm] at hu
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_eq_abs,
        abs_of_pos (half_pos hρ)]
      exact half_lt_self hρ
    · have : (ρ / 2) • u = 0 := by
        have := congrArg (· - χ p) (mem_singleton_iff.1 h)
        simpa using this
      rcases smul_eq_zero.1 this with h0 | h0
      · exact (half_pos hρ).ne' h0
      · rw [h0, norm_zero] at hu; exact zero_ne_one hu
  exact ⟨_, ⟨_, mem_image_of_mem ψ hmem, rfl⟩⟩

/-- **The level-`c` slice of the star of a local maximum is one slice polygon** when `c` is not a
vertex height. -/
theorem exists_isSimplePolygon_starSlice (hm : 1 < m) (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) (hp : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ c) :
    ∃ l, IsSimplePolygon l ∧ polygonSet l = starSlice K ℓ p c := by
  classical
  obtain ⟨L, hLs, hLd, hLU⟩ := IsLocallyPlanar.exists_slice_polygons hm hKf hS hoff
  obtain ⟨hXc, x₀, hx₀⟩ := isPreconnected_starSlice hlow hc hKf hS hp
  have hXsl : starSlice K ℓ p c ⊆ ⋃ l ∈ L, polygonSet l := fun x hx => by
    rw [hLU]; exact ⟨starAbove_subset_space hx.1, hx.2⟩
  obtain ⟨l₀, hl₀, hx₀l⟩ := mem_iUnion₂.1 (hXsl hx₀)
  have hslab := space_inter_slab_eq_starAbove_union (d := ℓ p) hlow hc le_rfl
  -- the polygon through `x₀` lies in the star
  have hl₀S : polygonSet l₀ ⊆ starAbove K ℓ p c := by
    refine subset_left_of_isPreconnected (isClosed_starAbove hKf)
      (isClosed_slabAway (ℓ := ℓ) (p := p) (c := c) (d := ℓ p) hKf)
      (isPreconnected_polygonSet l₀) ?_ ?_ hx₀l hx₀.1
    · intro x hx
      have hx' : x ∈ K.space ∩ {x | ℓ x = c} := hLU ▸ mem_iUnion₂.2 ⟨l₀, hl₀, hx⟩
      rw [← hslab]
      exact ⟨hx'.1, by rw [mem_ofPred_eq, hx'.2]; exact ⟨le_rfl, hc.le⟩⟩
    · rw [(disjoint_starAbove_slabAway (d := ℓ p) hlow).inter_eq, inter_empty]
  refine ⟨l₀, hLs l₀ hl₀, Subset.antisymm (fun x hx => ⟨hl₀S hx, ?_⟩) ?_⟩
  · have hx' : x ∈ K.space ∩ {x | ℓ x = c} := hLU ▸ mem_iUnion₂.2 ⟨l₀, hl₀, hx⟩
    exact hx'.2
  · -- the slice is preconnected, so it is the polygon through `x₀`
    have hD₂ : IsClosed (⋃ l ∈ L.erase l₀, polygonSet l) :=
      (L.erase l₀).finite_toSet.isClosed_biUnion fun l _ => (isCompact_polygonSet l).isClosed
    refine subset_left_of_isPreconnected (isCompact_polygonSet l₀).isClosed hD₂ hXc ?_ ?_ hx₀ hx₀l
    · intro x hx
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 (hXsl hx)
      by_cases hll : l = l₀
      · exact Or.inl (hll ▸ hxl)
      · exact Or.inr (mem_iUnion₂.2 ⟨l, Finset.mem_erase.2 ⟨hll, hl⟩, hxl⟩)
    · refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨-, hx₁, hx₂⟩ := hx
      obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx₂
      obtain ⟨hll, hl⟩ := Finset.mem_erase.1 hl
      exact Set.disjoint_left.1 (hLd hl₀ hl (Ne.symm hll)) hx₁ hxl

end Max

/-! ### Cones in `ℝ³` -/

section Three

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {c d : ℝ}

/-- **The local maximum model of the base case.** Let `K` be a finite complex in `ℝ³` with locally
planar space, `p` a vertex whose neighbours all lie strictly below the level `c < ℓ p`, `c` not a
vertex height and `d ≥ ℓ p`. Then the component of `p` in the slab part `|K| ∩ {c ≤ ℓ ≤ d}` is the
cone from `p` over its level-`c` slice, which is a simple polygon, and this cone capped by any
planar disk of the level with the polygon as its rim bounds the cone over the disk. -/
theorem exists_isPLBallFilling_cone_of_max (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
    (hp : p ∈ K.vertices) (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < c)
    (hc : c < ℓ p) (hd : ℓ p ≤ d) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ c) :
    ∃ l, IsSimplePolygon l ∧
      polygonSet l = connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p ∩ {x | ℓ x = c} ∧
      connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p = convexJoin ℝ {p} (polygonSet l) ∧
      ∀ D ⊆ {x | ℓ x = c}, ∀ Ψ : PLHomeo D (closedDisk 2), chartRim Ψ = polygonSet l →
        IsPLBallFilling 3 (D ∪ connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p)
          (convexJoin ℝ {p} D) := by
  obtain ⟨l, hl, hlX⟩ := exists_isSimplePolygon_starSlice hlow hc (by norm_num) hKf hS hp hoff
  have hX : (starSlice K ℓ p c).Nonempty := (isPreconnected_starSlice hlow hc hKf hS hp).2
  have hcomp := connectedComponentIn_slab_eq_starAbove hlow hc hKf hp hd
  have hcone : connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p =
      convexJoin ℝ {p} (polygonSet l) := by
    rw [hcomp, starAbove_eq_convexJoin hlow hc hX, hlX]
  refine ⟨l, hl, by rw [hcomp, hlX]; rfl, hcone, fun D hD Ψ hΨ => ?_⟩
  have h := isPLBallFilling_convexJoin_of_level (n := 2) ℓ hD hc.ne' Ψ
  rw [chartBoundary_eq_chartRim, hΨ] at h
  rw [hcone]
  exact h

/-- The same, with a planar cap: the slice polygon bounds a planar disk `D` of the level meeting the
component exactly in the polygon, and the capped component bounds the cone over `D`. -/
theorem exists_isPLBallFilling_cone_of_max' (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
    (hℓ : ℓ ≠ 0) (hp : p ∈ K.vertices) (hlow : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → ℓ v < c)
    (hc : c < ℓ p) (hd : ℓ p ≤ d) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ c) :
    ∃ D, D ⊆ {x | ℓ x = c} ∧
      D ∩ connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p =
        connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p ∩ {x | ℓ x = c} ∧
      IsPLBallFilling 3 (D ∪ connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p)
        (convexJoin ℝ {p} D) := by
  obtain ⟨l, hl, hlev, hcone, hfill⟩ :=
    exists_isPLBallFilling_cone_of_max hKf hS hp hlow hc hd hoff
  have hlc : polygonSet l ⊆ {x | ℓ x = c} := by rw [hlev]; exact inter_subset_right
  obtain ⟨-, D, hlD, hD, Ψ, hΨ⟩ := hl.exists_isPLDisk_of_level hℓ hlc
  have hrim : chartRim Ψ = polygonSet l := by
    ext x
    constructor
    · rintro ⟨hxD, hx⟩
      exact (hΨ ⟨x, hxD⟩).1 hx
    · intro hx
      exact ⟨hlD hx, (hΨ ⟨x, hlD hx⟩).2 hx⟩
  refine ⟨D, hD, Subset.antisymm ?_ ?_, hfill D hD Ψ hrim⟩
  · rintro x ⟨hxD, hx⟩
    exact ⟨hx, hD hxD⟩
  · rintro x hx
    refine ⟨hlD ?_, hx.1⟩
    rw [hlev]
    exact hx

/-- **The local minimum model of the base case**: the same with all neighbours of `p` strictly
above the level `d > ℓ p` (apply the maximum model to `-ℓ`). -/
theorem exists_isPLBallFilling_cone_of_min (hKf : K.faces.Finite) (hS : IsLocallyPlanar K.space)
    (hℓ : ℓ ≠ 0) (hp : p ∈ K.vertices) (hhigh : ∀ σ ∈ K.faces, p ∈ σ → ∀ v ∈ σ, v ≠ p → d < ℓ v)
    (hd : ℓ p < d) (hc : c ≤ ℓ p) (hoff : ∀ v ∈ K.vertices, ℓ v ≠ d) :
    ∃ D, D ⊆ {x | ℓ x = d} ∧
      D ∩ connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p =
        connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p ∩ {x | ℓ x = d} ∧
      IsPLBallFilling 3 (D ∪ connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc c d}) p)
        (convexJoin ℝ {p} D) := by
  have hneg : ∀ y, (-ℓ) y = -(ℓ y) := fun y => rfl
  have hslab : {y : Fin 3 → ℝ | ℓ y ∈ Icc c d} = {y | (-ℓ) y ∈ Icc (-d) (-c)} := by
    ext y
    simp only [mem_ofPred_eq, mem_Icc, hneg, neg_le_neg_iff]
    exact and_comm
  have hlev : {x : Fin 3 → ℝ | ℓ x = d} = {x | (-ℓ) x = -d} := by
    ext y
    simp only [mem_ofPred_eq, hneg, neg_inj]
  rw [hslab, hlev]
  exact exists_isPLBallFilling_cone_of_max' hKf hS (neg_ne_zero.2 hℓ) hp
    (fun σ hσ hpσ v hv hvp => by
      rw [hneg, neg_lt_neg_iff]
      exact hhigh σ hσ hpσ v hv hvp)
    (by simp only [hneg, neg_lt_neg_iff]; exact hd)
    (by simp only [hneg, neg_le_neg_iff]; exact hc)
    (fun v hv h => hoff v hv (by simpa using h))

end Three

end FCT.Geometry
