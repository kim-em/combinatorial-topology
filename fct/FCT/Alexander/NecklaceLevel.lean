module

public import FCT.Alexander.NecklaceChain

/-!
# Level data at the vertex level: more caps, rims at the vertex, the middle square

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10).

* **More caps** (`IsWalledLevelData.mono_caps`, **`IsWalledLevelData.union_caps_of_level`**):
  walled level data stay valid when caps are added that meet the curves only in rims, in
  particular caps lying at levels outside `R`. This adds the caps `E \ box` (at the level of `p`)
  and the old caps (at other levels) to the face level data of `eventually_face_levelData`.
* **The vertex lies on the rim of every cap at its level**
  (**`IsVertexLevelData.mem_chartRim_of_petal`**): if a petal polygon passes through `p`, a cap
  of the level of `p` containing `p` cannot contain a neighbourhood of `p` in the level, since the
  petal has points there that miss the caps. This is the hypothesis `p ∈ chartRim` of
  `PLHomeo.eventually_disk_sdiff_box`, for every cap through `p`.
* **The middle square** (`preimage_sphere_inter_level`, **`exists_middle_square`**): the trace
  `γ` of the box boundary `e⁻¹' sphere (e p) ρ` on the level of `p` is a simple polygon of that
  level, with any finitely many of its points as vertices (the square of the plane coordinates,
  `exists_sphere_polygon`, lifted by `chartLift`, then `IsSimplePolygon.exists_insert_finset`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Adding caps to walled level data -/

section MoreCaps

variable {X : Set (Fin 3 → ℝ)} {𝓔 𝓔' : Set (Set (Fin 3 → ℝ))} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {R : Finset ℝ} {N : Finset (Set (Fin 3 → ℝ))}

/-- **Walled level data stay valid for more caps**, if the new caps meet the curves only in their
rims. -/
theorem IsWalledLevelData.mono_caps (h : IsWalledLevelData X 𝓔 ℓ R N) (hsub : 𝓔 ⊆ 𝓔')
    (hrim : ∀ C ∈ N, ∀ E ∈ 𝓔', E ∉ 𝓔 → ∀ Ψ : PLHomeo E (closedDisk 2), C ∩ E ⊆ chartRim Ψ) :
    IsWalledLevelData X 𝓔' ℓ R N := by
  refine ⟨h.circle, h.level, h.pairwiseDisjoint, h.subset, fun C hC E hE Ψ => ?_,
    fun r hr => (h.slice r hr).trans (union_subset_union_left _ (sUnion_mono ?_))⟩
  · by_cases hE𝓔 : E ∈ 𝓔
    · exact h.rim C hC E hE𝓔 Ψ
    · exact hrim C hC E hE hE𝓔 Ψ
  · exact fun E ⟨hE, hEr⟩ => ⟨hsub hE, hEr⟩

/-- **Caps at levels off `R` can be added to walled level data**: the curves lie at the levels of
`R`, so they miss such caps. -/
theorem IsWalledLevelData.union_caps_of_level (h : IsWalledLevelData X 𝓔 ℓ R N)
    {𝓕 : Set (Set (Fin 3 → ℝ))} (h𝓕 : ∀ E ∈ 𝓕, ∃ s ∉ R, E ⊆ {x | ℓ x = s}) :
    IsWalledLevelData X (𝓔 ∪ 𝓕) ℓ R N := by
  refine h.mono_caps subset_union_left fun C hC E hE hE𝓔 Ψ => ?_
  have hE𝓕 : E ∈ 𝓕 := hE.resolve_left hE𝓔
  obtain ⟨s, hsR, hEs⟩ := h𝓕 E hE𝓕
  obtain ⟨r, hrR, hCr⟩ := h.level C hC
  rintro x ⟨hxC, hxE⟩
  exact (hsR (((hEs hxE).symm.trans (hCr hxC)) ▸ hrR)).elim

end MoreCaps

/-! ### The vertex is on the rim of the caps at its level -/

section RimVertex

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {S A : Set (Fin 3 → ℝ)}
  {L P : Finset (List (Fin 3 → ℝ))}

/-- **The vertex lies on the rim of every cap of its level through it**, as soon as a petal
polygon passes through it: a cap containing a neighbourhood of `p` in the level would contain
points of the petal other than `p`, but petals meet the caps at most in `p`. -/
theorem IsVertexLevelData.mem_chartRim_of_petal (hℓ : ℓ ≠ 0) (hD : IsVertexLevelData S A ℓ p L P)
    {l₀ : List (Fin 3 → ℝ)} (hl₀ : l₀ ∈ P) {E : Set (Fin 3 → ℝ)} (hEA : E ⊆ A)
    (hE : E ⊆ {x | ℓ x = ℓ p}) (hpE : p ∈ E) (Ψ : PLHomeo E (closedDisk 2)) :
    p ∈ chartRim Ψ := by
  by_contra hpr
  obtain ⟨ε, hε, hb⟩ := exists_ball_inter_level_subset hℓ Ψ hE hpE hpr
  obtain ⟨hsimp, hp⟩ := hD.petals l₀ hl₀
  obtain ⟨q, hql, hqp⟩ : ∃ q ∈ l₀, q ≠ p := by
    obtain ⟨a, b, t, rfl⟩ : ∃ a b t, l₀ = a :: b :: t := by
      match l₀, hsimp.three_le_length with
      | a :: b :: t, _ => exact ⟨a, b, t, rfl⟩
    have hab : a ≠ b := fun h =>
      (List.nodup_cons.1 hsimp.nodup).1 (h ▸ List.mem_cons_self)
    by_cases ha : a = p
    · exact ⟨b, by simp, fun h => hab (ha.trans h.symm)⟩
    · exact ⟨a, List.mem_cons_self, ha⟩
  have hcl := mem_closure_sdiff_pair (isPreconnected_polygonSet l₀) hp
    (mem_polygonSet_of_mem hql) hqp.symm
  obtain ⟨x, hx, hxp⟩ := Metric.mem_closure_iff.1 hcl ε hε
  have hxl : x ∈ polygonSet l₀ := hx.1
  have hxne : x ≠ p := fun h => hx.2 (Or.inl h)
  have hxlev : x ∈ {y | ℓ y = ℓ p} :=
    hD.polygonSet_subset_level (Finset.mem_union_right _ hl₀) hxl
  have hxE : x ∈ E := hb ⟨by rw [mem_ball, dist_comm]; exact hxp, hxlev⟩
  exact hxne (hD.inter_caps l₀ (Finset.mem_union_right _ hl₀) ⟨hxl, hEA hxE⟩)

end RimVertex

/-! ### The middle square of the box -/

section MiddleSquare

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ : ℝ}

/-- **The trace of the box boundary on the level of its centre**: in the plane coordinates, the
square of radius `ρ` about the centre. -/
theorem preimage_sphere_inter_level (he : ∀ x, e x 0 = ℓ x) :
    e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p} =
      {x | ℓ x = ℓ p ∧ chartTail e x ∈ sphere (chartTail e p) ρ} := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_sphere, mem_ofPred_eq, chartTail_apply]
  constructor
  · rintro ⟨h, hx⟩
    refine ⟨hx, ?_⟩
    rw [← dist_eq_dist_tail (by rw [he, he, hx])]
    exact h
  · rintro ⟨hx, h⟩
    refine ⟨?_, hx⟩
    rw [dist_eq_dist_tail (by rw [he, he, hx])]
    exact h

/-- **The middle square is a simple polygon of the level of `p`**, with any finitely many of its
points as vertices. -/
theorem exists_middle_square (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) (F : Finset (Fin 3 → ℝ))
    (hF : (F : Set (Fin 3 → ℝ)) ⊆ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) :
    ∃ g : List (Fin 3 → ℝ), IsSimplePolygon g ∧
      polygonSet g = e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p} ∧ ∀ y ∈ F, y ∈ g := by
  set z := chartTail e p
  have hc : ∀ s : ℝ, |s| = 1 → z + (fun _ => s * ρ) ∈ sphere z ρ := fun s hs => by
    rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, pi_norm_const, Real.norm_eq_abs, abs_mul,
      hs, one_mul, abs_of_pos hρ]
  have hne : z + (fun _ => (1 : ℝ) * ρ) ≠ z + (fun _ => (-1 : ℝ) * ρ) := fun h => by
    have h0 : (1 : ℝ) * ρ = -1 * ρ := congrFun (add_left_cancel h) 0
    linarith
  obtain ⟨m₁, m₂, hg, hgS⟩ := exists_sphere_polygon hρ (hc 1 (by simp)) (hc (-1) (by simp)) hne
  set f := chartLift e (ℓ p)
  have hg' := hg.map_of_injOn f (chartLift_injective (ℓ p)).injOn
  have hgS' : polygonSet (((z + (fun _ => (1 : ℝ) * ρ)) :: (m₁ ++ (z + (fun _ => (-1 : ℝ) * ρ)) ::
      m₂)).map f) = e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p} := by
    rw [polygonSet_map, hgS, image_chartLift he, preimage_sphere_inter_level he]
  obtain ⟨g, hg'', hgS'', hF''⟩ := hg'.exists_insert_finset F (hgS'.symm ▸ hF)
  exact ⟨g, hg'', hgS''.trans hgS', hF''⟩

end MiddleSquare

/-! ### Opposite sides at a transverse crossing of the cut -/

section Crossing

variable {D₁ D₂ T : Set (Fin 3 → ℝ)}

/-- **The half-disk argument at a crossing of the cut.** Let the box boundary `D₁ ∪ D₂` be cut
along `T = D₁ ∩ D₂`, the common rim of the disks. Suppose that near a point `q ∈ T` (in an open
set `O`) the boundary is a convex set `W` (a wall face) and the cut is the zero set in `W` of an
affine function `φ` (the trace of one triangle). If `q` lies strictly between two points `u`,
`w` of `W` with `φ u ≠ 0`, and the open segments from `u` to `q` and from `q` to `w` lie on the
boundary off the cut, then the two closed segments lie in opposite disks. -/
theorem subset_and_subset_or_of_crossing (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) (h₁ : chartRim d₁ = T) (h₂ : chartRim d₂ = T)
    (hII : D₁ ∩ D₂ = T) {q u w : Fin 3 → ℝ} (hq : q ∈ T) {O W : Set (Fin 3 → ℝ)}
    (hO : IsOpen O) (hqO : q ∈ O) (hW : Convex ℝ W) (hWO : (D₁ ∪ D₂) ∩ O = W ∩ O)
    (φ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hTO : T ∩ O = W ∩ O ∩ {x | φ x = 0}) (hu : u ∈ W) (hw : w ∈ W)
    (hquw : q ∈ openSegment ℝ u w) (hφu : φ u ≠ 0)
    (hus : openSegment ℝ u q ⊆ (D₁ ∪ D₂) \ T) (hws : openSegment ℝ q w ⊆ (D₁ ∪ D₂) \ T) :
    (segment ℝ u q ⊆ D₁ ∧ segment ℝ q w ⊆ D₂) ∨ (segment ℝ u q ⊆ D₂ ∧ segment ℝ q w ⊆ D₁) := by
  have hφc : Continuous φ := φ.continuous_of_finiteDimensional
  have hqTO : q ∈ T ∩ O := ⟨hq, hqO⟩
  rw [hTO] at hqTO
  have hqW : q ∈ W := hqTO.1.1
  have hφq : φ q = 0 := hqTO.2
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO q hqO
  set A := W ∩ ball q ε ∩ {x | 0 < φ x} with hA
  set B := W ∩ ball q ε ∩ {x | φ x < 0} with hB
  have hconv : ∀ s : Set ℝ, Convex ℝ s → Convex ℝ (W ∩ ball q ε ∩ {x | φ x ∈ s}) :=
    fun s hs => (hW.inter (convex_ball q ε)).inter (hs.affine_preimage φ)
  have hAc : IsPreconnected A := (hconv (Ioi 0) (convex_Ioi 0)).isPreconnected
  have hBc : IsPreconnected B := (hconv (Iio 0) (convex_Iio 0)).isPreconnected
  have hoff : ∀ x ∈ W ∩ ball q ε, φ x ≠ 0 → x ∈ (D₁ ∪ D₂) \ T := by
    intro x ⟨hxW, hxb⟩ hφx
    have hxO : x ∈ O := hεO hxb
    have hx : x ∈ (D₁ ∪ D₂) ∩ O := by rw [hWO]; exact ⟨hxW, hxO⟩
    refine ⟨hx.1, fun hxT => hφx ?_⟩
    have : x ∈ T ∩ O := ⟨hxT, hxO⟩
    rw [hTO] at this
    exact this.2
  have hAs : A ⊆ (D₁ ∪ D₂) \ T := fun x hx => hoff x hx.1 (ne_of_gt hx.2)
  have hBs : B ⊆ (D₁ ∪ D₂) \ T := fun x hx => hoff x hx.1 (ne_of_lt hx.2)
  have hcov : ball q ε ∩ ((D₁ ∪ D₂) \ T) ⊆ A ∪ B := by
    rintro x ⟨hxb, hxD, hxT⟩
    have hx : x ∈ (D₁ ∪ D₂) ∩ O := ⟨hxD, hεO hxb⟩
    rw [hWO] at hx
    rcases lt_trichotomy (φ x) 0 with h | h | h
    · exact Or.inr ⟨⟨hx.1, hxb⟩, h⟩
    · refine (hxT ?_).elim
      have : x ∈ W ∩ O ∩ {x | φ x = 0} := ⟨hx, h⟩
      rw [← hTO] at this
      exact this.1
    · exact Or.inl ⟨⟨hx.1, hxb⟩, h⟩
  have hsides := subset_and_subset_or_of_mem_rim d₁ d₂ h₁ h₂ hII hq isOpen_ball
    (mem_ball_self hε) hAc hBc hAs hBs hcov
  -- an open segment ending at `q` off the cut lies on the side of its points near `q`
  have key : ∀ v ∈ W, φ v ≠ 0 → openSegment ℝ v q ⊆ (D₁ ∪ D₂) \ T →
      ∀ D : Set (Fin 3 → ℝ), (D = D₁ ∨ D = D₂) → (0 < φ v → A ⊆ D) → (φ v < 0 → B ⊆ D) →
      segment ℝ v q ⊆ D := by
    intro v hv hφv hvs D hD hpos hneg
    have hvq : v ≠ q := fun h => hφv (h ▸ hφq)
    have hlim : Filter.Tendsto (fun t : ℝ => AffineMap.lineMap q v t) (𝓝[>] 0) (𝓝 q) := by
      have hc : Continuous fun t : ℝ => AffineMap.lineMap q v t := AffineMap.lineMap_continuous
      have := hc.tendsto' 0 q (by simp)
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨t, htb, ht⟩ := ((hlim.eventually (isOpen_ball.mem_nhds (mem_ball_self hε))).and
      (Ioo_mem_nhdsGT one_pos)).exists
    set x := AffineMap.lineMap q v t with hx
    have hxs : x ∈ openSegment ℝ v q := by
      rw [openSegment_symm, openSegment_eq_image_lineMap]
      exact ⟨t, ht, rfl⟩
    have hxW : x ∈ W := hW.openSegment_subset hv hqW hxs
    have hφx : φ x = t * φ v := by
      rw [hx, AffineMap.apply_lineMap, hφq, AffineMap.lineMap_apply_module]
      simp
    have hxD : x ∈ D := by
      rcases lt_or_gt_of_ne hφv with h | h
      · exact hneg h ⟨⟨hxW, htb⟩, show φ x < 0 by rw [hφx]; exact mul_neg_of_pos_of_neg ht.1 h⟩
      · exact hpos h ⟨⟨hxW, htb⟩, show 0 < φ x by rw [hφx]; exact mul_pos ht.1 h⟩
    have hsideOS : openSegment ℝ v q ⊆ D := by
      rcases subset_or_subset_of_sdiff d₁ d₂ (convex_openSegment v q).isPreconnected
          (fun y hy => (hvs hy).1)
          (eq_empty_of_forall_notMem fun y ⟨hy, hyT⟩ => (hvs hy).2 (hII ▸ hyT)) with h | h <;>
        rcases hD with rfl | rfl
      · exact h
      · exact ((hvs hxs).2 (hII ▸ ⟨h hxs, hxD⟩)).elim
      · exact ((hvs hxs).2 (hII ▸ ⟨hxD, h hxs⟩)).elim
      · exact h
    have hDc : IsClosed D := by rcases hD with rfl | rfl <;> assumption
    exact segment_subset_closure_openSegment.trans (closure_minimal hsideOS hDc)
  -- `φ w` has the sign opposite to `φ u`
  have hφw : φ w ≠ 0 ∧ (0 < φ u ↔ φ w < 0) := by
    rw [openSegment_eq_image_lineMap] at hquw
    obtain ⟨t, ht, hqt⟩ := hquw
    have h0 : (1 - t) * φ u + t * φ w = 0 := by
      rw [← hφq, ← hqt, AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp [smul_eq_mul]
    have ht0 := ht.1
    have ht1 : 0 < 1 - t := by linarith [ht.2]
    refine ⟨fun h => hφu ?_, ⟨fun h => ?_, fun h => ?_⟩⟩
    · rw [h, mul_zero, add_zero] at h0
      exact (mul_eq_zero.1 h0).resolve_left ht1.ne'
    · nlinarith
    · nlinarith
  have hws' : openSegment ℝ w q ⊆ (D₁ ∪ D₂) \ T := by rw [openSegment_symm]; exact hws
  have hsegw : ∀ D, segment ℝ w q ⊆ D → segment ℝ q w ⊆ D := fun D h => by
    rw [segment_symm]; exact h
  rcases hsides with ⟨hA₁, hB₂⟩ | ⟨hA₂, hB₁⟩
  · rcases lt_or_gt_of_ne hφu with h | h
    · right
      exact ⟨key u hu hφu hus D₂ (Or.inr rfl) (fun h' => absurd h' (not_lt.2 h.le)) fun _ => hB₂,
        hsegw D₁ (key w hw hφw.1 hws' D₁ (Or.inl rfl) (fun _ => hA₁)
          fun h' => absurd (hφw.2.2 h') (not_lt.2 h.le))⟩
    · left
      exact ⟨key u hu hφu hus D₁ (Or.inl rfl) (fun _ => hA₁) fun h' => absurd h' (not_lt.2 h.le),
        hsegw D₂ (key w hw hφw.1 hws' D₂ (Or.inr rfl)
          (fun h' => absurd (hφw.2.1 h) (not_lt.2 h'.le)) fun _ => hB₂)⟩
  · rcases lt_or_gt_of_ne hφu with h | h
    · left
      exact ⟨key u hu hφu hus D₁ (Or.inl rfl) (fun h' => absurd h' (not_lt.2 h.le)) fun _ => hB₁,
        hsegw D₂ (key w hw hφw.1 hws' D₂ (Or.inr rfl) (fun _ => hA₂)
          fun h' => absurd (hφw.2.2 h') (not_lt.2 h.le))⟩
    · right
      exact ⟨key u hu hφu hus D₂ (Or.inr rfl) (fun _ => hA₂) fun h' => absurd h' (not_lt.2 h.le),
        hsegw D₁ (key w hw hφw.1 hws' D₁ (Or.inl rfl)
          (fun h' => absurd (hφw.2.1 h) (not_lt.2 h'.le)) fun _ => hB₁)⟩

/-- **An edge off the cut lies in one disk.** -/
theorem segment_subset_or_of_openSegment (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) (hII : D₁ ∩ D₂ = T) {u w : Fin 3 → ℝ}
    (hs : openSegment ℝ u w ⊆ (D₁ ∪ D₂) \ T) :
    segment ℝ u w ⊆ D₁ ∨ segment ℝ u w ⊆ D₂ := by
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hcl : segment ℝ u w ⊆ closure (openSegment ℝ u w) := segment_subset_closure_openSegment
  rcases subset_or_subset_of_sdiff d₁ d₂ (convex_openSegment u w).isPreconnected
      (fun y hy => (hs hy).1)
      (eq_empty_of_forall_notMem fun y ⟨hy, hyT⟩ => (hs hy).2 (hII ▸ hyT)) with h | h
  · exact Or.inl (hcl.trans (closure_minimal h hD₁c))
  · exact Or.inr (hcl.trans (closure_minimal h hD₂c))

end Crossing

/-! ### The wall near a point of the middle square -/

section Wall

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ : ℝ}

/-- On a set where all coordinates of `v` but the `i`-th are below `ρ` in absolute value, `v` has
sup norm `ρ` exactly when its `i`-th coordinate has absolute value `ρ`. -/
theorem norm_eq_iff_of_lt {v : Fin 3 → ℝ} {i : Fin 3} (hρ : 0 < ρ)
    (h : ∀ k, k ≠ i → |v k| < ρ) : ‖v‖ = ρ ↔ |v i| = ρ := by
  constructor
  · intro hv
    by_contra hvi
    have hlt : ∀ k, ‖v k‖ < ρ := fun k => by
      rw [Real.norm_eq_abs]
      by_cases hk : k = i
      · subst hk
        exact lt_of_le_of_ne (by rw [← Real.norm_eq_abs, ← hv]; exact norm_le_pi_norm v k) hvi
      · exact h k hk
    exact (ne_of_lt ((pi_norm_lt_iff hρ).2 hlt)) hv
  · intro hvi
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hρ.le).2 fun k => ?_) ?_
    · rw [Real.norm_eq_abs]
      by_cases hk : k = i
      · subst hk; exact hvi.le
      · exact (h k hk).le
    · rw [← hvi, ← Real.norm_eq_abs]; exact norm_le_pi_norm v i

/-- **The box boundary near a point of the middle square off the corners is a wall plane.** If
`q` lies on the box boundary at the level of `p`, and its two plane coordinates differ from those
of `p` by different amounts, then near `q` the box boundary is the vertical plane
`{s (e x i - e p i) = ρ}` of one coordinate `i ≠ 0` and a sign `s = ± 1`. -/
theorem exists_wall_nbhd (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) {q : Fin 3 → ℝ}
    (hq : q ∈ e ⁻¹' sphere (e p) ρ) (hql : ℓ q = ℓ p)
    (hcorner : |e q 1 - e p 1| ≠ |e q 2 - e p 2|) :
    ∃ (i : Fin 3) (s : ℝ) (O : Set (Fin 3 → ℝ)), i ≠ 0 ∧ |s| = 1 ∧ IsOpen O ∧ q ∈ O ∧
      e ⁻¹' sphere (e p) ρ ∩ O = {x | s * (e x i - e p i) = ρ} ∩ O := by
  have hq' : ‖e q - e p‖ = ρ := by rw [← dist_eq_norm]; exact hq
  have hq0 : e q 0 - e p 0 = 0 := by rw [he, he, hql, sub_self]
  have hle : ∀ k, |e q k - e p k| ≤ ρ := fun k => by
    rw [← Real.norm_eq_abs, ← hq', ← Pi.sub_apply]; exact norm_le_pi_norm _ k
  have hcont : ∀ k : Fin 3, Continuous fun x : Fin 3 → ℝ => e x k - e p k := fun k =>
    ((continuous_apply k).comp e.continuous).sub continuous_const
  -- the wall coordinate `i` and the other plane coordinate `j`
  have main : ∀ i j : Fin 3, i ≠ 0 → j ≠ 0 → i ≠ j → (∀ k : Fin 3, k = 0 ∨ k = i ∨ k = j) →
      |e q j - e p j| < ρ → |e q i - e p i| = ρ →
      ∃ (i : Fin 3) (s : ℝ) (O : Set (Fin 3 → ℝ)), i ≠ 0 ∧ |s| = 1 ∧ IsOpen O ∧ q ∈ O ∧
        e ⁻¹' sphere (e p) ρ ∩ O = {x | s * (e x i - e p i) = ρ} ∩ O := by
    intro i j hi0 hj0 hij hk hj hi
    set s := (e q i - e p i) / ρ with hs
    have hsabs : |s| = 1 := by rw [hs, abs_div, hi, abs_of_pos hρ, div_self hρ.ne']
    have hsq : s * (e q i - e p i) = ρ := by
      rw [hs, div_mul_eq_mul_div, ← sq, ← sq_abs, hi, sq, mul_self_div_self]
    set O : Set (Fin 3 → ℝ) := {x | |e x 0 - e p 0| < ρ ∧ |e x j - e p j| < ρ ∧
      0 < s * (e x i - e p i)} with hO
    refine ⟨i, s, O, hi0, hsabs, ?_, ⟨by rw [hq0, abs_zero]; exact hρ, hj, by rw [hsq]; exact hρ⟩,
      ?_⟩
    · exact (isOpen_lt ((hcont 0).abs) continuous_const).inter
        ((isOpen_lt ((hcont j).abs) continuous_const).inter
          (isOpen_lt continuous_const (continuous_const.mul (hcont i))))
    · ext x
      simp only [mem_inter_iff, mem_preimage, mem_sphere, dist_eq_norm, mem_ofPred_eq]
      have habs : x ∈ O → |e x i - e p i| = s * (e x i - e p i) := fun hx => by
        have hpos := hx.2.2
        rcases abs_eq (zero_le_one' ℝ) |>.1 hsabs with h1 | h1
        · rw [h1, one_mul] at hpos ⊢; exact abs_of_pos hpos
        · rw [h1, neg_one_mul] at hpos ⊢; exact abs_of_neg (neg_pos.1 hpos)
      constructor
      · rintro ⟨hx, hxO⟩
        refine ⟨?_, hxO⟩
        have hk' : ∀ k, k ≠ i → |(e x - e p) k| < ρ := fun k hki => by
          rcases hk k with rfl | rfl | rfl
          · exact hxO.1
          · exact absurd rfl hki
          · exact hxO.2.1
        rw [← habs hxO]
        exact (norm_eq_iff_of_lt hρ hk').1 hx
      · rintro ⟨hx, hxO⟩
        refine ⟨?_, hxO⟩
        have hk' : ∀ k, k ≠ i → |(e x - e p) k| < ρ := fun k hki => by
          rcases hk k with rfl | rfl | rfl
          · exact hxO.1
          · exact absurd rfl hki
          · exact hxO.2.1
        rw [norm_eq_iff_of_lt hρ hk']
        rw [Pi.sub_apply, habs hxO]
        exact hx
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hk12 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  have hk21 : ∀ k : Fin 3, k = 0 ∨ k = 2 ∨ k = 1 := by decide
  -- one of the plane coordinates is at distance `ρ`
  have hmax : |e q 1 - e p 1| = ρ ∨ |e q 2 - e p 2| = ρ := by
    by_contra h
    push Not at h
    have hlt : ∀ k, ‖(e q - e p) k‖ < ρ := fun k => by
      rw [Real.norm_eq_abs, Pi.sub_apply]
      rcases hk12 k with rfl | rfl | rfl
      · rw [hq0, abs_zero]; exact hρ
      · exact lt_of_le_of_ne (hle 1) h.1
      · exact lt_of_le_of_ne (hle 2) h.2
    exact (ne_of_lt ((pi_norm_lt_iff hρ).2 hlt)) hq'
  rcases hmax with h | h
  · exact main 1 2 (by decide) (by decide) h12 hk12
      (lt_of_le_of_ne (hle 2) fun h' => hcorner (h.trans h'.symm)) h
  · exact main 2 1 (by decide) (by decide) h12.symm hk21
      (lt_of_le_of_ne (hle 1) fun h' => hcorner (h'.trans h.symm)) h

end Wall

end FCT.Geometry
