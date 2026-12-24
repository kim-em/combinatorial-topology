module

public import FCT.Alexander.CapPushFun
public import FCT.Alexander.CircleArc
public import FCT.Alexander.LocalLink

/-!
# The side on which the sphere leaves a flat cap

Part (a) of the cone push of `FCT.Alexander.CapPush`: let `E` be a flat cap of a relaxed thin
piece `S` lying in the level `ℓ = ℓ p` of the vertex `p`. Near every point `q ≠ p` of `E`, the
sphere leaves `E` on one side of the level only, and that side is the same for all such `q`.

* **Circles minus arcs** (`isPreconnected_diskBoundary_sdiff`,
  `isPreconnected_sdiff_of_homeomorph`): a closed circle minus a compact preconnected subset is
  preconnected (the subset is an arc of the square loop `squareLoop '' [a, b]` once the base point
  is moved off it, `exists_eq_image_squareLoop_Icc`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Circles minus arcs -/

section CircleMinusArc

theorem continuousOn_squareLoop : ContinuousOn squareLoop (Icc 0 8) :=
  isPiecewiseAffineOn_squareLoop.isPLOn.continuousOn

/-- The square boundary minus an arc `squareLoop '' [a, b]` with `0 < a ≤ b < 8` is the union of
the two arcs `squareLoop '' [0, a)` and `squareLoop '' (b, 8]`. -/
theorem diskBoundary_sdiff_image_squareLoop_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 8) :
    diskBoundary 2 \ squareLoop '' Icc a b = squareLoop '' Ico 0 a ∪ squareLoop '' Ioc b 8 := by
  ext w
  constructor
  · rintro ⟨hw, hwβ⟩
    rw [← image_squareLoop] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    by_cases hta : t < a
    · exact Or.inl ⟨t, ⟨ht.1, hta⟩, rfl⟩
    · refine Or.inr ⟨t, ⟨lt_of_not_ge fun htb => hwβ ⟨t, ⟨not_lt.1 hta, htb⟩, rfl⟩, ht.2⟩, rfl⟩
  · have hsub : ∀ s ∈ Icc a b, s ∈ Ico (0 : ℝ) 8 := fun s hs =>
      ⟨ha.le.trans hs.1, hs.2.trans_lt hb⟩
    rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · have ht8 : t < 8 := by linarith [ht.2]
      refine ⟨image_squareLoop ▸ mem_image_of_mem _ ⟨ht.1, ht8.le⟩, ?_⟩
      rintro ⟨s, hs, hst⟩
      have := injOn_squareLoop (hsub s hs) ⟨ht.1, ht8⟩ hst
      linarith [hs.1, ht.2]
    · have ht0 : 0 ≤ t := by linarith [ht.1]
      refine ⟨image_squareLoop ▸ mem_image_of_mem _ ⟨ht0, ht.2⟩, ?_⟩
      rintro ⟨s, hs, hst⟩
      rcases eq_or_lt_of_le ht.2 with h8 | h8
      · rw [h8, squareLoop_eight, ← squareLoop_zero] at hst
        have := injOn_squareLoop (hsub s hs) ⟨le_rfl, by norm_num⟩ hst
        linarith [hs.1]
      · have := injOn_squareLoop (hsub s hs) ⟨by linarith [ht.1, hs.1, hs.2], h8⟩ hst
        linarith [hs.2, ht.1]

/-- **The square boundary minus a compact preconnected set off the base point is
preconnected.** -/
theorem isPreconnected_diskBoundary_sdiff {β : Set (Fin 2 → ℝ)} (hβ : β ⊆ diskBoundary 2)
    (hc : IsCompact β) (hp : IsPreconnected β) (h0 : squareLoop 0 ∉ β) :
    IsPreconnected (diskBoundary 2 \ β) := by
  rcases β.eq_empty_or_nonempty with rfl | hne
  · rw [sdiff_empty, ← image_squareLoop]
    exact isPreconnected_Icc.image _ continuousOn_squareLoop
  obtain ⟨a, b, ha, hab, hb, rfl⟩ : ∃ a b, 0 < a ∧ a ≤ b ∧ b < 8 ∧ β = squareLoop '' Icc a b := by
    rcases hne.exists_eq_singleton_or_nontrivial with ⟨w, rfl⟩ | hn
    · have hw := hβ (mem_singleton w)
      rw [← image_squareLoop] at hw
      obtain ⟨c, hcI, rfl⟩ := hw
      have hc0 : c ≠ 0 := fun h => h0 (by rw [h]; exact mem_singleton _)
      have hc8 : c ≠ 8 := fun h => h0 (by
        rw [squareLoop_zero, ← squareLoop_eight, h]
        exact mem_singleton _)
      exact ⟨c, c, lt_of_le_of_ne hcI.1 (Ne.symm hc0), le_rfl, lt_of_le_of_ne hcI.2 hc8,
        by rw [Icc_self, image_singleton]⟩
    · obtain ⟨a, b, ha, hab, hb, e⟩ := exists_eq_image_squareLoop_Icc hβ hc hp hn h0
      exact ⟨a, b, ha, hab.le, hb, e⟩
  rw [diskBoundary_sdiff_image_squareLoop_Icc ha hab hb]
  refine IsPreconnected.union (squareLoop 0) (mem_image_of_mem _ ⟨le_rfl, ha⟩)
    ⟨8, ⟨by linarith, le_rfl⟩, by rw [squareLoop_eight, squareLoop_zero]⟩
    (isPreconnected_Ico.image _ (continuousOn_squareLoop.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩))
    (isPreconnected_Ioc.image _ (continuousOn_squareLoop.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩))

/-- **A circle minus a compact preconnected subset is preconnected.** -/
theorem isPreconnected_sdiff_of_homeomorph {X : Type*} [TopologicalSpace X] {P α : Set X}
    (h : P ≃ₜ diskBoundary 2) (hαP : α ⊆ P) (hc : IsCompact α) (hp : IsPreconnected α) :
    IsPreconnected (P \ α) := by
  set A : Set P := Subtype.val ⁻¹' α with hA
  have hAα : Subtype.val '' A = α := by rw [hA, Subtype.image_preimage_coe, inter_eq_right.2 hαP]
  have hAc : Subtype.val '' Aᶜ = P \ α := by
    ext x
    simp [hA]
  rw [← hAc, IsInducing.subtypeVal.isPreconnected_image]
  by_cases hAu : Aᶜ = ∅
  · rw [hAu]; exact isPreconnected_empty
  obtain ⟨y₀, hy₀⟩ := ne_empty_iff_nonempty.1 hAu
  obtain ⟨ρ, hρ⟩ := exists_plHomeo_diskBoundary_two_eq_squareLoop_zero (h y₀)
  set g : P ≃ₜ diskBoundary 2 := h.trans ρ.homeo
  set B : Set (diskBoundary 2) := g '' A
  have hApre : IsPreconnected A := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, hAα]; exact hp
  have hAcpt : IsCompact A := by
    rw [IsInducing.subtypeVal.isCompact_iff, hAα]; exact hc
  have hBpre : IsPreconnected (Subtype.val '' B) :=
    IsInducing.subtypeVal.isPreconnected_image.2 (hApre.image _ g.continuous.continuousOn)
  have hBc : IsCompact (Subtype.val '' B) :=
    (hAcpt.image g.continuous).image continuous_subtypeVal
  have h0 : squareLoop 0 ∉ Subtype.val '' B := by
    rintro ⟨w, ⟨y, hy, rfl⟩, hw⟩
    have : g y = g y₀ := Subtype.ext (hw.trans hρ.symm)
    exact hy₀ (g.injective this ▸ hy)
  have hBcpre : IsPreconnected (Subtype.val '' Bᶜ) := by
    have e : Subtype.val '' Bᶜ = diskBoundary 2 \ Subtype.val '' B := by
      ext w
      constructor
      · rintro ⟨w', hw', rfl⟩
        refine ⟨w'.2, ?_⟩
        rintro ⟨w'', hw'', he⟩
        exact hw' (Subtype.ext he ▸ hw'')
      · rintro ⟨hw, hwB⟩
        exact ⟨⟨w, hw⟩, fun h => hwB ⟨_, h, rfl⟩, rfl⟩
    rw [e]
    exact isPreconnected_diskBoundary_sdiff (fun _ ⟨w, _, hw⟩ => hw ▸ w.2) hBc hBpre h0
  have hAcB : Aᶜ = g.symm '' Bᶜ := by
    rw [g.image_symm, Set.preimage_compl, g.preimage_image]
  rw [hAcB]
  exact (IsInducing.subtypeVal.isPreconnected_image.1 hBcpre).image _
    g.symm.continuous.continuousOn

end CircleMinusArc

/-! ### Planar disks inside a surface -/

section PlanarDisk

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {r : ℝ}

/-- The plane is locally planar. -/
theorem isLocallyPlanar_univ_two : IsLocallyPlanar (univ : Set (Fin 2 → ℝ)) := fun _ _ =>
  ⟨univ, isOpen_univ, mem_univ _, id, id, continuousOn_id, continuousOn_id,
    by rw [inter_univ, image_id]; exact isOpen_univ, fun _ _ => rfl⟩

/-- **A level of a nonzero functional is locally planar.** -/
theorem isLocallyPlanar_setOf_apply_eq (hℓ : ℓ ≠ 0) (r : ℝ) :
    IsLocallyPlanar {x : Fin 3 → ℝ | ℓ x = r} := by
  obtain ⟨P⟩ := exists_plHomeo_level hℓ r
  exact isLocallyPlanar_univ_two.of_homeomorph P.homeo

/-- **A point of a planar disk with a planar neighbourhood in the disk is off the rim** (the
converse of `exists_ball_inter_level_subset`). -/
theorem notMem_chartRim_of_ball_inter_level_subset (hℓ : ℓ ≠ 0) {E : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) (hE : E ⊆ {x | ℓ x = r}) {x : Fin 3 → ℝ} (hx : x ∈ E)
    {ε : ℝ} (hε : 0 < ε) (hball : ball x ε ∩ {y | ℓ y = r} ⊆ E) : x ∉ chartRim Ψ := by
  obtain ⟨P⟩ := exists_plHomeo_level hℓ r
  let Q : PLHomeo (P.imageSet E) (closedDisk 2) := (P.restrictImage hE).symm.trans Ψ
  have hQx : Q.homeo ((P.restrictImage hE).homeo ⟨x, hx⟩) = Ψ.homeo ⟨x, hx⟩ := by
    change Ψ.homeo ((P.restrictImage hE).homeo.symm ((P.restrictImage hE).homeo ⟨x, hx⟩)) = _
    rw [Homeomorph.symm_apply_apply]
  set U : Set {y : Fin 3 → ℝ | ℓ y = r} := Subtype.val ⁻¹' ball x ε
  have hU : IsOpen U := isOpen_ball.preimage continuous_subtypeVal
  have hW : IsOpen (Subtype.val '' (P.homeo '' U)) :=
    isOpen_univ.isOpenMap_subtype_val _ (P.homeo.isOpenMap _ hU)
  have hWsub : Subtype.val '' (P.homeo '' U) ⊆ P.imageSet E := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (P.mem_imageSet E y).2 (hball ⟨hy, y.2⟩)
  have hx' : (P.homeo ⟨x, hE hx⟩ : Fin 2 → ℝ) ∈ interior (P.imageSet E) :=
    interior_maximal hWsub hW ⟨_, ⟨⟨x, hE hx⟩, mem_ball_self hε, rfl⟩, rfl⟩
  have hint := (Q.coe_apply_mem_interior_iff ((P.restrictImage hE).homeo ⟨x, hx⟩)).2 hx'
  rw [hQx, ← self_sdiff_frontier, frontier_closedDisk] at hint
  exact fun ⟨_, h⟩ => hint.2 h

variable {S E : Set (Fin 3 → ℝ)}

/-- **The rim of a planar disk in a surface is in the closure of the rest of the surface.** -/
theorem chartRim_subset_closure_sdiff (hℓ : ℓ ≠ 0) (hS : IsLocallyPlanar S)
    (Ψ : PLHomeo E (closedDisk 2)) (hE : E ⊆ {x | ℓ x = r}) (hES : E ⊆ S) :
    chartRim Ψ ⊆ closure (S \ E) := by
  intro q hq
  by_contra hcl
  rw [mem_closure_iff_nhds] at hcl
  push Not at hcl
  obtain ⟨t, ht, hte⟩ := hcl
  obtain ⟨O, hOt, hO, hqO⟩ := _root_.mem_nhds_iff.1 ht
  have hqE : q ∈ E := chartRim_subset Ψ hq
  have hSO : S ∩ O = E ∩ O := by
    ext x
    refine ⟨fun ⟨hxS, hxO⟩ => ⟨?_, hxO⟩, fun ⟨hxE, hxO⟩ => ⟨hES hxE, hxO⟩⟩
    by_contra hxE
    exact (eq_empty_iff_forall_notMem.1 hte) x ⟨hOt hxO, hxS, hxE⟩
  have hEq : IsLocallyPlanarAt E q := IsLocallyPlanarAt.congr (hS q (hES hqE)) hO hqO hSO
  obtain ⟨O', hO', hqO', hO'E⟩ := hEq.exists_open_inter_subset
    (isLocallyPlanar_setOf_apply_eq hℓ r q (hE hqE)) hqE isOpen_univ (mem_univ q)
    (fun x hx => hE hx.1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO' q hqO'
  exact notMem_chartRim_of_ball_inter_level_subset hℓ Ψ hE hqE hε
    (fun y ⟨hy, hyl⟩ => hO'E ⟨hyl, hball hy⟩) hq

/-- **Off its rim, a planar disk in a surface is open in the surface** (invariance of domain). -/
theorem eventually_mem_of_notMem_chartRim (hℓ : ℓ ≠ 0) (hS : IsLocallyPlanar S)
    (Ψ : PLHomeo E (closedDisk 2)) (hE : E ⊆ {x | ℓ x = r}) (hES : E ⊆ S) {q : Fin 3 → ℝ}
    (hqE : q ∈ E) (hq : q ∉ chartRim Ψ) : ∀ᶠ x in 𝓝 q, x ∈ S → x ∈ E := by
  obtain ⟨ε, hε, hball⟩ := exists_ball_inter_level_subset hℓ Ψ hE hqE hq
  have hEq : IsLocallyPlanarAt E q := by
    refine IsLocallyPlanarAt.congr (isLocallyPlanar_setOf_apply_eq hℓ r q (hE hqE)) isOpen_ball (mem_ball_self hε) ?_
    ext x
    exact ⟨fun ⟨hxl, hxb⟩ => ⟨hball ⟨hxb, hxl⟩, hxb⟩, fun ⟨hxE, hxb⟩ => ⟨hE hxE, hxb⟩⟩
  obtain ⟨O, hO, hqO, hOE⟩ :=
    hEq.exists_open_inter_subset (hS q (hES hqE)) hqE isOpen_univ (mem_univ q)
      (fun x hx => hES hx.1)
  filter_upwards [hO.mem_nhds hqO] with x hxO hxS using hOE ⟨hxS, hxO⟩

end PlanarDisk

/-! ### The slice near a point of a flat cap -/

section Slice

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}

/-- **Near a point `q ≠ p` of a flat cap `E` at the level of `p`**, the sphere lies in
`E ∪ |K₀|` and meets the level only in `E`: the other caps meet `E` in at most `p`, and the
polygons of the level data meet the caps in at most `p`. -/
theorem IsPetalThinInput.eventually_cap (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) {q : Fin 3 → ℝ} (hqE : q ∈ E) (hqp : q ≠ p) :
    ∀ᶠ x in 𝓝 q, x ∈ S → (x ∈ E ∨ x ∈ K₀.space) ∧ (ℓ x = ℓ p → x ∈ E) := by
  classical
  set Bad : Set (Fin 3 → ℝ) := ({p} ∪ ⋃ E₂ ∈ 𝓔 \ {E}, E₂) ∪ ⋃ l ∈ L ∪ P, polygonSet l
  have hcap : ∀ E₂ ∈ 𝓔, IsClosed E₂ := fun E₂ h => by
    obtain ⟨Ψ⟩ := hI.caps.disk E₂ h
    exact (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  have hBad : IsClosed Bad :=
    (isClosed_singleton.union ((hI.caps.finite.subset sdiff_subset).isClosed_biUnion
      fun E₂ h => hcap E₂ h.1)).union
        (isClosed_biUnion_finset fun l _ => (isCompact_polygonSet l).isClosed)
  have hqBad : q ∉ Bad := by
    rintro ((h | h) | h)
    · exact hqp h
    · obtain ⟨E₂, ⟨hE₂, hne⟩, hq₂⟩ := mem_iUnion₂.1 h
      rcases hI.caps.touch hE₂ hE hne with hdis | ⟨_, _, hsub⟩
      · exact Set.disjoint_left.1 hdis hq₂ hqE
      · exact hqp (hsub ⟨hq₂, hqE⟩)
    · obtain ⟨l, hl, hql⟩ := mem_iUnion₂.1 h
      exact hqp (hD.inter_caps l hl ⟨hql, mem_sUnion.2 ⟨E, ⟨hE, hEl⟩, hqE⟩⟩)
  filter_upwards [hBad.isOpen_compl.mem_nhds hqBad] with x hx hxS
  have hcapE : ∀ E₂ ∈ 𝓔, x ∈ E₂ → E₂ = E := fun E₂ h₂ hx₂ => by
    by_contra hne
    exact hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨E₂, ⟨h₂, hne⟩, hx₂⟩)))
  refine ⟨?_, fun hxl => ?_⟩
  · rcases hI.cover hxS with h | h
    · exact Or.inr h
    · obtain ⟨E₂, h₂, hx₂⟩ := mem_sUnion.1 h
      exact Or.inl (hcapE E₂ h₂ hx₂ ▸ hx₂)
  · have hmem : x ∈ insert p (S ∩ {x | ℓ x = ℓ p}) := Or.inr ⟨hxS, hxl⟩
    rw [← hD.slice] at hmem
    rcases hmem with h | h | h | h
    · exact absurd (Or.inl (Or.inl h)) hx
    · obtain ⟨E₂, ⟨h₂, -⟩, hx₂⟩ := mem_sUnion.1 h
      exact hcapE E₂ h₂ hx₂ ▸ hx₂
    · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 h
      exact absurd (Or.inr (mem_iUnion₂.2 ⟨l, Finset.mem_union_left _ hl, hxl'⟩)) hx
    · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 h
      exact absurd (Or.inr (mem_iUnion₂.2 ⟨l, Finset.mem_union_right _ hl, hxl'⟩)) hx

end Slice

end FCT.Geometry
