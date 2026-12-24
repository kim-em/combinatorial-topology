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
* **Planar disks in surfaces** (`chartRim_subset_closure_sdiff`,
  `eventually_mem_of_notMem_chartRim`): for a PL disk `E` in a plane inside a locally planar `S`,
  the rim of `E` is in the closure of `S \ E`, and off the rim `S` is `E` nearby (invariance of
  domain, `IsLocallyPlanarAt.exists_open_inter_subset`, with the plane locally planar).
* **Links of PL disks are preconnected** (`isPreconnected_inter_sphere_of_plHomeo`): within a
  local-cone radius, `E ∩ sphere q δ` is the radial image of a punctured neighbourhood of `q` in
  `E`; the chart carries it to a punctured neighbourhood of a point of the square, which is the
  fold (`squareFold`) of a punctured ball.
* **The slice near a cap point** (`IsPetalThinInput.eventually_cap`): near `q ∈ E \ {p}`, `S`
  lies in `E ∪ |K₀|` and meets the level only in `E`.
* **The side** (`IsPetalThinInput.eventually_side`, **`IsPetalThinInput.exists_side`**): the link
  of `S` at `q` is a PL circle (`PLHomeo.eventually_link_plHomeo`), the link of `E` is a compact
  preconnected part of it and all of it on the level, so the rest of the link is preconnected and
  on one side; `S` is the cone over its link near `q`. On the rim minus `p` (preconnected) the side
  is read off the closures of the two open sides, so it is constant.
* **`PetalCapCollarSideAt`** (part (b), the collar on the side, a named Prop) and
  **`petalCapPushAt_of_collarSideAt`**: with `FCT.Alexander.CapPushFun`, `PetalCapPushAt` follows.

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
    (isPreconnected_Ico.image _
      (continuousOn_squareLoop.mono fun t ht => ⟨ht.1, by linarith [ht.2]⟩))
    (isPreconnected_Ioc.image _
      (continuousOn_squareLoop.mono fun t ht => ⟨by linarith [ht.1], ht.2⟩))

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
    isOpen_univ.isOpenMap_subtypeVal _ (P.homeo.isOpenMap _ hU)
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
    refine IsLocallyPlanarAt.congr (isLocallyPlanar_setOf_apply_eq hℓ r q (hE hqE)) isOpen_ball
      (mem_ball_self hε) ?_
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

/-! ### Links of planar disks are preconnected -/

section DiskLink

/-- The fold of the plane about the sides of the square through `z`: the coordinates at which
`z` is on a side are reflected into the square, the others are kept. -/
noncomputable def squareFold (z w : Fin 2 → ℝ) : Fin 2 → ℝ := fun i =>
  if z i = 1 then 1 - |w i - 1| else if z i = -1 then -1 + |w i + 1| else w i

theorem continuous_squareFold (z : Fin 2 → ℝ) : Continuous (squareFold z) := by
  refine continuous_pi fun i => ?_
  simp only [squareFold]
  split_ifs <;> fun_prop

theorem abs_squareFold_sub (z w : Fin 2 → ℝ) (i : Fin 2) :
    |squareFold z w i - z i| = |w i - z i| := by
  simp only [squareFold]
  split_ifs with h1 h2
  · rw [h1, show 1 - |w i - 1| - 1 = -|w i - 1| by ring, abs_neg, abs_abs]
  · rw [h2, show -1 + |w i + 1| - -1 = |w i + 1| by ring, abs_abs, sub_neg_eq_add]
  · rfl

theorem norm_squareFold_sub (z w : Fin 2 → ℝ) : ‖squareFold z w - z‖ = ‖w - z‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
  · rw [Pi.sub_apply, Real.norm_eq_abs, abs_squareFold_sub, ← Real.norm_eq_abs, ← Pi.sub_apply]
    exact norm_le_pi_norm (w - z) i
  · rw [Pi.sub_apply, Real.norm_eq_abs, ← abs_squareFold_sub z w i, ← Real.norm_eq_abs,
      ← Pi.sub_apply]
    exact norm_le_pi_norm (squareFold z w - z) i

theorem squareFold_eq_self {z w : Fin 2 → ℝ} (hw : w ∈ closedDisk 2) : squareFold z w = w := by
  have hw' : ∀ i, |w i| ≤ 1 := fun i => by
    have := norm_le_pi_norm w i
    rw [Real.norm_eq_abs] at this
    exact this.trans (mem_closedBall_zero_iff.1 hw)
  funext i
  simp only [squareFold]
  have := abs_le.1 (hw' i)
  split_ifs
  · rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonneg (by linarith)]; ring
  · rfl

/-- **The square minus a point, near the point, is preconnected**: it is the fold of a
punctured ball. -/
theorem isPreconnected_closedDisk_inter_closedBall_sdiff {z : Fin 2 → ℝ} (hz : z ∈ closedDisk 2)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hside : ∀ i, |z i| = 1 ∨ r < 1 - |z i|) :
    IsPreconnected ((closedDisk 2 ∩ closedBall z r) \ {z}) := by
  have hz' : ∀ i, |z i| ≤ 1 := fun i => by
    have := norm_le_pi_norm z i
    rw [Real.norm_eq_abs] at this
    exact this.trans (mem_closedBall_zero_iff.1 hz)
  have himg : squareFold z '' (closedBall z r \ {z}) = (closedDisk 2 ∩ closedBall z r) \ {z} := by
    apply Subset.antisymm
    · rintro _ ⟨w, ⟨hw, hwz⟩, rfl⟩
      have hwr : ‖w - z‖ ≤ r := by rwa [mem_closedBall, dist_eq_norm] at hw
      refine ⟨⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_),
        ?_⟩, ?_⟩
      · have hi : |w i - z i| ≤ r := by
          have := norm_le_pi_norm (w - z) i
          rw [Pi.sub_apply, Real.norm_eq_abs] at this
          exact this.trans hwr
        rw [Real.norm_eq_abs]
        simp only [squareFold]
        split_ifs with h1 h2
        · rw [h1] at hi
          exact abs_le.2 ⟨by linarith [abs_nonneg (w i - 1)], by linarith [abs_nonneg (w i - 1)]⟩
        · rw [h2, sub_neg_eq_add] at hi
          exact abs_le.2 ⟨by linarith [abs_nonneg (w i + 1)], by linarith [abs_nonneg (w i + 1)]⟩
        · rcases hside i with h | h
          · rcases abs_eq (zero_le_one) |>.1 h with h' | h'
            · exact absurd h' h1
            · exact absurd h' h2
          · have := abs_sub_abs_le_abs_sub (w i) (z i)
            linarith
      · rw [mem_closedBall, dist_eq_norm, norm_squareFold_sub]; exact hwr
      · intro h
        apply hwz
        have h0 : ‖squareFold z w - z‖ = 0 := by rw [mem_singleton_iff.1 h, sub_self, norm_zero]
        rw [norm_squareFold_sub, norm_eq_zero, sub_eq_zero] at h0
        exact h0
    · rintro w ⟨⟨hwD, hwb⟩, hwz⟩
      exact ⟨w, ⟨hwb, hwz⟩, squareFold_eq_self hwD⟩
  rw [← himg]
  exact (isPreconnected_closedBall_diff_singleton z hr).image _
    (continuous_squareFold z).continuousOn

/-- **The link of a PL disk at a point is preconnected**: for a PL disk `E ⊆ ℝ³`, a point `q ∈ E`
and a radius `δ > 0` within which `E` is a cone from `q`, the trace `E ∩ sphere q δ` is
preconnected. It is the radial projection of a punctured neighbourhood of `q` in `E`, which the
chart identifies with a punctured neighbourhood of a point of the square. -/
theorem isPreconnected_inter_sphere_of_plHomeo {E : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
    {q : Fin 3 → ℝ} (hq : q ∈ E) {δ : ℝ} (hδ : 0 < δ) (hcone : IsLocalCone E q δ) :
    IsPreconnected (E ∩ sphere q δ) := by
  set z : closedDisk 2 := Ψ.homeo ⟨q, hq⟩
  set G : closedDisk 2 → Fin 3 → ℝ := fun w => (Ψ.homeo.symm w : Fin 3 → ℝ)
  have hG : Continuous G := continuous_subtypeVal.comp Ψ.homeo.symm.continuous
  have hGz : G z = q := by simp [G, z]
  -- a radius in the square whose preimage stays in the cone
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuous_iff.1 hG z δ hδ
  have hz' : ∀ i, |(z : Fin 2 → ℝ) i| ≤ 1 := fun i => by
    have := norm_le_pi_norm (z : Fin 2 → ℝ) i
    rw [Real.norm_eq_abs] at this
    exact this.trans (mem_closedBall_zero_iff.1 z.2)
  set m : Fin 2 → ℝ := fun i => if |(z : Fin 2 → ℝ) i| = 1 then 1 else 1 - |(z : Fin 2 → ℝ) i|
  have hm : ∀ i, 0 < m i := fun i => by
    simp only [m]
    split_ifs with h
    · exact zero_lt_one
    · exact sub_pos.2 (lt_of_le_of_ne (hz' i) h)
  set r := min (r₁ / 2) (min (1 / 2) (min (m 0) (m 1) / 2))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by norm_num)
    (by have := hm 0; have := hm 1; positivity))
  have hrr₁ : r < r₁ := (min_le_left _ _).trans_lt (by linarith)
  have hr1 : r ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (by norm_num))
  have hside : ∀ i, |(z : Fin 2 → ℝ) i| = 1 ∨ r < 1 - |(z : Fin 2 → ℝ) i| := fun i => by
    by_cases h : |(z : Fin 2 → ℝ) i| = 1
    · exact Or.inl h
    · right
      have hmi : m i = 1 - |(z : Fin 2 → ℝ) i| := by simp only [m, h, ite_false]
      have hmin : min (m 0) (m 1) ≤ m i := by
        fin_cases i
        · exact min_le_left _ _
        · exact min_le_right _ _
      have : r ≤ min (m 0) (m 1) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have := hm i
      linarith
  -- the punctured neighbourhood in the square and its preimage
  set Z : Set (closedDisk 2) :=
    Subtype.val ⁻¹' ((closedDisk 2 ∩ closedBall (z : Fin 2 → ℝ) r) \ {(z : Fin 2 → ℝ)})
  have hZ : IsPreconnected Z := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 (sdiff_subset.trans inter_subset_left)]
    exact isPreconnected_closedDisk_inter_closedBall_sdiff z.2 hr hr1 hside
  set Y := G '' Z
  have hYpre : IsPreconnected Y := hZ.image _ hG.continuousOn
  have hYE : ∀ y ∈ Y, y ∈ E ∧ y ≠ q ∧ ‖y - q‖ ≤ δ := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨(Ψ.homeo.symm w).2, fun h => hw.2 ?_, ?_⟩
    · exact mem_singleton_iff.2 (congrArg Subtype.val ((Ψ.homeo.symm_apply_eq).1 (Subtype.ext h)))
    · have hwz : dist w z < r₁ := by
        rw [Subtype.dist_eq, dist_eq_norm]
        exact (mem_closedBall_iff_norm.1 hw.1.2).trans_lt hrr₁
      have := hball₁ w hwz
      rw [hGz, dist_eq_norm] at this
      exact this.le
  -- the radial projection
  set π : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => q + (δ / ‖y - q‖) • (y - q)
  have hπ : ContinuousOn π Y := by
    refine continuousOn_const.add (ContinuousOn.smul (continuousOn_const.div
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn fun y hy => ?_)
        (continuous_id.sub continuous_const).continuousOn)
    exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hYE y hy).2.1)
  have himg : π '' Y = E ∩ sphere q δ := by
    apply Subset.antisymm
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨hyE, hyq, hyδ⟩ := hYE y hy
      have hN : 0 < ‖y - q‖ := norm_pos_iff.2 (sub_ne_zero.2 hyq)
      have hnorm : ‖(δ / ‖y - q‖) • (y - q)‖ = δ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hN.ne']
      refine ⟨hcone (y - q) hyδ _ (by positivity) hnorm.le (by rwa [add_sub_cancel]), ?_⟩
      rw [mem_sphere, dist_eq_norm, add_sub_cancel_left, hnorm]
    · rintro a ⟨haE, haδ⟩
      rw [mem_sphere, dist_eq_norm] at haδ
      -- points of the segment from `q` to `a` close to `q` are in `Y`
      have hΨ : Continuous fun y : E => (Ψ.homeo y : Fin 2 → ℝ) :=
        continuous_subtypeVal.comp Ψ.homeo.continuous
      obtain ⟨ρ, hρ, hballρ⟩ := Metric.continuous_iff.1 hΨ ⟨q, hq⟩ r hr
      set t : ℝ := min 1 (ρ / (2 * δ))
      have ht0 : 0 < t := lt_min one_pos (by positivity)
      have ht1 : t ≤ 1 := min_le_left _ _
      have htδ : t * δ < ρ := by
        have : t ≤ ρ / (2 * δ) := min_le_right _ _
        calc t * δ ≤ ρ / (2 * δ) * δ := mul_le_mul_of_nonneg_right this hδ.le
          _ = ρ / 2 := by field_simp
          _ < ρ := by linarith
      set y := q + t • (a - q)
      have hyE : y ∈ E := hcone (a - q) haδ.le t ht0.le
        (by rw [norm_smul, Real.norm_of_nonneg ht0.le, haδ]; nlinarith) (by rwa [add_sub_cancel])
      have hyq : ‖y - q‖ = t * δ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, haδ]
      have hyq0 : y ≠ q := fun h => by
        rw [h, sub_self, norm_zero] at hyq
        have : 0 < t * δ := by positivity
        linarith
      have hΨy := hballρ ⟨y, hyE⟩ (by rw [Subtype.dist_eq, dist_eq_norm, hyq]; exact htδ)
      refine ⟨y, ⟨Ψ.homeo ⟨y, hyE⟩, ⟨⟨(Ψ.homeo ⟨y, hyE⟩).2, ?_⟩, ?_⟩, by simp [G]⟩, ?_⟩
      · rw [mem_closedBall, ← Subtype.dist_eq]; exact hΨy.le
      · intro h
        apply hyq0
        have : Ψ.homeo ⟨y, hyE⟩ = Ψ.homeo ⟨q, hq⟩ := Subtype.ext h
        exact congrArg Subtype.val (Ψ.homeo.injective this)
      · have hyq' : y - q = t • (a - q) := add_sub_cancel_left _ _
        change q + (δ / ‖y - q‖) • (y - q) = a
        rw [hyq, hyq', smul_smul, show δ / (t * δ) * t = 1 by field_simp, one_smul,
          add_sub_cancel]
  rw [← himg]
  exact hYpre.image _ hπ

end DiskLink

/-! ### The side near one point of a flat cap -/

section LocalSide

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}

/-- **Near a point `q ≠ p` of a flat cap, the sphere leaves the cap on one side.** The link of
`S` at `q` is a circle; the link of `E` is a preconnected part of it, and it is all of the link
on the level. So the rest of the link is preconnected and off the level, hence on one side, and
`S` is the cone over its link near `q`. -/
theorem IsPetalThinInput.eventually_side (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) {q : Fin 3 → ℝ} (hqE : q ∈ E) (hqp : q ≠ p) :
    (∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ p < ℓ x) ∨ (∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ x < ℓ p) := by
  obtain ⟨φS⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE
  have hES : E ⊆ S := hI.caps.subset E hE
  obtain ⟨hEpoly, hEc⟩ :=
    Ψ.symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
      (isCompact_closedDisk 2)
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.1
    (hI.eventually_cap hD hE hEl hqE hqp)
  obtain ⟨r, ⟨⟨hlink, ⟨χ⟩⟩, hcone⟩, hr0, hrρ⟩ :=
    (((φS.eventually_link_plHomeo (hES hqE)).and (hEpoly.eventually_cone hqE)).and
      (Filter.Eventually.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))
        (Ioo_mem_nhdsGT hρ))).exists
  set Lk := S ∩ Metric.sphere q r
  set α := E ∩ Metric.sphere q r
  have hαL : α ⊆ Lk := fun y hy => ⟨hES hy.1, hy.2⟩
  have hαpre : IsPreconnected α := isPreconnected_inter_sphere_of_plHomeo Ψ hqE hr0 hcone
  have hαc : IsCompact α := hEc.inter_right isClosed_sphere
  have hpre : IsPreconnected (Lk \ α) := isPreconnected_sdiff_of_homeomorph χ.homeo hαL hαc hαpre
  have hoff : Lk \ α ⊆ {y | ℓ p < ℓ y} ∪ {y | ℓ y < ℓ p} := by
    rintro y ⟨⟨hyS, hyr⟩, hyα⟩
    rcases lt_trichotomy (ℓ p) (ℓ y) with h | h | h
    · exact Or.inl h
    · exfalso
      have hyb : y ∈ ball q ρ := by
        rw [mem_sphere] at hyr
        rw [Metric.mem_ball, hyr]
        exact hrρ.2
      exact hyα ⟨(hρball y hyb hyS).2 h.symm, hyr⟩
    · exact Or.inr h
  have hcone' : ∀ x ∈ ball q r, x ∈ S → x ∉ E → ∃ y ∈ Lk \ α, ∃ t : ℝ, 0 < t ∧
      ℓ x - ℓ p = t * (ℓ y - ℓ p) := by
    intro x hxb hxS hxE
    have hxc : x ∈ S ∩ closedBall q r := ⟨hxS, ball_subset_closedBall hxb⟩
    rw [hlink] at hxc
    rcases hxc with rfl | hxc
    · exact absurd hqE hxE
    obtain ⟨q', hq', y, hyL, s, t, hs, ht, hst, rfl⟩ := mem_convexJoin.1 hxc
    have hq'' : q' = q := hq'
    subst q'
    have hxq : s • q + t • y = q + t • (y - q) := by
      rw [smul_sub, show s = 1 - t by linarith, sub_smul, one_smul]; abel
    have hyα : y ∉ α := by
      intro hyα
      apply hxE
      rw [hxq]
      have hyr : ‖y - q‖ = r := by rw [← dist_eq_norm]; exact hyα.2
      refine hcone (y - q) hyr.le t ht ?_ (by rw [add_sub_cancel]; exact hyα.1)
      rw [norm_smul, Real.norm_of_nonneg ht, hyr]
      nlinarith
    have ht0 : 0 < t := by
      rcases ht.lt_or_eq with h | h
      · exact h
      · exfalso
        apply hxE
        rw [hxq, ← h, zero_smul, add_zero]
        exact hqE
    refine ⟨y, ⟨hyL, hyα⟩, t, ht0, ?_⟩
    rw [hxq, map_add, map_smul, map_sub, smul_eq_mul, show ℓ q = ℓ p from hEl hqE]
    ring
  rcases hpre.subset_or_subset (isOpen_lt continuous_const ℓ.continuous)
      (isOpen_lt ℓ.continuous continuous_const)
      (Set.disjoint_left.2 fun y (h₁ : ℓ p < ℓ y) (h₂ : ℓ y < ℓ p) => lt_asymm h₁ h₂) hoff with
    hup | hdn
  · left
    filter_upwards [ball_mem_nhds q hr0] with x hxb hxS hxE
    obtain ⟨y, hy, t, ht, he⟩ := hcone' x hxb hxS hxE
    have : ℓ p < ℓ y := hup hy
    nlinarith
  · right
    filter_upwards [ball_mem_nhds q hr0] with x hxb hxS hxE
    obtain ⟨y, hy, t, ht, he⟩ := hcone' x hxb hxS hxE
    have : ℓ y < ℓ p := hdn hy
    nlinarith

end LocalSide

/-! ### The side along the whole cap -/

section Side

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}

/-- The rim of a PL disk minus a point is preconnected. -/
theorem isPreconnected_chartRim_sdiff_singleton {E : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) (p : Fin 3 → ℝ) : IsPreconnected (chartRim Ψ \ {p}) := by
  have hsub : diskBoundary 2 ⊆ closedDisk 2 := sphere_subset_closedBall
  let R : PLHomeo (chartRim Ψ) (diskBoundary 2) :=
    Ψ.restrictIff (chartRim_subset Ψ) hsub fun x => (mem_chartRim_iff Ψ x).symm
  have h := isPreconnected_sdiff_of_homeomorph R.homeo (inter_subset_left (s := chartRim Ψ)
    (t := {p})) ((Set.finite_singleton p).subset inter_subset_right).isCompact
    (Set.Subsingleton.isPreconnected (subsingleton_singleton.anti inter_subset_right))
  rwa [Set.sdiff_self_inter] at h

/-- **The sphere leaves a flat cap on one side.** For a flat cap `E` at the level of `p` of a
relaxed thin piece with level data, there is `ℓ' ∈ {ℓ, -ℓ}` such that near every point `q ≠ p` of
`E`, the points of `S` off `E` lie strictly above the level for `ℓ'`. The side is constant on the
rim minus `p`, which is preconnected; off the rim, `S` is `E` near `q`. -/
theorem IsPetalThinInput.exists_side (hℓ : ℓ ≠ 0) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) :
    ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
      ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x := by
  obtain ⟨φS⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE
  have hES : E ⊆ S := hI.caps.subset E hE
  have hSlp : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φS.homeo
  set Up := closure (S ∩ {x | ℓ p < ℓ x})
  set Dn := closure (S ∩ {x | ℓ x < ℓ p})
  have hnotE : ∀ x, ℓ x ≠ ℓ p → x ∉ E := fun x h hx => h (hEl hx)
  have hcl := chartRim_subset_closure_sdiff hℓ hSlp Ψ hEl hES
  -- on the rim, the side is read off the closures
  have hside : ∀ q ∈ chartRim Ψ, ∀ (u : Set (Fin 3 → ℝ)),
      ∀ v : Set (Fin 3 → ℝ), (∀ x ∈ v, x ∉ E) → Disjoint u v →
      (∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → x ∈ u) → q ∈ closure (S ∩ u) ∧ q ∉ closure (S ∩ v) := by
    intro q hq u v hv huv h
    obtain ⟨W, hW, hWu⟩ := h.exists_mem
    refine ⟨mem_closure_iff_nhds.2 fun t ht => ?_, fun hqv => ?_⟩
    · obtain ⟨y, ⟨hyt, hyW⟩, hyS, hyE⟩ := mem_closure_iff_nhds.1 (hcl hq) _ (inter_mem ht hW)
      exact ⟨y, hyt, hyS, hWu y hyW hyS hyE⟩
    · obtain ⟨y, hyW, hyS, hyv⟩ := mem_closure_iff_nhds.1 hqv W hW
      exact Set.disjoint_left.1 huv (hWu y hyW hyS (hv y hyv)) hyv
  have hdisj : Disjoint {x : Fin 3 → ℝ | ℓ p < ℓ x} {x | ℓ x < ℓ p} :=
    Set.disjoint_left.2 fun y (h₁ : ℓ p < ℓ y) (h₂ : ℓ y < ℓ p) => lt_asymm h₁ h₂
  have hupv : ∀ x ∈ {x : Fin 3 → ℝ | ℓ x < ℓ p}, x ∉ E := fun x hx => hnotE x (ne_of_lt hx)
  have hdnv : ∀ x ∈ {x : Fin 3 → ℝ | ℓ p < ℓ x}, x ∉ E := fun x hx => hnotE x (ne_of_gt hx)
  have hrim : ∀ q ∈ chartRim Ψ \ {p}, ((∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ p < ℓ x) ∧ q ∈ Up ∧
      q ∉ Dn) ∨ ((∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ x < ℓ p) ∧ q ∈ Dn ∧ q ∉ Up) := by
    rintro q ⟨hq, hqp⟩
    rcases hI.eventually_side hD hE hEl (chartRim_subset Ψ hq) hqp with h | h
    · exact Or.inl ⟨h, hside q hq _ _ hupv hdisj h⟩
    · exact Or.inr ⟨h, hside q hq _ _ hdnv hdisj.symm h⟩
  have hR := isPreconnected_chartRim_sdiff_singleton Ψ p
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hR Up Dn isClosed_closure isClosed_closure
      (fun q hq => by
        rcases hrim q hq with ⟨-, h, -⟩ | ⟨-, h, -⟩
        · exact Or.inl h
        · exact Or.inr h)
      (eq_empty_of_forall_notMem fun q ⟨hq, hqU, hqD⟩ => by
        rcases hrim q hq with ⟨-, -, h⟩ | ⟨-, -, h⟩
        · exact h hqD
        · exact h hqU) with hU | hDn
  · refine ⟨ℓ, Or.inl rfl, fun q hqE hqp => ?_⟩
    by_cases hq : q ∈ chartRim Ψ
    · rcases hrim q ⟨hq, hqp⟩ with ⟨h, -⟩ | ⟨-, -, h⟩
      · exact h
      · exact absurd (hU ⟨hq, hqp⟩) h
    · filter_upwards [eventually_mem_of_notMem_chartRim hℓ hSlp Ψ hEl hES hqE hq] with x hx hxS
        hxE using absurd (hx hxS) hxE
  · refine ⟨-ℓ, Or.inr rfl, fun q hqE hqp => ?_⟩
    have key : ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ x < ℓ p := by
      by_cases hq : q ∈ chartRim Ψ
      · rcases hrim q ⟨hq, hqp⟩ with ⟨-, -, h⟩ | ⟨h, -⟩
        · exact absurd (hDn ⟨hq, hqp⟩) h
        · exact h
      · filter_upwards [eventually_mem_of_notMem_chartRim hℓ hSlp Ψ hEl hES hqE hq] with x hx hxS
          hxE using absurd (hx hxS) hxE
    filter_upwards [key] with x hx hxS hxE
    change -ℓ p < -ℓ x
    linarith [hx hxS hxE]

end Side

/-! ### The collar step on a given side -/

section CollarSide

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The collar of a flat cap on the side where the sphere leaves it** (part (b) of the cone push,
a named Prop). In a relaxed thin piece with level data, let `E` be a cap in the level of `p`, and
`ℓ' ∈ {ℓ, -ℓ}` such that near every point `q ≠ p` of `E` the points of `S` off `E` lie strictly
above the level for `ℓ'` (`IsPetalThinInput.exists_side`). Then for every `ε > 0` there are a PL
disk `E' ⊇ E` of `S` in `{ℓ' p ≤ ℓ' < ℓ' p + ε}` meeting the level only in `E`, and a polyhedral
set `F ⊇ S \ E'` meeting `E` in at most `p`. -/
def PetalCapCollarSideAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → ∀ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) →
      (∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x) → ∀ ε > 0,
        ∃ E' F : Set (Fin 3 → ℝ), Nonempty (PLHomeo E' (closedDisk 2)) ∧ E ⊆ E' ∧ E' ⊆ S ∧
          E' ∩ {x | ℓ' x = ℓ' p} ⊆ E ∧ E' ⊆ {x | ℓ' p ≤ ℓ' x ∧ ℓ' x < ℓ' p + ε} ∧
          IsPolyhedralSet F ∧ S \ E' ⊆ F ∧ E ∩ F ⊆ {p}

/-- The collar step on the side of the cap gives the collar step. -/
theorem petalCapCollarAt_of_collarSideAt (hℓ : ℓ ≠ 0) (h : PetalCapCollarSideAt K₀ ℓ p δ) :
    PetalCapCollarAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD E hE hEl ε hε
  obtain ⟨ℓ', hℓ', hside⟩ := hI.exists_side hℓ hD hE hEl
  exact ⟨ℓ', hℓ', h H a b c d S 𝓔 L P hI hD E hE hEl ℓ' hℓ' hside ε hε⟩

/-- **The push step from the collar step on the side of the cap.** -/
theorem petalCapPushAt_of_collarSideAt (hℓ : ℓ ≠ 0) (h : PetalCapCollarSideAt K₀ ℓ p δ) :
    PetalCapPushAt K₀ ℓ p δ :=
  petalCapPushAt_of_collarAt hℓ (petalCapCollarAt_of_collarSideAt hℓ h)

end CollarSide

end FCT.Geometry
