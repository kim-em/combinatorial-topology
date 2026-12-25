module

public import FCT.Alexander.NecklaceTurn
public import FCT.Alexander.NecklaceSide
public import FCT.Alexander.NecklaceChain

/-!
# The necklaces: walled level data of the excised sphere at the level of the vertex

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10): the
slice at `ℓ p` of the excised sphere `X = (S \ e⁻¹' ball (e p) ρ) ∪ D₁` is covered by the caps
`E \ e⁻¹' ball (e p) ρ` of the level and by finitely many disjoint PL circles of `X`: the circles
of the level data `L` and the **necklaces**, made of petal arcs outside the box and edges of the
middle square `γ` in `D₁`.

* `mem_chartRim_sdiff_ball`: a point of a cap of the level on the box boundary lies on the rim of
  the cap minus the open box, for every chart.
* `IsPetalCapFamily.subset_of_isPreconnected`: a preconnected set in the caps of the level that
  misses `p` lies in one cap (two caps of the level meet at most in `p`).
* **`IsPetalThinInput.eventually_vertex_levelData`**: for every small `ρ > 0` and every cut
  `D₁ ∪ D₂` of the box boundary along the link `T`, there are finitely many curves `N` such that
  `X` has walled level data at `{ℓ p}` with the caps `E \ e⁻¹' ball (e p) ρ` and curves `N`.

  Proof. The vertices of the middle square are the ends of the petal arcs (the crossing points of
  the petals with the box boundary) and the points of the cap rims on the box boundary, finitely
  many for small `ρ` (`PLHomeo.eventually_finite_chartRim_inter_sphere`). So each edge of `γ` lies
  in a cap or has its open part off the cut (`IsPreconnected.subset_or_disjoint_of_locally`). The
  edges kept are the gap edges in `D₁` and the cap edges whose collar lies in `D₁`. The vertex
  condition of `exists_simplePolygons_of_edges` holds at a crossing point by the half-disk argument
  (`IsPetalThinInput.subset_and_subset_or_of_petal`, with `IsSimplePolygon.mem_openSegment_of_wall`
  for the straightness of `γ` there), at a point of a cap by the collar side of the cap
  (`IsPetalThinInput.exists_collar_side`, no "Z"), and elsewhere because both edges meet off the
  cut.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

section Rim

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ : ℝ}

/-- **The box boundary is on the rim of a cap minus the open box.** For a planar PL disk `E` in
the level of `p`, every point of `E` on the boundary of the box `e⁻¹' closedBall (e p) ρ` lies on
the rim of `E \ e⁻¹' ball (e p) ρ`, for every chart. -/
theorem mem_chartRim_sdiff_ball (hℓ : ℓ ≠ 0) (hρ : 0 < ρ) {E : Set (Fin 3 → ℝ)} (hE : E ⊆ {x | ℓ x = ℓ p})
    (Ψ : PLHomeo (E \ e ⁻¹' ball (e p) ρ) (closedDisk 2)) {x : Fin 3 → ℝ} (hxE : x ∈ E)
    (hx : x ∈ e ⁻¹' sphere (e p) ρ) : x ∈ chartRim Ψ := by
  have hxb : x ∉ e ⁻¹' ball (e p) ρ := fun h => by
    rw [mem_preimage, mem_ball] at h
    rw [mem_preimage, mem_sphere] at hx
    exact h.ne hx
  by_contra hxr
  obtain ⟨ε, hε, hb⟩ := exists_ball_inter_level_subset hℓ Ψ (fun y hy => hE hy.1) ⟨hxE, hxb⟩ hxr
  have hcont : Continuous fun t : ℝ => AffineMap.lineMap x p t := AffineMap.lineMap_continuous
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap x p t ∈ ball x ε :=
    nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
      (by rw [AffineMap.lineMap_apply_zero]; exact isOpen_ball.mem_nhds (mem_ball_self hε)))
  obtain ⟨t, htb, ht0, ht1⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have hlev : AffineMap.lineMap x p t ∈ {y | ℓ y = ℓ p} := by
    change ℓ (AffineMap.lineMap x p t) = ℓ p
    have : ℓ (AffineMap.lineMap x p t) = AffineMap.lineMap (ℓ x) (ℓ p) t :=
      (ℓ.toLinearMap.toAffineMap).apply_lineMap x p t
    rw [this, show ℓ x = ℓ p from hE hxE, AffineMap.lineMap_same_apply]
  have hin := hb ⟨htb, hlev⟩
  apply hin.2
  rw [mem_preimage, mem_ball, dist_eq_norm]
  have h1 : e (AffineMap.lineMap x p t) = AffineMap.lineMap (e x) (e p) t :=
    e.toAffineEquiv.toAffineMap.apply_lineMap x p t
  have h2 : AffineMap.lineMap (e x) (e p) t - e p = (1 - t) • (e x - e p) := by
    rw [AffineMap.lineMap_apply_module]
    module
  rw [h1, h2, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← dist_eq_norm]
  have : dist (e x) (e p) = ρ := hx
  rw [this]
  nlinarith

end Rim

section Caps

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {p : Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **A preconnected set in the caps of the level lies in one cap**, if it misses `p`: two caps of
the level meet at most in `p`. -/
theorem IsPetalCapFamily.subset_of_isPreconnected (h : IsPetalCapFamily ℓ H p S 𝓔)
    {Q : Set (Fin 3 → ℝ)} (hQ : IsPreconnected Q) (hQA : Q ⊆ levelCaps 𝓔 ℓ p) (hQp : p ∉ Q)
    {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔) {x : Fin 3 → ℝ} (hxQ : x ∈ Q) (hxE : x ∈ E) : Q ⊆ E := by
  set B := ⋃₀ {E' | E' ∈ 𝓔 ∧ E' ⊆ {x | ℓ x = ℓ p} ∧ E' ≠ E} with hB
  have hclosed : ∀ E' ∈ 𝓔, IsClosed E' := fun E' hE' =>
    ((h.disk E' hE').some.isCompact (isCompact_closedDisk 2)).isClosed
  have hBc : IsClosed B :=
    (h.finite.subset (t := {E' | E' ∈ 𝓔 ∧ E' ⊆ {x | ℓ x = ℓ p} ∧ E' ≠ E}) fun E' hE' =>
      hE'.1).isClosed_sUnion fun E' hE' => hclosed E' hE'.1
  have hmeet : ∀ y ∈ E, ∀ y' ∈ B, y = y' → y = p := by
    rintro y hyE y' hy' rfl
    obtain ⟨E', ⟨hE', -, hne⟩, hyE'⟩ := mem_sUnion.1 hy'
    rcases h.touch hE hE' (Ne.symm hne) with hd | ⟨-, -, h3⟩
    · exact (Set.disjoint_left.1 hd hyE hyE').elim
    · exact h3 ⟨hyE, hyE'⟩
  have hcov : Q ⊆ E ∪ B := fun y hy => by
    obtain ⟨E', ⟨hE', hE'l⟩, hyE'⟩ := mem_sUnion.1 (hQA hy)
    by_cases hEE : E' = E
    · exact Or.inl (hEE ▸ hyE')
    · exact Or.inr (mem_sUnion_of_mem hyE' ⟨hE', hE'l, hEE⟩)
  have hdisj : Q ∩ (E ∩ B) = ∅ := eq_empty_of_forall_notMem fun y ⟨hy, hyE, hyB⟩ =>
    hQp (hmeet y hyE y hyB rfl ▸ hy)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hQ E B (hclosed E hE) hBc hcov hdisj with
    h' | h'
  · exact h'
  · exact (hQp (hmeet x hxE x (h' hxQ) rfl ▸ hxQ)).elim

end Caps

section Pairing

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
  {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The necklaces: walled level data of the excised sphere at the level of the vertex.** Let `S`
be a relaxed thin piece with level data at `p`, and `e` a generic flat box chart at `p`. For every
small `ρ > 0` and every cut of the box boundary `e⁻¹' sphere (e p) ρ` along the link
`T = S ∩ e⁻¹' sphere (e p) ρ` into planar PL disks `D₁`, `D₂`, the excised sphere
`(S \ e⁻¹' ball (e p) ρ) ∪ D₁` has walled level data at `{ℓ p}` with the caps
`E \ e⁻¹' ball (e p) ρ` of the caps `E` of the level, for some finite set of curves. -/
theorem IsPetalThinInput.eventually_vertex_levelData (hℓ : ℓ ≠ 0) (hKf : K₀.faces.Finite)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) (he : IsGenericFlatBoxChart K₀ ℓ p e)
    (hpK : p ∈ K₀.vertices) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ {D₁ D₂ : Set (Fin 3 → ℝ)} (d₁ : PLHomeo D₁ (closedDisk 2))
      (d₂ : PLHomeo D₂ (closedDisk 2)), chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
      chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
      D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ → D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ →
      ∃ N : Finset (Set (Fin 3 → ℝ)),
        IsWalledLevelData ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁)
          ((fun E => E \ e ⁻¹' ball (e p) ρ) '' {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}}) ℓ {ℓ p} N := by
  classical
  -- the rims of the caps of the level meet the box boundary in finitely many points
  have hE3 : ∀ E ∈ 𝓔, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), {x | x ∈ e ⁻¹' Metric.sphere (e p) ρ ∧
      E ⊆ {x | ℓ x = ℓ p} ∧ ∃ Ψ : PLHomeo E (closedDisk 2), x ∈ chartRim Ψ}.Finite := by
    intro E hE
    by_cases hEl : E ⊆ {x | ℓ x = ℓ p}
    · set Ψ₀ := (hI.caps.disk E hE).some
      filter_upwards [Ψ₀.eventually_finite_chartRim_inter_sphere he.height hEl p] with ρ hρ
      refine hρ.subset fun x ⟨hx, _, Ψ, hxΨ⟩ => ⟨?_, hx⟩
      rwa [chartRim_eq_of_level hℓ hEl Ψ Ψ₀] at hxΨ
    · exact Eventually.of_forall fun ρ => Set.Finite.subset finite_empty
        fun x ⟨_, hEl', _⟩ => hEl hEl'
  filter_upwards [hD.eventually_disjoint_box (e := e),
    (Finset.eventually_all (I := P)).2 fun l hl =>
      (hD.petals l hl).1.eventually_box_arc (hD.petals l hl).2 e,
    (hI.caps.finite.eventually_all).2 hE3,
    eventually_notMem_closedBall_of_notMem (e := e) hKf hpK, self_mem_nhdsWithin]
    with ρ hL hArc hE3' hfar' hρ
  intro D₁ D₂ d₁ d₂ h₁ h₂ hU hII
  have hρ0 : (0 : ℝ) < ρ := hρ
  choose cA aA MA hArc' using hArc
  -- notation
  set Sph := e ⁻¹' Metric.sphere (e p) ρ with hSph
  set T := S ∩ Sph with hT
  set Γ := Sph ∩ {x | ℓ x = ℓ p} with hΓ
  set A := levelCaps 𝓔 ℓ p with hA
  set Bl := e ⁻¹' ball (e p) ρ with hBl
  have hpB : p ∈ Bl := by rw [hBl, mem_preimage]; exact mem_ball_self hρ0
  have hSphB : ∀ x ∈ Sph, x ∉ Bl := fun x hx hxb => by
    rw [hSph, mem_preimage, mem_sphere] at hx
    rw [hBl, mem_preimage, mem_ball] at hxb
    exact hxb.ne hx
  have hpSph : p ∉ Sph := fun h => hSphB p h hpB
  have hAS : A ⊆ S := fun x hx => by
    obtain ⟨E, ⟨hE, -⟩, hxE⟩ := mem_sUnion.1 hx
    exact hI.caps.subset E hE hxE
  have hAc : IsClosed A := isClosed_levelCaps hI.caps.finite hI.caps.disk
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₁S : D₁ ⊆ Sph := fun x hx => hU ▸ Or.inl hx
  have hTD₁ : T ⊆ D₁ := hII ▸ inter_subset_left
  have hTD₂ : T ⊆ D₂ := hII ▸ inter_subset_right
  -- the crossing points
  set Cs := ⋃ l ∈ P, polygonSet l ∩ Sph with hCs
  have hCend : ∀ l (hl : l ∈ P), ({cA l hl, aA l hl} : Set (Fin 3 → ℝ)) = polygonSet l ∩ Sph :=
    fun l hl => (hArc' l hl).2.2.1.symm
  have hCΓ : Cs ⊆ Γ := fun x hx => by
    obtain ⟨l, hl, hxl, hxS⟩ := mem_iUnion₂.1 hx
    exact ⟨hxS, hD.polygonSet_subset_level (Finset.mem_union_right _ hl) hxl⟩
  have hCA : ∀ x ∈ Cs, x ∉ A := fun x hx hxA => by
    obtain ⟨l, hl, hxl, hxS⟩ := mem_iUnion₂.1 hx
    have : x = p := hD.inter_caps l (Finset.mem_union_right _ hl) ⟨hxl, hxA⟩
    exact hpSph (this ▸ hxS)
  have hTΓ : ∀ x ∈ Γ, x ∈ T ↔ x ∈ A ∨ x ∈ Cs := by
    intro x hx
    have hset := hD.inter_sphere_level hρ0 hL
    constructor
    · intro hxT
      have : x ∈ S ∩ Sph ∩ {x | ℓ x = ℓ p} := ⟨hxT, hx.2⟩
      rw [hset] at this
      rcases this with h | h
      · exact Or.inl h.1
      · exact Or.inr h
    · rintro (h | h)
      · exact ⟨hAS h, hx.1⟩
      · have : x ∈ S ∩ Sph ∩ {x | ℓ x = ℓ p} := by rw [hset]; exact Or.inr h
        exact this.1
  -- the vertices of the middle square
  set V₀ := ⋃ E ∈ 𝓔, {x | x ∈ Sph ∧ E ⊆ {x | ℓ x = ℓ p} ∧
    ∃ Ψ : PLHomeo E (closedDisk 2), x ∈ chartRim Ψ} with hV₀
  have hV₀f : V₀.Finite := hI.caps.finite.biUnion fun E hE => hE3' E hE
  have hCsf : Cs.Finite := P.finite_toSet.biUnion fun l hl => by
    rw [← hCend l hl]; exact (finite_singleton _).insert _
  set V := V₀ ∪ Cs with hV
  have hVf : V.Finite := hV₀f.union hCsf
  have hVΓ : V ⊆ Γ := by
    rintro x (hx | hx)
    · obtain ⟨E, hE, hxS, hEl, Ψ, hxΨ⟩ := mem_iUnion₂.1 hx
      exact ⟨hxS, hEl (chartRim_subset Ψ hxΨ)⟩
    · exact hCΓ hx
  obtain ⟨g, hg, hgΓ, hgV⟩ := exists_middle_square he.height hρ0 hVf.toFinset
    (by rw [Set.Finite.coe_toFinset]; exact hVΓ)
  have hgΓ' : polygonSet g = Γ := hgΓ
  have hgV' : ∀ x ∈ V, x ∈ g := fun x hx => hgV x (hVf.mem_toFinset.2 hx)
  -- every edge of the middle square lies in a cap or has its open part off the cut
  have hopenV : ∀ f ∈ cycleEdges g, openSegment ℝ f.1 f.2 ⊆ Γ \ V := by
    intro f hf x hx
    refine ⟨hgΓ' ▸ segment_subset_polygonSet hf (openSegment_subset_segment ℝ _ _ hx), fun hxV => ?_⟩
    have hne := hg.fst_ne_snd hf
    rcases hg.eq_or_eq_of_mem_segment (hgV' x hxV) hf (openSegment_subset_segment ℝ _ _ hx) with
      rfl | rfl
    · exact hne (left_mem_openSegment_iff.1 hx)
    · exact hne (right_mem_openSegment_iff.1 hx)
  have hloc : ∀ x ∈ Γ \ V, ∃ O, IsOpen O ∧ x ∈ O ∧ (O ∩ Γ ⊆ A ∨ Disjoint O A) := by
    rintro x ⟨hxΓ, hxV⟩
    obtain ⟨O, hO, hxO, h⟩ := exists_open_levelCaps_of_notMem_chartRim (p := p) hℓ hI.caps.finite
      hI.caps.disk (x := x) fun E hE hEl Ψ hxΨ =>
        hxV (Or.inl (mem_iUnion₂.2 ⟨E, hE, hxΓ.1, hEl, Ψ, hxΨ⟩))
    refine ⟨O, hO, hxO, h.imp (fun h' y hy => h' ⟨hy.1, hy.2.2⟩) id⟩
  have hdich : ∀ f ∈ cycleEdges g, segment ℝ f.1 f.2 ⊆ A ∨ openSegment ℝ f.1 f.2 ⊆ Γ \ T := by
    intro f hf
    rcases IsPreconnected.subset_or_disjoint_of_locally hloc
        (convex_openSegment f.1 f.2).isPreconnected (hopenV f hf) with h | h
    · exact Or.inl (segment_subset_closure_openSegment.trans (closure_minimal h hAc))
    · refine Or.inr fun x hx => ⟨(hopenV f hf hx).1, fun hxT => ?_⟩
      rcases (hTΓ x (hopenV f hf hx).1).1 hxT with h' | h'
      · exact Set.disjoint_left.1 h hx h'
      · exact (hopenV f hf hx).2 (Or.inr h')
  have hsegΓ : ∀ f ∈ cycleEdges g, segment ℝ f.1 f.2 ⊆ Γ := fun f hf =>
    hgΓ' ▸ segment_subset_polygonSet hf
  have hmid : ∀ f ∈ cycleEdges g, midpoint ℝ f.1 f.2 ∈ openSegment ℝ f.1 f.2 := fun f hf =>
    midpoint_mem_openSegment f.1 f.2
  -- a gap edge lies in one disk, and not in both
  have hgap₁ : ∀ f ∈ cycleEdges g, openSegment ℝ f.1 f.2 ⊆ Γ \ T →
      segment ℝ f.1 f.2 ⊆ D₁ ∨ segment ℝ f.1 f.2 ⊆ D₂ := fun f hf h =>
    segment_subset_or_of_openSegment d₁ d₂ hII fun x hx => ⟨hU ▸ (h hx).1.1, (h hx).2⟩
  have hgap₂ : ∀ f ∈ cycleEdges g, openSegment ℝ f.1 f.2 ⊆ Γ \ T →
      segment ℝ f.1 f.2 ⊆ D₂ → ¬ segment ℝ f.1 f.2 ⊆ D₁ := fun f hf h h₂' h₁' => by
    have hm := hmid f hf
    exact (h hm).2 (hII ▸ ⟨h₁' (openSegment_subset_segment ℝ _ _ hm),
      h₂' (openSegment_subset_segment ℝ _ _ hm)⟩)
  -- the collar vectors of the caps of the level
  have hcol := fun E (hE : E ∈ 𝓔) (hEl : E ⊆ {x | ℓ x = ℓ p}) =>
    hI.exists_collar_side hℓ hD hE hEl he.height hρ0 d₁ d₂ hU hII
  choose vE hvEspec using hcol
  -- the kept edges
  set F : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := (cycleEdges g).toFinset.filter fun f =>
    segment ℝ f.1 f.2 ⊆ D₁ ∧ ∀ E (hE : E ∈ 𝓔) (hEl : E ⊆ {x | ℓ x = ℓ p}),
      segment ℝ f.1 f.2 ⊆ E →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), midpoint ℝ f.1 f.2 + t • vE E hE hEl ∈ D₁ \ T with hF
  have hFmem : ∀ f ∈ cycleEdges g, f ∈ F ↔ segment ℝ f.1 f.2 ⊆ D₁ ∧
      ∀ E (hE : E ∈ 𝓔) (hEl : E ⊆ {x | ℓ x = ℓ p}), segment ℝ f.1 f.2 ⊆ E →
        ∀ᶠ t in 𝓝[>] (0 : ℝ), midpoint ℝ f.1 f.2 + t • vE E hE hEl ∈ D₁ \ T := fun f hf => by
    rw [hF, Finset.mem_filter, List.mem_toFinset]
    exact and_iff_right hf
  have hFgap : ∀ f ∈ cycleEdges g, openSegment ℝ f.1 f.2 ⊆ Γ \ T →
      (f ∈ F ↔ segment ℝ f.1 f.2 ⊆ D₁) := fun f hf h => by
    rw [hFmem f hf]
    refine ⟨And.left, fun h' => ⟨h', fun E hE hEl hsE => ?_⟩⟩
    have hm := hmid f hf
    have hmE := hsE (openSegment_subset_segment ℝ _ _ hm)
    exact ((h hm).2 ⟨hAS (mem_sUnion_of_mem hmE ⟨hE, hEl⟩), (h hm).1.1⟩).elim
  have hFcap : ∀ f ∈ cycleEdges g, ∀ E (hE : E ∈ 𝓔) (hEl : E ⊆ {x | ℓ x = ℓ p}),
      segment ℝ f.1 f.2 ⊆ E → (f ∈ F ↔
        ∀ᶠ t in 𝓝[>] (0 : ℝ), midpoint ℝ f.1 f.2 + t • vE E hE hEl ∈ D₁ \ T) := by
    intro f hf E hE hEl hsE
    rw [hFmem f hf]
    refine ⟨fun h => h.2 E hE hEl hsE, fun h => ⟨fun x hx => hTD₁ ⟨?_, (hsegΓ f hf hx).1⟩,
      fun E' hE' hEl' hsE' => ?_⟩⟩
    · exact hI.caps.subset E hE (hsE hx)
    · by_cases hEE : E' = E
      · subst hEE; exact h
      · have hm := hmid f hf
        have hmS := hsegΓ f hf (openSegment_subset_segment ℝ _ _ hm)
        rcases hI.caps.touch hE hE' (Ne.symm hEE) with hd | ⟨-, -, h3⟩
        · exact (Set.disjoint_left.1 hd (hsE (openSegment_subset_segment ℝ _ _ hm))
            (hsE' (openSegment_subset_segment ℝ _ _ hm))).elim
        · have := h3 ⟨hsE (openSegment_subset_segment ℝ _ _ hm),
            hsE' (openSegment_subset_segment ℝ _ _ hm)⟩
          exact (hpSph (this ▸ hmS.1)).elim
  -- the collar of a disk of the cut decides the side
  have hcolD : ∀ D, (D = D₁ ∨ D = D₂) → ∀ z w : Fin 3 → ℝ,
      (∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • w ∈ D \ T) →
      ((∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • w ∈ D₁ \ T) ↔ D = D₁) := by
    intro D hD' z w hz
    refine ⟨fun h => ?_, fun h => h ▸ hz⟩
    rcases hD' with rfl | rfl
    · rfl
    · obtain ⟨t, h1, h2⟩ := (h.and hz).exists
      exact (h1.2 (hII ▸ ⟨h1.1, h2.1⟩)).elim
  have hgapD : ∀ D, (D = D₁ ∨ D = D₂) → ∀ f ∈ cycleEdges g, openSegment ℝ f.1 f.2 ⊆ Γ \ T →
      segment ℝ f.1 f.2 ⊆ D → (segment ℝ f.1 f.2 ⊆ D₁ ↔ D = D₁) := by
    intro D hD' f hf h hsD
    refine ⟨fun h' => ?_, fun h' => h' ▸ hsD⟩
    rcases hD' with rfl | rfl
    · rfl
    · exact (hgap₂ f hf h hsD h').elim
  -- the petal arcs
  set Ar : Finset ((Fin 3 → ℝ) × List (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
    P.attach.image fun l => (cA l.1 l.2, MA l.1 l.2, aA l.1 l.2) with hAr
  have hArmem : ∀ x ∈ Ar, ∃ l, ∃ hl : l ∈ P, x = (cA l hl, MA l hl, aA l hl) := fun x hx => by
    obtain ⟨⟨l, hl⟩, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨l, hl, rfl⟩
  have hArmem' : ∀ l (hl : l ∈ P), (cA l hl, MA l hl, aA l hl) ∈ Ar := fun l hl =>
    Finset.mem_image.2 ⟨⟨l, hl⟩, Finset.mem_attach _ _, rfl⟩
  have hpath : ∀ l (hl : l ∈ P), pathSet (arcPath (cA l hl, MA l hl, aA l hl)) =
      polygonSet l \ Bl := fun l hl => by
    rw [arcPath_mk]; exact (hArc' l hl).2.1.symm
  have hend : ∀ v, (∃ x ∈ Ar, v ∈ ({x.1, x.2.2} : Set (Fin 3 → ℝ))) ↔ v ∈ Cs := by
    intro v
    constructor
    · rintro ⟨x, hx, hv⟩
      obtain ⟨l, hl, rfl⟩ := hArmem x hx
      have : v ∈ polygonSet l ∩ Sph := hCend l hl ▸ hv
      exact mem_iUnion₂.2 ⟨l, hl, this⟩
    · intro hv
      obtain ⟨l, hl, hv'⟩ := mem_iUnion₂.1 hv
      exact ⟨_, hArmem' l hl, by rw [hCend l hl]; exact hv'⟩
  -- the vertex condition
  have hv : ∀ e₁ ∈ cycleEdges g, ∀ e₂ ∈ cycleEdges g, e₁.2 = e₂.1 →
      ((∃ x ∈ Ar, e₁.2 ∈ ({x.1, x.2.2} : Set (Fin 3 → ℝ))) → (e₁ ∈ F ↔ e₂ ∉ F)) ∧
      ((¬ ∃ x ∈ Ar, e₁.2 ∈ ({x.1, x.2.2} : Set (Fin 3 → ℝ))) → (e₁ ∈ F ↔ e₂ ∈ F)) := by
    rintro ⟨u, v⟩ he₁ ⟨v', w⟩ he₂ (rfl : v = v')
    simp only [hend]
    have hv₁ : v ∈ segment ℝ u v := right_mem_segment ℝ u v
    have hv₂ : v ∈ segment ℝ v w := left_mem_segment ℝ v w
    have hvΓ : v ∈ Γ := hsegΓ _ he₂ hv₂
    refine ⟨fun hvC => ?_, fun hvC => ?_⟩
    · -- a crossing point: the half-disk argument
      have hvA : v ∉ A := hCA v hvC
      have hg₁ : openSegment ℝ u v ⊆ Γ \ T := (hdich _ he₁).resolve_left fun h => hvA (h hv₁)
      have hg₂ : openSegment ℝ v w ⊆ Γ \ T := (hdich _ he₂).resolve_left fun h => hvA (h hv₂)
      obtain ⟨l, hl, hvl, hvS⟩ := mem_iUnion₂.1 hvC
      have hvp : v ≠ p := fun h => hpSph (h ▸ hvS)
      have hfar : ∀ σ ∈ K₀.faces, p ∉ σ → v ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ)) :=
        fun σ hσ hpσ hvσ => hfar' σ hσ hpσ v hvσ (sphere_subset_closedBall hvS)
      have hquw : v ∈ openSegment ℝ u w := hg.mem_openSegment_of_wall he.height hρ0
        (hgΓ' ▸ subset_rfl) he₁ he₂ (hI.abs_ne_of_petal hD he hl hvl hvp hfar)
      rcases hI.subset_and_subset_or_of_petal hKf hdim hD he hρ0 d₁ d₂ h₁ h₂ hU hII hl hvl hvS
        hfar hquw hg₁ hg₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hFgap _ he₁ hg₁, hFgap _ he₂ hg₂]
        exact ⟨fun _ h' => hgap₂ _ he₂ hg₂ h2 h', fun _ => h1⟩
      · rw [hFgap _ he₁ hg₁, hFgap _ he₂ hg₂]
        exact ⟨fun h' => absurd h' (hgap₂ _ he₁ hg₁ h1), fun h' => absurd h2 h'⟩
    · by_cases hvA : v ∈ A
      · -- a point of a cap: the collar side
        obtain ⟨E, ⟨hE, hEl⟩, hvE⟩ := mem_sUnion.1 hvA
        have hcapE : ∀ f ∈ cycleEdges g, v ∈ segment ℝ f.1 f.2 → segment ℝ f.1 f.2 ⊆ A →
            segment ℝ f.1 f.2 ⊆ E := fun f hf hvf hfA =>
          hI.caps.subset_of_isPreconnected (convex_segment _ _).isPreconnected hfA
            (fun hp => hpSph (hsegΓ f hf hp).1) hE hvf hvE
        set α₁ : Set (Fin 3 → ℝ) := if segment ℝ u v ⊆ A then segment ℝ u v else {v} with hα₁
        set α₂ : Set (Fin 3 → ℝ) := if segment ℝ v w ⊆ A then segment ℝ v w else {v} with hα₂
        have hα₁P : v ∈ α₁ ∧ IsCompact α₁ ∧ IsPreconnected α₁ ∧ α₁ ⊆ E ∩ Sph := by
          rw [hα₁]
          split_ifs with h
          · exact ⟨hv₁, isCompact_segment u v, (convex_segment u v).isPreconnected,
              fun x hx => ⟨hcapE _ he₁ hv₁ h hx, (hsegΓ _ he₁ hx).1⟩⟩
          · exact ⟨mem_singleton v, isCompact_singleton, isPreconnected_singleton,
              singleton_subset_iff.2 ⟨hvE, hvΓ.1⟩⟩
        have hα₂P : v ∈ α₂ ∧ IsCompact α₂ ∧ IsPreconnected α₂ ∧ α₂ ⊆ E ∩ Sph := by
          rw [hα₂]
          split_ifs with h
          · exact ⟨hv₂, isCompact_segment v w, (convex_segment v w).isPreconnected,
              fun x hx => ⟨hcapE _ he₂ hv₂ h hx, (hsegΓ _ he₂ hx).1⟩⟩
          · exact ⟨mem_singleton v, isCompact_singleton, isPreconnected_singleton,
              singleton_subset_iff.2 ⟨hvE, hvΓ.1⟩⟩
        obtain ⟨D, hDD, hcollar, hgapseg⟩ := hvEspec E hE hEl (α₁ ∪ α₂)
          (union_subset hα₁P.2.2.2 hα₂P.2.2.2) (hα₁P.2.1.union hα₂P.2.1)
          (hα₁P.2.2.1.union v hα₁P.1 hα₂P.1 hα₂P.2.2.1) ⟨v, Or.inl hα₁P.1⟩
        -- the status of each edge at `v` is that of `D`
        have hstat₁ : (u, v) ∈ F ↔ D = D₁ := by
          rcases hdich _ he₁ with h | h
          · rw [hFcap _ he₁ E hE hEl (hcapE _ he₁ hv₁ h)]
            refine hcolD D hDD _ _ (hcollar _ (Or.inl ?_))
            simp only [hα₁, h, ↓reduceIte]
            exact openSegment_subset_segment ℝ _ _ (hmid _ he₁)
          · rw [hFgap _ he₁ h]
            refine hgapD D hDD _ he₁ h ?_
            have := hgapseg v (Or.inl hα₁P.1) u (by rw [openSegment_symm]; exact h)
            rwa [segment_symm] at this
        have hstat₂ : (v, w) ∈ F ↔ D = D₁ := by
          rcases hdich _ he₂ with h | h
          · rw [hFcap _ he₂ E hE hEl (hcapE _ he₂ hv₂ h)]
            refine hcolD D hDD _ _ (hcollar _ (Or.inr ?_))
            simp only [hα₂, h, ↓reduceIte]
            exact openSegment_subset_segment ℝ _ _ (hmid _ he₂)
          · rw [hFgap _ he₂ h]
            exact hgapD D hDD _ he₂ h (hgapseg v (Or.inl hα₁P.1) w h)
        rw [hstat₁, hstat₂]
      · -- a point off the cut: both edges are gap edges through it
        have hvT : v ∉ T := fun h => ((hTΓ v hvΓ).1 h).elim hvA hvC
        have hg₁ : openSegment ℝ u v ⊆ Γ \ T := (hdich _ he₁).resolve_left fun h => hvA (h hv₁)
        have hg₂ : openSegment ℝ v w ⊆ Γ \ T := (hdich _ he₂).resolve_left fun h => hvA (h hv₂)
        rw [hFgap _ he₁ hg₁, hFgap _ he₂ hg₂]
        rcases hgap₁ _ he₁ hg₁ with h1 | h1 <;> rcases hgap₁ _ he₂ hg₂ with h2 | h2
        · exact iff_of_true h1 h2
        · exact (hvT (hII ▸ ⟨h1 hv₁, h2 hv₂⟩)).elim
        · exact (hvT (hII ▸ ⟨h2 hv₂, h1 hv₁⟩)).elim
        · exact iff_of_false (hgap₂ _ he₁ hg₁ h1) (hgap₂ _ he₂ hg₂ h2)
  -- the pairing
  obtain ⟨N', hN's, hN'd, hN'U⟩ := exists_simplePolygons_of_edges hg F
    (fun f hf => List.mem_toFinset.1 (Finset.mem_filter.1 hf).1) Ar
    (fun x hx => by
      obtain ⟨l, hl, rfl⟩ := hArmem x hx
      rw [arcPath_mk]
      exact (hArc' l hl).2.2.2.isSimplePath_of_cons)
    (fun x hx => by
      obtain ⟨l, hl, rfl⟩ := hArmem x hx
      have hc : cA l hl ∈ Cs := mem_iUnion₂.2 ⟨l, hl, hCend l hl ▸ Or.inl rfl⟩
      have ha : aA l hl ∈ Cs := mem_iUnion₂.2 ⟨l, hl, hCend l hl ▸ Or.inr rfl⟩
      exact ⟨hgV' _ (Or.inr hc), hgV' _ (Or.inr ha)⟩)
    (fun x hx => by
      obtain ⟨l, hl, rfl⟩ := hArmem x hx
      rw [hpath l hl, hgΓ]
      rintro y ⟨⟨hyl, -⟩, hyΓ⟩
      have : y ∈ polygonSet l ∩ Sph := ⟨hyl, hyΓ.1⟩
      rw [← hCend l hl] at this
      exact this)
    (fun x hx x' hx' hne => by
      obtain ⟨l, hl, rfl⟩ := hArmem x hx
      obtain ⟨l', hl', rfl⟩ := hArmem x' hx'
      have hll : l ≠ l' := by rintro rfl; exact hne rfl
      rw [hpath l hl, hpath l' hl']
      refine Set.disjoint_left.2 fun y hy hy' => hy.2 ?_
      have : y ∈ polygonSet l ∩ polygonSet l' := ⟨hy.1, hy'.1⟩
      rw [hD.petals_inter l hl l' hl' hll] at this
      exact (mem_singleton_iff.1 this) ▸ hpB)
    hv
  -- the curves
  have hN'sub : ∀ n ∈ N', polygonSet n ⊆ (⋃ f ∈ F, segment ℝ f.1 f.2) ∪
      ⋃ x ∈ Ar, pathSet (arcPath x) := fun n hn y hy => hN'U ▸ mem_iUnion₂.2 ⟨n, hn, hy⟩
  have hFsub : ∀ f ∈ F, segment ℝ f.1 f.2 ⊆ D₁ ∩ Γ := fun f hf => by
    have hf' := List.mem_toFinset.1 (Finset.mem_filter.1 hf).1
    exact subset_inter ((hFmem f hf').1 hf).1 (hsegΓ f hf')
  have hPsub : ∀ x ∈ Ar, ∃ l ∈ P, pathSet (arcPath x) = polygonSet l \ Bl := fun x hx => by
    obtain ⟨l, hl, rfl⟩ := hArmem x hx
    exact ⟨l, hl, hpath l hl⟩
  have hN'pts : ∀ n ∈ N', ∀ y ∈ polygonSet n, (y ∈ D₁ ∧ y ∈ Γ) ∨
      ∃ l ∈ P, y ∈ polygonSet l ∧ y ∉ Bl := by
    intro n hn y hy
    rcases hN'sub n hn hy with h | h
    · obtain ⟨f, hf, hyf⟩ := mem_iUnion₂.1 h
      exact Or.inl (hFsub f hf hyf)
    · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 h
      obtain ⟨l, hl, hl'⟩ := hPsub x hx
      rw [hl'] at hyx
      exact Or.inr ⟨l, hl, hyx.1, hyx.2⟩
  set N : Finset (Set (Fin 3 → ℝ)) := L.image polygonSet ∪ N'.image polygonSet with hN
  have hLB : ∀ l ∈ L, ∀ y ∈ polygonSet l, y ∉ e ⁻¹' closedBall (e p) ρ := fun l hl y hy hyb =>
    Set.disjoint_left.1 (hL l hl) hy hyb
  refine ⟨N, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- circles
    intro C hC
    rcases Finset.mem_union.1 hC with h | h
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
      exact (hD.polygons l hl).1.nonempty_plHomeo
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h
      exact (hN's n hn).nonempty_plHomeo
  · -- the level
    intro C hC
    refine ⟨ℓ p, Finset.mem_singleton_self _, ?_⟩
    rcases Finset.mem_union.1 hC with h | h
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
      exact hD.polygonSet_subset_level (Finset.mem_union_left _ hl)
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h
      intro y hy
      rcases hN'pts n hn y hy with h' | ⟨l, hl, hyl, -⟩
      · exact h'.2.2
      · exact hD.polygonSet_subset_level (Finset.mem_union_right _ hl) hyl
  · -- pairwise disjoint
    intro C hC C' hC' hne
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hC) with h | h <;>
      rcases Finset.mem_union.1 (Finset.mem_coe.1 hC') with h' | h'
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 h'
      exact hD.pairwiseDisjoint hl hl' fun h'' => hne (h'' ▸ rfl)
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h'
      refine Set.disjoint_left.2 fun y hyl hyn => ?_
      rcases hN'pts n hn y hyn with h'' | ⟨l', hl', hyl', -⟩
      · exact hLB l hl y hyl (sphere_subset_closedBall h''.2.1)
      · exact Set.disjoint_left.1 (hD.disjoint_petals l hl l' hl') hyl hyl'
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h'
      refine Set.disjoint_left.2 fun y hyn hyl => ?_
      rcases hN'pts n hn y hyn with h'' | ⟨l', hl', hyl', -⟩
      · exact hLB l hl y hyl (sphere_subset_closedBall h''.2.1)
      · exact Set.disjoint_left.1 (hD.disjoint_petals l hl l' hl') hyl hyl'
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h
      obtain ⟨n', hn', rfl⟩ := Finset.mem_image.1 h'
      exact hN'd n hn n' hn' fun h'' => hne (h'' ▸ rfl)
  · -- the curves lie in the excised sphere
    intro C hC
    rcases Finset.mem_union.1 hC with h | h
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
      exact fun y hy => Or.inl ⟨hD.subset l (Finset.mem_union_left _ hl) hy,
        fun hyb => hLB l hl y hy (ball_subset_closedBall hyb)⟩
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h
      intro y hy
      rcases hN'pts n hn y hy with h' | ⟨l, hl, hyl, hyb⟩
      · exact Or.inr h'.1
      · exact Or.inl ⟨hD.subset l (Finset.mem_union_right _ hl) hyl, hyb⟩
  · -- the curves meet the caps only in their rims
    rintro C hC _ ⟨E, ⟨hE, hEl⟩, rfl⟩ Ψ y ⟨hyC, hyE⟩
    rcases Finset.mem_union.1 hC with h | h
    · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
      have : y = p := hD.inter_caps l (Finset.mem_union_left _ hl)
        ⟨hyC, mem_sUnion_of_mem hyE.1 ⟨hE, hEl⟩⟩
      exact ((hD.polygons l hl).2 (this ▸ hyC)).elim
    · obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h
      rcases hN'pts n hn y hyC with h' | ⟨l, hl, hyl, hyb⟩
      · exact mem_chartRim_sdiff_ball hℓ hρ0 hEl Ψ hyE.1 h'.2.1
      · have : y = p := hD.inter_caps l (Finset.mem_union_right _ hl)
          ⟨hyl, mem_sUnion_of_mem hyE.1 ⟨hE, hEl⟩⟩
        exact (hyb (this ▸ hpB)).elim
  · -- the slice
    intro r hr x ⟨hxX, hxl⟩
    rw [Finset.mem_singleton] at hr
    subst hr
    have hcap : ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → x ∈ E → x ∉ Bl →
        x ∈ ⋃₀ {E' | E' ∈ (fun E => E \ Bl) '' {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}} ∧
          E' ⊆ {x | ℓ x = ℓ p}} ∪ ⋃₀ (N : Set (Set (Fin 3 → ℝ))) :=
      fun E hE hEl hxE hxb => Or.inl (mem_sUnion_of_mem (t := E \ Bl) ⟨hxE, hxb⟩
        ⟨⟨E, ⟨hE, hEl⟩, rfl⟩, fun y hy => hEl hy.1⟩)
    have hcurve : ∀ n ∈ N', x ∈ polygonSet n →
        x ∈ ⋃₀ {E' | E' ∈ (fun E => E \ Bl) '' {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}} ∧
          E' ⊆ {x | ℓ x = ℓ p}} ∪ ⋃₀ (N : Set (Set (Fin 3 → ℝ))) :=
      fun n hn hxn => Or.inr (mem_sUnion_of_mem hxn (Finset.mem_coe.2
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn))))
    have harcpt : ∀ l ∈ P, x ∈ polygonSet l → x ∉ Bl →
        x ∈ ⋃₀ {E' | E' ∈ (fun E => E \ Bl) '' {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}} ∧
          E' ⊆ {x | ℓ x = ℓ p}} ∪ ⋃₀ (N : Set (Set (Fin 3 → ℝ))) := by
      intro l hl hxl' hxb
      have hx' : x ∈ (⋃ f ∈ F, segment ℝ f.1 f.2) ∪ ⋃ x ∈ Ar, pathSet (arcPath x) := by
        refine Or.inr (mem_iUnion₂.2 ⟨_, hArmem' l hl, ?_⟩)
        rw [hpath l hl]; exact ⟨hxl', hxb⟩
      rw [← hN'U] at hx'
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx'
      exact hcurve n hn hxn
    rcases hxX with ⟨hxS, hxb⟩ | hxD
    · have : x ∈ insert p (S ∩ {x | ℓ x = ℓ p}) := Or.inr ⟨hxS, hxl⟩
      rw [← hD.slice] at this
      rcases this with h | h | h | h
      · exact (hxb (h ▸ hpB)).elim
      · obtain ⟨E, ⟨hE, hEl⟩, hxE⟩ := mem_sUnion.1 h
        exact hcap E hE hEl hxE hxb
      · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 h
        exact Or.inr (mem_sUnion_of_mem hxl' (Finset.mem_coe.2
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hl))))
      · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 h
        exact harcpt l hl hxl' hxb
    · have hxΓ : x ∈ Γ := ⟨hD₁S hxD, hxl⟩
      by_cases hxT : x ∈ T
      · rcases (hTΓ x hxΓ).1 hxT with h | h
        · obtain ⟨E, ⟨hE, hEl⟩, hxE⟩ := mem_sUnion.1 h
          exact hcap E hE hEl hxE (hSphB x hxΓ.1)
        · obtain ⟨l, hl, hxl', hxS⟩ := mem_iUnion₂.1 h
          exact harcpt l hl hxl' (hSphB x hxS)
      · obtain ⟨f, hf, hxf⟩ := (mem_polygonSet_iff hg.ne_nil).1 (hgΓ' ▸ hxΓ)
        rcases hdich f hf with h | h
        · exact (hxT ⟨hAS (h hxf), hxΓ.1⟩).elim
        · have hfF : f ∈ F := by
            rw [hFgap f hf h]
            rcases hgap₁ f hf h with h1 | h1
            · exact h1
            · exact (hxT (hII ▸ ⟨hxD, h1 hxf⟩)).elim
          have hx' : x ∈ (⋃ f ∈ F, segment ℝ f.1 f.2) ∪ ⋃ x ∈ Ar, pathSet (arcPath x) :=
            Or.inl (mem_iUnion₂.2 ⟨f, hfF, hxf⟩)
          rw [← hN'U] at hx'
          obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx'
          exact hcurve n hn hxn

end Pairing

end FCT.Geometry
