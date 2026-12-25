module

public import FCT.Alexander.CapMerge
public import FCT.Alexander.WalledReroute
public import FCT.Alexander.WalledSideMove

/-!
# Iterated cap merging and hole compressions of walled pieces

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the base
pieces of the walled induction of the nested petals (`FCT.Alexander.PetalWalled`, W3 brief §42c
item 3 and §43c item 3). An inner base piece meets the end levels of its slab in caps touching
along rim arcs (mixed caps and compression disks). The closed-slab theorem
(`IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab`) needs pairwise disjoint caps, so the
touching caps are merged first, one pair at a time (`IsCapMerge`, `IsWalledPieceInput.merge`).

* **Merge chains** (`IsMergeChain`): a walled cap family is a merge chain if it is pairwise
  disjoint, or if two of its caps merge (`IsCapMerge`) into a merge chain. The points where two
  caps of a family meet (`capContact`) only shrink under merging (`capContact_mergeCaps_subset`).
* **Iterated merging** (`IsMergeChain.exists_pairwiseDisjoint`): a walled piece whose cap family
  is a merge chain, with walled level data whose curves miss the contact points, is a walled piece
  with a pairwise disjoint cap family with the same union, the same level data and at most as
  many caps.
* **The disk case of the inner base pieces**
  (`IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab_of_mergeChain`): the closed-slab
  theorem for walled pieces whose caps form a merge chain.
* **A transverse complex** (`IsWalledPieceInput.exists_isPLBallFilling_of_transverse`): the
  same with a finite complex that has no vertex height in the closed slab and agrees with `X` in
  the open slab; the vertex conditions at the end levels are then void, and local planarity comes
  from `X`.
* **Stars** (`isMergeChain_insert`): a cap `E₀` meeting each cap of a pairwise disjoint walled
  family at most in one arc (compact, preconnected, with two points, a proper part of both rims)
  gives a merge chain. This covers a compression disk hanging on several pairwise disjoint mixed
  caps along one arc each. Two arcs of contact with one cap make the union an annulus; that is
  the case of the hole compressions.
* **Hole compressions** (`exists_walled_hole_step`): in a walled piece without curves, a planar
  disk `D` at a level `r ∈ R` whose rim lies in `X`, which meets the caps only in its rim, and
  whose rim meets the caps only in their rims, meets `X` exactly in its rim (`X` meets the level
  only in caps). Compressing along `D` splits `X` into two walled pieces without curves, with
  caps `D` and the old caps on each side; no old cap goes to both sides
  (`ncard_capsOn_add_ncard_capsOn_le`). This is the compression along the inner boundary circle
  of an annular cap union.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Function

namespace FCT.Geometry

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {E₁ E₂ : Set (Fin 3 → ℝ)}

/-! ### Contact points and merge chains -/

/-- The points where two distinct caps of a family meet. -/
def capContact (𝓔 : Set (Set (Fin 3 → ℝ))) : Set (Fin 3 → ℝ) :=
  {z | ∃ F ∈ 𝓔, ∃ F' ∈ 𝓔, F ≠ F' ∧ z ∈ F ∩ F'}

theorem inter_subset_capContact (h₁ : E₁ ∈ 𝓔) (h₂ : E₂ ∈ 𝓔) (hne : E₁ ≠ E₂) :
    E₁ ∩ E₂ ⊆ capContact 𝓔 :=
  fun _ hz => ⟨E₁, h₁, E₂, h₂, hne, hz⟩

/-- **Merging does not create contact points**: two caps of the merged family meet only where
two caps of the old family meet. -/
theorem capContact_mergeCaps_subset (h₁ : E₁ ∈ 𝓔) (h₂ : E₂ ∈ 𝓔) :
    capContact (mergeCaps 𝓔 E₁ E₂) ⊆ capContact 𝓔 := by
  have hM : ∀ E' ∈ 𝓔 \ {E₁, E₂}, ∀ z ∈ (E₁ ∪ E₂) ∩ E', z ∈ capContact 𝓔 := by
    rintro E' ⟨hE', hE'n⟩ z ⟨hz | hz, hz'⟩
    · exact ⟨E₁, h₁, E', hE', fun h => hE'n (Or.inl h.symm), hz, hz'⟩
    · exact ⟨E₂, h₂, E', hE', fun h => hE'n (Or.inr h.symm), hz, hz'⟩
  rintro z ⟨F, hF, F', hF', hne, hzF, hzF'⟩
  rcases hF with rfl | hF <;> rcases hF' with rfl | hF'
  · exact (hne rfl).elim
  · exact hM F' hF' z ⟨hzF, hzF'⟩
  · exact hM F hF z ⟨hzF', hzF⟩
  · exact ⟨F, hF.1, F', hF'.1, hne, hzF, hzF'⟩

/-- **Merge chains**: a walled cap family is a merge chain if it is pairwise disjoint, or if two
of its caps merge into a merge chain. -/
inductive IsMergeChain (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (S : Set (Fin 3 → ℝ)) :
    Set (Set (Fin 3 → ℝ)) → Prop
  | disjoint {𝓔 : Set (Set (Fin 3 → ℝ))} : IsWalledCapFamily ℓ H S 𝓔 → 𝓔.PairwiseDisjoint id →
      IsMergeChain ℓ H S 𝓔
  | merge {𝓔 : Set (Set (Fin 3 → ℝ))} {E₁ E₂ : Set (Fin 3 → ℝ)} : IsCapMerge ℓ H S 𝓔 E₁ E₂ →
      IsMergeChain ℓ H S (mergeCaps 𝓔 E₁ E₂) → IsMergeChain ℓ H S 𝓔

section Piece

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {δ a b : ℝ}
  {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **Iterated merging.** A walled piece whose caps form a merge chain, with walled level data
whose curves miss the contact points of the caps, is a walled piece with pairwise disjoint caps,
with the same union of caps, the same level data, and at most as many caps. -/
theorem IsMergeChain.exists_pairwiseDisjoint (hℓ : ℓ ≠ 0) (hc : IsMergeChain ℓ H X 𝓔)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) (hd : ∀ C ∈ N, Disjoint C (capContact 𝓔)) :
    ∃ 𝓔' : Set (Set (Fin 3 → ℝ)), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔' ∧
      IsWalledLevelData X 𝓔' ℓ R N ∧ 𝓔'.PairwiseDisjoint id ∧ ⋃₀ 𝓔' = ⋃₀ 𝓔 ∧
      𝓔'.ncard ≤ 𝓔.ncard := by
  induction hc with
  | disjoint _ hpd => exact ⟨_, hI, hN, hpd, rfl, le_rfl⟩
  | @merge 𝓔 E₁ E₂ hm _ ih =>
    have hN' := hm.isWalledLevelData hℓ hN fun C hC =>
      (hd C hC).mono_right (inter_subset_capContact hm.mem_left hm.mem_right hm.ne)
    have hd' : ∀ C ∈ N, Disjoint C (capContact (mergeCaps 𝓔 E₁ E₂)) := fun C hC =>
      (hd C hC).mono_right (capContact_mergeCaps_subset hm.mem_left hm.mem_right)
    obtain ⟨𝓔', hI', hN'', hpd, hU, hcard⟩ := ih (hI.merge hℓ hm) hN' hd'
    refine ⟨𝓔', hI', hN'', hpd, hU.trans (sUnion_mergeCaps hm.mem_left hm.mem_right), ?_⟩
    exact hcard.trans
      (ncard_mergeCaps_lt hm.family.finite hm.mem_left hm.mem_right hm.ne).le

/-- **The disk case of the inner base pieces.** A walled piece without curves lying between two
levels `r₁ ≤ ℓ ≤ r₂` of `R`, whose caps form a merge chain, bounds a PL ball as soon as a finite
complex `K` covers it off the caps, has no vertex height in `(r₁, r₂)`, has its vertices at the
heights `r₁`, `r₂` off the caps, and is locally planar at its points with heights in `(r₁, r₂)`.
The caps are merged until they are pairwise disjoint (`IsMergeChain.exists_pairwiseDisjoint`),
which keeps their union, and then `IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab`
applies. -/
theorem IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab_of_mergeChain (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    (hc : IsMergeChain ℓ H X 𝓔) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hX : X ⊆ {x | r₁ ≤ ℓ x ∧ ℓ x ≤ r₂}) {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hv : ∀ v ∈ K.vertices, ℓ v ∉ Ioo r₁ r₂)
    (hvC : ∀ v ∈ K.vertices, (ℓ v = r₁ ∨ ℓ v = r₂) → v ∉ ⋃₀ 𝓔)
    (hKl : ∀ x ∈ K.space, ℓ x ∈ Ioo r₁ r₂ → IsLocallyPlanarAt K.space x)
    (hcov : X ⊆ K.space ∪ ⋃₀ 𝓔) : ∃ B, IsPLBallFilling 3 X B := by
  obtain ⟨𝓔', hI', hN', hpd, hU, -⟩ :=
    hc.exists_pairwiseDisjoint hℓ hI hN fun C hC => by simp at hC
  rw [← hU] at hvC hcov
  exact hI'.exists_isPLBallFilling_of_closedSlab hℓ hN' hr₁ hr₂ hX hpd hKf hv hvC hKl hcov

/-- **The inner base pieces with a transverse complex.** As
`IsWalledPieceInput.exists_isPLBallFilling_of_closedSlab_of_mergeChain`, for a finite complex `K`
crossing the closed slab `[r₁, r₂]` transversally: no vertex of `K` has its height in `[r₁, r₂]`,
and `K` agrees with `X` in the open slab. Then the vertex conditions at the end levels are void,
and `K` is locally planar in the open slab because `X` is a PL sphere. This is the form in which the
transverse ambient complex of the W3 brief (§42c, item 2) enters: its vertices lie at the heights
`r₁ - κ`, `r₂ + κ` or off the slab. -/
theorem IsWalledPieceInput.exists_isPLBallFilling_of_transverse (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    (hc : IsMergeChain ℓ H X 𝓔) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hr : r₁ ≤ r₂)
    (hX : X ⊆ {x | r₁ ≤ ℓ x ∧ ℓ x ≤ r₂}) {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc r₁ r₂)
    (hKX : K.space ∩ {x | ℓ x ∈ Ioo r₁ r₂} = X ∩ {x | ℓ x ∈ Ioo r₁ r₂})
    (hcov : X ⊆ K.space ∪ ⋃₀ 𝓔) : ∃ B, IsPLBallFilling 3 X B := by
  obtain ⟨φ⟩ := hI.sphere
  have hXl : IsLocallyPlanar X := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hO : IsOpen {x : Fin 3 → ℝ | ℓ x ∈ Ioo r₁ r₂} := isOpen_Ioo.preimage ℓ.continuous
  refine hI.exists_isPLBallFilling_of_closedSlab_of_mergeChain hℓ hN hc hr₁ hr₂ hX hKf
    (fun v hv' h => hv v hv' (Ioo_subset_Icc_self h)) (fun v hv' h => ?_) (fun x hx hxl => ?_)
    hcov
  · rcases h with h | h
    · exact (hv v hv' ⟨h.ge, h ▸ hr⟩).elim
    · exact (hv v hv' ⟨h ▸ hr, h.le⟩).elim
  · have hxX : x ∈ X := ((hKX ▸ (⟨hx, hxl⟩ : x ∈ K.space ∩ {x | ℓ x ∈ Ioo r₁ r₂})) :
      x ∈ X ∩ {x | ℓ x ∈ Ioo r₁ r₂}).1
    exact (hXl.isLocallyPlanarAt hxX).congr hO hxl hKX.symm

end Piece

/-! ### Stars of caps -/

theorem mergeCaps_insert {E₀ E : Set (Fin 3 → ℝ)} {𝓕 : Set (Set (Fin 3 → ℝ))} (hE₀ : E₀ ∉ 𝓕) :
    mergeCaps (insert E₀ 𝓕) E₀ E = insert (E₀ ∪ E) (𝓕 \ {E}) := by
  unfold mergeCaps
  congr 1
  ext F
  simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff, not_or]
  constructor
  · rintro ⟨hF | hF, hF₀, hFE⟩
    · exact (hF₀ hF).elim
    · exact ⟨hF, hFE⟩
  · rintro ⟨hF, hFE⟩
    exact ⟨Or.inr hF, fun h => hE₀ (h ▸ hF), hFE⟩

/-- **A star of caps is a merge chain.** Let `insert E₀ 𝓕` be a walled cap family with `𝓕`
pairwise disjoint and `E₀ ∉ 𝓕`, and let `E₀` meet each cap of `𝓕` at most in an arc: a
preconnected set with two points which is a proper part of both rims. Then the family is a merge
chain: merging `E₀` with the caps of `𝓕` one at a time keeps the contacts arcs, because the caps of
`𝓕` are disjoint, and the merged cap still has rim points off each remaining cap. -/
theorem isMergeChain_insert (hℓ : ℓ ≠ 0) {E₀ : Set (Fin 3 → ℝ)} {𝓕 : Set (Set (Fin 3 → ℝ))}
    (h : IsWalledCapFamily ℓ H S (insert E₀ 𝓕)) (hE₀ : E₀ ∉ 𝓕) (hd : 𝓕.PairwiseDisjoint id)
    (harc : ∀ E ∈ 𝓕, (E₀ ∩ E).Nonempty → IsPreconnected (E₀ ∩ E) ∧ (E₀ ∩ E).Nontrivial ∧
      (∀ Ψ : PLHomeo E₀ (closedDisk 2), E₀ ∩ E ≠ chartRim Ψ) ∧
      ∀ Ψ : PLHomeo E (closedDisk 2), E₀ ∩ E ≠ chartRim Ψ) :
    IsMergeChain ℓ H S (insert E₀ 𝓕) := by
  have hf : 𝓕.Finite := h.finite.subset (subset_insert _ _)
  induction h' : 𝓕.ncard using Nat.strong_induction_on generalizing E₀ 𝓕 with
  | _ n ihn =>
  by_cases hall : ∀ E ∈ 𝓕, E₀ ∩ E = ∅
  · refine .disjoint h (hd.insert fun E hE hne => ?_)
    exact Set.disjoint_iff_inter_eq_empty.2 (hall E hE)
  push Not at hall
  obtain ⟨E, hE, hEne⟩ := hall
  have hEne' : (E₀ ∩ E).Nonempty := hEne
  obtain ⟨hpc, hnt, hr₀, hrE⟩ := harc E hE hEne'
  have hne : E₀ ≠ E := fun h' => hE₀ (h' ▸ hE)
  have hm : IsCapMerge ℓ H S (insert E₀ 𝓕) E₀ E :=
    ⟨h, mem_insert _ _, mem_insert_of_mem _ hE, hne, hpc, hnt, hr₀, hrE⟩
  refine .merge hm ?_
  have hfam := hm.isWalledCapFamily hℓ
  rw [mergeCaps_insert hE₀] at hfam ⊢
  -- the caps of `𝓕` other than `E` miss `E`
  have hdisj : ∀ F ∈ 𝓕 \ {E}, E ∩ F = ∅ := fun F ⟨hF, hFE⟩ =>
    Set.disjoint_iff_inter_eq_empty.1 (hd hE hF fun h' => hFE h'.symm)
  have hinter : ∀ F ∈ 𝓕 \ {E}, (E₀ ∪ E) ∩ F = E₀ ∩ F := fun F hF => by
    rw [union_inter_distrib_right, hdisj F hF, union_empty]
  -- a rim point of `E` off `E₀` lies on the rim of the merged cap
  obtain ⟨ΨE⟩ := h.disk E (mem_insert_of_mem _ hE)
  obtain ⟨Ψ₀⟩ := h.disk E₀ (mem_insert _ _)
  have hsub : E₀ ∩ E ⊆ chartRim ΨE := fun z hz =>
    (h.touch (mem_insert _ _) (mem_insert_of_mem _ hE) hne Ψ₀ ΨE hz).2
  obtain ⟨z, hzR, hzγ⟩ : ∃ z ∈ chartRim ΨE, z ∉ E₀ ∩ E := by
    by_contra hcon
    push Not at hcon
    exact hrE ΨE (hsub.antisymm hcon)
  obtain ⟨rE, -, hEl⟩ := h.level E (mem_insert_of_mem _ hE)
  have hzM : ∀ Ψ : PLHomeo (E₀ ∪ E) (closedDisk 2), z ∈ chartRim Ψ := fun Ψ =>
    hm.mem_chartRim_of_notMem hℓ Ψ
      (fun _ Ψ₂ => Or.inr (by rwa [chartRim_eq_of_level hℓ hEl Ψ₂ ΨE])) hzγ
  have hzE : z ∈ E := chartRim_subset ΨE hzR
  have hlt : (𝓕 \ {E}).ncard < n := h' ▸ ncard_sdiff_singleton_lt_of_mem hE hf
  refine ihn _ hlt hfam ?_ (hd.subset sdiff_subset) ?_ (hf.subset sdiff_subset) rfl
  · rintro (hM : E₀ ∪ E ∈ 𝓕 \ {E})
    have h0 := hdisj _ hM
    rw [inter_eq_left.2 subset_union_right] at h0
    exact hzR.elim fun hz _ => (h0 ▸ hz : z ∈ (∅ : Set (Fin 3 → ℝ)))
  · intro F hF hFne
    rw [hinter F hF] at hFne ⊢
    obtain ⟨hpc', hnt', -, hrF⟩ := harc F hF.1 hFne
    refine ⟨hpc', hnt', fun Ψ hΨ => ?_, hrF⟩
    have hzF : z ∈ E₀ ∩ F := hΨ ▸ hzM Ψ
    have := hdisj F hF
    exact (this ▸ (⟨hzE, hzF.2⟩ : z ∈ E ∩ F) : z ∈ (∅ : Set (Fin 3 → ℝ)))

/-! ### Hole compressions -/

section Hole

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {δ a b : ℝ}
  {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **A planar disk meeting the caps only in its rim meets a piece without curves only in its
rim**, if its rim lies in `X`: the piece meets the levels of `R` only in caps. -/
theorem IsWalledLevelData.inter_eq_of_hole (hN : IsWalledLevelData X 𝓔 ℓ R ∅) {r : ℝ}
    (hr : r ∈ R) {D : Set (Fin 3 → ℝ)} (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r})
    (hCX : chartRim Ψ ⊆ X) (hcap : ∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ) : D ∩ X = chartRim Ψ := by
  refine Subset.antisymm (fun z ⟨hzD, hzX⟩ => ?_) fun z hz => ⟨chartRim_subset Ψ hz, hCX hz⟩
  rcases hN.slice r hr ⟨hzX, hD hzD⟩ with h | h
  · obtain ⟨E, ⟨hE, -⟩, hzE⟩ := mem_sUnion.1 h
    exact hcap E hE ⟨hzD, hzE⟩
  · simp at h

/-- The rim of a planar disk meeting the caps only in their rims, as a curve of walled level
data. -/
theorem IsWalledLevelData.singleton_of_hole (hN : IsWalledLevelData X 𝓔 ℓ R ∅) {r : ℝ}
    (hr : r ∈ R) {D : Set (Fin 3 → ℝ)} (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r})
    (hCX : chartRim Ψ ⊆ X)
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ') :
    IsWalledLevelData X 𝓔 ℓ R {chartRim Ψ} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun r' hr' => (hN.slice r' hr').trans ?_⟩
  · intro C hC
    rw [Finset.mem_singleton.1 hC]
    exact ⟨Ψ.rimChart⟩
  · intro C hC
    rw [Finset.mem_singleton.1 hC]
    exact ⟨r, hr, (chartRim_subset Ψ).trans hD⟩
  · simp
  · intro C hC
    rw [Finset.mem_singleton.1 hC]
    exact hCX
  · intro C hC
    rw [Finset.mem_singleton.1 hC]
    exact hrim
  · simp

/-- The caps of a family lying in a set. -/
def capsOn (𝓔 : Set (Set (Fin 3 → ℝ))) (D : Set (Fin 3 → ℝ)) :
    Set (Set (Fin 3 → ℝ)) :=
  {E' | E' ∈ 𝓔 ∧ E' ⊆ D}

/-- **No cap lies on both sides of a compression along a curve meeting the caps in their
rims**: the caps on the two sides number at most the caps of the family. -/
theorem ncard_capsOn_add_ncard_capsOn_le (hf : 𝓔.Finite) {D₁ D₂ C : Set (Fin 3 → ℝ)}
    (hC : D₁ ∩ D₂ = C)
    (hdisk : ∀ E ∈ 𝓔, Nonempty (PLHomeo E (closedDisk 2)))
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), C ∩ E ⊆ chartRim Ψ') :
    (capsOn 𝓔 D₁).ncard + (capsOn 𝓔 D₂).ncard ≤ 𝓔.ncard := by
  have hdisj : Disjoint (capsOn 𝓔 D₁) (capsOn 𝓔 D₂) := by
    refine Set.disjoint_left.2 fun E ⟨hE, h₁⟩ ⟨_, h₂⟩ => ?_
    obtain ⟨Ψ'⟩ := hdisk E hE
    have hEC : E ⊆ C := hC ▸ subset_inter h₁ h₂
    obtain ⟨z, hz⟩ := chartInterior_nonempty Ψ'
    have h0 := chartInterior_inter_eq_empty_of_subset_chartRim Ψ' (hrim E hE Ψ')
    exact (h0 ▸ (⟨hz, hEC hz.1⟩ : z ∈ chartInterior Ψ' ∩ C) : z ∈ (∅ : Set (Fin 3 → ℝ)))
  rw [← ncard_union_eq hdisj (hf.subset fun _ h => h.1) (hf.subset fun _ h => h.1)]
  exact ncard_le_ncard (union_subset (fun _ h => h.1) fun _ h => h.1) hf

/-- **A hole compression.** In a walled piece without curves, let `D` be a planar disk at a level
`r ∈ R` whose rim lies in `X`, which meets every cap only in its rim, and whose rim meets every cap
only in the rim of that cap (the inner boundary circle of an annular union of caps, with the hole
as `D`). Then `D` meets `X` exactly in its rim, and compressing along `D` splits `X` into two
disks `D₁`, `D₂` meeting in the rim; the pieces `Dⱼ ∪ D` are walled pieces without curves, with
caps `D` and the caps of `X` in `Dⱼ`, no cap of `X` lies in both, and `X` bounds a ball as soon as
both pieces do. -/
theorem exists_walled_hole_step (hℓ : ℓ ≠ 0) (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R ∅) {r : ℝ} (hr : r ∈ R) {D : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r}) (hCX : chartRim Ψ ⊆ X)
    (hcap : ∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ)
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ') :
    ∃ D₁ D₂ : Set (Fin 3 → ℝ), D₁ ∪ D₂ = X ∧ D₁ ∩ D₂ = chartRim Ψ ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₁ ∪ D) (insert D (capsOn 𝓔 D₁)) ∧
      IsWalledLevelData (D₁ ∪ D) (insert D (capsOn 𝓔 D₁)) ℓ R ∅ ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₂ ∪ D) (insert D (capsOn 𝓔 D₂)) ∧
      IsWalledLevelData (D₂ ∪ D) (insert D (capsOn 𝓔 D₂)) ℓ R ∅ ∧
      (capsOn 𝓔 D₁).ncard + (capsOn 𝓔 D₂).ncard ≤ 𝓔.ncard ∧
      ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ D) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ D) B₂) →
        ∃ B, IsPLBallFilling 3 X B) := by
  classical
  have hN₁ := hN.singleton_of_hole hr Ψ hD hCX hrim
  have hDX := hN.inter_eq_of_hole hr Ψ hD hCX hcap
  obtain ⟨D₁, D₂, hU, hII, hI₁, hN₁', hI₂, hN₂', hglue⟩ :=
    exists_walled_free_step_filter hℓ hI hN₁ (Finset.mem_singleton_self _) hr Ψ hD rfl hDX
  have he : (({chartRim Ψ} : Finset (Set (Fin 3 → ℝ))).erase (chartRim Ψ)).filter
      (fun C => C ⊆ D₁) = ∅ := by simp
  have he₂ : (({chartRim Ψ} : Finset (Set (Fin 3 → ℝ))).erase (chartRim Ψ)).filter
      (fun C => C ⊆ D₂) = ∅ := by simp
  rw [he] at hN₁'
  rw [he₂] at hN₂'
  exact ⟨D₁, D₂, hU, hII, hI₁, hN₁', hI₂, hN₂',
    ncard_capsOn_add_ncard_capsOn_le hI.caps.finite hII hI.caps.disk hrim, hglue⟩

end Hole

end FCT.Geometry
