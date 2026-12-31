module

public import FCT.Alexander.WalledBlocked

/-!
# Hole compressions followed by merges

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (`FCT.Alexander.PetalWalled`). The inner induction of the blocked
walled pieces (`FCT.Alexander.WalledBlocked`) asked for hole disks (`WalledHoleDisks`) at every
level of `R` that disconnects a piece without curves off its caps, and kept a general
lexicographic reduction as the fourth step for pieces with curves. This file replaces both by one
concrete step (W3 brief §46c).

* **`WalledHoleDisks` is false in general** (W3 brief §46c, finding 1), so it is not the right
  target. Take a cup with a pillar: a solid square cylinder of height 2 minus an annular well of
  depth 1 open at the top, plus a pillar standing in the well up to the top level `r`. Its
  boundary `X` meets the level `r` in the top annulus `A` (two caps along two arcs) and the top
  `E` of the pillar. The annulus disconnects `X`, but the only bounded complementary region of
  `A ∪ E` in the level is the annular gap between them, so no planar disk has its interior off
  the caps and its rim in them. The pillar top must first be pushed off the level (a flat move,
  which needs the entry's complex `K`). Pinched holes (caps touching in a point) are a second
  obstruction.
* **The concrete step** (`WalledHoleMergeData`). A hole disk `D` at a level `r ∈ R` (its rim in
  `X`, meeting every cap only in its own rim, its rim meeting every cap only in the rim of that
  cap, missing the curves), with two caps `E₀ ≠ E₁` at `r` that meet `D`, and `D ∪ E₀` meets
  `E₁`, in a proper rim arc (`IsMergeContact`). Compressing along `D` (`exists_walled_hole_step`
  with curves: the free step along the rim of `D` added to the curves) and then merging `D` with
  `E₀` and `E₁` in the pieces that contain them gives pieces with at most the old curves and
  strictly fewer caps at the levels of `R` (`exists_walled_holeMerge_step`), wherever `E₀` and
  `E₁` end up. So the data give a lexicographic reduction
  (`WalledHoleMergeData.walledLexReduction`).
* **Pieces with curves** (W3 brief §46c, finding 2): the configuration "a cluster of caps with a
  hole strictly inside an innermost disk" is this step, so the fourth step of `WalledCurveStepAt`
  narrows to hole merge data (`WalledCurveHoleStepAt`, `WalledCurveHoleStepAt.walledCurveStepAt`).
* **Pieces without curves**: `WalledNoCurveStepAt` (from the entry) asks, at a piece that some
  level of `R` disconnects off its caps, for flat move data, merge data or hole merge data. With
  `WalledSlabBaseAt`, every walled piece without curves bounds a ball by strong induction on the
  caps at the levels of `R` (`exists_isPLBallFilling_of_walled_noCurve_steps`), and so
  `WalledBlockedAt` holds (`walledBlockedAt_of_holeMerge_steps`) without `WalledHoleDisks`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Filter Topology

namespace FCT.Geometry

/-! ### Merge contacts -/

section Contact

/-- **A merge contact**: `A ∩ E` is preconnected and nontrivial and is the whole rim of no chart
of `A` or of `E`. These are the contact fields of `IsCapMerge`. -/
def IsMergeContact (A E : Set (Fin 3 → ℝ)) : Prop :=
  IsPreconnected (A ∩ E) ∧ (A ∩ E).Nontrivial ∧
    (∀ Ψ : PLHomeo A (closedDisk 2), A ∩ E ≠ chartRim Ψ) ∧
    ∀ Ψ' : PLHomeo E (closedDisk 2), A ∩ E ≠ chartRim Ψ'

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {A E : Set (Fin 3 → ℝ)}

/-- Two distinct caps of a walled family in merge contact can be merged. -/
theorem IsMergeContact.isCapMerge (h : IsMergeContact A E) (hf : IsWalledCapFamily ℓ H S 𝓔)
    (hA : A ∈ 𝓔) (hE : E ∈ 𝓔) (hne : A ≠ E) : IsCapMerge ℓ H S 𝓔 A E :=
  ⟨hf, hA, hE, hne, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

end Contact

/-! ### The hole merge step -/

section Step

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **Hole merge data.** A planar disk `D` at a level `r ∈ R` whose rim lies in `X`, which meets
every cap only in its own rim, whose rim meets every cap only in the rim of that cap, and which
misses the curves (a hole of a cluster of caps), together with two distinct caps `E₀`, `E₁` at `r`
such that `D` meets `E₀` and `E₁`, and `D ∪ E₀` meets `E₁`, in merge contacts, the last one missing
the curves. -/
def WalledHoleMergeData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  ∃ r ∈ R, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ {x | ℓ x = r} ∧
    chartRim Ψ ⊆ X ∧ (∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ) ∧
    (∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ') ∧
    (∀ C ∈ N, Disjoint C D) ∧
    ∃ E₀ ∈ 𝓔, ∃ E₁ ∈ 𝓔, E₀ ≠ E₁ ∧ E₀ ∪ E₁ ⊆ {x | ℓ x = r} ∧ IsMergeContact D E₀ ∧
      IsMergeContact D E₁ ∧ IsMergeContact (D ∪ E₀) E₁ ∧ ∀ C ∈ N, Disjoint C ((D ∪ E₀) ∩ E₁)

open Classical in
/-- **A hole compression followed by merges.** In a walled piece with walled level data, let `D`
be a planar disk at a level `r ∈ R` as in `WalledHoleMergeData`, with the caps `E₀`, `E₁`.
Compressing along `D` splits `X` into two walled pieces with caps `D` and the caps on each side,
and with the curves on each side; in the piece containing `E₀` (resp. `E₁`), `D` is merged with it,
and if both lie on the same side, `D ∪ E₀` is merged with `E₁` as well. The two resulting pieces
have curves among those of `N` and strictly fewer caps at the levels of `R` than `X`, and `X`
bounds a ball as soon as both do. -/
theorem exists_walled_holeMerge_step (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {r : ℝ} (hr : r ∈ R) {D : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r}) (hCX : chartRim Ψ ⊆ X)
    (hcap : ∀ E ∈ 𝓔, D ∩ E ⊆ chartRim Ψ)
    (hrim : ∀ E ∈ 𝓔, ∀ Ψ' : PLHomeo E (closedDisk 2), chartRim Ψ ∩ E ⊆ chartRim Ψ')
    (hND : ∀ C ∈ N, Disjoint C D) {E₀ E₁ : Set (Fin 3 → ℝ)} (hE₀ : E₀ ∈ 𝓔) (hE₁ : E₁ ∈ 𝓔)
    (hne : E₀ ≠ E₁) (hl : E₀ ∪ E₁ ⊆ {x | ℓ x = r}) (h₀ : IsMergeContact D E₀)
    (h₁ : IsMergeContact D E₁) (h₀₁ : IsMergeContact (D ∪ E₀) E₁)
    (hN₀₁ : ∀ C ∈ N, Disjoint C ((D ∪ E₀) ∩ E₁)) :
    ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
      (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
      N₁ ⊆ N ∧ (levelsCaps 𝓔₁ ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
      N₂ ⊆ N ∧ (levelsCaps 𝓔₂ ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
        ∃ B, IsPLBallFilling 3 X B) := by
  classical
  set C := chartRim Ψ with hCdef
  have hCD : C ⊆ D := chartRim_subset Ψ
  have hE₀l : E₀ ⊆ {x | ℓ x = r} := subset_union_left.trans hl
  have hE₁l : E₁ ⊆ {x | ℓ x = r} := subset_union_right.trans hl
  -- `D` lies in no cap
  have hDsub : ∀ E ∈ 𝓔, ¬ D ⊆ E := fun E hE hDE => by
    obtain ⟨z, hz⟩ := chartInterior_nonempty Ψ
    have h0 := chartInterior_inter_eq_empty_of_subset_chartRim Ψ (C := D)
      (fun u hu => hcap E hE ⟨hu.1, hDE hu.2⟩)
    exact (eq_empty_iff_forall_notMem.1 h0) z ⟨hz, hz.1⟩
  have hDne : ∀ E ∈ 𝓔, D ≠ E := fun E hE h => hDsub E hE h.le
  have hD₀₁ : D ∪ E₀ ≠ E₁ := fun h => hDsub E₁ hE₁ (h ▸ subset_union_left)
  -- `D` meets `X` in its rim
  have hDX : D ∩ X = C := by
    refine Subset.antisymm (fun z ⟨hzD, hzX⟩ => ?_) fun z hz => ⟨hCD hz, hCX hz⟩
    rcases hN.slice r hr ⟨hzX, hD hzD⟩ with h | h
    · obtain ⟨E, ⟨hE, -⟩, hzE⟩ := mem_sUnion.1 h
      exact hcap E hE ⟨hzD, hzE⟩
    · obtain ⟨C', hC', hzC'⟩ := mem_sUnion.1 h
      exact (Set.disjoint_left.1 (hND C' hC') hzC' hzD).elim
  -- the rim of `D` as an additional curve
  have hCN : C ∉ N := fun h => by
    obtain ⟨z, hz⟩ := chartRim_nonempty Ψ
    exact Set.disjoint_left.1 (hND C h) hz (hCD hz)
  have hN' : IsWalledLevelData X 𝓔 ℓ R (insert C N) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, fun r' hr' => (hN.slice r' hr').trans
      (union_subset_union_right _ (sUnion_mono (Finset.coe_subset.2 (Finset.subset_insert _ _))))⟩
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact ⟨Ψ.rimChart⟩
      · exact hN.circle C' h
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact ⟨r, hr, hCD.trans hD⟩
      · exact hN.level C' h
    · rw [Finset.coe_insert]
      exact hN.pairwiseDisjoint.insert fun C' hC' _ =>
        ⟨(hND C' hC').symm.mono_left hCD, (hND C' hC').mono_right hCD⟩
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact hCX
      · exact hN.subset C' h
    · intro C' hC'
      rcases Finset.mem_insert.1 hC' with rfl | h
      · exact hrim
      · exact hN.rim C' h
  obtain ⟨D₁, D₂, hU, hII, hI₁, hN₁, hI₂, hN₂, hglue⟩ :=
    exists_walled_free_step_filter hℓ hI hN' (Finset.mem_insert_self _ _) hr Ψ hD rfl hDX
  rw [Finset.erase_insert hCN] at hN₁ hN₂
  -- both sides are closed
  have hclosed : ∀ (Dⱼ : Set (Fin 3 → ℝ)), Dⱼ ⊆ X → C ⊆ Dⱼ →
      Nonempty (PLHomeo (Dⱼ ∪ D) (diskBoundary 3)) → IsClosed Dⱼ := fun Dⱼ hDX' hCj ⟨φ⟩ => by
    obtain ⟨φX⟩ := hI.sphere
    have e₁ := (φ.isCompact (isCompact_sphere 0 1)).isClosed
    have e₂ := (φX.isCompact (isCompact_sphere 0 1)).isClosed
    have he : Dⱼ = (Dⱼ ∪ D) ∩ X := by
      refine Subset.antisymm (fun z hz => ⟨Or.inl hz, hDX' hz⟩) ?_
      rintro z ⟨hz | hz, hzX⟩
      · exact hz
      · exact hCj (hDX ▸ (⟨hz, hzX⟩ : z ∈ D ∩ X))
    rw [he]
    exact e₁.inter e₂
  have hc₁ := hclosed D₁ (hU ▸ subset_union_left) (hII ▸ inter_subset_left) hI₁.sphere
  have hc₂ := hclosed D₂ (hU ▸ subset_union_right) (hII ▸ inter_subset_right) hI₂.sphere
  -- every cap lies on one side
  have hcapside : ∀ E ∈ 𝓔, E ⊆ D₁ ∨ E ⊆ D₂ := fun E hE => by
    obtain ⟨Ψ'⟩ := hI.caps.disk E hE
    have hEX := hI.caps.subset E hE
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_chartInterior Ψ')
      D₁ D₂ hc₁ hc₂ (hU.symm ▸ fun z hz => hEX hz.1)
      (hII.symm ▸ chartInterior_inter_eq_empty_of_subset_chartRim Ψ' (hrim E hE Ψ')) with h | h
    · exact Or.inl ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₁))
    · exact Or.inr ((subset_closure_chartInterior Ψ').trans (closure_minimal h hc₂))
  -- the caps at the levels of `R` on the two sides
  set L := levelsCaps 𝓔 ℓ R with hLdef
  have hLf : L.Finite := hI.caps.finite.subset fun _ h => h.1
  have hsum : (capsOn L D₁).ncard + (capsOn L D₂).ncard ≤ L.ncard :=
    ncard_capsOn_add_ncard_capsOn_le hLf hII (fun E hE => hI.caps.disk E hE.1)
      fun E hE => hrim E hE.1
  have hcf : ∀ Dⱼ : Set (Fin 3 → ℝ), (capsOn L Dⱼ).Finite :=
    fun Dⱼ => hLf.subset fun E (h : E ∈ capsOn L Dⱼ) => h.1
  have hbound : ∀ Dⱼ : Set (Fin 3 → ℝ),
      (levelsCaps (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ Dⱼ}) ℓ R).ncard ≤ (capsOn L Dⱼ).ncard + 1 := by
    intro Dⱼ
    have hsub : levelsCaps (insert D {E' | E' ∈ 𝓔 ∧ E' ⊆ Dⱼ}) ℓ R ⊆ insert D (capsOn L Dⱼ) := by
      rintro E ⟨hE | hE, r', hr', hEr⟩
      · exact Or.inl hE
      · exact Or.inr ⟨⟨hE.1, r', hr', hEr⟩, hE.2⟩
    exact (ncard_le_ncard hsub ((hcf Dⱼ).insert _)).trans (ncard_insert_le _ _)
  have hL₀ : E₀ ∈ L := ⟨hE₀, r, hr, hE₀l⟩
  have hL₁ : E₁ ∈ L := ⟨hE₁, r, hr, hE₁l⟩
  have hpos : ∀ Dⱼ : Set (Fin 3 → ℝ), ∀ E ∈ L, E ⊆ Dⱼ → 1 ≤ (capsOn L Dⱼ).ncard :=
    fun Dⱼ E hE hEj => (ncard_pos (hcf Dⱼ)).2 ⟨E, hE, hEj⟩
  have hpos₂ : ∀ Dⱼ : Set (Fin 3 → ℝ), E₀ ⊆ Dⱼ → E₁ ⊆ Dⱼ → 2 ≤ (capsOn L Dⱼ).ncard :=
    fun Dⱼ h0 h1 => (ncard_pair hne).symm.le.trans (ncard_le_ncard
      (insert_subset ⟨hL₀, h0⟩ (singleton_subset_iff.2 ⟨hL₁, h1⟩)) (hcf Dⱼ))
  -- one merge on a side
  have red1 : ∀ (Y : Set (Fin 3 → ℝ)) (𝓕 : Set (Set (Fin 3 → ℝ))) (M : Finset (Set (Fin 3 → ℝ))),
      𝓕 ⊆ 𝓔 → IsWalledPieceInput K₀ ℓ p δ H a b U W R Y (insert D 𝓕) →
      IsWalledLevelData Y (insert D 𝓕) ℓ R M → M ⊆ N → ∀ E ∈ 𝓕, E ⊆ {x | ℓ x = r} →
      IsMergeContact D E →
      ∃ 𝓔', IsWalledPieceInput K₀ ℓ p δ H a b U W R Y 𝓔' ∧ IsWalledLevelData Y 𝓔' ℓ R M ∧
        (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps (insert D 𝓕) ℓ R).ncard := by
    intro Y 𝓕 M h𝓕 hIY hNY hMN E hE hEl hc
    have hm : IsCapMerge ℓ H Y (insert D 𝓕) D E :=
      hc.isCapMerge hIY.caps (mem_insert _ _) (mem_insert_of_mem _ hE) (hDne E (h𝓕 hE))
    exact ⟨_, hIY.merge hℓ hm, hm.isWalledLevelData hℓ hNY fun C' hC' =>
        (hND C' (hMN hC')).mono_right inter_subset_left,
      ncard_levelsCaps_mergeCaps_lt hIY.caps.finite hm.mem_left hm.mem_right hm.ne hr
        (union_subset hD hEl)⟩
  -- two merges on a side
  have red2 : ∀ (Y : Set (Fin 3 → ℝ)) (𝓕 : Set (Set (Fin 3 → ℝ))) (M : Finset (Set (Fin 3 → ℝ))),
      𝓕 ⊆ 𝓔 → IsWalledPieceInput K₀ ℓ p δ H a b U W R Y (insert D 𝓕) →
      IsWalledLevelData Y (insert D 𝓕) ℓ R M → M ⊆ N → E₀ ∈ 𝓕 → E₁ ∈ 𝓕 →
      ∃ 𝓔', IsWalledPieceInput K₀ ℓ p δ H a b U W R Y 𝓔' ∧ IsWalledLevelData Y 𝓔' ℓ R M ∧
        (levelsCaps 𝓔' ℓ R).ncard + 1 < (levelsCaps (insert D 𝓕) ℓ R).ncard := by
    intro Y 𝓕 M h𝓕 hIY hNY hMN h0 h1
    have hm : IsCapMerge ℓ H Y (insert D 𝓕) D E₀ :=
      h₀.isCapMerge hIY.caps (mem_insert _ _) (mem_insert_of_mem _ h0) (hDne E₀ hE₀)
    have hNm := hm.isWalledLevelData hℓ hNY fun C' hC' =>
      (hND C' (hMN hC')).mono_right inter_subset_left
    have hE₁m : E₁ ∈ mergeCaps (insert D 𝓕) D E₀ := by
      refine Or.inr ⟨mem_insert_of_mem _ h1, ?_⟩
      rintro (h | h)
      · exact hDne E₁ hE₁ h.symm
      · exact hne h.symm
    have hm' : IsCapMerge ℓ H Y (mergeCaps (insert D 𝓕) D E₀) (D ∪ E₀) E₁ :=
      h₀₁.isCapMerge (hm.isWalledCapFamily hℓ) (mem_insert _ _) hE₁m hD₀₁
    have hlt₁ := ncard_levelsCaps_mergeCaps_lt hIY.caps.finite hm.mem_left hm.mem_right hm.ne hr
      (union_subset hD hE₀l)
    have hlt₂ := ncard_levelsCaps_mergeCaps_lt (hm.isWalledCapFamily hℓ).finite hm'.mem_left
      hm'.mem_right hm'.ne hr (union_subset (union_subset hD hE₀l) hE₁l)
    exact ⟨_, (hIY.merge hℓ hm).merge hℓ hm', hm'.isWalledLevelData hℓ hNm fun C' hC' =>
      hN₀₁ C' (hMN hC'), by omega⟩
  have hF₁ : {E' | E' ∈ 𝓔 ∧ E' ⊆ D₁} ⊆ 𝓔 := sep_subset _ _
  have hF₂ : {E' | E' ∈ 𝓔 ∧ E' ⊆ D₂} ⊆ 𝓔 := sep_subset _ _
  have hM₁ : N.filter (fun C => C ⊆ D₁) ⊆ N := Finset.filter_subset _ _
  have hM₂ : N.filter (fun C => C ⊆ D₂) ⊆ N := Finset.filter_subset _ _
  have hb₁ := hbound D₁
  have hb₂ := hbound D₂
  -- the conclusion from reduced families on both sides
  have fin : ∀ 𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₁ ∪ D) 𝓔₁ →
      IsWalledLevelData (D₁ ∪ D) 𝓔₁ ℓ R (N.filter fun C => C ⊆ D₁) →
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₂ ∪ D) 𝓔₂ →
      IsWalledLevelData (D₂ ∪ D) 𝓔₂ ℓ R (N.filter fun C => C ⊆ D₂) →
      (levelsCaps 𝓔₁ ℓ R).ncard < L.ncard → (levelsCaps 𝓔₂ ℓ R).ncard < L.ncard →
      ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
        (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
        IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
        N₁ ⊆ N ∧ (levelsCaps 𝓔₁ ℓ R).ncard < L.ncard ∧
        IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
        N₂ ⊆ N ∧ (levelsCaps 𝓔₂ ℓ R).ncard < L.ncard ∧
        ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
          ∃ B, IsPLBallFilling 3 X B) :=
    fun 𝓔₁ 𝓔₂ hI₁' hN₁' hI₂' hN₂' hlt₁ hlt₂ =>
      ⟨_, _, 𝓔₁, 𝓔₂, _, _, hI₁', hN₁', hM₁, hlt₁, hI₂', hN₂', hM₂, hlt₂, hglue⟩
  rcases hcapside E₀ hE₀ with h0 | h0 <;> rcases hcapside E₁ hE₁ with h1 | h1
  · -- both on the first side
    obtain ⟨𝓔₁, hI₁', hN₁', hlt₁⟩ := red2 _ _ _ hF₁ hI₁ hN₁ hM₁ ⟨hE₀, h0⟩ ⟨hE₁, h1⟩
    have := hpos₂ D₁ h0 h1
    exact fin 𝓔₁ _ hI₁' hN₁' hI₂ hN₂ (by omega) (by omega)
  · -- `E₀` on the first side, `E₁` on the second
    obtain ⟨𝓔₁, hI₁', hN₁', hlt₁⟩ := red1 _ _ _ hF₁ hI₁ hN₁ hM₁ E₀ ⟨hE₀, h0⟩ hE₀l h₀
    obtain ⟨𝓔₂, hI₂', hN₂', hlt₂⟩ := red1 _ _ _ hF₂ hI₂ hN₂ hM₂ E₁ ⟨hE₁, h1⟩ hE₁l h₁
    have := hpos D₁ E₀ hL₀ h0
    have := hpos D₂ E₁ hL₁ h1
    exact fin 𝓔₁ 𝓔₂ hI₁' hN₁' hI₂' hN₂' (by omega) (by omega)
  · -- `E₀` on the second side, `E₁` on the first
    obtain ⟨𝓔₁, hI₁', hN₁', hlt₁⟩ := red1 _ _ _ hF₁ hI₁ hN₁ hM₁ E₁ ⟨hE₁, h1⟩ hE₁l h₁
    obtain ⟨𝓔₂, hI₂', hN₂', hlt₂⟩ := red1 _ _ _ hF₂ hI₂ hN₂ hM₂ E₀ ⟨hE₀, h0⟩ hE₀l h₀
    have := hpos D₁ E₁ hL₁ h1
    have := hpos D₂ E₀ hL₀ h0
    exact fin 𝓔₁ 𝓔₂ hI₁' hN₁' hI₂' hN₂' (by omega) (by omega)
  · -- both on the second side
    obtain ⟨𝓔₂, hI₂', hN₂', hlt₂⟩ := red2 _ _ _ hF₂ hI₂ hN₂ hM₂ ⟨hE₀, h0⟩ ⟨hE₁, h1⟩
    have := hpos₂ D₂ h0 h1
    exact fin _ 𝓔₂ hI₁ hN₁ hI₂' hN₂' (by omega) (by omega)

variable {N : Finset (Set (Fin 3 → ℝ))}

/-- **Hole merge data give a lexicographic reduction** (`exists_walled_holeMerge_step`): both
pieces have at most the curves of `N` and fewer caps at the levels of `R`. -/
theorem WalledHoleMergeData.walledLexReduction (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (h : WalledHoleMergeData ℓ R X 𝓔 N) : WalledLexReduction K₀ ℓ p δ a b U W R X 𝓔 N := by
  intro ih
  obtain ⟨r, hr, D, Ψ, hD, hCX, hcap, hrim, hND, E₀, hE₀, E₁, hE₁, hne, hl, h₀, h₁, h₀₁,
    hN₀₁⟩ := h
  obtain ⟨X₁, X₂, 𝓔₁, 𝓔₂, N₁, N₂, hI₁, hN₁, hs₁, hlt₁, hI₂, hN₂, hs₂, hlt₂, hglue⟩ :=
    exists_walled_holeMerge_step hℓ hI hN hr Ψ hD hCX hcap hrim hND hE₀ hE₁ hne hl h₀ h₁ h₀₁
      hN₀₁
  have lex : ∀ N' : Finset (Set (Fin 3 → ℝ)), N' ⊆ N → ∀ 𝓔' : Set (Set (Fin 3 → ℝ)),
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard →
      N'.card < N.card ∨
        (N'.card = N.card ∧ (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard) :=
    fun N' hs 𝓔' hlt => by
      rcases (Finset.card_le_card hs).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hlt⟩
  exact hglue (ih _ _ _ _ hI₁ hN₁ (lex N₁ hs₁ 𝓔₁ hlt₁)) (ih _ _ _ _ hI₂ hN₂ (lex N₂ hs₂ 𝓔₂ hlt₂))

end Step

/-! ### The narrowed steps and the inner induction without hole disks -/

section Induction

/-- **The steps for blocked walled pieces with curves, narrowed** (from the entry). As
`WalledCurveStepAt`, with the general lexicographic reduction replaced by hole merge data (a cluster
of caps with a hole inside an innermost disk). -/
def WalledCurveHoleStepAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → N.Nonempty →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    WalledRegionData ℓ R X 𝓔 N ∨ WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 N ∨
      WalledHoleMergeData ℓ R X 𝓔 N

/-- **The steps for pieces without curves** (from the entry). Every walled piece with level data
`∅` that some level of `R` disconnects off its caps admits flat move data, merge data or hole merge
data. -/
def WalledNoCurveStepAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    (∃ r ∈ R, ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 ∅ ∨ WalledHoleMergeData ℓ R X 𝓔 ∅

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- The narrowed steps give the steps of `WalledCurveStepAt`
(`WalledHoleMergeData.walledLexReduction`). -/
theorem WalledCurveHoleStepAt.walledCurveStepAt (hℓ : ℓ ≠ 0)
    (h : WalledCurveHoleStepAt K₀ ℓ p δ U W R) : WalledCurveStepAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 N hI hN hne hblk
  rcases h H a b X 𝓔 N hI hN hne hblk with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (h.walledLexReduction hℓ hI hN)))

/-- **The inner induction for walled pieces without curves, without hole disks.** Given the steps
for pieces without curves and the localized base pieces, every walled piece without curves bounds
a ball. Strong induction on the caps at the levels of `R`: if every level of `R` keeps the piece
connected off its caps, it is localized and a base piece; otherwise a flat move, a merge or a hole
compression followed by merges drops the caps at the levels of `R`. -/
theorem exists_isPLBallFilling_of_walled_noCurve_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hnc : WalledNoCurveStepAt K₀ ℓ p δ U W R) (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R)
    {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅) :
    ∃ B, IsPLBallFilling 3 X B := by
  suffices key : ∀ m, ∀ H' X' 𝓔', (levelsCaps 𝓔' ℓ R).ncard = m →
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R ∅ →
      ∃ B, IsPLBallFilling 3 X' B from key _ H X 𝓔 rfl hI hN
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro H' X' 𝓔' hm hI' hN'
  have ihl : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      N''.card < (∅ : Finset (Set (Fin 3 → ℝ))).card ∨
        (N''.card = (∅ : Finset (Set (Fin 3 → ℝ))).card ∧
          (levelsCaps 𝓔'' ℓ R).ncard < (levelsCaps 𝓔' ℓ R).ncard) →
      ∃ B', IsPLBallFilling 3 X'' B' := by
    rintro H'' X'' 𝓔'' N'' hI'' hN'' (h | ⟨h, hlt⟩)
    · simp at h
    · rw [Finset.card_empty, Finset.card_eq_zero] at h
      subst h
      exact ihm _ (hm ▸ hlt) H'' X'' 𝓔'' rfl hI'' hN''
  by_cases hc : ∀ r ∈ R, IsPreconnected (X' \ ⋃₀ {E | E ∈ 𝓔' ∧ E ⊆ {x | ℓ x = r}})
  · exact hbase H' a b X' 𝓔' hI' hN' hc (hN'.localize hc)
  push Not at hc
  rcases hnc H' a b X' 𝓔' hI' hN' hc with hmove | hmerge | hhm
  · -- the flat move of a one-sided cap
    obtain ⟨E, hE, r, hr, hEl, ℓ', hℓ', hside, K, hKf, hXK, η, hη, hKv, hKl⟩ := hmove
    obtain ⟨r', X'', 𝓔'', N'', -, -, -, -, hI'', hN'', hsub, hlt, hglue⟩ :=
      exists_walled_flatMove_of_side hℓ hK₀f hI' hN' hE hr hEl hℓ' hside hKf hXK hη hKv hKl
    rw [Finset.subset_empty] at hsub
    subst hsub
    exact hglue (ihl _ _ _ _ hI'' hN'' (Or.inr ⟨rfl, hlt⟩))
  · -- merging two caps along an arc
    obtain ⟨E₁, E₂, r, hr, hl, hmg, hd⟩ := hmerge
    exact ihl _ _ _ _ (hI'.merge hℓ hmg) (hmg.isWalledLevelData hℓ hN' hd)
      (Or.inr ⟨rfl, ncard_levelsCaps_mergeCaps_lt hI'.caps.finite hmg.mem_left hmg.mem_right
        hmg.ne hr hl⟩)
  · -- a hole compression followed by merges
    exact hhm.walledLexReduction hℓ hI' hN' ihl

/-- **`WalledBlockedAt` without hole disks.** Given the steps for blocked pieces with curves, the
steps for pieces without curves and the localized base pieces, every blocked walled piece bounds a
ball. Pieces without curves are `exists_isPLBallFilling_of_walled_noCurve_steps`; pieces with
curves run the induction of `walledBlockedAt_of_steps`. -/
theorem walledBlockedAt_of_holeMerge_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hstep : WalledCurveStepAt K₀ ℓ p δ U W R) (hnc : WalledNoCurveStepAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) : WalledBlockedAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 N hI hN _ ih
  rcases N.eq_empty_or_nonempty with rfl | hNne
  · exact exists_isPLBallFilling_of_walled_noCurve_steps hℓ hK₀f hnc hbase hI hN
  suffices key : ∀ m, ∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))), N'.card = N.card →
      (levelsCaps 𝓔' ℓ R).ncard = m → IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' →
      IsWalledLevelData X' 𝓔' ℓ R N' → ∃ B, IsPLBallFilling 3 X' B from
    key _ H X 𝓔 N rfl rfl hI hN
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro H' X' 𝓔' N' hcard hm hI' hN'
  have ihc : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      N''.card < N'.card → ∃ B', IsPLBallFilling 3 X'' B' :=
    fun H'' X'' 𝓔'' N'' hI'' hN'' hlt => ih H'' X'' 𝓔'' N'' hI'' hN'' (hcard ▸ hlt)
  have ihl : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      N''.card < N'.card ∨
        (N''.card = N'.card ∧ (levelsCaps 𝓔'' ℓ R).ncard < (levelsCaps 𝓔' ℓ R).ncard) →
      ∃ B', IsPLBallFilling 3 X'' B' := by
    rintro H'' X'' 𝓔'' N'' hI'' hN'' (hlt | ⟨heq, hlt⟩)
    · exact ihc H'' X'' 𝓔'' N'' hI'' hN'' hlt
    · exact ihm _ (hm ▸ hlt) H'' X'' 𝓔'' N'' (heq.trans hcard) rfl hI'' hN''
  by_cases hfree : ∃ C ∈ N', ∃ r ∈ R, ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} ∧ chartRim Ψ = C ∧ E ∩ X' = C
  · obtain ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩ := hfree
    obtain ⟨X₁, X₂, 𝓔₁, 𝓔₂, N₁, N₂, hI₁, hN₁, hI₂, hN₂, hlt₁, hlt₂, hglue⟩ :=
      exists_walled_free_step hℓ hI' hN' hC hr Ψ hE hrim hEX
    exact hglue (ihc _ _ _ _ hI₁ hN₁ hlt₁) (ihc _ _ _ _ hI₂ hN₂ hlt₂)
  have hN'ne : N'.Nonempty := Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 hNne)
  have hblk : ∀ C ∈ N', ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X' ≠ C :=
    fun C hC r hr E Ψ hE hrim hEX => hfree ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩
  rcases hstep H' a b X' 𝓔' N' hI' hN' hN'ne hblk with hreg | hmove | hmerge | hlex
  · -- rerouting around the regions of an innermost disk
    obtain ⟨C₀, hC₀, r, hr, D, ΨD, hD, hrimD, hinn, hND, 𝓡, h𝓡f, h𝓡U, h𝓡d, h𝓡rim, h𝓡pw,
      hcap, hfd⟩ := hreg
    exact exists_isPLBallFilling_of_innermost_regions hℓ hI' hN' hC₀ hr ΨD hD hrimD hinn hND
      h𝓡f h𝓡U h𝓡d h𝓡rim h𝓡pw hcap hfd ihc
  · -- the flat move of a one-sided cap
    obtain ⟨E, hE, r, hr, hEl, ℓ', hℓ', hside, K, hKf, hXK, η, hη, hKv, hKl⟩ := hmove
    obtain ⟨r', X'', 𝓔'', N'', -, -, -, -, hI'', hN'', hsub, hlt, hglue⟩ :=
      exists_walled_flatMove_of_side hℓ hK₀f hI' hN' hE hr hEl hℓ' hside hKf hXK hη hKv hKl
    refine hglue (ihl _ _ _ _ hI'' hN'' ?_)
    rcases (Finset.card_le_card hsub).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hlt⟩
  · -- merging two caps along an arc
    obtain ⟨E₁, E₂, r, hr, hl, hmg, hd⟩ := hmerge
    exact ihl _ _ _ _ (hI'.merge hℓ hmg) (hmg.isWalledLevelData hℓ hN' hd)
      (Or.inr ⟨rfl, ncard_levelsCaps_mergeCaps_lt hI'.caps.finite hmg.mem_left hmg.mem_right
        hmg.ne hr hl⟩)
  · exact hlex ihl

/-- **Every walled piece bounds a ball, given the narrowed steps**, the steps for pieces without
curves and the localized base pieces (`walledBlockedAt_of_holeMerge_steps` and
`exists_isPLBallFilling_of_walled`). -/
theorem exists_isPLBallFilling_of_walled_holeMerge_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hstep : WalledCurveHoleStepAt K₀ ℓ p δ U W R) (hnc : WalledNoCurveStepAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N) :
    ∃ B, IsPLBallFilling 3 X B :=
  exists_isPLBallFilling_of_walled hℓ (walledBlockedAt_of_holeMerge_steps hℓ hK₀f
    (hstep.walledCurveStepAt hℓ) hnc hbase) hI hN

end Induction

end FCT.Geometry
