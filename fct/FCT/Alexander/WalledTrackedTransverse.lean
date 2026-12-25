module

public import FCT.Alexander.WalledSlabFlat
public import FCT.Alexander.WalledTrackedEntry

/-!
# The tracked walled induction with one-sided and transverse complexes

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the nested
petals at a saddle vertex `p` via the flat-box excision (route (A)). The walled induction on
*tracked* pieces (caps at a common height off the levels `R` pairwise disjoint,
`IsWalledOffLevelDisjoint`, `FCT.Alexander.WalledTrackedInduction`) still asked for the complexes
of the flat moves as complexes covering every piece (`WalledIsolatedCapComplexTrackedAt`). The
route of `FCT.Alexander.WalledSlabFlat` replaces them by piece-independent one-sided complexes near
the levels, asked in transverse form for the excised sphere. This file runs that route on tracked
pieces.

* **The localized flat move keeps the invariant** (**`exists_walled_flatMove_of_slab_offLevel`**):
  `exists_walled_flatMove_of_slab` with `IsWalledOffLevelDisjoint` in hypothesis and conclusion
  (the new cap lies at a fresh height and misses every cap and curve; same proof). The new family
  is exposed as well (a cap missing all caps and curves, together with old caps).
* **Lexicographic steps for tracked pieces** (`WalledCurveStepTrackedAt`,
  `WalledNoCurveLexStepTrackedAt`, named Props): region data, merge data, or a reduction for
  tracked pieces (`WalledTrackedLexReduction`); **`walledTrackedBlockedAt_of_lex_steps`**.
* **Isolated caps with one-sided complexes**
  (**`IsWalledLevelData.walledTrackedLexReduction_of_levelComplex`**), and the planar cases with
  them: `WalledInnermostPlanarTrackedAt.walledCurveStepTrackedAt_of_levelComplex`,
  `WalledNoCurvePlanarTrackedAt.walledNoCurveLexStepTrackedAt_of_levelComplex`,
  **`walledTrackedBlockedAt_of_levelComplex`**.
* **Merge chains at the levels** (`WalledLevelMergeChainTrackedAt`, named Prop: the caps at each
  level of `R` of a localized tracked piece form a merge chain) and the localized base pieces from
  transverse slab complexes (**`walledSlabBaseTrackedAt_sheetWallOff_of_transverse`**). Off the
  levels the merge chains come from the invariant (`isMergeChain_of_offLevel`).
* **The entry** (**`IsPetalThinInput.eventually_walledPiece_faceCaps_offLevel`**: the entry piece
  with the cover of the face levels by caps and the invariant, the proofs of
  `IsPetalThinInput.eventually_walledPiece_faceCaps` and
  `IsPetalThinInput.eventually_walledPiece_offLevel` combined),
  **`PetalWalledTransverseStepsTrackedAt`** (named Prop),
  **`petalNestFlatBoxAt_of_transverseStepsTracked`**,
  `AlexanderSaddleWalledTransverseTrackedReduction` and
  **`ballFilling_three_of_saddleWalledTransverseTrackedReduction`**.

Own proofs; the copies follow the proofs they are named after line by line. Only Mathlib and
`TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Metric Filter Topology

namespace FCT.Geometry

/-! ### The localized flat move keeps the invariant -/

section Move

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **The flat move with a complex on one side keeps the invariant.** As
`exists_walled_flatMove_of_slab` (same proof), with `IsWalledOffLevelDisjoint` for the old and the
new caps: the new family is the new cap, at a height off `H` and missing all caps, together with the
caps on one side of the compression (`IsWalledOffLevelDisjoint.insert_of_disjoint`). The conclusion
also records this: some `E'` missing every cap and every curve with `𝓔' ⊆ insert E' 𝓔`, so other
invariants of the families can be carried along. -/
theorem exists_walled_flatMove_of_slab_offLevel (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ}
    (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r})
    (hisoE : ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ ⊆ {x | ℓ x = r} → Disjoint E E₂)
    (hisoN : ∀ C ∈ N, Disjoint E C) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ'or : ℓ' = ℓ ∨ ℓ' = -ℓ)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x)
    {c : ℝ} (hc : ∀ x, ℓ x = r → ℓ' x = c) {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) {η : ℝ} (hη : 0 < η)
    (hXK : ∀ x ∈ X, ℓ' x ∈ Ioo c (c + η) → x ∈ K.space ∪ ⋃₀ 𝓔)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, ℓ' x ∈ Ioo c (c + η) → IsLocallyPlanarAt K.space x) :
    ∃ (r' : ℝ) (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ)))
      (N' : Finset (Set (Fin 3 → ℝ))),
      0 < |r' - r| ∧ |r' - r| < η ∧ r' ∉ H ∧ X' ⊆ X ∪ {x | ℓ x = r'} ∧
      IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
      IsWalledLevelData X' 𝓔' ℓ R N' ∧ IsWalledOffLevelDisjoint ℓ R 𝓔' ∧
      (∃ E', (∀ E₂ ∈ 𝓔, Disjoint E' E₂) ∧ (∀ C ∈ N, Disjoint C E') ∧ 𝓔' ⊆ insert E' 𝓔) ∧ N' ⊆ N ∧
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) := by
  classical
  -- the height `ℓ'` and the level `c` of `E` for it
  have hℓ' : ℓ' ≠ 0 := by
    rcases hℓ'or with h | h <;> rw [h]
    · exact hℓ
    · exact neg_ne_zero.2 hℓ
  obtain ⟨y₀, hy₀⟩ : E.Nonempty := by
    obtain ⟨Ψ₀⟩ := hI.caps.disk E hE𝓔
    obtain ⟨x, hx⟩ := chartRim_nonempty Ψ₀
    exact ⟨x, chartRim_subset Ψ₀ hx⟩
  have habs : ∀ x, |ℓ' x - c| = |ℓ x - r| := by
    intro x
    have hy₀r : ℓ y₀ = r := hEl hy₀
    rw [← hc y₀ hy₀r]
    rcases hℓ'or with h | h
    · rw [h, hy₀r]
    · rw [h, neg_apply, neg_apply, hy₀r, ← abs_neg]
      congr 1
      ring
  have hlev : ∀ x, ℓ' x = c ↔ ℓ x = r := fun x => by
    have h := habs x
    constructor <;> intro hx
    · rw [hx, sub_self, abs_zero] at h
      exact sub_eq_zero.1 (abs_eq_zero.1 h.symm)
    · rw [hx, sub_self, abs_zero] at h
      exact sub_eq_zero.1 (abs_eq_zero.1 h)
  obtain ⟨φS⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE𝓔
  have hES : E ⊆ X := hI.caps.subset E hE𝓔
  have hcapc : ∀ E₂ ∈ 𝓔, IsClosed E₂ := fun E₂ h => by
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ h
    exact (Ψ₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hcapne : ∀ E₂ ∈ 𝓔, E₂.Nonempty := fun E₂ h => by
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ h
    obtain ⟨x, hx⟩ := chartRim_nonempty Ψ₂
    exact ⟨x, chartRim_subset Ψ₂ hx⟩
  have hcircc : ∀ C ∈ N, IsClosed C := fun C h => by
    obtain ⟨φC⟩ := hN.circle C h
    exact (φC.isCompact (isCompact_diskBoundary 2)).isClosed
  have hcapH : ∀ y ∈ ⋃₀ 𝓔, ℓ y ∈ H := by
    intro y hy
    obtain ⟨E₂, hE₂, hy₂⟩ := mem_sUnion.1 hy
    obtain ⟨h, hh, hE₂h⟩ := hI.caps.level E₂ hE₂
    rw [show ℓ y = h from hE₂h hy₂]
    exact hh
  have hcircH : ∀ C ∈ N, ∀ y ∈ C, ℓ y ∈ H := by
    intro C hC y hy
    obtain ⟨r₁, hr₁, hCr₁⟩ := hN.level C hC
    rw [show ℓ y = r₁ from hCr₁ hy]
    exact hI.levels hr₁
  -- the radius: no other cap height, and no other vertex height of `K₀`, near `r`
  obtain ⟨εH, hεH, hHgap⟩ := exists_pos_forall_le (H.filter (· ≠ r)) (fun h => |h - r|)
    fun h hh => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hh).2)
  set V₀ : Finset ℝ := ((finite_vertices_of_finite hK₀f).toFinset.image ℓ).filter (· ≠ r)
  obtain ⟨εV, hεV, hVgap⟩ := exists_pos_forall_le V₀ (fun h => |h - r|)
    fun h hh => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hh).2)
  -- the hypotheses of the flat compression
  set H' : Finset ℝ := H ∪ H.image Neg.neg
  have hCH : ∀ y ∈ ⋃₀ 𝓔, ℓ' y ∈ H' := by
    intro y hy
    have h := hcapH y hy
    rcases hℓ'or with h' | h' <;> rw [h']
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ℓ y, h, (neg_apply ℓ y).symm⟩)
  set Rs : Set (Fin 3 → ℝ) := (⋃ E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ≠ E ∧ E₂ ⊆ {x | ℓ x = r}}, E₂) ∪
    ⋃ C ∈ N, C with hRsdef
  have hRc : IsClosed Rs :=
    ((hI.caps.finite.subset fun E₂ (h : E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ≠ E ∧ E₂ ⊆ {x | ℓ x = r}}) =>
      h.1).isClosed_biUnion fun E₂ h => hcapc E₂ h.1).union
        (isClosed_biUnion_finset fun C hC => hcircc C hC)
  have hER : Disjoint E Rs := by
    refine Set.disjoint_left.2 fun x hxE hxR => ?_
    rcases hxR with h | h
    · obtain ⟨E₂, ⟨hE₂, hne, hE₂l⟩, hx₂⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hisoE E₂ hE₂ hne hE₂l) hxE hx₂
    · obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hisoN C hC) hxE hxC
  have hSR : ∀ x ∈ X, ℓ' x = c → x ∈ E ∨ x ∈ Rs := by
    intro x hxX hx
    rcases hN.slice r hr ⟨hxX, (hlev x).1 hx⟩ with h | h
    · obtain ⟨E₂, ⟨hE₂, hE₂l⟩, hx₂⟩ := mem_sUnion.1 h
      by_cases he : E₂ = E
      · exact Or.inl (he ▸ hx₂)
      · exact Or.inr (Or.inl (mem_iUnion₂.2 ⟨E₂, ⟨hE₂, he, hE₂l⟩, hx₂⟩))
    · obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
      exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨C, hC, hxC⟩))
  have hEl' : E ⊆ {x | ℓ' x = c} := fun x hx => (hlev x).2 (hEl hx)
  have hv : ∀ v ∈ K.vertices, ℓ' v ∈ Icc (c - η) (c + η) → ℓ' v = c ∧ v ∉ E := by
    intro v hvK hvI
    have h1 : |ℓ v - r| ≤ η := by
      rw [← habs]
      exact abs_le.2 ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
    obtain ⟨h2, h3⟩ := hKv v hvK h1
    exact ⟨(hlev v).2 h2, h3⟩
  have hside' : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → c < ℓ' x := fun y hy => by
    have := hside y hy
    rwa [show ℓ' y = c from hEl' hy] at this
  -- the flat compression
  obtain ⟨τ, hτ, hτε, E', Ψ', hE'l, hE'S, hDstmt⟩ := exists_flatCompression_of_slab hKf hℓ'
    (by linarith : c - η < c) (by linarith : c < c + η) hv hKl φS
    (hI.caps.finite.isClosed_sUnion hcapc) hCH hXK Ψ hES hEl' hside' hRc hER hSR
    (lt_min hη (lt_min hεH hεV))
  have hτη : τ < η := hτε.trans_le (min_le_left _ _)
  have hτH : τ < εH := hτε.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hτV : τ < εV := hτε.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the new level for `ℓ`
  obtain ⟨r', hr'x, hr'τ⟩ : ∃ r', (∀ x, ℓ' x = c + τ → ℓ x = r') ∧ |r' - r| = τ := by
    rcases hℓ'or with h | h
    · have hcr : c = r := by
        obtain ⟨y, hy⟩ := hcapne E hE𝓔
        have h1 := hEl' hy
        have h2 := hEl hy
        simp only [mem_ofPred_eq, h] at h1 h2
        rw [← h1, h2]
      refine ⟨r + τ, fun x hx => ?_, by rw [add_sub_cancel_left, abs_of_pos hτ]⟩
      rw [h, hcr] at hx
      exact hx
    · have hcr : c = -r := by
        obtain ⟨y, hy⟩ := hcapne E hE𝓔
        have h1 := hEl' hy
        have h2 := hEl hy
        simp only [mem_ofPred_eq, h, neg_apply] at h1 h2
        rw [← h1, h2]
      refine ⟨r - τ, fun x hx => ?_, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]⟩
      rw [h, hcr, neg_apply] at hx
      linarith
  have hE'r : E' ⊆ {x | ℓ x = r'} := fun x hx => hr'x x (hE'l hx)
  have hr'r : r' ≠ r := fun h => by rw [h, sub_self, abs_zero] at hr'τ; exact hτ.ne' hr'τ.symm
  have hr'H : r' ∉ H := fun h => by
    have := hHgap r' (Finset.mem_filter.2 ⟨h, hr'r⟩)
    rw [hr'τ] at this
    linarith
  have hr'R : r' ∉ R := fun h => hr'H (hI.levels h)
  have hr'V : ∀ v ∈ K₀.vertices, ℓ v ≠ r' := by
    intro v hvK hvr
    by_cases hv' : ℓ v = r
    · exact hr'r (hvr.symm.trans hv')
    have := hVgap (ℓ v) (Finset.mem_filter.2 ⟨Finset.mem_image.2
      ⟨v, (Set.Finite.mem_toFinset _).2 hvK, rfl⟩, hv'⟩)
    rw [hvr, hr'τ] at this
    linarith
  have hrimr' : ∀ x ∈ chartRim Ψ', ℓ x = r' := fun x hx => hE'r (chartRim_subset Ψ' hx)
  have hE'ne : E'.Nonempty := by
    obtain ⟨e', he'⟩ := chartRim_nonempty Ψ'
    exact ⟨e', chartRim_subset Ψ' he'⟩
  have hr'ab : r' ∈ Ioo a b := by
    obtain ⟨e', he'⟩ := chartRim_nonempty Ψ'
    have h1 : a < ℓ e' ∧ ℓ e' < b := hI.slab (hE'S.symm.subset he').2
    rw [hrimr' e' he'] at h1
    exact h1
  -- the caps and the curves of `X` miss the rim
  have hcaprim : ∀ E₂ ∈ 𝓔, Disjoint E₂ (chartRim Ψ') := fun E₂ hE₂ =>
    Set.disjoint_left.2 fun x hx₂ hxr => hr'H (hrimr' x hxr ▸ hcapH x (mem_sUnion.2 ⟨E₂, hE₂, hx₂⟩))
  have hcircrim : ∀ C ∈ N, Disjoint C (chartRim Ψ') := fun C hC =>
    Set.disjoint_left.2 fun x hxC hxr => hr'H (hrimr' x hxr ▸ hcircH C hC x hxC)
  obtain ⟨q₀, hq₀⟩ := hcapne E hE𝓔
  have hq₀C : q₀ ∉ chartRim Ψ' := fun h => Set.disjoint_left.1 (hcaprim E hE𝓔) hq₀ h
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, hs₁, hs₂⟩ := φS.exists_split Ψ' hE'S (hES hq₀) hq₀C
  -- the move, for the piece `D` containing `E`
  suffices key : ∀ (D D' : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2))
      (d' : PLHomeo D' (closedDisk 2)), chartRim d = chartRim Ψ' → chartRim d' = chartRim Ψ' →
      D ∪ D' = X → D ∩ D' = chartRim Ψ' → Nonempty (PLHomeo (D ∪ E') (diskBoundary 3)) →
      Nonempty (PLHomeo (D' ∪ E') (diskBoundary 3)) → E ⊆ D →
      ∃ (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ))) (N' : Finset (Set (Fin 3 → ℝ))),
        X' ⊆ X ∪ {x | ℓ x = r'} ∧
        IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
        IsWalledLevelData X' 𝓔' ℓ R N' ∧ IsWalledOffLevelDisjoint ℓ R 𝓔' ∧
        (∃ E', (∀ E₂ ∈ 𝓔, Disjoint E' E₂) ∧ (∀ C ∈ N, Disjoint C E') ∧ 𝓔' ⊆ insert E' 𝓔) ∧
        N' ⊆ N ∧
        (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
        ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) by
    have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
    have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
    have hτ' : 0 < |r' - r| := by rw [hr'τ]; exact hτ
    have hτ'' : |r' - r| < η := by rw [hr'τ]; exact hτη
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 Ψ.isPreconnected_of_closedDisk D₁ D₂
        hD₁c hD₂c (hU ▸ hES) (by rw [hII]; exact (hcaprim E hE𝓔).inter_eq) with h | h
    · obtain ⟨X', 𝓔', N', h⟩ := key D₁ D₂ d₁ d₂ h₁ h₂ hU hII hs₁ hs₂ h
      exact ⟨r', X', 𝓔', N', hτ', hτ'', hr'H, h⟩
    · obtain ⟨X', 𝓔', N', h⟩ := key D₂ D₁ d₂ d₁ h₂ h₁ (by rw [union_comm]; exact hU)
        (by rw [inter_comm]; exact hII) hs₂ hs₁ h
      exact ⟨r', X', 𝓔', N', hτ', hτ'', hr'H, h⟩
  intro D D' dd dd' hd hd' hDD' hDI hsph hsph' hED
  have hDc : IsClosed D := (dd.isCompact (isCompact_closedDisk 2)).isClosed
  have hD'c : IsClosed D' := (dd'.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨-, hballD⟩ := hDstmt D D' hDD' hDI hDc hD'c hED hsph
  have hD'X : D' ⊆ X := hDD' ▸ subset_union_right
  have hrimE' : chartRim Ψ' ⊆ E' := chartRim_subset Ψ'
  have hDD'r : ∀ x ∈ D, x ∈ D' → ℓ x = r' := fun x hx hx' => hrimr' x (hDI ▸ ⟨hx, hx'⟩)
  -- caps and curves go to one side
  have hcapside : ∀ E₂ ∈ 𝓔, E₂ ⊆ D ∨ E₂ ⊆ D' := by
    intro E₂ hE₂
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ hE₂
    exact isPreconnected_iff_subset_of_disjoint_closed.1 Ψ₂.isPreconnected_of_closedDisk D D'
      hDc hD'c (hDD' ▸ hI.caps.subset E₂ hE₂)
      (by rw [hDI]; exact (hcaprim E₂ hE₂).inter_eq)
  have hcircside : ∀ C ∈ N, C ⊆ D ∨ C ⊆ D' := by
    intro C hC
    obtain ⟨φC⟩ := hN.circle C hC
    exact subset_or_subset_of_plCircle φC hDc hD'c (hDD' ▸ hN.subset C hC)
      (by rw [hDI]; exact (hcircrim C hC).inter_eq)
  have hD'E : ∀ x ∈ D', x ∈ E → False := fun x hx hxE =>
    hr'r ((hDD'r x (hED hxE) hx).symm.trans (hEl hxE))
  have hED' : ¬ E ⊆ D' := fun h => hD'E q₀ (h hq₀) hq₀
  have hE'cap : ∀ E₂ ∈ 𝓔, Disjoint E' E₂ := fun E₂ hE₂ =>
    Set.disjoint_left.2 fun x hx hx₂ =>
      hr'H (hE'r hx ▸ hcapH x (mem_sUnion.2 ⟨E₂, hE₂, hx₂⟩))
  have hE'circ : ∀ C ∈ N, Disjoint C E' := fun C hC =>
    Set.disjoint_left.2 fun x hxC hx => hr'H (hE'r hx ▸ hcircH C hC x hxC)
  -- the new piece
  set 𝓔' : Set (Set (Fin 3 → ℝ)) := insert E' {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'} with h𝓔'
  set N' := N.filter fun C => C ⊆ D' with hN'
  have hN'mem : ∀ C ∈ N', C ∈ N ∧ C ⊆ D' := fun C hC => Finset.mem_filter.1 hC
  have hcaps' : IsWalledCapFamily ℓ (insert r' H) (D' ∪ E') 𝓔' := by
    refine ⟨(hI.caps.finite.subset fun E₂ (h : E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'}) => h.1).insert E',
      ?_, ?_, ?_, ?_⟩
    · rintro E₂ (rfl | hE₂)
      · exact subset_union_right
      · exact hE₂.2.trans subset_union_left
    · rintro E₂ (rfl | hE₂)
      · exact ⟨r', Finset.mem_insert_self _ _, hE'r⟩
      · obtain ⟨h, hh, hE₂h⟩ := hI.caps.level E₂ hE₂.1
        exact ⟨h, Finset.mem_insert_of_mem hh, hE₂h⟩
    · rintro E₂ (rfl | hE₂)
      · exact ⟨Ψ'⟩
      · exact hI.caps.disk E₂ hE₂.1
    · intro E₁ hE₁ E₂ hE₂ hne
      rcases hE₁ with rfl | ⟨hE₁, -⟩ <;> rcases hE₂ with rfl | ⟨hE₂, -⟩
      · exact absurd rfl hne
      · intro _ _ x hx
        exact (Set.disjoint_left.1 (hE'cap E₂ hE₂) hx.1 hx.2).elim
      · intro _ _ x hx
        exact (Set.disjoint_left.1 (hE'cap E₁ hE₁) hx.2 hx.1).elim
      · exact hI.caps.touch hE₁ hE₂ hne
  refine ⟨D' ∪ E', 𝓔', N', ?_, ⟨fun h hh hhp v hvK hvh => ?_, ?_, hI.le_a, hI.b_le, hI.a_lt,
    hI.lt_b, hI.unique, hsph', ?_, hcaps', ?_⟩, ⟨fun C hC => hN.circle C (hN'mem C hC).1,
    fun C hC => hN.level C (hN'mem C hC).1,
    hN.pairwiseDisjoint.mono fun C hC => (hN'mem C hC).1,
    fun C hC => (hN'mem C hC).2.trans subset_union_left, ?_, ?_⟩,
    (hQ.mono (sep_subset _ _)).insert_of_disjoint fun E₂ hE₂ => hE'cap E₂ hE₂.1,
    ⟨E', hE'cap, hE'circ, insert_subset_insert (sep_subset _ _)⟩,
    Finset.filter_subset _ _, ?_, fun hB' =>
    IsCompression.exists_isPLBallFilling
      (⟨hℓ, hE'r, hE'S, hd, hd', hDD', hDI⟩ : IsCompression ℓ r' X E' D D' Ψ' dd dd')
      φS hballD hB'⟩
  · -- the new piece lies in `X` and the new level
    rintro x (hx | hx)
    · exact Or.inl (hD'X hx)
    · exact Or.inr (hE'r hx)
  · -- no vertex at the new height
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact hr'V v hvK hvh
    · exact hI.heights h hh hhp v hvK hvh
  · exact hI.levels.trans (Finset.subset_insert _ _)
  · -- the slab
    rintro x (hx | hx)
    · exact hI.slab (hD'X hx)
    · rw [mem_ofPred_eq, hE'r hx]
      exact hr'ab
  · -- the cover
    rintro x (hx | hx)
    · rcases hI.cover (hD'X hx) with h | h
      · exact Or.inl h
      · obtain ⟨E₂, hE₂, hx₂⟩ := mem_sUnion.1 h
        rcases hcapside E₂ hE₂ with h' | h'
        · exact Or.inr (mem_sUnion.2 ⟨E', Or.inl rfl, hrimE' (hDI ▸ ⟨h' hx₂, hx⟩)⟩)
        · exact Or.inr (mem_sUnion.2 ⟨E₂, Or.inr ⟨hE₂, h'⟩, hx₂⟩)
    · exact Or.inr (mem_sUnion.2 ⟨E', Or.inl rfl, hx⟩)
  · -- the curves meet the caps only in their rims
    intro C hC E₂ hE₂ Ψ₂ x hx
    obtain ⟨hCN, -⟩ := hN'mem C hC
    rcases hE₂ with rfl | ⟨hE₂, -⟩
    · exact (Set.disjoint_left.1 (hE'circ C hCN) hx.1 hx.2).elim
    · exact hN.rim C hCN E₂ hE₂ Ψ₂ hx
  · -- the slices
    intro r₁ hr₁ x ⟨hx, hxl⟩
    rcases hx with hxD' | hxE'
    · rcases hN.slice r₁ hr₁ ⟨hD'X hxD', hxl⟩ with h | h
      · obtain ⟨E₂, ⟨hE₂, hE₂l⟩, hx₂⟩ := mem_sUnion.1 h
        rcases hcapside E₂ hE₂ with h' | h'
        · exact absurd ((hDD'r x (h' hx₂) hxD').symm.trans hxl ▸ hr₁) hr'R
        · exact Or.inl (mem_sUnion.2 ⟨E₂, ⟨Or.inr ⟨hE₂, h'⟩, hE₂l⟩, hx₂⟩)
      · obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
        rcases hcircside C hC with h' | h'
        · exact absurd ((hDD'r x (h' hxC) hxD').symm.trans hxl ▸ hr₁) hr'R
        · exact Or.inr (mem_sUnion.2 ⟨C, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hC, h'⟩), hxC⟩)
    · exact absurd ((hE'r hxE').symm.trans hxl ▸ hr₁) hr'R
  · -- fewer caps at the levels of `R`
    have hE'R : ∀ r₁ ∈ R, ¬ E' ⊆ {x | ℓ x = r₁} := fun r₁ hr₁ h =>
      hr'R ((hE'r hE'ne.some_mem).symm.trans (h hE'ne.some_mem) ▸ hr₁)
    refine Set.ncard_lt_ncard ?_ (hI.caps.finite.subset fun E₂ h => h.1)
    refine ⟨fun E₂ ⟨hE₂, r₁, hr₁, hE₂l⟩ => ?_, fun hsub => ?_⟩
    · rcases hE₂ with rfl | hE₂
      · exact absurd hE₂l (hE'R r₁ hr₁)
      · exact ⟨hE₂.1, r₁, hr₁, hE₂l⟩
    · obtain ⟨hE, -⟩ := hsub ⟨hE𝓔, r, hr, hEl⟩
      rcases hE with he | hE
      · exact hr'r ((hE'r (he ▸ hq₀)).symm.trans (hEl hq₀))
      · exact hED' hE.2


end Move

/-! ### Lexicographic steps for tracked pieces -/

section Steps

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}

/-- **The steps for blocked tracked pieces with curves** (named Prop). As `WalledCurveStepAt`, for
tracked pieces, with the flat moves folded into the reductions: every tracked walled piece with
curves, none of which bounds a free disk at its level, admits region data of an innermost curve,
merge data, or a reduction for tracked pieces. -/
def WalledCurveStepTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → IsWalledOffLevelDisjoint ℓ R 𝓔 → N.Nonempty →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    WalledRegionData ℓ R X 𝓔 N ∨ WalledMergeData ℓ H R X 𝓔 N ∨
      WalledTrackedLexReduction K₀ ℓ p δ a b U W R X 𝓔 N

/-- **The steps for tracked pieces without curves** (named Prop). As `WalledNoCurveLexStepAt`, for
tracked pieces, with the flat moves folded into the reductions: merge data or a reduction for
tracked pieces. -/
def WalledNoCurveLexStepTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    IsWalledOffLevelDisjoint ℓ R 𝓔 →
    (∃ r ∈ R, ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    WalledMergeData ℓ H R X 𝓔 ∅ ∨ WalledTrackedLexReduction K₀ ℓ p δ a b U W R X 𝓔 ∅

/-- **Flat move data give a reduction for tracked pieces**
(`exists_walled_flatMove_of_side_offLevel`). -/
theorem WalledFlatMoveData.walledTrackedLexReduction (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R N) (h : WalledFlatMoveData ℓ R X 𝓔) :
    WalledTrackedLexReduction K₀ ℓ p δ a b U W R X 𝓔 N := by
  intro ih
  obtain ⟨E, hE, r, hr, hEl, ℓ', hℓ', hside, K, hKf, hXK, η, hη, hKv, hKl⟩ := h
  obtain ⟨r', X', 𝓔', N', -, -, -, -, hI', hN', hQ', hsub, hlt, hglue⟩ :=
    exists_walled_flatMove_of_side_offLevel hℓ hK₀f hI hQ hN hE hr hEl hℓ' hside hKf hXK hη hKv
      hKl
  refine hglue (ih _ _ _ _ hI' hN' hQ' ?_)
  rcases (Finset.card_le_card hsub).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hlt⟩

/-- **An isolated cap of a tracked piece gives a reduction for tracked pieces**, given the
one-sided complexes near the levels. As `IsWalledLevelData.walledLexReduction_of_levelComplex`, with
the localized flat move keeping the invariant (`exists_walled_flatMove_of_slab_offLevel`). -/
theorem IsWalledLevelData.walledTrackedLexReduction_of_levelComplex (hℓ : ℓ ≠ 0)
    (hK₀f : K₀.faces.Finite) (hI : IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔)
    (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N)
    {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔) {r : ℝ} (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r})
    (hiso : ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E')
    (hisoN : ∀ C ∈ N, Disjoint C E) (hK : WalledLevelComplexAt ℓ W R) :
    WalledTrackedLexReduction K₀ ℓ p δ a b univ W R X 𝓔 N := by
  intro ih
  obtain ⟨ℓ', hℓ', hside⟩ := hN.exists_side_of_isolated hI hE hr hEl hiso hisoN
  obtain ⟨c, hc, η, hη, K, hKf, hXK, hKv, hKl⟩ := hI.exists_levelComplex_side hK (E := E) hr hℓ'
  obtain ⟨r', X', 𝓔', N', -, -, -, -, hI', hN', hQ', -, hsub, hlt, hglue⟩ :=
    exists_walled_flatMove_of_slab_offLevel hℓ hK₀f hI hQ hN hE hr hEl hiso
      (fun C hC => (hisoN C hC).symm) hℓ' hside hc hKf hη hXK hKv hKl
  refine hglue (ih _ _ _ _ hI' hN' hQ' ?_)
  rcases (Finset.card_le_card hsub).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, hlt⟩

/-- **The inner induction for tracked pieces without curves, with general reductions.** As
`exists_isPLBallFilling_of_walledTracked_noCurve_steps`, from `WalledNoCurveLexStepTrackedAt`. -/
theorem exists_isPLBallFilling_of_walledTracked_noCurve_lexSteps (hℓ : ℓ ≠ 0)
    (hnc : WalledNoCurveLexStepTrackedAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseTrackedAt K₀ ℓ p δ U W R)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R ∅)
    (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔) : ∃ B, IsPLBallFilling 3 X B := by
  suffices key : ∀ m, ∀ H' X' 𝓔', (levelsCaps 𝓔' ℓ R).ncard = m →
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R ∅ →
      IsWalledOffLevelDisjoint ℓ R 𝓔' → ∃ B, IsPLBallFilling 3 X' B from key _ H X 𝓔 rfl hI hN hQ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro H' X' 𝓔' hm hI' hN' hQ'
  have ihl : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      IsWalledOffLevelDisjoint ℓ R 𝓔'' →
      N''.card < (∅ : Finset (Set (Fin 3 → ℝ))).card ∨
        (N''.card = (∅ : Finset (Set (Fin 3 → ℝ))).card ∧
          (levelsCaps 𝓔'' ℓ R).ncard < (levelsCaps 𝓔' ℓ R).ncard) →
      ∃ B', IsPLBallFilling 3 X'' B' := by
    rintro H'' X'' 𝓔'' N'' hI'' hN'' hQ'' (h | ⟨h, hlt⟩)
    · simp at h
    · rw [Finset.card_empty, Finset.card_eq_zero] at h
      subst h
      exact ihm _ (hm ▸ hlt) H'' X'' 𝓔'' rfl hI'' hN'' hQ''
  by_cases hc : ∀ r ∈ R, IsPreconnected (X' \ ⋃₀ {E | E ∈ 𝓔' ∧ E ⊆ {x | ℓ x = r}})
  · exact hbase H' a b X' 𝓔' hI' hN' hQ' hc (hN'.localize hc)
  push Not at hc
  rcases hnc H' a b X' 𝓔' hI' hN' hQ' hc with hmerge | hlex
  · -- merging two caps along an arc
    obtain ⟨E₁, E₂, r, hr, hl, hmg, hd⟩ := hmerge
    exact ihl _ _ _ _ (hI'.merge hℓ hmg) (hmg.isWalledLevelData hℓ hN' hd) (hQ'.mergeCaps hr hl)
      (Or.inr ⟨rfl, ncard_levelsCaps_mergeCaps_lt hI'.caps.finite hmg.mem_left hmg.mem_right
        hmg.ne hr hl⟩)
  · -- a reduction to tracked pieces with fewer caps at the levels of `R`
    exact hlex ihl

/-- **The blocked tracked pieces from the lexicographic steps.** As
`walledTrackedBlockedAt_of_innermost_steps`, from `WalledCurveStepTrackedAt` and
`WalledNoCurveLexStepTrackedAt` (the flat moves are among the reductions). -/
theorem walledTrackedBlockedAt_of_lex_steps (hℓ : ℓ ≠ 0)
    (hstep : WalledCurveStepTrackedAt K₀ ℓ p δ U W R)
    (hnc : WalledNoCurveLexStepTrackedAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseTrackedAt K₀ ℓ p δ U W R) :
    WalledTrackedBlockedAt K₀ ℓ p δ U W R := by
  classical
  intro H a b X 𝓔 N hI hN hQ _ ih
  rcases N.eq_empty_or_nonempty with rfl | hNne
  · exact exists_isPLBallFilling_of_walledTracked_noCurve_lexSteps hℓ hnc hbase hI hN hQ
  suffices key : ∀ m, ∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))), N'.card = N.card →
      (levelsCaps 𝓔' ℓ R).ncard = m → IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' →
      IsWalledLevelData X' 𝓔' ℓ R N' → IsWalledOffLevelDisjoint ℓ R 𝓔' →
      ∃ B, IsPLBallFilling 3 X' B from key _ H X 𝓔 N rfl rfl hI hN hQ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro H' X' 𝓔' N' hcard hm hI' hN' hQ'
  have ihc : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      IsWalledOffLevelDisjoint ℓ R 𝓔'' → N''.card < N'.card → ∃ B', IsPLBallFilling 3 X'' B' :=
    fun H'' X'' 𝓔'' N'' hI'' hN'' hQ'' hlt => ih H'' X'' 𝓔'' N'' hI'' hN'' hQ'' (hcard ▸ hlt)
  have ihl : ∀ H'' X'' 𝓔'' (N'' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H'' a b U W R X'' 𝓔'' → IsWalledLevelData X'' 𝓔'' ℓ R N'' →
      IsWalledOffLevelDisjoint ℓ R 𝓔'' →
      N''.card < N'.card ∨
        (N''.card = N'.card ∧ (levelsCaps 𝓔'' ℓ R).ncard < (levelsCaps 𝓔' ℓ R).ncard) →
      ∃ B', IsPLBallFilling 3 X'' B' := by
    rintro H'' X'' 𝓔'' N'' hI'' hN'' hQ'' (hlt | ⟨heq, hlt⟩)
    · exact ihc H'' X'' 𝓔'' N'' hI'' hN'' hQ'' hlt
    · exact ihm _ (hm ▸ hlt) H'' X'' 𝓔'' N'' (heq.trans hcard) rfl hI'' hN'' hQ''
  by_cases hfree : ∃ C ∈ N', ∃ r ∈ R, ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} ∧ chartRim Ψ = C ∧ E ∩ X' = C
  · obtain ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩ := hfree
    obtain ⟨D₁, D₂, -, -, hI₁, hN₁, hI₂, hN₂, hglue⟩ :=
      exists_walled_free_step_filter hℓ hI' hN' hC hr Ψ hE hrim hEX
    exact hglue (ihc _ _ _ _ hI₁ hN₁ (hQ'.insert_sep hr hE D₁) (card_filter_erase_lt hC _))
      (ihc _ _ _ _ hI₂ hN₂ (hQ'.insert_sep hr hE D₂) (card_filter_erase_lt hC _))
  have hN'ne : N'.Nonempty := Finset.card_pos.1 (hcard ▸ Finset.card_pos.2 hNne)
  have hblk : ∀ C ∈ N', ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X' ≠ C :=
    fun C hC r hr E Ψ hE hrim hEX => hfree ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩
  rcases hstep H' a b X' 𝓔' N' hI' hN' hQ' hN'ne hblk with hreg | hmerge | hlex
  · -- rerouting around the regions of an innermost disk
    obtain ⟨C₀, hC₀, r, hr, D, ΨD, hD, hrimD, hinn, hND, 𝓡, h𝓡f, h𝓡U, h𝓡d, h𝓡rim, h𝓡pw,
      hcap, hfd⟩ := hreg
    exact exists_isPLBallFilling_of_innermost_regions_offLevel hℓ hI' hQ' hN' hC₀ hr ΨD hD hrimD
      hinn hND h𝓡f h𝓡U h𝓡d h𝓡rim h𝓡pw hcap hfd ihc
  · -- merging two caps along an arc
    obtain ⟨E₁, E₂, r, hr, hl, hmg, hd⟩ := hmerge
    exact ihl _ _ _ _ (hI'.merge hℓ hmg) (hmg.isWalledLevelData hℓ hN' hd) (hQ'.mergeCaps hr hl)
      (Or.inr ⟨rfl, ncard_levelsCaps_mergeCaps_lt hI'.caps.finite hmg.mem_left hmg.mem_right
        hmg.ne hr hl⟩)
  · exact hlex ihl

/-- **The planar cases at an innermost disk give the tracked curve steps**, given the one-sided
complexes near the levels: case (b) by the localized flat move
(`IsWalledLevelData.walledTrackedLexReduction_of_levelComplex`), cases (c) and (d) as in
`WalledInnermostPlanarTrackedAt.walledInnermostStepTrackedAt`
(`WalledInnermostCaseData.trackedSteps`). -/
theorem WalledInnermostPlanarTrackedAt.walledCurveStepTrackedAt_of_levelComplex (hℓ : ℓ ≠ 0)
    (hK₀f : K₀.faces.Finite) (hK : WalledLevelComplexAt ℓ W R)
    (h : WalledInnermostPlanarTrackedAt K₀ ℓ p δ univ W R) :
    WalledCurveStepTrackedAt K₀ ℓ p δ univ W R := by
  intro H a b X 𝓔 N hI hN hQ hne hblk
  rcases h H a b X 𝓔 N hI hN hQ hne hblk with hreg |
    ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, hcase⟩
  · exact Or.inl hreg
  have hfold : WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 N ∨
      WalledTrackedLexReduction K₀ ℓ p δ a b univ W R X 𝓔 N →
      WalledRegionData ℓ R X 𝓔 N ∨ WalledMergeData ℓ H R X 𝓔 N ∨
        WalledTrackedLexReduction K₀ ℓ p δ a b univ W R X 𝓔 N := fun h =>
    h.elim (fun hm => Or.inr (Or.inr (hm.walledTrackedLexReduction hℓ hK₀f hI hQ hN))) Or.inr
  rcases hcase with ⟨E, hE, hED, hC₀E, hiso⟩ | hmerge |
    ⟨D, Ψ, hDD, hC₀D, hCX, hDX, E₀, hE₀, E₁, hE₁, hne', hl, hE₁D, h₀, h₁, h₀₁, hC₀₁⟩
  · have hNE : ∀ C ∈ N, Disjoint C E := fun C hC => by
      by_cases hCC : C = C₀
      · exact hCC ▸ hC₀E
      · exact (hND C hC hCC).mono_right hED
    exact Or.inr (Or.inr (hN.walledTrackedLexReduction_of_levelComplex hℓ hK₀f hI hQ hE hr
      (hED.trans hD₀) hiso hNE hK))
  · exact hfold (WalledInnermostCaseData.trackedSteps hℓ hI hQ hN
      ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, Or.inr (Or.inl hmerge)⟩)
  · obtain ⟨hcap, hrim⟩ := hI.caps.hole_of_inter_subset hℓ Ψ (hDD.trans hD₀) hDX
    have hC : Disjoint C₀ ((D ∪ E₀) ∩ E₁) := by
      rw [union_inter_distrib_right]
      exact (hC₀D.mono_right inter_subset_left).union_right hC₀₁
    exact hfold (WalledInnermostCaseData.trackedSteps hℓ hI hQ hN
      ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, Or.inr (Or.inr ⟨D, Ψ, hDD, hC₀D, hCX, hcap, hrim,
        E₀, hE₀, E₁, hE₁, hne', hl, hE₁D, h₀, h₁, h₀₁, hC⟩)⟩)

/-- **The planar cases for tracked pieces without curves give their steps**, given the one-sided
complexes near the levels (`IsWalledLevelData.walledTrackedLexReduction_of_levelComplex` for an
isolated cap, `walledHoleStepData_of_inter_subset` for a hole). -/
theorem WalledNoCurvePlanarTrackedAt.walledNoCurveLexStepTrackedAt_of_levelComplex (hℓ : ℓ ≠ 0)
    (hK₀f : K₀.faces.Finite) (hK : WalledLevelComplexAt ℓ W R)
    (h : WalledNoCurvePlanarTrackedAt K₀ ℓ p δ univ W R) :
    WalledNoCurveLexStepTrackedAt K₀ ℓ p δ univ W R := by
  intro H a b X 𝓔 hI hN hQ hc
  have hN0 : ∀ C ∈ (∅ : Finset (Set (Fin 3 → ℝ))), ∀ T : Set (Fin 3 → ℝ), Disjoint C T :=
    fun C hC => absurd hC (Finset.notMem_empty C)
  rcases h H a b X 𝓔 hI hN hQ hc with ⟨E, hE, r, hr, hEl, hiso⟩ | hmerge |
    ⟨r, hr, D, Ψ, hD, hCX, hDX, E₀, hE₀, E₁, hE₁, hne, hl, h₀, h₁, h₀₁⟩
  · exact Or.inr (hN.walledTrackedLexReduction_of_levelComplex hℓ hK₀f hI hQ hE hr hEl hiso
      (fun C hC => hN0 C hC E) hK)
  · exact Or.inl hmerge
  · exact Or.inr (WalledHoleStepData.walledTrackedLexReduction hℓ hI hQ hN
      (walledHoleStepData_of_inter_subset hℓ hI.caps hr Ψ hD hCX hDX (fun C hC => hN0 C hC D)
        hE₀ hE₁ hne hl h₀ h₁ h₀₁ fun C hC => hN0 C hC _))

/-- **The blocked tracked pieces from the planar cases and the one-sided complexes near the
levels** (`walledTrackedBlockedAt_of_lex_steps`). Unlike `walledTrackedBlockedAt_of_planar`, no
complex covering whole pieces is asked for. -/
theorem walledTrackedBlockedAt_of_levelComplex (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK : WalledLevelComplexAt ℓ W R) (hstep : WalledInnermostPlanarTrackedAt K₀ ℓ p δ univ W R)
    (hnc : WalledNoCurvePlanarTrackedAt K₀ ℓ p δ univ W R)
    (hbase : WalledSlabBaseTrackedAt K₀ ℓ p δ univ W R) :
    WalledTrackedBlockedAt K₀ ℓ p δ univ W R :=
  walledTrackedBlockedAt_of_lex_steps hℓ
    (hstep.walledCurveStepTrackedAt_of_levelComplex hℓ hK₀f hK)
    (hnc.walledNoCurveLexStepTrackedAt_of_levelComplex hℓ hK₀f hK) hbase

end Steps

/-! ### Smaller walls -/

section Mono

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W W' : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- The planar cases at innermost disks of tracked pieces for a wall hold for every smaller wall. -/
theorem WalledInnermostPlanarTrackedAt.mono_wall
    (h : WalledInnermostPlanarTrackedAt K₀ ℓ p δ U W' R) (hW : W ⊆ W') :
    WalledInnermostPlanarTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 N hI => h H a b X 𝓔 N (hI.mono_wall hW)

/-- The planar cases of tracked pieces without curves for a wall hold for every smaller wall. -/
theorem WalledNoCurvePlanarTrackedAt.mono_wall
    (h : WalledNoCurvePlanarTrackedAt K₀ ℓ p δ U W' R) (hW : W ⊆ W') :
    WalledNoCurvePlanarTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI => h H a b X 𝓔 (hI.mono_wall hW)

/-- The planar cases off merge chains for a wall hold for every smaller wall. -/
theorem WalledNoCurveHoleTrackedAt.mono_wall (h : WalledNoCurveHoleTrackedAt K₀ ℓ p δ U W' R)
    (hW : W ⊆ W') : WalledNoCurveHoleTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI => h H a b X 𝓔 (hI.mono_wall hW)

/-- The localized tracked base pieces for a wall bound balls for every smaller wall. -/
theorem WalledSlabBaseTrackedAt.mono_wall (h : WalledSlabBaseTrackedAt K₀ ℓ p δ U W' R)
    (hW : W ⊆ W') : WalledSlabBaseTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI => h H a b X 𝓔 (hI.mono_wall hW)

end Mono

/-! ### The localized base pieces from transverse slab complexes -/

section Base

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {W W' : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **Merge chains at the levels for localized tracked pieces** (named Prop): for every tracked
walled piece with box `univ`, no curves, and connected off its caps at each level of `R`, the caps
at each level of `R` form a merge chain. Off the levels of `R` this holds for every tracked piece
(`isMergeChain_of_offLevel`). It is the hypothesis of `walledSlabBaseTrackedAt_of_mergeChain`. -/
def WalledLevelMergeChainTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (W : Set (Fin 3 → ℝ)) (R : Finset ℝ) :
    Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    IsWalledOffLevelDisjoint ℓ R 𝓔 →
    (∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    ∀ r ∈ R, IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}

/-- Merge chains at the levels for a wall hold for every smaller wall. -/
theorem WalledLevelMergeChainTrackedAt.mono_wall (h : WalledLevelMergeChainTrackedAt K₀ ℓ p δ W' R)
    (hW : W ⊆ W') : WalledLevelMergeChainTrackedAt K₀ ℓ p δ W R :=
  fun H a b X 𝓔 hI => h H a b X 𝓔 (hI.mono_wall hW)

/-- **The localized tracked base pieces for the sheet wall off the faces from transverse slab
complexes** of the excised sphere, given merge chains at the three levels
(`walledSlabBaseTrackedAt_of_mergeChain`, `walledSlabComplexAt_of_transverse`). -/
theorem walledSlabBaseTrackedAt_sheetWallOff_of_transverse (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) {S D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ)
    (hX₀ : Nonempty (PLHomeo ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) (diskBoundary 3)))
    (hch : WalledLevelMergeChainTrackedAt K₀ ℓ p δ
      (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
      {ℓ p - ρ, ℓ p, ℓ p + ρ})
    (hT : WalledSlabTransverseAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ}) :
    WalledSlabBaseTrackedAt K₀ ℓ p δ univ
      (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
      {ℓ p - ρ, ℓ p, ℓ p + ρ} := by
  refine walledSlabBaseTrackedAt_of_mergeChain hℓ hK₀f hK₀ (fun x hx => ?_)
    ⟨ℓ p - ρ, by simp, by linarith⟩ ⟨ℓ p + ρ, by simp, by linarith⟩ hch
    (walledSlabComplexAt_of_transverse
      (isLocallyPlanar_of_homeomorph_diskBoundary hX₀.some.homeo)
      (sheetWallOff_subset_excised (K₀ := K₀) (ℓ := ℓ)) hT)
  rcases hx with hx | hx
  · exact Or.inl hx.1.2
  · have hb := abs_le.1 (abs_sub_le_of_mem_box he
      (sphere_subset_closedBall (hD₁ hx.1) : x ∈ e ⁻¹' closedBall (e p) ρ))
    exact Or.inr ⟨⟨ℓ p - ρ, by simp, by linarith [hb.1]⟩, ⟨ℓ p + ρ, by simp, by linarith [hb.2]⟩⟩

end Base

/-! ### The entry piece with the face caps and the invariant -/

section Entry

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
  {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The entry step with the face caps, keeping the caps apart.** The proofs of
`IsPetalThinInput.eventually_walledPiece_faceCaps` and
`IsPetalThinInput.eventually_walledPiece_offLevel` combined: eventually for small `ρ`, the excised
sphere `(S \ e⁻¹' ball (e p) ρ) ∪ D₁` is a walled piece with walled level data at
`{ℓ p - ρ, ℓ p, ℓ p + ρ}`, whose caps cover `D₁` at the face levels `ℓ p ± ρ`, and in which two
distinct caps are disjoint unless both are mixed caps of `D₁` at one face level. In particular the
piece is tracked. -/
theorem IsPetalThinInput.eventually_walledPiece_faceCaps_offLevel (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) (he : IsGenericFlatBoxChart K₀ ℓ p e)
    (hpK : p ∈ K₀.vertices) (hcap : ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → p ∈ E)
    {l₀ : List (Fin 3 → ℝ)} (hl₀ : l₀ ∈ P) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      S ∩ e ⁻¹' closedBall (e p) ρ =
          insert p (convexJoin ℝ {p} (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) ∧
        ∃ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2))
          (d₂ : PLHomeo D₂ (closedDisk 2)),
          chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ ∧
          chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ ∧
          D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ ∧ D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ ∧
          ∃ (𝓔' : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))),
            IsWalledPieceInput K₀ ℓ p δ (H ∪ {ℓ p - ρ, ℓ p, ℓ p + ρ}) a b
              (e ⁻¹' closedBall (e p) ρ) D₁ {ℓ p - ρ, ℓ p, ℓ p + ρ}
              ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔' ∧
            IsWalledLevelData ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) 𝓔' ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} N ∧
            D₁ ∩ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ} ⊆ ⋃₀ 𝓔' ∧
            𝓔'.Pairwise (fun E E' => Disjoint E E' ∨
              ∃ r, (r = ℓ p - ρ ∨ r = ℓ p + ρ) ∧ E ∪ E' ⊆ D₁ ∩ {x | ℓ x = r}) ∧
            IsWalledOffLevelDisjoint ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} 𝓔' := by
  classical
  have hp : p ∈ S := hD.mem_of_petal hl₀
  have hdim := card_le_three_of_plHomeo_space hKf hK₀.some
  -- the caps of the level minus a small box are planar PL disks
  have hF4 : ∀ E ∈ 𝓔, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), E ⊆ {x | ℓ x = ℓ p} →
      Nonempty (PLHomeo (E \ e ⁻¹' ball (e p) ρ) (closedDisk 2)) := by
    intro E hE
    by_cases hEl : E ⊆ {x | ℓ x = ℓ p}
    · set Ψ := (hI.caps.disk E hE).some
      have hEA : E ⊆ levelCaps 𝓔 ℓ p := fun x hx => mem_sUnion_of_mem hx ⟨hE, hEl⟩
      have hpr := hD.mem_chartRim_of_petal hℓ hl₀ hEA hEl (hcap E hE hEl) Ψ
      filter_upwards [Ψ.eventually_disk_sdiff_box he.height hEl hpr] with ρ ⟨Ψ', _⟩ _
      exact ⟨Ψ'⟩
    · exact Eventually.of_forall fun _ h => absurd h hEl
  -- the caps off the level miss a small box
  have hF5 : ∀ h ∈ H, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), h ≠ ℓ p → ρ < |h - ℓ p| := by
    intro h _
    by_cases hh : h = ℓ p
    · exact Eventually.of_forall fun _ h' => absurd hh h'
    · filter_upwards [Ioo_mem_nhdsGT (abs_pos.2 (sub_ne_zero.2 hh))] with ρ hρ _ using hρ.2
  have hab : 0 < min (ℓ p - a) (b - ℓ p) :=
    lt_min (sub_pos.2 hI.a_lt) (sub_pos.2 hI.lt_b)
  filter_upwards [hI.sphere.some.eventually_affineBoxCut e hp,
    hI.eventually_face_levelData_cover hKf hK₀ he.toIsFlatBoxChart hpK
      (hD.mem_closure_level_of_petal hl₀),
    hI.eventually_vertex_levelData hℓ hKf hdim hD he hpK,
    (hI.caps.finite.eventually_all).2 hF4, (Finset.eventually_all (I := H)).2 hF5,
    Ioo_mem_nhdsGT hab] with ρ ⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII⟩ hface hvert hdisk hfar
    hρab
  have hρ : 0 < ρ := hρab.1
  have hρa : ρ < ℓ p - a := hρab.2.trans_le (min_le_left _ _)
  have hρb : ρ < b - ℓ p := hρab.2.trans_le (min_le_right _ _)
  refine ⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, ?_⟩
  obtain ⟨N₁, 𝓡, hN₁, h𝓡f, h𝓡sub, h𝓡disk, h𝓡pw, -, h𝓡cov⟩ := hface hρ hcone d₁ d₂ h₁ hU hII
  obtain ⟨N₂, hN₂⟩ := hvert d₁ d₂ h₁ h₂ hU hII
  set Bl := e ⁻¹' ball (e p) ρ with hBl
  set X := (S \ Bl) ∪ D₁ with hX
  set 𝓔₀ : Set (Set (Fin 3 → ℝ)) := {E | E ∈ 𝓔 ∧ ¬ E ⊆ {x | ℓ x = ℓ p}} with h𝓔₀
  set 𝓔ₗ : Set (Set (Fin 3 → ℝ)) :=
    (fun E => E \ Bl) '' {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}} with h𝓔ₗ
  set 𝓔' := 𝓔₀ ∪ 𝓔ₗ ∪ 𝓡 with h𝓔'
  have hD₁S : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ := hU ▸ subset_union_left
  have hD₁box : ∀ x ∈ D₁, |ℓ x - ℓ p| ≤ ρ := fun x hx =>
    abs_sub_le_of_mem_box he.height (sphere_subset_closedBall (hD₁S hx))
  -- the levels of the caps
  have hlev₀ : ∀ E ∈ 𝓔₀, ∃ h ∈ H, h ≠ ℓ p ∧ ρ < |h - ℓ p| ∧ E ⊆ {x | ℓ x = h} := by
    rintro E ⟨hE, hEl⟩
    obtain ⟨h, hH, hEh⟩ := hI.caps.level E hE
    have hh : h ≠ ℓ p := fun h' => hEl (h' ▸ hEh)
    exact ⟨h, hH, hh, hfar h hH hh, hEh⟩
  have hlevₗ : ∀ E ∈ 𝓔ₗ, E ⊆ {x | ℓ x = ℓ p} := by
    rintro _ ⟨E, ⟨-, hEl⟩, rfl⟩ x hx
    exact hEl hx.1
  have hlevR : ∀ E ∈ 𝓡, E ⊆ {x | ℓ x = ℓ p - ρ} ∨ E ⊆ {x | ℓ x = ℓ p + ρ} := fun E hE =>
    (h𝓡sub E hE).2
  have hne₁ : ℓ p - ρ ≠ ℓ p := by linarith
  have hne₂ : ℓ p + ρ ≠ ℓ p := by linarith
  have hne₃ : ℓ p - ρ ≠ ℓ p + ρ := by linarith
  have hfarne : ∀ h, ρ < |h - ℓ p| → h ≠ ℓ p - ρ ∧ h ≠ ℓ p + ρ := fun h hh => by
    constructor <;> rintro rfl <;> simp [abs_of_pos hρ] at hh
  -- the caps off the level miss the box
  have hoffbox : ∀ E ∈ 𝓔₀, E ∩ Bl = ∅ := by
    intro E hE
    obtain ⟨h, -, -, hh, hEh⟩ := hlev₀ E hE
    refine eq_empty_of_forall_notMem fun x ⟨hxE, hxB⟩ => ?_
    have := abs_sub_le_of_mem_box he.height (ball_subset_closedBall hxB)
    rw [hEh hxE] at this
    linarith
  -- distinct caps are disjoint, unless both are mixed caps of one face
  have hpair : 𝓔'.Pairwise (fun E E' => Disjoint E E' ∨
      ∃ r, (r = ℓ p - ρ ∨ r = ℓ p + ρ) ∧ E ∪ E' ⊆ D₁ ∩ {x | ℓ x = r}) := by
    have hR₀ : ∀ E ∈ 𝓔₀, ∀ E' ∈ 𝓡, E ∩ E' = ∅ := by
      intro E hE E' hE'
      obtain ⟨h, -, -, hh, hEh⟩ := hlev₀ E hE
      rcases hlevR E' hE' with h' | h'
      · exact inter_eq_empty_of_level_ne (hfarne h hh).1 hEh h'
      · exact inter_eq_empty_of_level_ne (hfarne h hh).2 hEh h'
    have hRₗ : ∀ E ∈ 𝓔ₗ, ∀ E' ∈ 𝓡, E ∩ E' = ∅ := by
      intro E hE E' hE'
      rcases hlevR E' hE' with h' | h'
      · exact inter_eq_empty_of_level_ne hne₁.symm (hlevₗ E hE) h'
      · exact inter_eq_empty_of_level_ne hne₂.symm (hlevₗ E hE) h'
    have h₀ₗ : ∀ E ∈ 𝓔₀, ∀ E' ∈ 𝓔ₗ, E ∩ E' = ∅ := by
      intro E hE E' hE'
      obtain ⟨h, -, hh, -, hEh⟩ := hlev₀ E hE
      exact inter_eq_empty_of_level_ne hh hEh (hlevₗ E' hE')
    have hd : ∀ {E E' : Set (Fin 3 → ℝ)}, E ∩ E' = ∅ → Disjoint E E' ∨
        ∃ r, (r = ℓ p - ρ ∨ r = ℓ p + ρ) ∧ E ∪ E' ⊆ D₁ ∩ {x | ℓ x = r} :=
      fun h => Or.inl (Set.disjoint_iff_inter_eq_empty.2 h)
    intro E hE E' hE' hne
    rcases hE with (hE | hE) | hE <;> rcases hE' with (hE' | hE') | hE'
    · rcases hI.caps.touch hE.1 hE'.1 hne with h | ⟨h1, -, -⟩
      · exact Or.inl h
      · exact absurd h1 hE.2
    · exact hd (h₀ₗ E hE E' hE')
    · exact hd (hR₀ E hE E' hE')
    · exact hd (by rw [inter_comm]; exact h₀ₗ E' hE' E hE)
    · obtain ⟨E₁, ⟨hE₁, -⟩, rfl⟩ := hE
      obtain ⟨E₂, ⟨hE₂, -⟩, rfl⟩ := hE'
      have hne' : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
      refine hd (eq_empty_of_forall_notMem fun x ⟨hx₁, hx₂⟩ => ?_)
      rcases hI.caps.touch hE₁ hE₂ hne' with h | ⟨-, -, h3⟩
      · exact Set.disjoint_left.1 h hx₁.1 hx₂.1
      · have : x = p := h3 ⟨hx₁.1, hx₂.1⟩
        exact hx₁.2 (this ▸ (by rw [hBl, mem_preimage]; exact mem_ball_self hρ))
    · exact hd (hRₗ E hE E' hE')
    · exact hd (by rw [inter_comm]; exact hR₀ E' hE' E hE)
    · exact hd (by rw [inter_comm]; exact hRₗ E' hE' E hE)
    · have hsub := fun {F} (hF : F ∈ 𝓡) => (h𝓡sub F hF).1
      rcases hlevR E hE with h | h <;> rcases hlevR E' hE' with h' | h'
      · exact Or.inr ⟨ℓ p - ρ, Or.inl rfl, union_subset (subset_inter (hsub hE) h)
          (subset_inter (hsub hE') h')⟩
      · exact hd (inter_eq_empty_of_level_ne hne₃ h h')
      · exact hd (inter_eq_empty_of_level_ne hne₃.symm h h')
      · exact Or.inr ⟨ℓ p + ρ, Or.inr rfl, union_subset (subset_inter (hsub hE) h)
          (subset_inter (hsub hE') h')⟩
  have hoff : IsWalledOffLevelDisjoint ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} 𝓔' :=
    IsWalledOffLevelDisjoint.of_pairwise fun E hE E' hE' hne =>
      (hpair hE hE' hne).imp_right fun ⟨r, hr, hl⟩ =>
        ⟨r, by rcases hr with rfl | rfl <;> simp, hl.trans inter_subset_right⟩
  refine ⟨𝓔', N₁ ∪ N₂, ⟨?_, ?_, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, ?_, ?_, ?_, ?_⟩, ?_,
    ?_, hpair, hoff⟩
  · -- heights
    intro h hh hhp v hv hvh
    rcases Finset.mem_union.1 hh with hH | hR
    · exact hI.heights h hH hhp v hv hvh
    · have hvab : ℓ v ∈ Ioo a b := by
        rw [hvh]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hR
        rcases hR with rfl | rfl | rfl
        · constructor <;> linarith
        · exact absurd rfl hhp
        · constructor <;> linarith
      have := hI.unique v hv hvab
      subst this
      exact hhp hvh.symm
  · -- the levels are heights
    exact Finset.subset_union_right
  · -- the excised sphere is a PL sphere
    exact hI.sphere.some.nonempty_plHomeo_affineBoxCut e hp hρ hcone d₁ hD₁S h₁
  · -- the slab
    rintro x (⟨hxS, -⟩ | hxD)
    · exact hI.slab hxS
    · have := abs_le.1 (hD₁box x hxD)
      exact ⟨by linarith, by linarith⟩
  · -- the caps
    refine ⟨((hI.caps.finite.subset (t := 𝓔₀) fun E hE => hE.1).union
        ((hI.caps.finite.subset (t := {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}})
          fun E hE => hE.1).image _)).union h𝓡f, ?_, ?_, ?_, ?_⟩
    · rintro E ((hE | ⟨E, ⟨hE, -⟩, rfl⟩) | hE)
      · intro x hx
        refine Or.inl ⟨hI.caps.subset E hE.1 hx, fun hxB => ?_⟩
        have : x ∈ E ∩ Bl := ⟨hx, hxB⟩
        rw [hoffbox E hE] at this
        exact this
      · exact fun x hx => Or.inl ⟨hI.caps.subset E hE hx.1, hx.2⟩
      · exact fun x hx => Or.inr ((h𝓡sub E hE).1 hx)
    · rintro E ((hE | hE) | hE)
      · obtain ⟨h, hH, -, -, hEh⟩ := hlev₀ E hE
        exact ⟨h, Finset.mem_union_left _ hH, hEh⟩
      · exact ⟨ℓ p, by simp, hlevₗ E hE⟩
      · rcases hlevR E hE with h | h
        · exact ⟨ℓ p - ρ, by simp, h⟩
        · exact ⟨ℓ p + ρ, by simp, h⟩
    · rintro E ((hE | ⟨E, ⟨hE, hEl⟩, rfl⟩) | hE)
      · exact hI.caps.disk E hE.1
      · exact hdisk E hE hEl
      · exact h𝓡disk E hE
    · -- two caps meet only in their rims
      have hempty : ∀ {E E' : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
          (Ψ' : PLHomeo E' (closedDisk 2)), E ∩ E' = ∅ → E ∩ E' ⊆ chartRim Ψ ∩ chartRim Ψ' :=
        fun _ _ h => h ▸ empty_subset _
      have hR₀ : ∀ E ∈ 𝓔₀, ∀ E' ∈ 𝓡, E ∩ E' = ∅ := by
        intro E hE E' hE'
        obtain ⟨h, -, -, hh, hEh⟩ := hlev₀ E hE
        rcases hlevR E' hE' with h' | h'
        · exact inter_eq_empty_of_level_ne (hfarne h hh).1 hEh h'
        · exact inter_eq_empty_of_level_ne (hfarne h hh).2 hEh h'
      have hRₗ : ∀ E ∈ 𝓔ₗ, ∀ E' ∈ 𝓡, E ∩ E' = ∅ := by
        intro E hE E' hE'
        rcases hlevR E' hE' with h' | h'
        · exact inter_eq_empty_of_level_ne hne₁.symm (hlevₗ E hE) h'
        · exact inter_eq_empty_of_level_ne hne₂.symm (hlevₗ E hE) h'
      have h₀ₗ : ∀ E ∈ 𝓔₀, ∀ E' ∈ 𝓔ₗ, E ∩ E' = ∅ := by
        intro E hE E' hE'
        obtain ⟨h, -, hh, -, hEh⟩ := hlev₀ E hE
        exact inter_eq_empty_of_level_ne hh hEh (hlevₗ E' hE')
      intro E hE E' hE' hne Ψ Ψ'
      rcases hE with (hE | hE) | hE <;> rcases hE' with (hE' | hE') | hE'
      · -- two caps off the level
        refine hempty Ψ Ψ' ?_
        rcases hI.caps.touch hE.1 hE'.1 hne with hd | ⟨h1, -, -⟩
        · exact hd.inter_eq
        · exact absurd h1 hE.2
      · exact hempty Ψ Ψ' (h₀ₗ E hE E' hE')
      · exact hempty Ψ Ψ' (hR₀ E hE E' hE')
      · exact hempty Ψ Ψ' (by rw [inter_comm]; exact h₀ₗ E' hE' E hE)
      · -- two caps of the level minus the box
        obtain ⟨E₁, ⟨hE₁, -⟩, rfl⟩ := hE
        obtain ⟨E₂, ⟨hE₂, -⟩, rfl⟩ := hE'
        have hne' : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
        refine hempty Ψ Ψ' (eq_empty_of_forall_notMem fun x ⟨hx₁, hx₂⟩ => ?_)
        rcases hI.caps.touch hE₁ hE₂ hne' with hd | ⟨-, -, h3⟩
        · exact Set.disjoint_left.1 hd hx₁.1 hx₂.1
        · have : x = p := h3 ⟨hx₁.1, hx₂.1⟩
          exact hx₁.2 (this ▸ (by rw [hBl, mem_preimage]; exact mem_ball_self hρ))
      · exact hempty Ψ Ψ' (hRₗ E hE E' hE')
      · exact hempty Ψ Ψ' (by rw [inter_comm]; exact hR₀ E' hE' E hE)
      · exact hempty Ψ Ψ' (by rw [inter_comm]; exact hRₗ E' hE' E hE)
      · exact h𝓡pw hE hE' hne Ψ Ψ'
  · -- the cover
    rintro x (⟨hxS, hxB⟩ | hxD)
    · rcases hI.cover hxS with hxK | hxE
      · exact Or.inl (Or.inl ⟨hxK, by rwa [interior_preimage_closedBall hρ]⟩)
      · obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 hxE
        by_cases hEl : E ⊆ {x | ℓ x = ℓ p}
        · exact Or.inr (mem_sUnion_of_mem (t := E \ Bl) ⟨hxE, hxB⟩
            (Or.inl (Or.inr ⟨E, ⟨hE, hEl⟩, rfl⟩)))
        · exact Or.inr (mem_sUnion_of_mem hxE (Or.inl (Or.inl ⟨hE, hEl⟩)))
    · exact Or.inl (Or.inr hxD)
  · -- the level data
    have hN₁' : IsWalledLevelData X 𝓔' ℓ {ℓ p - ρ, ℓ p + ρ} N₁ := by
      have := hN₁.union_caps_of_level (𝓕 := 𝓔₀ ∪ 𝓔ₗ) (by
        rintro E (hE | hE)
        · obtain ⟨h, -, -, hh, hEh⟩ := hlev₀ E hE
          refine ⟨h, ?_, hEh⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact hfarne h hh
        · refine ⟨ℓ p, ?_, hlevₗ E hE⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hne₁.symm, hne₂.symm⟩)
      rwa [union_comm] at this
    have hN₂' : IsWalledLevelData X 𝓔' ℓ {ℓ p} N₂ := by
      have := hN₂.union_caps_of_level (𝓕 := 𝓔₀ ∪ 𝓡) (by
        rintro E (hE | hE)
        · obtain ⟨h, -, hh, -, hEh⟩ := hlev₀ E hE
          exact ⟨h, by simpa using hh, hEh⟩
        · rcases hlevR E hE with h' | h'
          · exact ⟨ℓ p - ρ, by simpa using hne₁, h'⟩
          · exact ⟨ℓ p + ρ, by simpa using hne₂, h'⟩)
      have h𝓔eq : 𝓔ₗ ∪ (𝓔₀ ∪ 𝓡) = 𝓔' := by
        ext E
        simp only [h𝓔', mem_union]
        tauto
      rwa [h𝓔eq] at this
    have hR : ({ℓ p - ρ, ℓ p, ℓ p + ρ} : Finset ℝ) = {ℓ p - ρ, ℓ p + ρ} ∪ {ℓ p} := by
      ext r
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
      tauto
    rw [hR]
    exact hN₁'.union hN₂' (Finset.disjoint_singleton_right.2 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne₁.symm, hne₂.symm⟩))
  · -- the wall at the face levels lies in the mixed caps
    rintro x ⟨hxD, hxl⟩
    have hr : |ℓ x - ℓ p| = ρ := by
      rcases hxl with h | h
      · rw [h, sub_sub_cancel_left, abs_neg, abs_of_pos hρ]
      · rw [mem_singleton_iff.1 h, add_sub_cancel_left, abs_of_pos hρ]
    obtain ⟨E, hE, hxE⟩ := mem_sUnion.1 (h𝓡cov (ℓ x) hr ⟨hxD, rfl⟩)
    exact mem_sUnion_of_mem hxE (Or.inr hE)

end Entry

/-! ### The tracked entry with transverse complexes -/

section Assembly

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **The tracked walled steps of the nested petals with transverse complexes of the excised
sphere** (named Prop). As `PetalWalledTransverseStepsOffAt`, for the tracked induction: the
transverse complexes near the levels and of the inner slabs of the excised sphere
`(S \ e⁻¹' ball (e p) ρ) ∪ D₁` (which may be assumed to be a PL sphere), the planar cases at
innermost disks and off merge chains for tracked pieces, and merge chains at the three levels for
localized tracked pieces, all for the sheet wall off the faces. -/
def PetalWalledTransverseStepsTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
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
        Nonempty (PLHomeo ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) (diskBoundary 3)) →
        WalledLevelTransverseAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledInnermostPlanarTrackedAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledNoCurveHoleTrackedAt K₀ ℓ p δ univ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledSlabTransverseAt ℓ ((S \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} ∧
          WalledLevelMergeChainTrackedAt K₀ ℓ p δ
            (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ (D₁ \ ℓ ⁻¹' {ℓ p - ρ, ℓ p + ρ}))
            {ℓ p - ρ, ℓ p, ℓ p + ρ}

/-- **The flat-box nested petals from the tracked walled steps with transverse complexes.** The
entry piece is tracked and its caps cover the face levels of `D₁`
(`IsPetalThinInput.eventually_walledPiece_faceCaps_offLevel`), so it lies in the sheet wall off the
faces off its caps (`IsWalledPieceInput.sheetWallOff`); the transverse complexes give the one-sided
complexes (`walledLevelComplexAt_of_transverse`) and the base pieces
(`walledSlabBaseTrackedAt_sheetWallOff_of_transverse`), and the tracked induction fills it
(`exists_isPLBallFilling_of_walledTracked`, `walledTrackedBlockedAt_of_levelComplex`). -/
theorem petalNestFlatBoxAt_of_transverseStepsTracked
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hpK : p ∈ K₀.vertices)
    (h : PetalWalledTransverseStepsTrackedAt K₀ ℓ p δ) : PetalNestFlatBoxAt K₀ ℓ p δ := by
  intro hKf hℓ H a b c d S 𝓔 L P hI hD hcap _ _ hinn _
  obtain ⟨l₀, hl₀, -⟩ := hinn
  obtain ⟨e, he⟩ := exists_isGenericFlatBoxChart_of_plHomeo hKf hK₀.some hℓ hI.apply_ne
  obtain ⟨ρ, ⟨⟨hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, 𝓔', N, hW, hN, hface, -, hQ⟩, hb⟩, hρ⟩ :=
    (((hI.eventually_walledPiece_faceCaps_offLevel hKf hK₀ hℓ hD he hpK hcap hl₀).and
      (h H a b c d S 𝓔 L P hI hD e he)).and self_mem_nhdsWithin).exists
  obtain ⟨hT, hs, hnc, hST, hch⟩ := hb hcone D₁ D₂ d₁ d₂ h₁ h₂ hU hII hW.sphere
  have hK := walledLevelComplexAt_of_transverse
    (isLocallyPlanar_of_homeomorph_diskBoundary hW.sphere.some.homeo)
    (sheetWallOff_subset_excised (K₀ := K₀) (ℓ := ℓ)) hT
  have hbase := walledSlabBaseTrackedAt_sheetWallOff_of_transverse hℓ hKf hK₀ he.height hρ
    (hU ▸ subset_union_left) hW.sphere hch hST
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_walledTracked hℓ
    (walledTrackedBlockedAt_of_levelComplex hℓ hKf hK hs hnc.walledNoCurvePlanarTrackedAt hbase)
    (hW.sheetWallOff hρ hface) hN hQ
  exact ⟨e, he.toIsFlatBoxChart, ρ, hρ, hcone, D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, B, hB⟩

/-- **The tracked walled saddle reduction with transverse complexes** (named Prop): the rim-disk
case, the touching rim case and, at every saddle vertex `p`, for one radius `δ`,
`PetalWalledTransverseStepsTrackedAt`. -/
def AlexanderSaddleWalledTransverseTrackedReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalWalledTransverseStepsTrackedAt K₀ ℓ p δ

/-- **Alexander's theorem from the tracked walled saddle reduction with transverse complexes**
(`petalNestFlatBoxAt_of_transverseStepsTracked`). -/
theorem ballFilling_three_of_saddleWalledTransverseTrackedReduction
    (h : AlexanderSaddleWalledTransverseTrackedReduction) : BallFilling 3 :=
  ballFilling_three_of_saddlePetalFlatBoxReduction ⟨h.1, h.2.1,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
      obtain ⟨δ, hδ, hs⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
      exact ⟨δ, hδ, petalNestFlatBoxAt_of_transverseStepsTracked hK₀ hp hs⟩⟩

end Assembly

end FCT.Geometry
