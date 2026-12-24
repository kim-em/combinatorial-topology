module

public import FCT.Alexander.PetalWalled
public import FCT.Alexander.WalledRimStack

/-!
# Flat moves of walled pieces

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (`FCT.Alexander.PetalWalled`, W3 brief §39b, step 3b). The flat
move of relaxed thin pieces (`flatCapMoveAt`) pushes a flat cap off the level of the vertex. Here
the same move is made for a walled piece `X` and an isolated cap `E` at one of the levels `R` of
the walled induction: `X` leaves `E` on one side, and a finite complex `K` covers `X` off the caps,
has its vertices near the level at the level and off `E`, and is locally planar at its points just
off the level. For walled pieces `K` triangulates the part of `|K₀|` off the box together with the
wall, near the level.

* **`exists_walled_flatMove`**: compressing `X` along the planar disk `E'` of the rim stack of `E`
  at a nearby regular height `r'` (`exists_flatCompression_of_local`) gives a walled piece
  `X' = D' ∪ E'` with heights `insert r' H`, walled level data with curves `N' ⊆ N`, and fewer caps
  at the levels of `R` (`levelsCaps`); `X` bounds a ball as soon as `X'` does.

The new cap `E'` lies at a height off `H`, so it misses every other cap and every curve, and the
curves keep their levels. Only Mathlib and `TauCeti` are imported (with siblings in
`FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-- The caps of a family lying in the levels of `R`. -/
def levelsCaps (𝓔 : Set (Set (Fin 3 → ℝ))) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) :
    Set (Set (Fin 3 → ℝ)) :=
  {E | E ∈ 𝓔 ∧ ∃ r ∈ R, E ⊆ {x | ℓ x = r}}

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **The flat move of a walled piece.** Let `X` be a walled piece with walled level data, and
`E ∈ 𝓔` a cap at a level `r ∈ R`, disjoint from the other caps of that level and from the curves.
Assume that `X` leaves `E` on the side where `ℓ' = ±ℓ` grows, and that a finite complex `K` covers
`X` off the caps, with its vertices of height within `η` of `r` at the level `r` and off `E`, and
`|K|` locally planar at its points of height within `η` of `r` off the level. Then for some height
`r'` off `H` with `0 < |r' - r| < η` there is a walled piece `X' ⊆ X ∪ {ℓ = r'}` with heights
`insert r' H` and walled level data with curves `N' ⊆ N`, with fewer caps at the levels of `R`,
such that `X` bounds a ball if `X'` does.

Proof: `exists_flatCompression_of_local` gives the planar disk `E'` at `r'` meeting `X` in its rim;
the piece `D` of the compression containing `E` bounds a ball and meets the level of `E` only in
`E`. The other piece `X' = D' ∪ E'` keeps the caps and curves lying in `D'`, and gets `E'`, whose
height is off `H`; the compression step (`IsCompression.exists_isPLBallFilling`) gives the ball. -/
theorem exists_walled_flatMove (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {E : Set (Fin 3 → ℝ)} (hE𝓔 : E ∈ 𝓔) {r : ℝ}
    (hr : r ∈ R) (hEl : E ⊆ {x | ℓ x = r})
    (hisoE : ∀ E₂ ∈ 𝓔, E₂ ≠ E → E₂ ⊆ {x | ℓ x = r} → Disjoint E E₂)
    (hisoN : ∀ C ∈ N, Disjoint E C) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ'or : ℓ' = ℓ ∨ ℓ' = -ℓ)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x)
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hXK : X ⊆ K.space ∪ ⋃₀ 𝓔) {η : ℝ} (hη : 0 < η)
    (hKv : ∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E)
    (hKl : ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x) :
    ∃ (r' : ℝ) (X' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ)))
      (N' : Finset (Set (Fin 3 → ℝ))),
      0 < |r' - r| ∧ |r' - r| < η ∧ r' ∉ H ∧ X' ⊆ X ∪ {x | ℓ x = r'} ∧
      IsWalledPieceInput K₀ ℓ p δ (insert r' H) a b U W R X' 𝓔' ∧
      IsWalledLevelData X' 𝓔' ℓ R N' ∧ N' ⊆ N ∧
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard ∧
      ((∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B) := by
  classical
  -- the height `ℓ'` and the level `c` of `E` for it
  have hℓ' : ℓ' ≠ 0 := by
    rcases hℓ'or with h | h <;> rw [h]
    · exact hℓ
    · exact neg_ne_zero.2 hℓ
  obtain ⟨c, habs⟩ : ∃ c : ℝ, ∀ x, |ℓ' x - c| = |ℓ x - r| := by
    rcases hℓ'or with h | h
    · exact ⟨r, fun x => by rw [h]⟩
    · refine ⟨-r, fun x => ?_⟩
      rw [h, neg_apply, ← abs_neg]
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
  have hKl' : ∀ x ∈ K.space, ℓ' x ∈ Ioo c (c + η) → IsLocallyPlanarAt K.space x := by
    intro x hxK hx
    have h1 : |ℓ' x - c| = ℓ' x - c := abs_of_pos (by linarith [hx.1])
    exact hKl x hxK (by rw [← habs, h1]; linarith [hx.1]) (by rw [← habs, h1]; linarith [hx.2])
  have hside' : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → c < ℓ' x := fun y hy => by
    have := hside y hy
    rwa [show ℓ' y = c from hEl' hy] at this
  -- the flat compression
  obtain ⟨τ, hτ, hτε, E', Ψ', hE'l, hE'S, hDstmt⟩ := exists_flatCompression_of_local hKf hℓ'
    (by linarith : c - η < c) (by linarith : c < c + η) hv hKl' φS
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
        IsWalledLevelData X' 𝓔' ℓ R N' ∧ N' ⊆ N ∧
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

end FCT.Geometry
