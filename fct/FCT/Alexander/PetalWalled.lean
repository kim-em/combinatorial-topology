module

public import FCT.Alexander.PetalFlatBox

/-!
# Walled pieces: the free compressions of the walled induction

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the nested
petals at a saddle vertex `p`. Flat-box excision (`FCT.Alexander.PetalFlatBox`) replaces the
sphere `S` by the excised sphere `X = (S \ e ⁻¹' ball (e p) ρ) ∪ D₁`, where the wall `D₁` is a disk
of the boundary of the flat box `U = e ⁻¹' closedBall (e p) ρ`. The vertex `p` is gone, but the
pinch at `p` moves to the wall at three levels `ℓ p - ρ`, `ℓ p`, `ℓ p + ρ`: the slices of `X` there
are caps together with curves that run along the rims of the caps (the necklaces and mixed caps of
the design check, W3 brief §37b). This file sets up the class of pieces for the induction over
those levels, and proves its free step.

* **Rims of planar disks** (`chartRim_eq_of_level`): the rim of a PL disk lying in a level does not
  depend on the chart (invariance of domain in the plane, `exists_ball_inter_level_subset` and
  `notMem_chartRim_of_ball_inter_level_subset`).
* **Walled cap families** (`IsWalledCapFamily`): as `IsCapFamily`, but two caps may meet, in points
  of the rims of both. Every cap family and every relaxed cap family is one
  (`IsCapFamily.isWalledCapFamily`, `IsPetalCapFamily.isWalledCapFamily`), and a walled family of
  pairwise disjoint caps is a cap family (`IsWalledCapFamily.isCapFamily_of_pairwiseDisjoint`).
* **Walled level data** (`IsWalledLevelData X 𝓔 ℓ R N`): at every level `r ∈ R`, the slice of `X`
  lies in the caps at that level together with finitely many pairwise disjoint PL circles `N` of
  `X` in the levels of `R`, which meet the caps only in their rims. The measure of the walled
  induction is `N.card`, the total number of curves at the levels of `R`.
* **Walled pieces** (`IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔`): the slab data of
  `IsPetalThinInput` without the window, the levels `R ⊆ H`, a PL sphere `X` in the slab with a
  walled cap family, covered by the part of `K₀.space` off the open box `interior U`, the wall `W`
  and the caps.
* **The free step** (**`exists_walled_free_step`**): if a planar disk `E` at a level of `R` has rim
  one of the curves and meets `X` only in its rim, compressing along `E` gives two walled pieces
  with walled level data and fewer curves, and `X` bounds a ball as soon as both do. The caps and
  the other curves go to one side each (`subset_or_subset_of_chartInterior`,
  `chartInterior_inter_eq_empty_of_subset_chartRim`, `subset_or_subset_of_plCircle`).
* **The walled induction** (**`exists_isPLBallFilling_of_walled`**): strong induction on the number
  of curves reduces every walled piece with walled level data to the **blocked** walled pieces
  (`WalledBlockedAt`, named Prop: no curve bounds a planar disk meeting `X` only in it; the Prop
  receives the induction hypothesis for fewer curves). It holds once Alexander's theorem does
  (`walledBlockedAt_of_ballFilling`).
* **Innermost curves** (`PLHomeo.exists_disk_of_level`, **`IsWalledLevelData.exists_innermost`**,
  **`IsWalledLevelData.exists_innermost_cap`**): some curve of a level bounds a planar disk `D`
  whose points of `X` off the curve lie in caps of that level, all inside `D`; if no curve of the
  level is free, `D` contains such a cap not inside the curve (the input of the walled flat move).
* **Walled pieces off the level of `p`** (`IsWalledPieceInput.isPetalThinInput`,
  `isVertexLevelData_of_inter_level_eq_empty`, `thinPieceCount_eq_zero_of_inter_level_eq_empty`,
  **`IsWalledPieceInput.exists_isPLBallFilling_of_inter_level_eq_empty`**): a walled piece covered
  by `K₀.space` and pairwise disjoint caps, missing the level of `p`, is a relaxed thin piece with
  `thinPieceCount = 0`, so the induction hypothesis of `PetalNestFlatBoxAt` (any count `n > 0`)
  fills it. These are the base pieces outside the box slab.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}

/-! ### Rims of planar disks -/

/-- **The rim of a planar disk does not depend on the chart.** -/
theorem chartRim_eq_of_level (hℓ : ℓ ≠ 0) {E : Set (Fin 3 → ℝ)} {r : ℝ}
    (hE : E ⊆ {x | ℓ x = r}) (Ψ Ψ' : PLHomeo E (closedDisk 2)) : chartRim Ψ = chartRim Ψ' := by
  have key : ∀ Ψ₁ Ψ₂ : PLHomeo E (closedDisk 2), chartRim Ψ₁ ⊆ chartRim Ψ₂ := by
    intro Ψ₁ Ψ₂ x hx
    by_contra hx'
    obtain ⟨ε, hε, hb⟩ := exists_ball_inter_level_subset hℓ Ψ₂ hE (chartRim_subset Ψ₁ hx) hx'
    exact notMem_chartRim_of_ball_inter_level_subset hℓ Ψ₁ hE (chartRim_subset Ψ₁ hx) hε hb hx
  exact (key Ψ Ψ').antisymm (key Ψ' Ψ)

/-- A set meeting a disk only in the rim of a chart misses the open part of that chart. -/
theorem chartInterior_inter_eq_empty_of_subset_chartRim {E C : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) (h : C ∩ E ⊆ chartRim Ψ) : chartInterior Ψ ∩ C = ∅ :=
  eq_empty_of_forall_notMem fun x ⟨⟨hxE, hxb⟩, hxC⟩ => by
    obtain ⟨_, hx⟩ := h ⟨hxC, hxE⟩
    exact hxb hx

/-- A PL circle covered by two closed sets whose intersection it misses lies in one of them. -/
theorem subset_or_subset_of_plCircle {C D D' : Set (Fin 3 → ℝ)} (φ : PLHomeo C (diskBoundary 2))
    (hDc : IsClosed D) (hD'c : IsClosed D') (hsub : C ⊆ D ∪ D') (hI : C ∩ (D ∩ D') = ∅) :
    C ⊆ D ∨ C ⊆ D' :=
  isPreconnected_iff_subset_of_disjoint_closed.1 φ.isJordanCurve.isConnected.isPreconnected D D'
    hDc hD'c hsub hI

/-! ### Walled cap families -/

/-- **A walled cap family**: as `IsCapFamily`, but two caps may meet, in points of the rims of
both (for every chart; by `chartRim_eq_of_level` the rim of a planar disk does not depend on the
chart). -/
structure IsWalledCapFamily (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (S : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) : Prop where
  finite : 𝓔.Finite
  subset : ∀ E ∈ 𝓔, E ⊆ S
  level : ∀ E ∈ 𝓔, ∃ h ∈ H, E ⊆ {x | ℓ x = h}
  disk : ∀ E ∈ 𝓔, Nonempty (PLHomeo E (closedDisk 2))
  touch : 𝓔.Pairwise fun E E' => ∀ (Ψ : PLHomeo E (closedDisk 2)) (Ψ' : PLHomeo E' (closedDisk 2)),
    E ∩ E' ⊆ chartRim Ψ ∩ chartRim Ψ'

variable {H : Finset ℝ} {p : Fin 3 → ℝ} {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- A cap family is a walled cap family. -/
theorem IsCapFamily.isWalledCapFamily (h : IsCapFamily ℓ H S 𝓔) : IsWalledCapFamily ℓ H S 𝓔 :=
  ⟨h.finite, h.subset, h.level, h.disk, fun _ hE _ hE' hne _ _ _ hx =>
    (Set.disjoint_left.1 (h.disjoint hE hE' hne) hx.1 hx.2).elim⟩

/-- **A relaxed cap family is a walled cap family**: two caps through `p` meeting in `p` have `p`
on both rims. -/
theorem IsPetalCapFamily.isWalledCapFamily (hℓ : ℓ ≠ 0) (h : IsPetalCapFamily ℓ H p S 𝓔) :
    IsWalledCapFamily ℓ H S 𝓔 := by
  refine ⟨h.finite, h.subset, h.level, h.disk, fun E hE E' hE' hne Ψ Ψ' x hx => ?_⟩
  rcases h.touch hE hE' hne with hd | ⟨h1, h2, h3⟩
  · exact (Set.disjoint_left.1 hd hx.1 hx.2).elim
  · have hxp : x = p := h3 hx
    have h12 : E ∩ E' = {p} := Subset.antisymm h3 (singleton_subset_iff.2 (hxp ▸ hx))
    have h21 : E' ∩ E = {p} := by rw [inter_comm]; exact h12
    rw [hxp]
    exact ⟨mem_chartRim_of_inter_eq_singleton hℓ h1 h2 h12 Ψ' Ψ,
      mem_chartRim_of_inter_eq_singleton hℓ h2 h1 h21 Ψ Ψ'⟩

namespace IsWalledCapFamily

/-- A walled cap family of pairwise disjoint caps is a cap family. -/
theorem isCapFamily_of_pairwiseDisjoint (h : IsWalledCapFamily ℓ H S 𝓔)
    (hd : 𝓔.PairwiseDisjoint id) : IsCapFamily ℓ H S 𝓔 :=
  ⟨h.finite, h.subset, h.level, h.disk, hd⟩

theorem mono_heights (h : IsWalledCapFamily ℓ H S 𝓔) {H' : Finset ℝ} (hH : H ⊆ H') :
    IsWalledCapFamily ℓ H' S 𝓔 :=
  ⟨h.finite, h.subset, fun E hE => by
    obtain ⟨r, hr, hEr⟩ := h.level E hE
    exact ⟨r, hH hr, hEr⟩, h.disk, h.touch⟩

end IsWalledCapFamily

/-! ### Walled level data and walled pieces -/

/-- **Walled level data.** At every level `r ∈ R`, the slice of `X` lies in the caps of `𝓔` at that
level together with the curves `N`: finitely many pairwise disjoint PL circles of `X`, each in a
level of `R`, meeting the caps only in their rims. The curves may run along the rims of caps (the
necklaces at the level of `p` and the curves through the mixed caps on the top and bottom faces of
the flat box, W3 brief §37b). -/
structure IsWalledLevelData (X : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ)))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) (N : Finset (Set (Fin 3 → ℝ))) : Prop where
  circle : ∀ C ∈ N, Nonempty (PLHomeo C (diskBoundary 2))
  level : ∀ C ∈ N, ∃ r ∈ R, C ⊆ {x | ℓ x = r}
  pairwiseDisjoint : (N : Set (Set (Fin 3 → ℝ))).Pairwise Disjoint
  subset : ∀ C ∈ N, C ⊆ X
  rim : ∀ C ∈ N, ∀ E ∈ 𝓔, ∀ Ψ : PLHomeo E (closedDisk 2), C ∩ E ⊆ chartRim Ψ
  slice : ∀ r ∈ R, X ∩ {x | ℓ x = r} ⊆
    ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} ∪ ⋃₀ (N : Set (Set (Fin 3 → ℝ)))

/-- **A walled piece**: the slab data of `IsPetalThinInput` (without the window), the levels
`R ⊆ H` of the walled induction, and a PL sphere `X` in the slab with a walled cap family, covered
by the part of `K₀.space` off the open box `interior U`, the wall `W` and the caps. -/
structure IsWalledPieceInput (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (H : Finset ℝ) (a b : ℝ)
    (U W : Set (Fin 3 → ℝ)) (R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) : Prop where
  heights : ∀ h ∈ H, h ≠ ℓ p → ∀ v ∈ K₀.vertices, ℓ v ≠ h
  levels : R ⊆ H
  le_a : ℓ p - δ ≤ a
  b_le : b ≤ ℓ p + δ
  a_lt : a < ℓ p
  lt_b : ℓ p < b
  unique : ∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → v = p
  sphere : Nonempty (PLHomeo X (diskBoundary 3))
  slab : X ⊆ {x | a < ℓ x ∧ ℓ x < b}
  caps : IsWalledCapFamily ℓ H X 𝓔
  cover : X ⊆ (K₀.space \ interior U) ∪ W ∪ ⋃₀ 𝓔

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {δ a b : ℝ} {U W X : Set (Fin 3 → ℝ)}
  {R : Finset ℝ}

/-! ### The free step -/

/-- **A free compression of a walled piece.** Let `X` be a walled piece with walled level data, and
`E` a planar disk at a level `r₀ ∈ R` whose rim is one of the curves `C₀` and which meets `X` only
in `C₀`. Compressing along `E` gives two walled pieces `D₁ ∪ E`, `D₂ ∪ E` with walled level data
and fewer curves, and `X` bounds a ball as soon as both do. -/
theorem exists_walled_free_step (hℓ : ℓ ≠ 0) (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N) {C₀ : Set (Fin 3 → ℝ)}
    (hC₀ : C₀ ∈ N) {r₀ : ℝ} (hr₀ : r₀ ∈ R) {E : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
    (hE : E ⊆ {x | ℓ x = r₀}) (hrim : chartRim Ψ = C₀) (hEX : E ∩ X = C₀) :
    ∃ (X₁ X₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
      (N₁ N₂ : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₁ 𝓔₁ ∧ IsWalledLevelData X₁ 𝓔₁ ℓ R N₁ ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X₂ 𝓔₂ ∧ IsWalledLevelData X₂ 𝓔₂ ℓ R N₂ ∧
      N₁.card < N.card ∧ N₂.card < N.card ∧
      ((∃ B₁, IsPLBallFilling 3 X₁ B₁) → (∃ B₂, IsPLBallFilling 3 X₂ B₂) →
        ∃ B, IsPLBallFilling 3 X B) := by
  classical
  obtain ⟨φ⟩ := hI.sphere
  obtain ⟨q, hqS, hqr⟩ := φ.exists_mem_apply_ne hℓ r₀
  have hES : E ∩ X = chartRim Ψ := hEX.trans hrim.symm
  have hqC : q ∉ chartRim Ψ := fun h => hqr (hE (chartRim_subset Ψ h))
  obtain ⟨D₁, D₂, d₁, d₂, hd₁, hd₂, hU, hII, h₁, h₂⟩ := φ.exists_split Ψ hES hqS hqC
  have hc : IsCompression ℓ r₀ X E D₁ D₂ Ψ d₁ d₂ := ⟨hℓ, hE, hES, hd₁, hd₂, hU, hII⟩
  rw [hrim] at hII
  have hCE : C₀ ⊆ E := hrim ▸ chartRim_subset Ψ
  -- the new cap lies in the slab
  have hEslab : E ⊆ {x | a < ℓ x ∧ ℓ x < b} := by
    obtain ⟨y, hy⟩ := chartRim_nonempty Ψ
    have hyEX : y ∈ E ∩ X := hES.symm.subset hy
    intro x hx
    have h1 : ℓ x = ℓ y := (hE hx).trans (hE hyEX.1).symm
    have h2 := hI.slab hyEX.2
    change a < ℓ x ∧ ℓ x < b
    rw [h1]
    exact h2
  -- every cap lies on one side
  have hcapside : ∀ D D' : Set (Fin 3 → ℝ), IsClosed D → IsClosed D' → D ∪ D' = X →
      D ∩ D' = C₀ → ∀ E' ∈ 𝓔, E' ⊆ D ∨ E' ⊆ D' := by
    intro D D' hDc hD'c hDD' hDI E' hE'
    obtain ⟨Ψ'⟩ := hI.caps.disk E' hE'
    refine subset_or_subset_of_chartInterior Ψ' hDc hD'c (hDD' ▸ hI.caps.subset E' hE') ?_
    rw [hDI]
    exact chartInterior_inter_eq_empty_of_subset_chartRim Ψ' (hN.rim C₀ hC₀ E' hE' Ψ')
  -- every other curve lies on one side
  have hcircside : ∀ D D' : Set (Fin 3 → ℝ), IsClosed D → IsClosed D' → D ∪ D' = X →
      D ∩ D' = C₀ → ∀ C ∈ N, C ≠ C₀ → C ⊆ D ∨ C ⊆ D' := by
    intro D D' hDc hD'c hDD' hDI C hC hCC₀
    obtain ⟨φC⟩ := hN.circle C hC
    refine subset_or_subset_of_plCircle φC hDc hD'c (hDD' ▸ hN.subset C hC) ?_
    rw [hDI]
    exact eq_empty_of_forall_notMem fun x hx =>
      Set.disjoint_left.1 (hN.pairwiseDisjoint hC hC₀ hCC₀) hx.1 hx.2
  -- the two pieces
  have piece : ∀ D D' : Set (Fin 3 → ℝ), IsClosed D → IsClosed D' → D ∪ D' = X →
      D ∩ D' = C₀ → Nonempty (PLHomeo (D ∪ E) (diskBoundary 3)) →
      ∃ (𝓔' : Set (Set (Fin 3 → ℝ))) (N' : Finset (Set (Fin 3 → ℝ))),
        IsWalledPieceInput K₀ ℓ p δ H a b U W R (D ∪ E) 𝓔' ∧
        IsWalledLevelData (D ∪ E) 𝓔' ℓ R N' ∧ N' ⊆ N.erase C₀ := by
    intro D D' hDc hD'c hDD' hDI hsph
    have hcs := hcapside D D' hDc hD'c hDD' hDI
    have hls := hcircside D D' hDc hD'c hDD' hDI
    have hDX : D ⊆ X := hDD' ▸ subset_union_left
    have hother : ∀ {x : Fin 3 → ℝ}, x ∈ D → x ∈ D' → x ∈ E := fun hx hx' =>
      hCE (hDI ▸ ⟨hx, hx'⟩)
    set N' := (N.erase C₀).filter fun C => C ⊆ D with hN'
    have hN'mem : ∀ C ∈ N', C ∈ N ∧ C ≠ C₀ ∧ C ⊆ D := fun C hC => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC
      exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1, h2⟩
    -- the caps of the piece
    have hcap : IsWalledCapFamily ℓ H (D ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) := by
      have hnew : ∀ E' ∈ 𝓔, ∀ (Ψ₁ : PLHomeo E (closedDisk 2)) (Ψ' : PLHomeo E' (closedDisk 2)),
          E ∩ E' ⊆ chartRim Ψ₁ ∩ chartRim Ψ' := by
        intro E' hE' Ψ₁ Ψ' x hx
        have hxC : x ∈ C₀ := hEX ▸ ⟨hx.1, hI.caps.subset E' hE' hx.2⟩
        refine ⟨?_, hN.rim C₀ hC₀ E' hE' Ψ' ⟨hxC, hx.2⟩⟩
        rw [chartRim_eq_of_level hℓ hE Ψ₁ Ψ, hrim]
        exact hxC
      refine ⟨(hI.caps.finite.subset fun E' (hE' : E' ∈ {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) =>
        hE'.1).insert E, ?_, ?_, ?_, ?_⟩
      · rintro E' (rfl | ⟨-, hE'D⟩)
        · exact subset_union_right
        · exact hE'D.trans subset_union_left
      · rintro E' (rfl | ⟨hE', -⟩)
        · exact ⟨r₀, hI.levels hr₀, hE⟩
        · exact hI.caps.level E' hE'
      · rintro E' (rfl | ⟨hE', -⟩)
        · exact ⟨Ψ⟩
        · exact hI.caps.disk E' hE'
      · intro E₁ hE₁ E₂ hE₂ hne
        rcases hE₁ with rfl | ⟨hE₁, -⟩ <;> rcases hE₂ with rfl | ⟨hE₂, -⟩
        · exact absurd rfl hne
        · exact hnew E₂ hE₂
        · intro Ψ₁ Ψ₂ x hx
          obtain ⟨h1, h2⟩ := hnew E₁ hE₁ Ψ₂ Ψ₁ ⟨hx.2, hx.1⟩
          exact ⟨h2, h1⟩
        · exact hI.caps.touch hE₁ hE₂ hne
    refine ⟨insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}, N', ⟨hI.heights, hI.levels, hI.le_a, hI.b_le,
      hI.a_lt, hI.lt_b, hI.unique, hsph, ?_, hcap, ?_⟩, ⟨fun C hC => hN.circle C (hN'mem C hC).1,
      fun C hC => hN.level C (hN'mem C hC).1,
      hN.pairwiseDisjoint.mono fun C hC => (hN'mem C hC).1,
      fun C hC => (hN'mem C hC).2.2.trans subset_union_left, ?_, ?_⟩,
      fun C hC => (Finset.mem_filter.1 hC).1⟩
    · rintro x (hx | hx)
      · exact hI.slab (hDX hx)
      · exact hEslab hx
    · -- the cover
      rintro x (hx | hx)
      · rcases hI.cover (hDX hx) with h | h
        · exact Or.inl h
        · obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 h
          rcases hcs E' hE' with h' | h'
          · exact Or.inr (mem_sUnion.2 ⟨E', Or.inr ⟨hE', h'⟩, hxE'⟩)
          · exact Or.inr (mem_sUnion.2 ⟨E, Or.inl rfl, hother hx (h' hxE')⟩)
      · exact Or.inr (mem_sUnion.2 ⟨E, Or.inl rfl, hx⟩)
    · -- the curves meet the new caps only in their rims
      intro C hC E'' hE'' Ψ'' x hx
      obtain ⟨hCN, hCC₀, hCD⟩ := hN'mem C hC
      rcases hE'' with rfl | ⟨hE'', -⟩
      · have hxC₀ : x ∈ C₀ := hEX ▸ ⟨hx.2, hDX (hCD hx.1)⟩
        exact (Set.disjoint_left.1 (hN.pairwiseDisjoint hCN hC₀ hCC₀) hx.1 hxC₀).elim
      · exact hN.rim C hCN E'' hE'' Ψ'' hx
    · -- the slices of the piece
      intro r hr x ⟨hx, hxl⟩
      have hinE : x ∈ E → x ∈ ⋃₀ {E' | E' ∈ insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D} ∧
          E' ⊆ {x | ℓ x = r}} ∪ ⋃₀ (N' : Set (Set (Fin 3 → ℝ))) := fun hxE => by
        have hrr : r₀ = r := (hE hxE).symm.trans hxl
        exact Or.inl (mem_sUnion.2 ⟨E, ⟨Or.inl rfl, hrr ▸ hE⟩, hxE⟩)
      rcases hx with hxD | hxE
      · rcases hN.slice r hr ⟨hDX hxD, hxl⟩ with h | h
        · obtain ⟨E', ⟨hE', hE'l⟩, hxE'⟩ := mem_sUnion.1 h
          rcases hcs E' hE' with h' | h'
          · exact Or.inl (mem_sUnion.2 ⟨E', ⟨Or.inr ⟨hE', h'⟩, hE'l⟩, hxE'⟩)
          · exact hinE (hother hxD (h' hxE'))
        · obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
          by_cases hCC₀ : C = C₀
          · subst hCC₀
            exact hinE (hCE hxC)
          rcases hls C hC hCC₀ with h' | h'
          · exact Or.inr (mem_sUnion.2 ⟨C, Finset.mem_coe.2 (Finset.mem_filter.2
              ⟨Finset.mem_erase.2 ⟨hCC₀, hC⟩, h'⟩), hxC⟩)
          · exact hinE (hother hxD (h' hxC))
      · exact hinE hxE
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨𝓔₁, N₁, hI₁, hN₁, hs₁⟩ := piece D₁ D₂ hD₁c hD₂c hU hII h₁
  obtain ⟨𝓔₂, N₂, hI₂, hN₂, hs₂⟩ := piece D₂ D₁ hD₂c hD₁c (by rw [union_comm]; exact hU)
    (by rw [inter_comm]; exact hII) h₂
  have hlt : ∀ s ⊆ N.erase C₀, s.card < N.card := fun s hs =>
    (Finset.card_le_card hs).trans_lt (Finset.card_erase_lt_of_mem hC₀)
  exact ⟨D₁ ∪ E, D₂ ∪ E, 𝓔₁, 𝓔₂, N₁, N₂, hI₁, hN₁, hI₂, hN₂, hlt _ hs₁, hlt _ hs₂,
    hc.exists_isPLBallFilling φ⟩

/-! ### The walled induction -/

/-- **The blocked walled pieces**: the walled pieces with walled level data in which no curve
bounds a planar disk of its level meeting `X` only in the curve, given the induction hypothesis for
walled pieces (same slab, box, wall and levels) with fewer curves. -/
def WalledBlockedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    (∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
      N'.card < N.card → ∃ B', IsPLBallFilling 3 X' B') →
    ∃ B, IsPLBallFilling 3 X B

/-- The blocked walled pieces bound balls once Alexander's theorem holds. -/
theorem walledBlockedAt_of_ballFilling (hB : BallFilling 3) : WalledBlockedAt K₀ ℓ p δ U W R :=
  fun _ _ _ _ _ _ hI _ _ _ => hB hI.sphere

/-- **The walled induction.** Strong induction on the number of curves: a free curve gives a free
compression (`exists_walled_free_step`) into two walled pieces with fewer curves; otherwise the
piece is blocked. So every walled piece with walled level data bounds a ball, given the blocked
pieces. -/
theorem exists_isPLBallFilling_of_walled (hℓ : ℓ ≠ 0) (hbl : WalledBlockedAt K₀ ℓ p δ U W R)
    {N : Finset (Set (Fin 3 → ℝ))} (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R N) : ∃ B, IsPLBallFilling 3 X B := by
  classical
  suffices h : ∀ n, ∀ H X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), N.card = n →
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R N →
      ∃ B, IsPLBallFilling 3 X B from h _ H X 𝓔 N rfl hI hN
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H X 𝓔 N hn hI hN
  have ih' : ∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
      N'.card < N.card → ∃ B', IsPLBallFilling 3 X' B' :=
    fun H' X' 𝓔' N' hI' hN' hlt => ih _ (hn ▸ hlt) H' X' 𝓔' N' rfl hI' hN'
  by_cases hfree : ∃ C ∈ N, ∃ r ∈ R, ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} ∧ chartRim Ψ = C ∧ E ∩ X = C
  · obtain ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩ := hfree
    obtain ⟨X₁, X₂, 𝓔₁, 𝓔₂, N₁, N₂, hI₁, hN₁, hI₂, hN₂, hlt₁, hlt₂, hglue⟩ :=
      exists_walled_free_step hℓ hI hN hC hr Ψ hE hrim hEX
    exact hglue (ih' _ _ _ _ hI₁ hN₁ hlt₁) (ih' _ _ _ _ hI₂ hN₂ hlt₂)
  · exact hbl H a b X 𝓔 N hI hN (fun C hC r hr E Ψ hE hrim hEX =>
      hfree ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩) ih'

/-! ### Innermost curves -/

/-- **A PL circle in a level bounds a planar disk of that level** (`ballFilling_two`). -/
theorem PLHomeo.exists_disk_of_level (hℓ : ℓ ≠ 0) {C : Set (Fin 3 → ℝ)}
    (φ : PLHomeo C (diskBoundary 2)) {r : ℝ} (hC : C ⊆ {x | ℓ x = r}) :
    ∃ D, C ⊆ D ∧ D ⊆ {x | ℓ x = r} ∧ ∃ Ψ : PLHomeo D (closedDisk 2), chartRim Ψ = C := by
  obtain ⟨e, he⟩ := exists_affineEquiv_level ℓ hℓ r
  obtain ⟨D, hCD, hD, Ψ, hΨ⟩ :=
    φ.exists_isPLDisk_image_level ballFilling_two e (t := 0) fun x hx => (he x).2 (hC hx)
  refine ⟨D, hCD, fun x hx => (he x).1 (hD x hx), Ψ, ?_⟩
  ext x
  exact ⟨fun ⟨hx, h⟩ => (hΨ ⟨x, hx⟩).1 h, fun hx => ⟨hCD hx, (hΨ ⟨x, hCD hx⟩).2 hx⟩⟩

/-- **Innermost curves of walled level data.** If some curve lies in the level `r ∈ R`, then some
curve `C₀` of that level bounds a planar disk `D` of the level such that every point of `D ∩ X`
off `C₀` lies in a cap of `𝓔` at that level, and every such cap lies in `D` (the caps hanging on
`C₀` included: a cap meets `C₀` only in its rim, so its open part is connected and misses `C₀`). -/
theorem IsWalledLevelData.exists_innermost (hℓ : ℓ ≠ 0) (hcaps : IsWalledCapFamily ℓ H X 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N) {r : ℝ} (hr : r ∈ R)
    (hne : ∃ C ∈ N, C ⊆ {x | ℓ x = r}) :
    ∃ C₀ ∈ N, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ {x | ℓ x = r} ∧
      chartRim Ψ = C₀ ∧ ∀ x ∈ D ∩ X, x ∉ C₀ →
        ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ x ∈ E ∧ E ⊆ D := by
  classical
  set s := N.filter fun C => C ⊆ {x | ℓ x = r} with hs
  have hdisk : ∀ C : s, ∃ D, (C.1 ⊆ D ∧ D ⊆ {x | ℓ x = r}) ∧
      ∃ Ψ : PLHomeo D (closedDisk 2), chartRim Ψ = C.1 := by
    rintro ⟨C, hC⟩
    obtain ⟨hCN, hCl⟩ := Finset.mem_filter.1 hC
    obtain ⟨φ⟩ := hN.circle C hCN
    obtain ⟨D, hCD, hDl, Ψ, hΨ⟩ := φ.exists_disk_of_level hℓ hCl
    exact ⟨D, ⟨hCD, hDl⟩, Ψ, hΨ⟩
  choose D hDD Ψ hΨ using hdisk
  obtain ⟨C₁, hC₁, hC₁l⟩ := hne
  have hC₁s : C₁ ∈ s := Finset.mem_filter.2 ⟨hC₁, hC₁l⟩
  obtain ⟨q, hq⟩ : C₁.Nonempty := by
    obtain ⟨φ⟩ := hN.circle C₁ hC₁
    exact φ.isJordanCurve.isConnected.nonempty
  have htouch : ∀ i ∈ (Finset.univ : Finset s), ∀ j ∈ (Finset.univ : Finset s), i ≠ j →
      chartRim (Ψ i) ∩ chartRim (Ψ j) ⊆ {q} := by
    intro i _ j _ hij x ⟨hxi, hxj⟩
    rw [hΨ] at hxi hxj
    have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    exact (Set.disjoint_left.1 (hN.pairwiseDisjoint (Finset.mem_filter.1 i.2).1
      (Finset.mem_filter.1 j.2).1 hij') hxi hxj).elim
  have hs' : ∃ i ∈ (Finset.univ : Finset s), q ∈ D i → q ∈ chartRim (Ψ i) :=
    ⟨⟨C₁, hC₁s⟩, Finset.mem_univ _, fun _ => by rw [hΨ]; exact hq⟩
  obtain ⟨i, -, -, hi⟩ := exists_innermost_level_touching hℓ Finset.univ Ψ
    (fun i _ => (hDD i).2) (hC₁l hq) htouch hs'
  obtain ⟨hiN, -⟩ := Finset.mem_filter.1 i.2
  refine ⟨i.1, hiN, D i, Ψ i, (hDD i).2, hΨ i, ?_⟩
  rintro x ⟨hxD, hxX⟩ hxC
  have hxl : ℓ x = r := (hDD i).2 hxD
  rcases hN.slice r hr ⟨hxX, hxl⟩ with h | h
  · obtain ⟨E, ⟨hE, hEl⟩, hxE⟩ := mem_sUnion.1 h
    refine ⟨E, hE, hEl, hxE, ?_⟩
    obtain ⟨ΨE⟩ := hcaps.disk E hE
    have hDc : IsClosed (D i) := ((Ψ i).isCompact (isCompact_closedDisk 2)).isClosed
    have hxr : x ∉ chartRim (Ψ i) := by rw [hΨ]; exact hxC
    obtain ⟨ε, hε, hball⟩ := exists_ball_inter_level_subset hℓ (Ψ i) (hDD i).2 hxD hxr
    obtain ⟨y, hyI, hyx⟩ := Metric.mem_closure_iff.1 (subset_closure_chartInterior ΨE hxE) ε hε
    have hIE : chartInterior ΨE ⊆ E := fun _ ⟨h, _⟩ => h
    have hyD : y ∈ D i :=
      hball ⟨by rw [Metric.mem_ball, dist_comm]; exact hyx, hEl (hIE hyI)⟩
    have hdisj : Disjoint (chartInterior ΨE) (chartRim (Ψ i)) := by
      rw [hΨ, Set.disjoint_iff_inter_eq_empty]
      exact chartInterior_inter_eq_empty_of_subset_chartRim ΨE (hN.rim i.1 hiN E hE ΨE)
    have hID := IsPreconnected.subset_of_level_disk hℓ (Ψ i) (hDD i).2
      (isPreconnected_chartInterior ΨE) (hIE.trans hEl) hdisj hyI hyD
    exact (subset_closure_chartInterior ΨE).trans (closure_minimal hID hDc)
  · obtain ⟨C, hC, hxC'⟩ := mem_sUnion.1 h
    exfalso
    have hCl : C ⊆ {x | ℓ x = r} := by
      obtain ⟨r', -, hr'⟩ := hN.level C hC
      intro y hy
      have h1 : ℓ y = r' := hr' hy
      have h2 : ℓ x = r' := hr' hxC'
      change ℓ y = r
      rw [h1, ← h2, hxl]
    have hCs : C ∈ s := Finset.mem_filter.2 ⟨hC, hCl⟩
    by_cases hCi : (⟨C, hCs⟩ : s) = i
    · have hCi' : C = i.1 := congrArg Subtype.val hCi
      exact hxC (hCi' ▸ hxC')
    · have h' := hi ⟨C, hCs⟩ (Finset.mem_univ _) hCi x (by rw [hΨ]; exact hxC') hxD
      rw [hΨ] at h'
      exact hxC h'

/-- **Blocked curves carry a cap.** In a walled piece where no curve of the level `r ∈ R` is free,
the innermost disk `D` of `IsWalledLevelData.exists_innermost` contains a cap of `𝓔` at that level
not contained in its rim `C₀`. This is the input of the walled flat move. -/
theorem IsWalledLevelData.exists_innermost_cap (hℓ : ℓ ≠ 0) (hcaps : IsWalledCapFamily ℓ H X 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N) {r : ℝ} (hr : r ∈ R)
    (hne : ∃ C ∈ N, C ⊆ {x | ℓ x = r})
    (hbl : ∀ C ∈ N, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) :
    ∃ C₀ ∈ N, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ {x | ℓ x = r} ∧
      chartRim Ψ = C₀ ∧ (∀ x ∈ D ∩ X, x ∉ C₀ →
        ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ x ∈ E ∧ E ⊆ D) ∧
      ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ E ⊆ D ∧ ¬ E ⊆ C₀ := by
  obtain ⟨C₀, hC₀, D, Ψ, hDl, hrim, hin⟩ := hN.exists_innermost hℓ hcaps hr hne
  refine ⟨C₀, hC₀, D, Ψ, hDl, hrim, hin, ?_⟩
  have hsub : C₀ ⊆ D ∩ X := fun x hx =>
    ⟨chartRim_subset Ψ (hrim.symm ▸ hx), hN.subset C₀ hC₀ hx⟩
  obtain ⟨x, hxDX, hxC⟩ : ∃ x ∈ D ∩ X, x ∉ C₀ := by
    by_contra h
    push Not at h
    exact hbl C₀ hC₀ D Ψ hDl hrim (Subset.antisymm h hsub)
  obtain ⟨E, hE, hEl, hxE, hED⟩ := hin x hxDX hxC
  exact ⟨E, hE, hEl, hED, fun h => hxC (h hxE)⟩

/-! ### Walled pieces off the level of `p` -/

/-- **A walled piece covered by `K₀.space` and pairwise disjoint caps is a relaxed thin piece**, for
every window around `ℓ p` missing the cap heights other than `ℓ p`. -/
theorem IsWalledPieceInput.isPetalThinInput (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hcov : X ⊆ K₀.space ∪ ⋃₀ 𝓔) (hd : 𝓔.PairwiseDisjoint id) {c d : ℝ} (hc : c < ℓ p)
    (hd' : ℓ p < d) (hoff : ∀ h ∈ H, h ≠ ℓ p → h ∉ Icc c d) :
    IsPetalThinInput K₀ ℓ p δ H a b c d X 𝓔 :=
  ⟨hI.heights, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hc, hd', hoff, hI.sphere, hI.slab,
    (hI.caps.isCapFamily_of_pairwiseDisjoint hd).isPetalCapFamily p, hcov⟩

/-- A set missing the level of `p` has no caps at that level. -/
theorem levelCaps_eq_empty_of_inter_level_eq_empty (hsub : ∀ E ∈ 𝓔, E ⊆ S)
    (h : S ∩ {x | ℓ x = ℓ p} = ∅) : levelCaps 𝓔 ℓ p = ∅ :=
  eq_empty_of_forall_notMem fun x hx => by
    obtain ⟨E, ⟨hE, hEl⟩, hxE⟩ := mem_sUnion.1 hx
    exact (eq_empty_iff_forall_notMem.1 h) x ⟨hsub E hE hxE, hEl hxE⟩

/-- **A sphere missing the level of `p` has empty vertex level data.** -/
theorem isVertexLevelData_of_inter_level_eq_empty (hsub : ∀ E ∈ 𝓔, E ⊆ S)
    (h : S ∩ {x | ℓ x = ℓ p} = ∅) : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p ∅ ∅ := by
  rw [levelCaps_eq_empty_of_inter_level_eq_empty hsub h]
  refine ⟨fun l hl => absurd hl (Finset.notMem_empty l), fun l hl => absurd hl
    (Finset.notMem_empty l), by simp, fun l hl => absurd hl (Finset.notMem_empty l),
    fun l hl => absurd hl (Finset.notMem_empty l), fun l hl => by simp at hl,
    fun l hl => by simp at hl, ?_⟩
  rw [h]
  simp

/-- A sphere missing the level of `p` has `thinPieceCount = 0`. -/
theorem thinPieceCount_eq_zero_of_inter_level_eq_empty (hsub : ∀ E ∈ 𝓔, E ⊆ S)
    (h : S ∩ {x | ℓ x = ℓ p} = ∅) : thinPieceCount S 𝓔 ℓ p = 0 := by
  rw [thinPieceCount, (isVertexLevelData_of_inter_level_eq_empty hsub h).levelPieceCount_eq]
  rfl

/-- **Walled pieces off the level of `p`.** A walled piece missing the level of `p`, covered by
`K₀.space` and pairwise disjoint caps, bounds a ball, given the induction hypothesis of
`PetalNestFlatBoxAt` (relaxed thin pieces with level data and `thinPieceCount` below some `n > 0`)
and a window around `ℓ p` missing the cap heights other than `ℓ p`. These are the base pieces of
the walled induction outside the box slab. -/
theorem IsWalledPieceInput.exists_isPLBallFilling_of_inter_level_eq_empty
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hcov : X ⊆ K₀.space ∪ ⋃₀ 𝓔)
    (hd : 𝓔.PairwiseDisjoint id) (hX : X ∩ {x | ℓ x = ℓ p} = ∅) {c d : ℝ} (hc : c < ℓ p)
    (hd' : ℓ p < d) (hoff : ∀ h ∈ H, h ≠ ℓ p → h ∉ Icc c d) {n : ℕ} (hn : 0 < n)
    (ih : ∀ H' c' d' S' 𝓔' (L' P' : Finset (List (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' →
      IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L' P' →
      thinPieceCount S' 𝓔' ℓ p < n → ∃ B', IsPLBallFilling 3 S' B') :
    ∃ B, IsPLBallFilling 3 X B :=
  ih H c d X 𝓔 ∅ ∅ (hI.isPetalThinInput hcov hd hc hd' hoff)
    (isVertexLevelData_of_inter_level_eq_empty hI.caps.subset hX)
    ((thinPieceCount_eq_zero_of_inter_level_eq_empty hI.caps.subset hX).symm ▸ hn)

end FCT.Geometry
