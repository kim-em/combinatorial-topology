module

public import FCT.Alexander.WalledOffLevel

/-!
# The walled induction keeping the caps off the levels pairwise disjoint

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10). The walled
induction of `FCT.Alexander.PetalWalled`, `FCT.Alexander.WalledBlocked` and
`FCT.Alexander.WalledCapSide`, run on the walled pieces whose caps at a common height off the
levels `R` are pairwise disjoint (`IsWalledOffLevelDisjoint`, `FCT.Alexander.WalledOffLevel`). Every
step keeps the invariant, so the named Props of the induction need only be proved for such pieces
(*tracked* pieces; the names carry `Tracked`).

* **Reductions** (`WalledTrackedLexReduction`): as `WalledLexReduction`, with the induction
  hypothesis for pieces with the invariant. Hole step data give one
  (`WalledHoleStepData.walledTrackedLexReduction`).
* **Rerouting** (`exists_isPLBallFilling_of_free_curves_offLevel`,
  `exists_isPLBallFilling_of_reroute_offLevel`,
  **`exists_isPLBallFilling_of_innermost_regions_offLevel`**):
  the region step with the induction hypothesis for pieces with the invariant (the proofs of the
  originals; the pieces of the free steps are explicit).
* **The blocked pieces** (`WalledTrackedBlockedAt`, named Prop) and the outer induction
  (**`exists_isPLBallFilling_of_walledTracked`**): free steps keep the invariant
  (`exists_walled_free_step_filter`).
* **The steps for pieces with the invariant** (`WalledInnermostStepTrackedAt`,
  `WalledNoCurveCaseTrackedAt`, `WalledSlabBaseTrackedAt`, named Props, the restrictions of
  `WalledInnermostStepAt`, `WalledNoCurveCaseAt`, `WalledSlabBaseAt`), and
  **`walledTrackedBlockedAt_of_innermost_steps`**: the inner induction of
  `walledBlockedAt_of_lex_steps` with the flat move, merges and hole steps keeping the invariant.
* **The planar cases** (`WalledIsolatedCapComplexTrackedAt`, `WalledInnermostPlanarTrackedAt`,
  `WalledNoCurvePlanarTrackedAt`, the restrictions of the Props of `FCT.Alexander.WalledHoleRim`),
  and **`walledTrackedBlockedAt_of_planar`**. At a disconnecting level whose caps form a merge chain
  the case choice holds (**`IsWalledPieceInput.exists_isolated_or_merge_of_isMergeChain`**: an
  isolated cap or a merge), so the planar cases without curves are needed only at the other levels
  (`WalledNoCurveHoleTrackedAt`, named Prop,
  `WalledNoCurveHoleTrackedAt.walledNoCurvePlanarTrackedAt`).
* **The localized base pieces need merge chains only at the levels**
  (**`walledSlabBaseTrackedAt_of_mergeChain`**, `walledSlabBaseTrackedAt_sheetWall`): with the
  invariant, the caps at a height off `R` form a merge chain (`isMergeChain_of_offLevel`), so the
  hypothesis of `walledSlabBaseAt_of_mergeChain` is needed only at the levels of `R`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Metric Filter Topology Function

namespace FCT.Geometry

/-! ### Reductions and rerouting -/

section Reroute

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {p : Fin 3 → ℝ} {𝓔 : Set (Set (Fin 3 → ℝ))}
  {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {δ a b : ℝ} {U W X : Set (Fin 3 → ℝ)}
  {R : Finset ℝ}

/-- **A reduction for pieces with the invariant**: as `WalledLexReduction`, with the induction
hypothesis only for pieces whose caps off the levels are pairwise disjoint. -/
def WalledTrackedLexReduction (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ a b : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) (X : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ)))
    (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  (∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
    IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
    IsWalledOffLevelDisjoint ℓ R 𝓔' →
    N'.card < N.card ∨
      (N'.card = N.card ∧ (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard) →
    ∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B

/-- **Hole step data give a reduction for pieces with the invariant**
(`exists_walled_holeMerge_step_offLevel`, `exists_walled_holeMerge_step_of_meet_offLevel`). -/
theorem WalledHoleStepData.walledTrackedLexReduction (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N)
    (h : WalledHoleStepData ℓ R X 𝓔 N) : WalledTrackedLexReduction K₀ ℓ p δ a b U W R X 𝓔 N := by
  intro ih
  have lex : ∀ N' : Finset (Set (Fin 3 → ℝ)), N' ⊆ N → ∀ 𝓔' : Set (Set (Fin 3 → ℝ)),
      (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard →
      N'.card < N.card ∨
        (N'.card = N.card ∧ (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard) :=
    fun N' hs 𝓔' hlt => by
      rcases (Finset.card_le_card hs).lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hlt⟩
  rcases h with ⟨r, hr, D, Ψ, hD, hCX, hcap, hrim, hND, E₀, hE₀, E₁, hE₁, hne, hl, h₀, h₁, h₀₁,
      hN₀₁⟩ | ⟨r, hr, D, Ψ, hD, hCX, hcap, hrim, hND, E₀, hE₀, E₁, hE₁, hne, hl, h₀, hmeet, h₀₁,
      hN₀₁⟩
  · obtain ⟨X₁, X₂, 𝓔₁, 𝓔₂, N₁, N₂, hI₁, hN₁, hQ₁, hs₁, hlt₁, hI₂, hN₂, hQ₂, hs₂, hlt₂, hglue⟩ :=
      exists_walled_holeMerge_step_offLevel hℓ hI hQ hN hr Ψ hD hCX hcap hrim hND hE₀ hE₁ hne hl
        h₀ h₁ h₀₁ hN₀₁
    exact hglue (ih _ _ _ _ hI₁ hN₁ hQ₁ (lex N₁ hs₁ 𝓔₁ hlt₁))
      (ih _ _ _ _ hI₂ hN₂ hQ₂ (lex N₂ hs₂ 𝓔₂ hlt₂))
  · obtain ⟨X₁, X₂, 𝓔₁, 𝓔₂, N₁, N₂, hI₁, hN₁, hQ₁, hs₁, hlt₁, hI₂, hN₂, hQ₂, hs₂, hlt₂, hglue⟩ :=
      exists_walled_holeMerge_step_of_meet_offLevel hℓ hI hQ hN hr Ψ hD hCX hcap hrim hND hE₀ hE₁
        hne hl h₀ hmeet h₀₁ hN₀₁
    exact hglue (ih _ _ _ _ hI₁ hN₁ hQ₁ (lex N₁ hs₁ 𝓔₁ hlt₁))
      (ih _ _ _ _ hI₂ hN₂ hQ₂ (lex N₂ hs₂ 𝓔₂ hlt₂))

open Classical in
/-- **Iterated free compressions keep the invariant.** As `exists_isPLBallFilling_of_free_curves`
(same proof), for pieces with `IsWalledOffLevelDisjoint`: the pieces of a free step have the
compression disk, at a level of `R`, and the caps on one side. -/
theorem exists_isPLBallFilling_of_free_curves_offLevel (hℓ : ℓ ≠ 0)
    (Df : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (F : Finset (Set (Fin 3 → ℝ))) :
    ∀ {H : Finset ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
      {N : Finset (Set (Fin 3 → ℝ))},
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R N →
      IsWalledOffLevelDisjoint ℓ R 𝓔 → F ⊆ N →
      (∀ C ∈ F, ∃ r ∈ R, Df C ⊆ {x | ℓ x = r} ∧
        (∃ Ψ : PLHomeo (Df C) (closedDisk 2), chartRim Ψ = C) ∧ Df C ∩ X = C) →
      (F : Set (Set (Fin 3 → ℝ))).Pairwise (Disjoint on Df) →
      (∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
        IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
      IsWalledOffLevelDisjoint ℓ R 𝓔' →
        N'.card + F.card ≤ N.card → ∃ B', IsPLBallFilling 3 X' B') →
      ∃ B, IsPLBallFilling 3 X B := by
  classical
  induction F using Finset.strongInduction with
  | H F IH =>
  intro H X 𝓔 N hI hN hQ hFN hfree hdisj ih
  rcases F.eq_empty_or_nonempty with rfl | ⟨C, hC⟩
  · exact ih H X 𝓔 N hI hN hQ (by simp)
  obtain ⟨r, hr, hDl, ⟨Ψ, hrim⟩, hDX⟩ := hfree C hC
  obtain ⟨D₁, D₂, hU, -, hI₁, hN₁, hI₂, hN₂, hglue⟩ :=
    exists_walled_free_step_filter hℓ hI hN (hFN hC) hr Ψ hDl hrim hDX
  have piece : ∀ Dj : Set (Fin 3 → ℝ), Dj ⊆ X →
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (Dj ∪ Df C) (insert (Df C) {E' | E' ∈ 𝓔 ∧ E' ⊆ Dj}) →
      IsWalledLevelData (Dj ∪ Df C) (insert (Df C) {E' | E' ∈ 𝓔 ∧ E' ⊆ Dj}) ℓ R
        ((N.erase C).filter fun C' => C' ⊆ Dj) →
      ∃ B, IsPLBallFilling 3 (Dj ∪ Df C) B := by
    intro Dj hDjX hIj hNj
    have hQj : IsWalledOffLevelDisjoint ℓ R (insert (Df C) {E' | E' ∈ 𝓔 ∧ E' ⊆ Dj}) :=
      hQ.insert_sep hr hDl Dj
    set Nj := (N.erase C).filter fun C' => C' ⊆ Dj with hNj'
    set Fj := (F.erase C).filter fun C' => C' ⊆ Dj with hFj'
    have hFj : Fj ⊂ F := (Finset.filter_subset _ _).trans_ssubset (Finset.erase_ssubset hC)
    have hmem : ∀ C' ∈ Fj, C' ∈ F ∧ C' ≠ C ∧ C' ⊆ Dj := fun C' hC' => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hC'
      exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1, h2⟩
    have hFjN : Fj ⊆ Nj := fun C' hC' => by
      obtain ⟨h1, h2, h3⟩ := hmem C' hC'
      exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨h2, hFN h1⟩, h3⟩
    -- the count of the remaining curves does not grow
    have hcard : Nj.card + F.card ≤ N.card + Fj.card := by
      have hsd : Nj \ Fj ⊆ N \ F := by
        intro c hc
        obtain ⟨hcN, hcF⟩ := Finset.mem_sdiff.1 hc
        obtain ⟨hcE, hcD⟩ := Finset.mem_filter.1 hcN
        refine Finset.mem_sdiff.2 ⟨Finset.mem_of_mem_erase hcE, fun hcF' => hcF ?_⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hcE, hcF'⟩, hcD⟩
      have h1 := Finset.card_sdiff_add_card_eq_card hFjN
      have h2 := Finset.card_sdiff_add_card_eq_card hFN
      have h3 := Finset.card_le_card hsd
      omega
    refine IH Fj hFj hIj hNj hQj hFjN (fun C' hC' => ?_)
      (hdisj.mono fun C' hC' => (hmem C' hC').1)
      fun H' X' 𝓔' N' hI' hN' hQ' hc' => ih H' X' 𝓔' N' hI' hN' hQ' (by omega)
    obtain ⟨hC'F, hC'C, hC'D⟩ := hmem C' hC'
    obtain ⟨r', hr', hDl', ⟨Ψ', hrim'⟩, hDX'⟩ := hfree C' hC'F
    refine ⟨r', hr', hDl', ⟨Ψ', hrim'⟩, Subset.antisymm ?_ fun z hz => ⟨?_, Or.inl (hC'D hz)⟩⟩
    · rintro z ⟨hz, hz' | hz'⟩
      · exact hDX'.subset ⟨hz, hDjX hz'⟩
      · exact (Set.disjoint_left.1 (hdisj hC'F hC hC'C) hz hz').elim
    · rw [← hrim'] at hz
      exact chartRim_subset Ψ' hz
  exact hglue (piece D₁ (hU ▸ subset_union_left) hI₁ hN₁)
    (piece D₂ (hU ▸ subset_union_right) hI₂ hN₂)

/-- **The rerouting step for pieces with the invariant.** As `exists_isPLBallFilling_of_reroute`
(same proof), with the induction hypothesis only for pieces with `IsWalledOffLevelDisjoint`. -/
theorem exists_isPLBallFilling_of_reroute_offLevel (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {C₀ : Set (Fin 3 → ℝ)} (hC₀ : C₀ ∈ N)
    {F : Finset (Set (Fin 3 → ℝ))} (Df : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ))
    (hfree : ∀ C ∈ F, ∃ r ∈ R, Df C ⊆ {x | ℓ x = r} ∧
      (∃ Ψ : PLHomeo (Df C) (closedDisk 2), chartRim Ψ = C) ∧ Df C ∩ X = C)
    (hpw : (F : Set (Set (Fin 3 → ℝ))).Pairwise (Disjoint on Df))
    (hdisj : ∀ C ∈ F, ∀ C' ∈ N, C' ≠ C₀ → Disjoint C C')
    (hrim : ∀ C ∈ F, ∀ E ∈ 𝓔, ∀ Ψ : PLHomeo E (closedDisk 2), C ∩ E ⊆ chartRim Ψ)
    (hcover : C₀ ⊆ ⋃₀ (F : Set (Set (Fin 3 → ℝ))) ∪
      ⋃₀ {E | E ∈ 𝓔 ∧ ∃ r, E ⊆ {x | ℓ x = r}})
    (ih : ∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
      IsWalledOffLevelDisjoint ℓ R 𝓔' →
      N'.card < N.card → ∃ B', IsPLBallFilling 3 X' B') :
    ∃ B, IsPLBallFilling 3 X B := by
  classical
  -- the free curves lie in their disks
  have hCD : ∀ C ∈ F, C ⊆ Df C := fun C hC z hz => by
    obtain ⟨-, -, -, ⟨Ψ, hrim⟩, -⟩ := hfree C hC
    rw [← hrim] at hz
    exact chartRim_subset Ψ hz
  have hN' := hN.reroute (F := F)
    (fun C hC => by
      obtain ⟨-, -, -, ⟨Ψ, hrim⟩, -⟩ := hfree C hC
      exact hrim ▸ ⟨Ψ.rimChart⟩)
    (fun C hC => by
      obtain ⟨r, hr, hDl, -, -⟩ := hfree C hC
      exact ⟨r, hr, (hCD C hC).trans hDl⟩)
    (fun C hC C' hC' hne => (hpw hC hC' hne).mono (hCD C hC) (hCD C' hC'))
    hdisj
    (fun C hC => by
      obtain ⟨-, -, -, -, hDX⟩ := hfree C hC
      exact hDX ▸ inter_subset_right)
    hrim hcover
  refine exists_isPLBallFilling_of_free_curves_offLevel hℓ Df F hI hN' hQ Finset.subset_union_right
    (fun C hC => by
      obtain ⟨r, hr, hDl, hΨ, hDX⟩ := hfree C hC
      exact ⟨r, hr, hDl, hΨ, hDX⟩) hpw
    fun H' X' 𝓔' N' hI' hN'' hQ' hc => ih H' X' 𝓔' N' hI' hN'' hQ' ?_
  have := card_reroute_le (F := F) hC₀
  omega

/-- **Rerouting around hanging caps for pieces with the invariant.** As
`exists_isPLBallFilling_of_innermost_regions` (same proof), with the induction hypothesis only for
pieces with `IsWalledOffLevelDisjoint`. -/
theorem exists_isPLBallFilling_of_innermost_regions_offLevel (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))}
    (hN : IsWalledLevelData X 𝓔 ℓ R N) {C₀ : Set (Fin 3 → ℝ)} (hC₀ : C₀ ∈ N) {r : ℝ}
    (hr : r ∈ R) {D : Set (Fin 3 → ℝ)} (ΨD : PLHomeo D (closedDisk 2)) (hD : D ⊆ {x | ℓ x = r})
    (hrimD : chartRim ΨD = C₀)
    (hinn : ∀ x ∈ D ∩ X, x ∉ C₀ → ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ x ∈ E ∧ E ⊆ D)
    (hND : ∀ C' ∈ N, C' ≠ C₀ → Disjoint C' D) {𝓡 : Set (Set (Fin 3 → ℝ))} (h𝓡f : 𝓡.Finite)
    (h𝓡U : ⋃₀ 𝓡 = D) (h𝓡d : ∀ R' ∈ 𝓡, Nonempty (PLHomeo R' (closedDisk 2)))
    (h𝓡rim : ∀ R' ∈ 𝓡, ∀ Ψ' : PLHomeo R' (closedDisk 2), chartRim Ψ' ⊆ X)
    (h𝓡pw : 𝓡.Pairwise fun R₁ R₂ => ∀ (Ψ₁ : PLHomeo R₁ (closedDisk 2))
      (Ψ₂ : PLHomeo R₂ (closedDisk 2)), R₁ ∩ R₂ ⊆ chartRim Ψ₁ ∩ chartRim Ψ₂)
    (hcap : ∀ E ∈ 𝓔, E ⊆ D → E ∈ 𝓡) (hfd : (𝓡 \ 𝓔).Pairwise Disjoint)
    (ih : ∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
      IsWalledOffLevelDisjoint ℓ R 𝓔' →
      N'.card < N.card → ∃ B', IsPLBallFilling 3 X' B') :
    ∃ B, IsPLBallFilling 3 X B := by
  classical
  have hRD : ∀ R' ∈ 𝓡, R' ⊆ D := fun R' hR' => h𝓡U ▸ subset_sUnion_of_mem hR'
  have hRl : ∀ R' ∈ 𝓡, R' ⊆ {x | ℓ x = r} := fun R' hR' => (hRD R' hR').trans hD
  have hC₀D : C₀ ⊆ D := hrimD ▸ chartRim_subset ΨD
  have hC₀X : C₀ ⊆ X := hN.subset C₀ hC₀
  -- a chart and the rim of each region
  set ch : ∀ R' ∈ 𝓡, PLHomeo R' (closedDisk 2) := fun R' hR' => Classical.choice (h𝓡d R' hR')
    with hch
  set rimOf : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun R' =>
    if h : R' ∈ 𝓡 then chartRim (ch R' h) else ∅ with hrimOf
  have hrimOf : ∀ R' (h : R' ∈ 𝓡), rimOf R' = chartRim (ch R' h) := fun R' h => by
    simp only [hrimOf, h, ↓reduceDIte]
  -- the free regions are free
  have hfree : ∀ R' ∈ 𝓡 \ 𝓔, R' ∩ X = rimOf R' := by
    rintro R' ⟨hR', hR'E⟩
    rw [hrimOf R' hR']
    refine Subset.antisymm (fun z ⟨hzR, hzX⟩ => ?_) fun z hz =>
      ⟨chartRim_subset _ hz, h𝓡rim R' hR' _ hz⟩
    by_contra hzr
    by_cases hzC : z ∈ C₀
    · obtain ⟨ε, hε, hb⟩ := exists_ball_inter_level_subset hℓ (ch R' hR') (hRl R' hR') hzR hzr
      exact notMem_chartRim_of_ball_inter_level_subset hℓ ΨD hD (hRD R' hR' hzR) hε
        (hb.trans (hRD R' hR')) (hrimD ▸ hzC)
    · obtain ⟨E, hE, -, hzE, hED⟩ := hinn z ⟨hRD R' hR' hzR, hzX⟩ hzC
      obtain ⟨ΨE⟩ := hI.caps.disk E hE
      have hne : E ≠ R' := fun h => hR'E (h ▸ hE)
      exact hzr (h𝓡pw (hcap E hE hED) hR' hne ΨE (ch R' hR') ⟨hzE, hzR⟩).2
  have hrimsub : ∀ R' ∈ 𝓡, rimOf R' ⊆ R' := fun R' hR' => by
    rw [hrimOf R' hR']
    exact chartRim_subset _
  have hrimne : ∀ R' ∈ 𝓡, (rimOf R').Nonempty := fun R' hR' => by
    rw [hrimOf R' hR']
    exact chartRim_nonempty _
  -- distinct free regions have distinct rims
  have hinj : ∀ R₁ ∈ 𝓡 \ 𝓔, ∀ R₂ ∈ 𝓡 \ 𝓔, rimOf R₁ = rimOf R₂ → R₁ = R₂ := by
    intro R₁ h₁ R₂ h₂ he
    by_contra hne
    obtain ⟨z, hz⟩ := hrimne R₁ h₁.1
    exact Set.disjoint_left.1 (hfd h₁ h₂ hne) (hrimsub R₁ h₁.1 hz)
      (hrimsub R₂ h₂.1 (he ▸ hz))
  -- the rerouting curves and their disks
  set F : Finset (Set (Fin 3 → ℝ)) := (h𝓡f.sdiff (t := 𝓔)).toFinset.image rimOf with hF
  set Df : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun C =>
    if h : ∃ R' ∈ 𝓡 \ 𝓔, rimOf R' = C then h.choose else ∅ with hDf
  have hDfeq : ∀ R' ∈ 𝓡 \ 𝓔, Df (rimOf R') = R' := fun R' hR' => by
    have h : ∃ R'' ∈ 𝓡 \ 𝓔, rimOf R'' = rimOf R' := ⟨R', hR', rfl⟩
    simp only [hDf, h, ↓reduceDIte]
    exact hinj _ h.choose_spec.1 R' hR' h.choose_spec.2
  have hFmem : ∀ C ∈ F, ∃ R' ∈ 𝓡 \ 𝓔, rimOf R' = C := fun C hC => by
    obtain ⟨R', hR', rfl⟩ := Finset.mem_image.1 hC
    exact ⟨R', (Set.Finite.mem_toFinset _).1 hR', rfl⟩
  have hmemF : ∀ R' ∈ 𝓡 \ 𝓔, rimOf R' ∈ F := fun R' hR' =>
    Finset.mem_image.2 ⟨R', (Set.Finite.mem_toFinset _).2 hR', rfl⟩
  refine exists_isPLBallFilling_of_reroute_offLevel hℓ hI hQ hN hC₀ (F := F) Df ?_ ?_ ?_ ?_ ?_ ih
  · -- the disks are free
    intro C hC
    obtain ⟨R', hR', rfl⟩ := hFmem C hC
    rw [hDfeq R' hR']
    exact ⟨r, hr, hRl R' hR'.1, ⟨ch R' hR'.1, (hrimOf R' hR'.1).symm⟩, hfree R' hR'⟩
  · -- pairwise disjoint disks
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨R₁, hR₁, rfl⟩ := hFmem C₁ hC₁
    obtain ⟨R₂, hR₂, rfl⟩ := hFmem C₂ hC₂
    change Disjoint (Df (rimOf R₁)) (Df (rimOf R₂))
    rw [hDfeq R₁ hR₁, hDfeq R₂ hR₂]
    exact hfd hR₁ hR₂ fun h => hne (h ▸ rfl)
  · -- the curves miss the other curves
    intro C hC C' hC' hne
    obtain ⟨R', hR', rfl⟩ := hFmem C hC
    exact ((hND C' hC' hne).mono_right ((hrimsub R' hR'.1).trans (hRD R' hR'.1))).symm
  · -- the curves meet the caps only in their rims
    intro C hC E hE Ψ z ⟨hzC, hzE⟩
    obtain ⟨R', hR', rfl⟩ := hFmem C hC
    have hzR := hrimsub R' hR'.1 hzC
    by_cases hED : E ⊆ D
    · have hne : E ≠ R' := fun h => hR'.2 (h ▸ hE)
      exact (h𝓡pw (hcap E hE hED) hR'.1 hne Ψ (ch R' hR'.1) ⟨hzE, hzR⟩).1
    by_cases hzC₀ : z ∈ C₀
    · exact hN.rim C₀ hC₀ E hE Ψ ⟨hzC₀, hzE⟩
    · have hzX : z ∈ X := by
        rw [hrimOf R' hR'.1] at hzC
        exact h𝓡rim R' hR'.1 _ hzC
      obtain ⟨E'', hE'', -, hzE'', hE''D⟩ := hinn z ⟨hRD R' hR'.1 hzR, hzX⟩ hzC₀
      obtain ⟨Ψ''⟩ := hI.caps.disk E'' hE''
      have hne : E ≠ E'' := fun h => hED (h ▸ hE''D)
      exact (hI.caps.touch hE hE'' hne Ψ Ψ'' ⟨hzE, hzE''⟩).1
  · -- the curves and the caps cover `C₀`
    intro z hz
    obtain ⟨R', hR', hzR⟩ := mem_sUnion.1 (h𝓡U ▸ hC₀D hz : z ∈ ⋃₀ 𝓡)
    by_cases hR'E : R' ∈ 𝓔
    · exact Or.inr (mem_sUnion.2 ⟨R', ⟨hR'E, r, hRl R' hR'⟩, hzR⟩)
    · have h' : R' ∈ 𝓡 \ 𝓔 := ⟨hR', hR'E⟩
      refine Or.inl (mem_sUnion.2 ⟨rimOf R', Finset.mem_coe.2 (hmemF R' h'), ?_⟩)
      rw [← hfree R' h']
      exact ⟨hzR, hC₀X hz⟩

end Reroute

/-! ### The outer induction -/

section Outer

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- **The blocked walled pieces with the invariant** (named Prop): as `WalledBlockedAt`, for the
walled pieces whose caps off the levels are pairwise disjoint, given the induction hypothesis for
such pieces (same slab, box, wall and levels) with fewer curves. -/
def WalledTrackedBlockedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → IsWalledOffLevelDisjoint ℓ R 𝓔 →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    (∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
      IsWalledOffLevelDisjoint ℓ R 𝓔' → N'.card < N.card → ∃ B', IsPLBallFilling 3 X' B') →
    ∃ B, IsPLBallFilling 3 X B

/-- The blocked walled pieces with the invariant bound balls once Alexander's theorem holds. -/
theorem walledTrackedBlockedAt_of_ballFilling (hB : BallFilling 3) :
    WalledTrackedBlockedAt K₀ ℓ p δ U W R :=
  fun _ _ _ _ _ _ hI _ _ _ _ => hB hI.sphere

/-- A free step drops the number of curves. -/
theorem card_filter_erase_lt {N : Finset (Set (Fin 3 → ℝ))} {C : Set (Fin 3 → ℝ)} (hC : C ∈ N)
    (f : Set (Fin 3 → ℝ) → Prop) [DecidablePred f] : ((N.erase C).filter f).card < N.card :=
  (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem hC)

/-- **The walled induction keeping the invariant.** As `exists_isPLBallFilling_of_walled`: strong
induction on the number of curves, the free steps keeping the invariant
(`exists_walled_free_step_filter`, `IsWalledOffLevelDisjoint.insert_sep`). -/
theorem exists_isPLBallFilling_of_walledTracked (hℓ : ℓ ≠ 0)
    (hbl : WalledTrackedBlockedAt K₀ ℓ p δ U W R)
    {N : Finset (Set (Fin 3 → ℝ))} (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R N) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔) :
    ∃ B, IsPLBallFilling 3 X B := by
  classical
  suffices h : ∀ n, ∀ H X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), N.card = n →
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R N →
      IsWalledOffLevelDisjoint ℓ R 𝓔 → ∃ B, IsPLBallFilling 3 X B from h _ H X 𝓔 N rfl hI hN hQ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H X 𝓔 N hn hI hN hQ
  have ih' : ∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
      IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
      IsWalledOffLevelDisjoint ℓ R 𝓔' → N'.card < N.card → ∃ B', IsPLBallFilling 3 X' B' :=
    fun H' X' 𝓔' N' hI' hN' hQ' hlt => ih _ (hn ▸ hlt) H' X' 𝓔' N' rfl hI' hN' hQ'
  by_cases hfree : ∃ C ∈ N, ∃ r ∈ R, ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} ∧ chartRim Ψ = C ∧ E ∩ X = C
  · obtain ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩ := hfree
    obtain ⟨D₁, D₂, -, -, hI₁, hN₁, hI₂, hN₂, hglue⟩ :=
      exists_walled_free_step_filter hℓ hI hN hC hr Ψ hE hrim hEX
    exact hglue (ih' _ _ _ _ hI₁ hN₁ (hQ.insert_sep hr hE D₁) (card_filter_erase_lt hC _))
      (ih' _ _ _ _ hI₂ hN₂ (hQ.insert_sep hr hE D₂) (card_filter_erase_lt hC _))
  · exact hbl H a b X 𝓔 N hI hN hQ (fun C hC r hr E Ψ hE hrim hEX =>
      hfree ⟨C, hC, r, hr, E, Ψ, hE, hrim, hEX⟩) ih'

end Outer

/-! ### The inner induction -/

section Inner

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b : ℝ} {H : Finset ℝ} {U W X : Set (Fin 3 → ℝ)} {R : Finset ℝ}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}

/-- **The case analysis at innermost disks for pieces with the invariant** (named Prop): the
restriction of `WalledInnermostStepAt` to walled pieces whose caps off the levels are pairwise
disjoint. -/
def WalledInnermostStepTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → IsWalledOffLevelDisjoint ℓ R 𝓔 → N.Nonempty →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    WalledRegionData ℓ R X 𝓔 N ∨ WalledInnermostCaseData ℓ H R X 𝓔 N

/-- **The cases for pieces without curves with the invariant** (named Prop): the restriction of
`WalledNoCurveCaseAt`. -/
def WalledNoCurveCaseTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    IsWalledOffLevelDisjoint ℓ R 𝓔 →
    (∃ r ∈ R, ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    WalledIsolatedCapData ℓ R X 𝓔 ∅ ∨ WalledMergeData ℓ H R X 𝓔 ∅ ∨ WalledHoleStepData ℓ R X 𝓔 ∅

/-- **The localized base pieces with the invariant** (named Prop): the restriction of
`WalledSlabBaseAt`. -/
def WalledSlabBaseTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    IsWalledOffLevelDisjoint ℓ R 𝓔 →
    (∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    ((∀ r ∈ R, X ⊆ {x | ℓ x ≤ r}) ∨ (∀ r ∈ R, X ⊆ {x | r ≤ ℓ x}) ∨
      ∃ r₁ ∈ R, ∃ r₂ ∈ R, X ⊆ {x | r₁ ≤ ℓ x ∧ ℓ x ≤ r₂} ∧ ∀ r ∈ R, r ≤ r₁ ∨ r₂ ≤ r) →
    ∃ B, IsPLBallFilling 3 X B

theorem WalledInnermostStepAt.tracked (h : WalledInnermostStepAt K₀ ℓ p δ U W R) :
    WalledInnermostStepTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 N hI hN _ hne hblk => h H a b X 𝓔 N hI hN hne hblk

theorem WalledNoCurveCaseAt.tracked (h : WalledNoCurveCaseAt K₀ ℓ p δ U W R) :
    WalledNoCurveCaseTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI hN _ hc => h H a b X 𝓔 hI hN hc

theorem WalledSlabBaseAt.tracked (h : WalledSlabBaseAt K₀ ℓ p δ U W R) :
    WalledSlabBaseTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI hN _ hc hloc => h H a b X 𝓔 hI hN hc hloc

/-- **The cases inside an innermost disk give steps keeping the invariant**: as
`WalledInnermostCaseData.steps`, with the hole steps as a reduction for pieces with the invariant
(`WalledHoleStepData.walledTrackedLexReduction`). -/
theorem WalledInnermostCaseData.trackedSteps (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hQ : IsWalledOffLevelDisjoint ℓ R 𝓔)
    (hN : IsWalledLevelData X 𝓔 ℓ R N) (h : WalledInnermostCaseData ℓ H R X 𝓔 N) :
    WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 N ∨
      WalledTrackedLexReduction K₀ ℓ p δ a b U W R X 𝓔 N := by
  obtain ⟨C₀, -, r, hr, D₀, Ψ₀, hD₀, -, hND, hcase⟩ := h
  have hmiss : ∀ T ⊆ D₀, Disjoint C₀ T → ∀ C ∈ N, Disjoint C T := fun T hT h₀ C hC => by
    by_cases hC₀ : C = C₀
    · exact hC₀ ▸ h₀
    · exact (hND C hC hC₀).mono_right hT
  rcases hcase with ⟨E, hE, hED, hC₀E, hiso, K, hKf, hXK, η, hη, hKv, hKl⟩ |
    ⟨E₁, E₂, hED, hm, hC₀m⟩ |
    ⟨D, Ψ, hDD, hC₀D, hCX, hcap, hrim, E₀, hE₀, E₁, hE₁, hne, hl, hE₁D, h₀, h₁, h₀₁, hC₀₁⟩
  · exact Or.inl (walledFlatMoveData_of_isolated hI hN hE hr (hED.trans hD₀) hiso
      (hmiss E hED hC₀E) hKf hXK hη hKv hKl)
  · exact Or.inr (Or.inl ⟨E₁, E₂, r, hr, hED.trans hD₀, hm,
      hmiss _ (inter_subset_left.trans (subset_union_left.trans hED)) hC₀m⟩)
  · have hND' := hmiss D hDD hC₀D
    have hN₀₁ := hmiss _ (inter_subset_right.trans hE₁D) hC₀₁
    refine Or.inr (Or.inr (WalledHoleStepData.walledTrackedLexReduction hℓ hI hQ hN ?_))
    rcases h₁ with h₁ | hmeet
    · exact Or.inl ⟨r, hr, D, Ψ, hDD.trans hD₀, hCX, hcap, hrim, hND', E₀, hE₀, E₁, hE₁, hne,
        hl, h₀, h₁, h₀₁, hN₀₁⟩
    · exact Or.inr ⟨r, hr, D, Ψ, hDD.trans hD₀, hCX, hcap, hrim, hND', E₀, hE₀, E₁, hE₁, hne,
        hl, h₀, hmeet, h₀₁, hN₀₁⟩

/-- **The inner induction for pieces without curves keeping the invariant.** As
`exists_isPLBallFilling_of_walled_noCurve_lexSteps`: strong induction on the number of caps at the
levels of `R`; the flat move adds a cap missing all caps
(`exists_walled_flatMove_of_side_offLevel`), merges are at a level of `R`
(`IsWalledOffLevelDisjoint.mergeCaps`), and hole steps are reductions for pieces with the
invariant. -/
theorem exists_isPLBallFilling_of_walledTracked_noCurve_steps (hℓ : ℓ ≠ 0)
    (hK₀f : K₀.faces.Finite) (hnc : WalledNoCurveCaseTrackedAt K₀ ℓ p δ U W R)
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
  rcases hnc H' a b X' 𝓔' hI' hN' hQ' hc with hiso | hmerge | hhole
  · -- the flat move of an isolated cap
    obtain ⟨E, hE, r, hr, hEl, ℓ', hℓ', hside, K, hKf, hXK, η, hη, hKv, hKl⟩ :=
      hiso.walledFlatMoveData hI' hN'
    obtain ⟨r', X'', 𝓔'', N'', -, -, -, -, hI'', hN'', hQ'', hsub, hlt, hglue⟩ :=
      exists_walled_flatMove_of_side_offLevel hℓ hK₀f hI' hQ' hN' hE hr hEl hℓ' hside hKf hXK
        hη hKv hKl
    rw [Finset.subset_empty] at hsub
    subst hsub
    exact hglue (ihl _ _ _ _ hI'' hN'' hQ'' (Or.inr ⟨rfl, hlt⟩))
  · -- merging two caps along an arc
    obtain ⟨E₁, E₂, r, hr, hl, hmg, hd⟩ := hmerge
    exact ihl _ _ _ _ (hI'.merge hℓ hmg) (hmg.isWalledLevelData hℓ hN' hd) (hQ'.mergeCaps hr hl)
      (Or.inr ⟨rfl, ncard_levelsCaps_mergeCaps_lt hI'.caps.finite hmg.mem_left hmg.mem_right
        hmg.ne hr hl⟩)
  · -- a hole step
    exact hhole.walledTrackedLexReduction hℓ hI' hQ' hN' ihl

/-- **The blocked walled pieces with the invariant from the case analyses.** As
`walledBlockedAt_of_innermost_steps`: pieces without curves go to
`exists_isPLBallFilling_of_walledTracked_noCurve_steps`; for pieces with curves, strong induction on
the caps at the levels of `R` among pieces with as many curves, every step keeping the invariant
(free steps by `exists_walled_free_step_filter`, rerouting by
`exists_isPLBallFilling_of_innermost_regions_offLevel`, the flat move by
`exists_walled_flatMove_of_side_offLevel`, merges at a level of `R`, hole steps by
`WalledInnermostCaseData.trackedSteps`). -/
theorem walledTrackedBlockedAt_of_innermost_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hstep : WalledInnermostStepTrackedAt K₀ ℓ p δ U W R)
    (hnc : WalledNoCurveCaseTrackedAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseTrackedAt K₀ ℓ p δ U W R) :
    WalledTrackedBlockedAt K₀ ℓ p δ U W R := by
  classical
  intro H a b X 𝓔 N hI hN hQ _ ih
  rcases N.eq_empty_or_nonempty with rfl | hNne
  · exact exists_isPLBallFilling_of_walledTracked_noCurve_steps hℓ hK₀f hnc hbase hI hN hQ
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
  rcases hstep H' a b X' 𝓔' N' hI' hN' hQ' hN'ne hblk with hreg | hcase
  · -- rerouting around the regions of an innermost disk
    obtain ⟨C₀, hC₀, r, hr, D, ΨD, hD, hrimD, hinn, hND, 𝓡, h𝓡f, h𝓡U, h𝓡d, h𝓡rim, h𝓡pw,
      hcap, hfd⟩ := hreg
    exact exists_isPLBallFilling_of_innermost_regions_offLevel hℓ hI' hQ' hN' hC₀ hr ΨD hD hrimD
      hinn hND h𝓡f h𝓡U h𝓡d h𝓡rim h𝓡pw hcap hfd ihc
  rcases hcase.trackedSteps hℓ hI' hQ' hN' with hmove | hmerge | hlex
  · -- the flat move of a one-sided cap
    obtain ⟨E, hE, r, hr, hEl, ℓ', hℓ', hside, K, hKf, hXK, η, hη, hKv, hKl⟩ := hmove
    obtain ⟨r', X'', 𝓔'', N'', -, -, -, -, hI'', hN'', hQ'', hsub, hlt, hglue⟩ :=
      exists_walled_flatMove_of_side_offLevel hℓ hK₀f hI' hQ' hN' hE hr hEl hℓ' hside hKf hXK
        hη hKv hKl
    refine hglue (ihl _ _ _ _ hI'' hN'' hQ'' ?_)
    rcases (Finset.card_le_card hsub).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hlt⟩
  · -- merging two caps along an arc
    obtain ⟨E₁, E₂, r, hr, hl, hmg, hd⟩ := hmerge
    exact ihl _ _ _ _ (hI'.merge hℓ hmg) (hmg.isWalledLevelData hℓ hN' hd) (hQ'.mergeCaps hr hl)
      (Or.inr ⟨rfl, ncard_levelsCaps_mergeCaps_lt hI'.caps.finite hmg.mem_left hmg.mem_right
        hmg.ne hr hl⟩)
  · exact hlex ihl

end Inner

/-! ### The planar cases for pieces with the invariant -/

section Planar

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **The complexes of the flat moves for pieces with the invariant** (named Prop): the
restriction of `WalledIsolatedCapComplexAt`. -/
def WalledIsolatedCapComplexTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → IsWalledOffLevelDisjoint ℓ R 𝓔 → ∀ E ∈ 𝓔, ∀ r ∈ R,
    E ⊆ {x | ℓ x = r} → (∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') →
    (∀ C ∈ N, Disjoint C E) →
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧ X ⊆ K.space ∪ ⋃₀ 𝓔 ∧
      ∃ η : ℝ, 0 < η ∧ (∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E) ∧
        ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x

/-- **The planar cases at an innermost disk for pieces with the invariant** (named Prop): the
restriction of `WalledInnermostPlanarAt`. -/
def WalledInnermostPlanarTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → IsWalledOffLevelDisjoint ℓ R 𝓔 → N.Nonempty →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    WalledRegionData ℓ R X 𝓔 N ∨
      ∃ C₀ ∈ N, ∃ r ∈ R, ∃ (D₀ : Set (Fin 3 → ℝ)) (Ψ₀ : PLHomeo D₀ (closedDisk 2)),
        D₀ ⊆ {x | ℓ x = r} ∧ chartRim Ψ₀ = C₀ ∧ (∀ C ∈ N, C ≠ C₀ → Disjoint C D₀) ∧
        ((∃ E ∈ 𝓔, E ⊆ D₀ ∧ Disjoint C₀ E ∧
            ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') ∨
          (∃ E₁ E₂ : Set (Fin 3 → ℝ), E₁ ∪ E₂ ⊆ D₀ ∧ IsCapMerge ℓ H X 𝓔 E₁ E₂ ∧
            Disjoint C₀ (E₁ ∩ E₂)) ∨
          ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ D₀ ∧ Disjoint C₀ D ∧
            chartRim Ψ ⊆ X ∧ D ∩ X ⊆ chartRim Ψ ∧
            ∃ E₀ ∈ 𝓔, ∃ E₁ ∈ 𝓔, E₀ ≠ E₁ ∧ E₀ ∪ E₁ ⊆ {x | ℓ x = r} ∧ E₁ ⊆ D₀ ∧
              IsMergeContact D E₀ ∧ (IsMergeContact D E₁ ∨ ∃ z ∈ E₀ ∩ E₁, z ∉ D) ∧
              IsMergeContact (D ∪ E₀) E₁ ∧ Disjoint C₀ (E₀ ∩ E₁))

/-- **The planar cases for pieces without curves with the invariant** (named Prop): the
restriction of `WalledNoCurvePlanarAt`. -/
def WalledNoCurvePlanarTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    IsWalledOffLevelDisjoint ℓ R 𝓔 →
    (∃ r ∈ R, ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
    (∃ E ∈ 𝓔, ∃ r ∈ R, E ⊆ {x | ℓ x = r} ∧
      ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') ∨
      WalledMergeData ℓ H R X 𝓔 ∅ ∨
      ∃ r ∈ R, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ {x | ℓ x = r} ∧
        chartRim Ψ ⊆ X ∧ D ∩ X ⊆ chartRim Ψ ∧
        ∃ E₀ ∈ 𝓔, ∃ E₁ ∈ 𝓔, E₀ ≠ E₁ ∧ E₀ ∪ E₁ ⊆ {x | ℓ x = r} ∧ IsMergeContact D E₀ ∧
          (IsMergeContact D E₁ ∨ ∃ z ∈ E₀ ∩ E₁, z ∉ D) ∧ IsMergeContact (D ∪ E₀) E₁

theorem WalledIsolatedCapComplexAt.tracked (h : WalledIsolatedCapComplexAt K₀ ℓ p δ U W R) :
    WalledIsolatedCapComplexTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 N hI hN _ => h H a b X 𝓔 N hI hN

theorem WalledInnermostPlanarAt.tracked (h : WalledInnermostPlanarAt K₀ ℓ p δ U W R) :
    WalledInnermostPlanarTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 N hI hN _ hne hblk => h H a b X 𝓔 N hI hN hne hblk

theorem WalledNoCurvePlanarAt.tracked (h : WalledNoCurvePlanarAt K₀ ℓ p δ U W R) :
    WalledNoCurvePlanarTrackedAt K₀ ℓ p δ U W R :=
  fun H a b X 𝓔 hI hN _ hc => h H a b X 𝓔 hI hN hc

/-- **The planar case choice at a level whose caps form a merge chain.** Let a level `r ∈ R`
disconnect a walled piece without curves off its caps at `r`. Then there are caps at `r` (a PL
sphere is connected), and if they form a merge chain, either they are pairwise disjoint, so each of
them misses the others (the first case of `WalledNoCurvePlanarAt`), or two of them merge along an
arc (merge data). So the hole case of `WalledNoCurvePlanarAt` is needed only at levels whose caps
are no merge chain. -/
theorem IsWalledPieceInput.exists_isolated_or_merge_of_isMergeChain {H : Finset ℝ} {a b : ℝ}
    {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {r : ℝ} (hr : r ∈ R)
    (hc : ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}))
    (hmc : IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}) :
    (∃ E ∈ 𝓔, ∃ r ∈ R, E ⊆ {x | ℓ x = r} ∧
      ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') ∨
      WalledMergeData ℓ H R X 𝓔 ∅ := by
  obtain ⟨φ⟩ := hI.sphere
  -- there is a cap at `r`
  obtain ⟨E₀, hE₀⟩ : ({E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} : Set (Set (Fin 3 → ℝ))).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, sUnion_empty, sdiff_empty] at hc
    exact hc φ.isPreconnected_of_diskBoundary_three
  generalize h𝓕 : ({E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} : Set (Set (Fin 3 → ℝ))) = 𝓕 at hmc hE₀
  have hmem : ∀ E ∈ 𝓕, E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r} := fun E hE => by
    rw [← h𝓕] at hE
    exact hE
  have hmem' : ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = r} → E ∈ 𝓕 := fun E hE hEr => by
    rw [← h𝓕]
    exact ⟨hE, hEr⟩
  cases hmc with
  | disjoint _ hd =>
    obtain ⟨hE₀𝓔, hE₀r⟩ := hmem E₀ hE₀
    exact Or.inl ⟨E₀, hE₀𝓔, r, hr, hE₀r, fun E' hE' hne hE'r =>
      hd hE₀ (hmem' E' hE' hE'r) hne.symm⟩
  | merge hm _ =>
    obtain ⟨h₁, hr₁⟩ := hmem _ hm.mem_left
    obtain ⟨h₂, hr₂⟩ := hmem _ hm.mem_right
    exact Or.inr ⟨_, _, r, hr, union_subset hr₁ hr₂,
      ⟨hI.caps, h₁, h₂, hm.ne, hm.preconnected, hm.nontrivial, hm.ne_left, hm.ne_right⟩,
      fun C hC => absurd hC (Finset.notMem_empty C)⟩

/-- **The planar cases off merge chains** (named Prop): `WalledNoCurvePlanarTrackedAt` asked only at
a level of `R` that disconnects the piece off its caps and whose caps form no merge chain. -/
def WalledNoCurveHoleTrackedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R ∅ →
    IsWalledOffLevelDisjoint ℓ R 𝓔 → ∀ r ∈ R,
    ¬ IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}) →
    ¬ IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}} →
    (∃ E ∈ 𝓔, ∃ r ∈ R, E ⊆ {x | ℓ x = r} ∧
      ∀ E' ∈ 𝓔, E' ≠ E → E' ⊆ {x | ℓ x = r} → Disjoint E E') ∨
      WalledMergeData ℓ H R X 𝓔 ∅ ∨
      ∃ r ∈ R, ∃ (D : Set (Fin 3 → ℝ)) (Ψ : PLHomeo D (closedDisk 2)), D ⊆ {x | ℓ x = r} ∧
        chartRim Ψ ⊆ X ∧ D ∩ X ⊆ chartRim Ψ ∧
        ∃ E₀ ∈ 𝓔, ∃ E₁ ∈ 𝓔, E₀ ≠ E₁ ∧ E₀ ∪ E₁ ⊆ {x | ℓ x = r} ∧ IsMergeContact D E₀ ∧
          (IsMergeContact D E₁ ∨ ∃ z ∈ E₀ ∩ E₁, z ∉ D) ∧ IsMergeContact (D ∪ E₀) E₁

/-- **The planar cases for pieces without curves from the cases off merge chains**
(`IsWalledPieceInput.exists_isolated_or_merge_of_isMergeChain` at a level whose caps form a merge
chain). -/
theorem WalledNoCurveHoleTrackedAt.walledNoCurvePlanarTrackedAt
    (h : WalledNoCurveHoleTrackedAt K₀ ℓ p δ U W R) :
    WalledNoCurvePlanarTrackedAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 hI hN hQ ⟨r, hr, hc⟩
  by_cases hmc : IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}}
  · exact (hI.exists_isolated_or_merge_of_isMergeChain hr hc hmc).imp_right Or.inl
  · exact h H a b X 𝓔 hI hN hQ r hr hc hmc

/-- **The planar cases at an innermost disk give the case analysis** for pieces with the
invariant, as `WalledInnermostPlanarAt.walledInnermostStepAt`. -/
theorem WalledInnermostPlanarTrackedAt.walledInnermostStepTrackedAt (hℓ : ℓ ≠ 0)
    (hK : WalledIsolatedCapComplexTrackedAt K₀ ℓ p δ U W R)
    (h : WalledInnermostPlanarTrackedAt K₀ ℓ p δ U W R) :
    WalledInnermostStepTrackedAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 N hI hN hQ hne hblk
  rcases h H a b X 𝓔 N hI hN hQ hne hblk with hreg |
    ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, hcase⟩
  · exact Or.inl hreg
  refine Or.inr ⟨C₀, hC₀, r, hr, D₀, Ψ₀, hD₀, hrim₀, hND, ?_⟩
  rcases hcase with ⟨E, hE, hED, hC₀E, hiso⟩ | hmerge |
    ⟨D, Ψ, hDD, hC₀D, hCX, hDX, E₀, hE₀, E₁, hE₁, hne', hl, hE₁D, h₀, h₁, h₀₁, hC₀₁⟩
  · have hNE : ∀ C ∈ N, Disjoint C E := fun C hC => by
      by_cases hCC : C = C₀
      · exact hCC ▸ hC₀E
      · exact (hND C hC hCC).mono_right hED
    exact Or.inl ⟨E, hE, hED, hC₀E, hiso,
      hK H a b X 𝓔 N hI hN hQ E hE r hr (hED.trans hD₀) hiso hNE⟩
  · exact Or.inr (Or.inl hmerge)
  · obtain ⟨hcap, hrim⟩ := hI.caps.hole_of_inter_subset hℓ Ψ (hDD.trans hD₀) hDX
    refine Or.inr (Or.inr ⟨D, Ψ, hDD, hC₀D, hCX, hcap, hrim, E₀, hE₀, E₁, hE₁, hne', hl, hE₁D,
      h₀, h₁, h₀₁, ?_⟩)
    rw [union_inter_distrib_right]
    exact (hC₀D.mono_right inter_subset_left).union_right hC₀₁

/-- **The planar cases for pieces without curves give their cases** for pieces with the invariant,
as `WalledNoCurvePlanarAt.walledNoCurveCaseAt`. -/
theorem WalledNoCurvePlanarTrackedAt.walledNoCurveCaseTrackedAt (hℓ : ℓ ≠ 0)
    (hK : WalledIsolatedCapComplexTrackedAt K₀ ℓ p δ U W R)
    (h : WalledNoCurvePlanarTrackedAt K₀ ℓ p δ U W R) :
    WalledNoCurveCaseTrackedAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 hI hN hQ hc
  rcases h H a b X 𝓔 hI hN hQ hc with ⟨E, hE, r, hr, hEl, hiso⟩ | hmerge |
    ⟨r, hr, D, Ψ, hD, hCX, hDX, E₀, hE₀, E₁, hE₁, hne, hl, h₀, h₁, h₀₁⟩
  · have hNE : ∀ C ∈ (∅ : Finset (Set (Fin 3 → ℝ))), Disjoint C E := fun C hC =>
      absurd hC (Finset.notMem_empty C)
    exact Or.inl ⟨E, hE, r, hr, hEl, hiso, hNE, hK H a b X 𝓔 ∅ hI hN hQ E hE r hr hEl hiso hNE⟩
  · exact Or.inr (Or.inl hmerge)
  · exact Or.inr (Or.inr (walledHoleStepData_of_inter_subset hℓ hI.caps hr Ψ hD hCX hDX
      (fun C hC => absurd hC (Finset.notMem_empty C)) hE₀ hE₁ hne hl h₀ h₁ h₀₁
      (fun C hC => absurd hC (Finset.notMem_empty C))))

/-- **The blocked walled pieces with the invariant from the planar cases**, the complexes of the
flat moves and the localized base pieces (`walledTrackedBlockedAt_of_innermost_steps`). -/
theorem walledTrackedBlockedAt_of_planar (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK : WalledIsolatedCapComplexTrackedAt K₀ ℓ p δ U W R)
    (hstep : WalledInnermostPlanarTrackedAt K₀ ℓ p δ U W R)
    (hnc : WalledNoCurvePlanarTrackedAt K₀ ℓ p δ U W R)
    (hbase : WalledSlabBaseTrackedAt K₀ ℓ p δ U W R) : WalledTrackedBlockedAt K₀ ℓ p δ U W R :=
  walledTrackedBlockedAt_of_innermost_steps hℓ hK₀f (hstep.walledInnermostStepTrackedAt hℓ hK)
    (hnc.walledNoCurveCaseTrackedAt hℓ hK) hbase

end Planar

/-! ### The localized base pieces need merge chains only at the levels -/

section Base

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **The localized base pieces with the invariant, from merge chains at the levels.** As
`walledSlabBaseAt_of_mergeChain`, for pieces with the invariant: the caps at a height off `R` are
pairwise disjoint (`isMergeChain_of_offLevel`), so merge chains are asked for only at the levels of
`R`. -/
theorem walledSlabBaseTrackedAt_of_mergeChain (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hW : ∀ x ∈ W, x ∈ K₀.space ∨ ((∃ r ∈ R, r ≤ ℓ x) ∧ ∃ r ∈ R, ℓ x ≤ r))
    (hlo : ∃ r ∈ R, r < ℓ p) (hhi : ∃ r ∈ R, ℓ p < r)
    (hch : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ W R X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ R ∅ → IsWalledOffLevelDisjoint ℓ R 𝓔 →
      (∀ r ∈ R, IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ r ∈ R, IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})
    (hcx : WalledSlabComplexAt ℓ W R) : WalledSlabBaseTrackedAt K₀ ℓ p δ univ W R := by
  intro H a b X 𝓔 hI hN hQ hc hloc
  have hmc : IsMergeChain ℓ H X 𝓔 := isMergeChain_of_levels hℓ hI.caps fun t _ => by
    by_cases ht : t ∈ R
    · exact hch H a b X 𝓔 hI hN hQ hc t ht
    · exact isMergeChain_of_offLevel hI.caps hQ ht
  rcases hloc with h | h | ⟨r₁, hr₁, r₂, hr₂, hX, hR⟩
  · obtain ⟨r₀, hr₀, hpr⟩ := hlo
    exact hI.exists_isPLBallFilling_of_below hℓ hK₀f hK₀ hN hmc
      (fun x hx => (hW x hx).imp_right fun h => h.1) hr₀ hpr h
  · obtain ⟨r₀, hr₀, hpr⟩ := hhi
    exact hI.exists_isPLBallFilling_of_above hℓ hK₀f hK₀ hN hmc
      (fun x hx => (hW x hx).imp_right fun h => h.2) hr₀ hpr h
  · obtain ⟨φ⟩ := hI.sphere
    obtain ⟨x, hx⟩ := φ.nonempty_of_diskBoundary_three
    have hxr := Set.mem_ofPred_eq.mp (hX hx)
    rcases (hxr.1.trans hxr.2).lt_or_eq with hlt | heq
    · obtain ⟨K, hKf, hv, hKl, hWK⟩ := hcx r₁ hr₁ r₂ hr₂ hlt hR
      exact hI.exists_isPLBallFilling_of_inner hℓ hN hmc hr₁ hr₂ hlt.le hX hKf hv hKl hWK
    · refine (φ.not_subset_biUnion_level hℓ {r₁} fun y hy => ?_).elim
      have hyr := Set.mem_ofPred_eq.mp (hX hy)
      simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact Set.mem_ofPred_eq.mpr (le_antisymm (heq ▸ hyr.2) hyr.1)

/-- **The localized base pieces with the invariant for the sheet wall of the entry**
(`walledSlabBaseTrackedAt_of_mergeChain`, as `walledSlabBaseAt_sheetWall`). -/
theorem walledSlabBaseTrackedAt_sheetWall (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}
    (he : ∀ x, e x 0 = ℓ x) {ρ : ℝ} (hρ : 0 < ρ) {S D₁ : Set (Fin 3 → ℝ)}
    (hD₁ : D₁ ⊆ e ⁻¹' Metric.sphere (e p) ρ)
    (hch : ∀ H a b X 𝓔, IsWalledPieceInput K₀ ℓ p δ H a b univ
        (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁) {ℓ p - ρ, ℓ p, ℓ p + ρ} X 𝓔 →
      IsWalledLevelData X 𝓔 ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} ∅ →
      IsWalledOffLevelDisjoint ℓ {ℓ p - ρ, ℓ p, ℓ p + ρ} 𝓔 →
      (∀ r ∈ ({ℓ p - ρ, ℓ p, ℓ p + ρ} : Finset ℝ),
        IsPreconnected (X \ ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})) →
      ∀ r ∈ ({ℓ p - ρ, ℓ p, ℓ p + ρ} : Finset ℝ),
        IsMergeChain ℓ H X {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = r}})
    (hcx : WalledSlabComplexAt ℓ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
      {ℓ p - ρ, ℓ p, ℓ p + ρ}) :
    WalledSlabBaseTrackedAt K₀ ℓ p δ univ (((S ∩ K₀.space) \ e ⁻¹' ball (e p) ρ) ∪ D₁)
      {ℓ p - ρ, ℓ p, ℓ p + ρ} := by
  refine walledSlabBaseTrackedAt_of_mergeChain hℓ hK₀f hK₀ (fun x hx => ?_)
    ⟨ℓ p - ρ, by simp, by linarith⟩ ⟨ℓ p + ρ, by simp, by linarith⟩ hch hcx
  rcases hx with hx | hx
  · exact Or.inl hx.1.2
  · have hb := abs_le.1 (abs_sub_le_of_mem_box he
      (sphere_subset_closedBall (hD₁ hx) : x ∈ e ⁻¹' closedBall (e p) ρ))
    exact Or.inr ⟨⟨ℓ p - ρ, by simp, by linarith [hb.1]⟩, ⟨ℓ p + ρ, by simp, by linarith [hb.2]⟩⟩

end Base

end FCT.Geometry
