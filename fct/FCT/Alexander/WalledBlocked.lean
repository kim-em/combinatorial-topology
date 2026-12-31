module

public import FCT.Alexander.WalledHole

/-!
# The inner induction of the blocked walled pieces

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (`FCT.Alexander.PetalWalled`). The walled induction reduces to the
blocked pieces (`WalledBlockedAt`): no curve of the level data bounds a free disk, and pieces with
fewer curves bound balls. This file runs the inner induction inside `WalledBlockedAt` (W3 brief
§44c, finding 1) and records, as named Props, what it still needs.

* **The measure** is lexicographic: the number of curves (`N.card`), then the number of caps at the
  levels of `R` (`levelsCaps`); for pieces without curves, the size of a preconnected cover of the
  piece minus its caps at the levels of `R` (`FCT.Alexander.WalledHole`).
* **Merging drops the caps at the levels of `R`** (`ncard_levelsCaps_mergeCaps_lt`).
* **The steps for pieces with curves.** A blocked piece with curves is reduced by one of
  * a region decomposition of an innermost disk (`WalledRegionData`, the hypotheses of
    `exists_isPLBallFilling_of_innermost_regions`): rerouting, fewer curves;
  * a one-sided cap at a level of `R` with a complex for the flat move (`WalledFlatMoveData`, the
    hypotheses of `exists_walled_flatMove_of_side`): no more curves, fewer caps at the levels of
    `R`;
  * a merge of two caps at a level of `R` along an arc missing the curves (`WalledMergeData`, the
    hypotheses of `IsWalledPieceInput.merge`): the same curves, fewer caps at the levels of `R`;
  * any reduction to pieces smaller in the lexicographic measure (`WalledLexReduction`).
  `WalledCurveStepAt` asks for one of them at every blocked piece with curves.
* **`WalledBlockedAt` from the steps** (`walledBlockedAt_of_steps`): given `WalledCurveStepAt`,
  hole disks (`WalledHoleDisks`) and the localized base pieces (`WalledSlabBaseAt`), every blocked
  walled piece bounds a ball. With `exists_isPLBallFilling_of_walled`, every walled piece does
  (`exists_isPLBallFilling_of_walled_steps`).

What the entry still has to supply is exactly the three named Props: region decompositions of
innermost disks from the hanging caps and the complexes `K` of the flat moves (in
`WalledCurveStepAt`), and the localized base pieces with their transverse complexes
(`WalledSlabBaseAt`). `WalledHoleDisks` is planar topology, independent of the entry.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Filter Topology

namespace FCT.Geometry

/-! ### Merging and the caps at the levels of `R` -/

section Merge

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {𝓔 : Set (Set (Fin 3 → ℝ))} {E₁ E₂ : Set (Fin 3 → ℝ)}
  {R : Finset ℝ}

/-- **Merging two caps at a level of `R` drops the number of caps at the levels of `R`.** -/
theorem ncard_levelsCaps_mergeCaps_lt (hf : 𝓔.Finite) (h₁ : E₁ ∈ 𝓔) (h₂ : E₂ ∈ 𝓔)
    (hne : E₁ ≠ E₂) {r : ℝ} (hr : r ∈ R) (hl : E₁ ∪ E₂ ⊆ {x | ℓ x = r}) :
    (levelsCaps (mergeCaps 𝓔 E₁ E₂) ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard := by
  have hf' : (levelsCaps 𝓔 ℓ R).Finite := hf.subset fun _ h => h.1
  have h₁' : E₁ ∈ levelsCaps 𝓔 ℓ R := ⟨h₁, r, hr, subset_union_left.trans hl⟩
  have h₂' : E₂ ∈ levelsCaps 𝓔 ℓ R := ⟨h₂, r, hr, subset_union_right.trans hl⟩
  have hsub : levelsCaps (mergeCaps 𝓔 E₁ E₂) ℓ R ⊆ mergeCaps (levelsCaps 𝓔 ℓ R) E₁ E₂ := by
    rintro E ⟨hE | ⟨hE, hE'⟩, r', hr', hEr⟩
    · exact Or.inl hE
    · exact Or.inr ⟨⟨hE, r', hr', hEr⟩, hE'⟩
  exact (ncard_le_ncard hsub ((hf'.sdiff).insert _)).trans_lt
    (ncard_mergeCaps_lt hf' h₁' h₂' hne)

end Merge

/-! ### The steps for blocked pieces with curves -/

section Steps

/-- **Region data of an innermost curve**: the hypotheses of
`exists_isPLBallFilling_of_innermost_regions`. A curve `C₀ ∈ N` at a level `r ∈ R` bounds a planar
disk `D` whose points in `X` off `C₀` lie in caps inside `D`, which misses the other curves, and
which is covered by finitely many planar disks (the regions) pairwise meeting in rims, with rims in
`X`, among them every cap inside `D`, the other regions pairwise disjoint. The entry supplies them
from the crosscuts of `D` along the rims of the caps hanging on `C₀`. -/
def WalledRegionData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  ∃ C₀ ∈ N, ∃ r ∈ R, ∃ (D : Set (Fin 3 → ℝ)) (ΨD : PLHomeo D (closedDisk 2)),
    D ⊆ {x | ℓ x = r} ∧ chartRim ΨD = C₀ ∧
    (∀ x ∈ D ∩ X, x ∉ C₀ → ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = r} ∧ x ∈ E ∧ E ⊆ D) ∧
    (∀ C' ∈ N, C' ≠ C₀ → Disjoint C' D) ∧
    ∃ 𝓡 : Set (Set (Fin 3 → ℝ)), 𝓡.Finite ∧ ⋃₀ 𝓡 = D ∧
      (∀ R' ∈ 𝓡, Nonempty (PLHomeo R' (closedDisk 2))) ∧
      (∀ R' ∈ 𝓡, ∀ Ψ' : PLHomeo R' (closedDisk 2), chartRim Ψ' ⊆ X) ∧
      (𝓡.Pairwise fun R₁ R₂ => ∀ (Ψ₁ : PLHomeo R₁ (closedDisk 2))
        (Ψ₂ : PLHomeo R₂ (closedDisk 2)), R₁ ∩ R₂ ⊆ chartRim Ψ₁ ∩ chartRim Ψ₂) ∧
      (∀ E ∈ 𝓔, E ⊆ D → E ∈ 𝓡) ∧ (𝓡 \ 𝓔).Pairwise Disjoint

/-- **Flat move data**: the hypotheses of `exists_walled_flatMove_of_side`. A cap `E` at a level
`r ∈ R` which `X` leaves on one side, and a finite complex `K` with `X ⊆ |K| ∪ caps` whose
vertices within `η` of `r` lie at `r` and off `E`, locally planar within `η` of `r` off the level.
The entry supplies `K`. -/
def WalledFlatMoveData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) : Prop :=
  ∃ E ∈ 𝓔, ∃ r ∈ R, E ⊆ {x | ℓ x = r} ∧ ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
    (∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ X → x ∉ E → ℓ' y < ℓ' x) ∧
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧ X ⊆ K.space ∪ ⋃₀ 𝓔 ∧
      ∃ η : ℝ, 0 < η ∧ (∀ v ∈ K.vertices, |ℓ v - r| ≤ η → ℓ v = r ∧ v ∉ E) ∧
        ∀ x ∈ K.space, 0 < |ℓ x - r| → |ℓ x - r| < η → IsLocallyPlanarAt K.space x

/-- **Merge data**: two caps at a level of `R` meeting in a proper rim arc (`IsCapMerge`) that
misses the curves. -/
def WalledMergeData (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H R : Finset ℝ) (X : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  ∃ (E₁ E₂ : Set (Fin 3 → ℝ)), ∃ r ∈ R, E₁ ∪ E₂ ⊆ {x | ℓ x = r} ∧ IsCapMerge ℓ H X 𝓔 E₁ E₂ ∧
    ∀ C ∈ N, Disjoint C (E₁ ∩ E₂)

/-- **A lexicographic reduction**: the piece bounds a ball as soon as every walled piece (same
slab, box, wall and levels) with fewer curves, or with as many curves and fewer caps at the levels
of `R`, does. -/
def WalledLexReduction (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ a b : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) (X : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ)))
    (N : Finset (Set (Fin 3 → ℝ))) : Prop :=
  (∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
    IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
    N'.card < N.card ∨
      (N'.card = N.card ∧ (levelsCaps 𝓔' ℓ R).ncard < (levelsCaps 𝓔 ℓ R).ncard) →
    ∃ B', IsPLBallFilling 3 X' B') → ∃ B, IsPLBallFilling 3 X B

/-- **The steps for blocked walled pieces with curves** (from the entry). Every walled piece with
walled level data with curves, none of which bounds a free disk at its level, admits region data
of an innermost curve, flat move data, merge data, or a lexicographic reduction. -/
def WalledCurveStepAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (U W : Set (Fin 3 → ℝ))
    (R : Finset ℝ) : Prop :=
  ∀ H a b X 𝓔 (N : Finset (Set (Fin 3 → ℝ))), IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 →
    IsWalledLevelData X 𝓔 ℓ R N → N.Nonempty →
    (∀ C ∈ N, ∀ r ∈ R, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} → chartRim Ψ = C → E ∩ X ≠ C) →
    WalledRegionData ℓ R X 𝓔 N ∨ WalledFlatMoveData ℓ R X 𝓔 ∨ WalledMergeData ℓ H R X 𝓔 N ∨
      WalledLexReduction K₀ ℓ p δ a b U W R X 𝓔 N

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {U W : Set (Fin 3 → ℝ)} {R : Finset ℝ}

/-- **`WalledBlockedAt` from the steps.** Given the steps for blocked pieces with curves, hole
disks and the localized base pieces, every blocked walled piece bounds a ball. Pieces without
curves are `exists_isPLBallFilling_of_walled_noCurves`. For pieces with curves, strong induction
on the number of caps at the levels of `R` among pieces with as many curves: free curves give
pieces with fewer curves (`exists_walled_free_step`, the induction hypothesis of
`WalledBlockedAt`), rerouting gives fewer curves, and the flat move and merging keep at most as many
curves and drop the caps at the levels of `R`. -/
theorem walledBlockedAt_of_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hstep : WalledCurveStepAt K₀ ℓ p δ U W R) (hhole : WalledHoleDisks ℓ R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) : WalledBlockedAt K₀ ℓ p δ U W R := by
  intro H a b X 𝓔 N hI hN _ ih
  rcases N.eq_empty_or_nonempty with rfl | hNne
  · exact exists_isPLBallFilling_of_walled_noCurves hℓ hhole hbase hI hN
  suffices key : ∀ m, ∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))), N'.card = N.card →
      (levelsCaps 𝓔' ℓ R).ncard = m → IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' →
      IsWalledLevelData X' 𝓔' ℓ R N' → ∃ B, IsPLBallFilling 3 X' B from
    key _ H X 𝓔 N rfl rfl hI hN
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro H' X' 𝓔' N' hcard hm hI' hN'
  -- the two induction hypotheses, in the lexicographic form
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

/-- **Every walled piece bounds a ball, given the steps**, the hole disks and the localized base
pieces (`walledBlockedAt_of_steps` and `exists_isPLBallFilling_of_walled`). -/
theorem exists_isPLBallFilling_of_walled_steps (hℓ : ℓ ≠ 0) (hK₀f : K₀.faces.Finite)
    (hstep : WalledCurveStepAt K₀ ℓ p δ U W R) (hhole : WalledHoleDisks ℓ R)
    (hbase : WalledSlabBaseAt K₀ ℓ p δ U W R) {H : Finset ℝ} {a b : ℝ} {X : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} {N : Finset (Set (Fin 3 → ℝ))}
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) (hN : IsWalledLevelData X 𝓔 ℓ R N) :
    ∃ B, IsPLBallFilling 3 X B :=
  exists_isPLBallFilling_of_walled hℓ (walledBlockedAt_of_steps hℓ hK₀f hstep hhole hbase) hI hN

end Steps

end FCT.Geometry
