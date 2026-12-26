module

public import FCT.Alexander.PetalRelax

/-!
# The one-vertex case from thin pieces without caps at the vertex level

The reduction `alexanderOneVertexCase_of_thinPieceCase` of `FCT.Alexander.ThinPiece` uses its
hypothesis `AlexanderThinPieceAt` only for cap heights `H` with `ℓ p ∉ H`: every cap height of the
two-level induction is an original height, off `(c₀ - τ, d₀ + τ)`, or within `τ` of `c₀` or `d₀`,
while `c₀ + τ < ℓ p < d₀ - τ`. This file runs the same induction with the weaker hypothesis
`AlexanderThinOffLevelAt` (`FCT.Alexander.PetalRelax`), so that the petal induction with relaxed
caps can feed it:

* `exists_isPLBallFilling_of_levels_empty_offLevel`, `exists_isPLBallFilling_of_measure_offLevel`
  and **`alexanderOneVertexCase_of_thinOffLevelCase`**: the proofs of
  `exists_isPLBallFilling_of_levels_empty_thin`, `exists_isPLBallFilling_of_measure_thin` and
  `alexanderOneVertexCase_of_thinPieceCase`, with the one call of the thin-piece hypothesis
  supplied with `ℓ p ∉ H`.
* **`AlexanderPetalBlockedReduction`**: around every vertex, for some radius, the petal-free
  relaxed thin pieces (`PetalThinFreeAt`) and the blocked ones (`PetalThinBlockedAt`) bound balls.
  **`ballFilling_three_of_petalBlockedReduction`**: it implies Alexander's theorem, through
  `alexanderThinOffLevelAt_of_petalThin`; `alexanderPetalBlockedReduction_iff`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-- **The thin-piece case without caps at the vertex level**: for every triangulated PL 2-sphere,
height injective on its vertices and vertex `p`, `AlexanderThinOffLevelAt` holds for some radius. -/
def AlexanderThinOffLevelCase : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, ∃ δ > 0, AlexanderThinOffLevelAt K₀ ℓ p δ

/-! ### The induction at two levels around the vertex -/

section Thin

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ a b c₀ d₀ τ : ℝ} {H₀ : Finset ℝ}

/-- The measure-zero case of the two-level induction: a piece missing both levels lies below the
lower one or above the upper one (vertex-free, AX48) or between them (a thin piece). -/
theorem exists_isPLBallFilling_of_levels_empty_offLevel (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hthin : AlexanderThinOffLevelAt K₀ ℓ p δ)
    (hac : a < c₀ - τ) (hδc : ℓ p - δ ≤ c₀ - τ) (hcp : c₀ + τ < ℓ p) (hpd : ℓ p < d₀ - τ)
    (hδd : d₀ + τ ≤ ℓ p + δ) (hdb : d₀ + τ < b)
    (hsing : ∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → v = p)
    (hH₀ : ∀ h ∈ H₀, ∀ v ∈ K₀.vertices, ℓ v ≠ h) (hH₀cd : ∀ h ∈ H₀, h ∉ Ioo (c₀ - τ) (d₀ + τ))
    {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) (hSab : S ⊆ {x | a < ℓ x ∧ ℓ x < b})
    {g : ℝ → ℝ} {H : Finset ℝ} {𝓔 : Set (Set (Fin 3 → ℝ))}
    (hgc : |g c₀ - c₀| < τ) (hgd : |g d₀ - d₀| < τ)
    (hH : ∀ h ∈ H, h ∈ H₀ ∨ |h - c₀| < τ ∨ |h - d₀| < τ)
    (h𝓔 : IsCapFamily ℓ H S 𝓔) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔)
    (hec : S ∩ {x | ℓ x = g c₀} = ∅) (hed : S ∩ {x | ℓ x = g d₀} = ∅) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hgc' := abs_lt.1 hgc
  have hgd' := abs_lt.1 hgd
  obtain ⟨a₁, b₁, hab₁, hR⟩ := exists_slab_of_inter_level_eq_empty (R := {g c₀, g d₀})
    φ.isPolyhedralSet_of_diskBoundary.2 φ.isPreconnected_of_diskBoundary_three
    φ.nonempty_of_diskBoundary_three fun r hr => by
      rcases Finset.mem_insert.1 hr with rfl | hr
      · exact hec
      · rw [Finset.mem_singleton.1 hr]; exact hed
  have hRc : g c₀ ∉ Ioo a₁ b₁ := hR _ (Finset.mem_insert_self _ _)
  have hRd : g d₀ ∉ Ioo a₁ b₁ := hR _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨x, hx⟩ := φ.nonempty_of_diskBoundary_three
  have hx₁ := hab₁ x hx
  -- the vertex-free outer slabs
  have outer : ∀ a' b' : ℝ, a ≤ a' → b' ≤ b → (ℓ p ≤ a' ∨ b' ≤ ℓ p) →
      S ⊆ {x | a' < ℓ x ∧ ℓ x < b'} → ∃ B, IsPLBallFilling 3 S B := by
    intro a' b' ha' hb' hp' hS'
    refine exists_isPLBallFilling_of_vertexFree hK₀f hK₀ hℓ (a := a') (b := b')
      (fun v hv hva => ?_) ⟨φ⟩ hS' h𝓔 hcov
    have := hsing v hv ⟨by linarith [hva.1], by linarith [hva.2]⟩
    subst this
    rcases hp' with h | h
    · linarith [hva.1]
    · linarith [hva.2]
  rcases lt_or_gt_of_ne (show ℓ x ≠ g c₀ from fun h => hRc (h ▸ hx₁)) with hxc | hxc
  · -- below the lower level
    have hb₁ : b₁ ≤ g c₀ := not_lt.1 fun h => hRc ⟨hx₁.1.trans hxc, h⟩
    exact outer a (g c₀) le_rfl (by linarith) (Or.inr (by linarith))
      fun y hy => ⟨(hSab hy).1, (hab₁ y hy).2.trans_le hb₁⟩
  have ha₁ : g c₀ ≤ a₁ := not_lt.1 fun h => hRc ⟨h, hxc.trans hx₁.2⟩
  rcases lt_or_gt_of_ne (show ℓ x ≠ g d₀ from fun h => hRd (h ▸ hx₁)) with hxd | hxd
  · -- the thin piece between the two levels
    have hb₁ : b₁ ≤ g d₀ := not_lt.1 fun h => hRd ⟨hx₁.1.trans hxd, h⟩
    refine hthin H ?_ (fun h hh _ v hv he => ?_) (g c₀) (g d₀) (c₀ + τ) (d₀ - τ) (by linarith)
      (by linarith) (by linarith) (by linarith) (fun v hv hva => hsing v hv
        ⟨by linarith [hva.1], by linarith [hva.2]⟩) hcp hpd (fun h hh _ hcd => ?_) S ⟨φ⟩
      (fun y hy => ⟨ha₁.trans_lt (hab₁ y hy).1, (hab₁ y hy).2.trans_le hb₁⟩) 𝓔 h𝓔 hcov
    · -- no cap at the vertex level
      intro hm
      have hτ : 0 < τ := lt_of_le_of_lt (abs_nonneg _) hgc
      rcases hH _ hm with hh | hh | hh
      · exact hH₀cd _ hh ⟨by linarith, by linarith⟩
      · linarith [(abs_lt.1 hh).2]
      · linarith [(abs_lt.1 hh).1]
    · rcases hH h hh with hh | hh | hh
      · exact hH₀ h hh v hv he
      · have hv' := hsing v hv (by
          rw [he]; constructor <;> linarith [(abs_lt.1 hh).1, (abs_lt.1 hh).2])
        subst hv'
        linarith [(abs_lt.1 hh).2]
      · have hv' := hsing v hv (by
          rw [he]; constructor <;> linarith [(abs_lt.1 hh).1, (abs_lt.1 hh).2])
        subst hv'
        linarith [(abs_lt.1 hh).1]
    · rcases hH h hh with hh | hh | hh
      · exact hH₀cd h hh ⟨by linarith [hcd.1], by linarith [hcd.2]⟩
      · linarith [(abs_lt.1 hh).2, hcd.1]
      · linarith [(abs_lt.1 hh).1, hcd.2]
  · -- above the upper level
    have ha₁' : g d₀ ≤ a₁ := not_lt.1 fun h => hRd ⟨h, hxd.trans hx₁.2⟩
    exact outer (g d₀) b (by linarith) le_rfl (Or.inl (by linarith))
      fun y hy => ⟨ha₁'.trans_lt (hab₁ y hy).1, (hSab hy).2⟩

/-- **The compression induction at two levels around the vertex.** Every PL sphere `K.space` in
the slab `a < ℓ < b` (levels `g c₀`, `g d₀` within `τ` of `c₀`, `d₀`, off the vertices of `K` and
off the cap heights; caps at heights of `H₀` or within `τ` of `c₀`, `d₀`, forming a cap family
covering the part of `K.space` off `K₀.space`) bounds a PL ball, by strong induction on its
measure, given the thin-piece case at `p` with a radius `δ` reaching beyond both levels. -/
theorem exists_isPLBallFilling_of_measure_offLevel (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0)
    (hthin : AlexanderThinOffLevelAt K₀ ℓ p δ) (hτ : 0 < τ)
    (hac : a < c₀ - τ) (hδc : ℓ p - δ ≤ c₀ - τ) (hcp : c₀ + τ < ℓ p) (hpd : ℓ p < d₀ - τ)
    (hδd : d₀ + τ ≤ ℓ p + δ) (hdb : d₀ + τ < b)
    (hsing : ∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → v = p)
    (hH₀ : ∀ h ∈ H₀, ∀ v ∈ K₀.vertices, ℓ v ≠ h) (hH₀cd : ∀ h ∈ H₀, h ∉ Ioo (c₀ - τ) (d₀ + τ)) :
    ∀ (n : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (g : ℝ → ℝ) (H : Finset ℝ)
      (𝓔 : Set (Set (Fin 3 → ℝ))),
      K.faces.Finite → Nonempty (PLHomeo K.space (diskBoundary 3)) →
      K.space ⊆ {x | a < ℓ x ∧ ℓ x < b} →
      (∀ r ∈ ({c₀, d₀} : Finset ℝ), |g r - r| < τ) →
      (∀ r ∈ ({c₀, d₀} : Finset ℝ), ∀ v ∈ K.vertices, ℓ v ≠ g r) →
      (∀ r ∈ ({c₀, d₀} : Finset ℝ), g r ∉ H) →
      (∀ h ∈ H, h ∈ H₀ ∨ |h - c₀| < τ ∨ |h - d₀| < τ) →
      IsCapFamily ℓ H K.space 𝓔 → K.space ⊆ K₀.space ∪ ⋃₀ 𝓔 →
      levelMeasure K.space ℓ (({c₀, d₀} : Finset ℝ).image g) = n →
      ∃ B, IsPLBallFilling 3 K.space B := by
  classical
  have hc₀R : c₀ ∈ ({c₀, d₀} : Finset ℝ) := Finset.mem_insert_self _ _
  have hd₀R : d₀ ∈ ({c₀, d₀} : Finset ℝ) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  -- the levels stay inside the slab
  have hlev : ∀ g : ℝ → ℝ, (∀ r ∈ ({c₀, d₀} : Finset ℝ), |g r - r| < τ) →
      ∀ r ∈ ({c₀, d₀} : Finset ℝ), a < g r ∧ g r < b := by
    intro g hg r hr
    have := abs_lt.1 (hg r hr)
    rcases Finset.mem_insert.1 hr with rfl | hr
    · constructor <;> linarith
    · rw [Finset.mem_singleton.1 hr] at this ⊢
      constructor <;> linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro K g H 𝓔 hKf hK hKab hg hoff hgH hH h𝓔 hcov hμ
  obtain ⟨φ⟩ := hK
  by_cases hex : ∃ r ∈ ({c₀, d₀} : Finset ℝ).image g, (K.space ∩ {x | ℓ x = r}).Nonempty
  swap
  · push Not at hex
    have hemp : ∀ r ∈ ({c₀, d₀} : Finset ℝ), K.space ∩ {x | ℓ x = g r} = ∅ := fun r hr =>
      hex _ (Finset.mem_image_of_mem g hr)
    exact exists_isPLBallFilling_of_levels_empty_offLevel hK₀f hK₀ hℓ hthin hac hδc hcp hpd hδd hdb
      hsing hH₀ hH₀cd φ hKab (hg c₀ hc₀R) (hg d₀ hd₀R) hH h𝓔 hcov (hemp c₀ hc₀R) (hemp d₀ hd₀R)
  obtain ⟨r₀, hr₀, hne⟩ := hex
  have hoff' : ∀ r ∈ ({c₀, d₀} : Finset ℝ).image g, ∀ v ∈ K.vertices, ℓ v ≠ r := by
    intro r hr v hv
    obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hr
    exact hoff r' hr' v hv
  obtain ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, hS₁, hS₂, hdec, hrec⟩ :=
    exists_compression_step hKf φ hℓ hoff' hr₀ hne
  obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.1 hr₀
  have hrim : chartRim Ψ ⊆ {x | ℓ x = g r₁} := (chartRim_subset Ψ).trans hc.level
  have piece : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = K.space → D ∩ D' = chartRim Ψ →
      IsClosed D → IsClosed D' → Nonempty (PLHomeo (D ∪ E) (diskBoundary 3)) →
      (∀ η > 0, ∀ H' : Finset ℝ, ∃ f : ℝ → ℝ,
        (∀ r ∈ ({c₀, d₀} : Finset ℝ).image g, |f r - r| < η ∧ f r ∉ H') ∧
        levelMeasure (D ∪ E) ℓ ((({c₀, d₀} : Finset ℝ).image g).image f) + 1 ≤
          levelMeasure K.space ℓ (({c₀, d₀} : Finset ℝ).image g)) →
      ∃ B, IsPLBallFilling 3 (D ∪ E) B := by
    intro D D' hDD' hI hDc hD'c hDE hdecD
    obtain ⟨hcap, hcov'⟩ := h𝓔.compress hcov (hgH r₁ hr₁) hDD' (hI ▸ hrim) hDc hD'c Ψ hc.level
    have hDEab : D ∪ E ⊆ {x | a < ℓ x ∧ ℓ x < b} := by
      rintro x (hx | hx)
      · exact hKab (hDD' ▸ subset_union_left hx)
      · have : ℓ x = g r₁ := hc.level hx
        rw [mem_ofPred_eq, this]
        exact hlev g hg r₁ hr₁
    obtain ⟨ψ⟩ := hDE
    obtain ⟨hPp, hPc⟩ := ψ.isPolyhedralSet_of_diskBoundary
    obtain ⟨K', hK'f, hK'⟩ := hPp.exists_simplicialComplex hPc
    obtain ⟨η, hη, hηle⟩ :=
      exists_pos_forall_le ({c₀, d₀} : Finset ℝ) (fun r => τ - |g r - r|) fun r hr =>
        sub_pos.2 (hg r hr)
    obtain ⟨f, hf, hfμ⟩ := hdecD η hη
      ((finite_vertices_of_finite hK'f).toFinset.image ℓ ∪ insert (g r₁) H)
    rw [Finset.image_image] at hfμ
    rw [← hK']
    refine ih _ (by rw [hK']; omega) K' (f ∘ g) (insert (g r₁) H) _ hK'f (hK' ▸ ⟨ψ⟩)
      (hK' ▸ hDEab) (fun r hr => ?_) (fun r hr v hv he => ?_) (fun r hr hm => ?_)
      (fun h hh => ?_) (hK' ▸ hcap) (hK' ▸ hcov') rfl
    · have h1 := (hf (g r) (Finset.mem_image_of_mem g hr)).1
      have h2 := hηle r hr
      have h3 := abs_sub_le (f (g r)) (g r) r
      simp only [Function.comp_apply]
      linarith
    · refine (hf (g r) (Finset.mem_image_of_mem g hr)).2 (Finset.mem_union_left _ ?_)
      rw [Function.comp_apply] at he
      rw [← he]
      exact Finset.mem_image_of_mem ℓ ((Set.Finite.mem_toFinset _).2 hv)
    · exact (hf (g r) (Finset.mem_image_of_mem g hr)).2 (Finset.mem_union_right _ hm)
    · rcases Finset.mem_insert.1 hh with rfl | hh
      · rcases Finset.mem_insert.1 hr₁ with rfl | hr₁'
        · exact Or.inr (Or.inl (hg _ hr₁))
        · rw [Finset.mem_singleton.1 hr₁'] at hr₁ ⊢
          exact Or.inr (Or.inr (hg _ hr₁))
      · exact hH h hh
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  exact hrec (piece D₁ D₂ hc.union_eq hc.disks_inter hD₁c hD₂c hS₁ fun η hη H' =>
      (hdec η hη H').1)
    (piece D₂ D₁ (by rw [union_comm]; exact hc.union_eq) (by rw [inter_comm]; exact hc.disks_inter)
      hD₂c hD₁c hS₂ fun η hη H' => (hdec η hη H').2)

end Thin

/-! ### The reduction -/

/-- **The one-vertex case reduces to the thin-piece case.** Given the radius `δ` of the thin-piece
case at `p`, the compression induction is run at two levels `c₀ < ℓ p < d₀` within `δ` of `ℓ p`,
inside the cap-free window `[c, d]` and off the vertex heights of a triangulation of `S`. -/
theorem alexanderOneVertexCase_of_thinOffLevelCase (hT : AlexanderThinOffLevelCase) :
    AlexanderOneVertexCase := by
  classical
  intro K₀ hK₀f hK₀ ℓ hℓ hinj H hH a b c d hsing hcd hHcd p hp hpab S hS hSab 𝓔 h𝓔 hcov
  obtain ⟨δ, hδ, hthin⟩ := hT K₀ hK₀f hK₀ ℓ hℓ hinj p hp
  have hpcd := hcd p hp hpab
  obtain ⟨φ⟩ := hS
  obtain ⟨hPp, hPc⟩ := φ.isPolyhedralSet_of_diskBoundary
  obtain ⟨K, hKf, hKS⟩ := hPp.exists_simplicialComplex hPc
  obtain ⟨lo, hlo⟩ : ∃ lo, lo = max (max a c) (ℓ p - δ) := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ hi, hi = min (min b d) (ℓ p + δ) := ⟨_, rfl⟩
  have hlop : lo < ℓ p := by
    rw [hlo]
    exact max_lt (max_lt hpab.1 hpcd.1) (by linarith)
  have hpih : ℓ p < hi := by
    rw [hhi]
    exact lt_min (lt_min hpab.2 hpcd.2) (by linarith)
  have hloa : a ≤ lo ∧ c ≤ lo ∧ ℓ p - δ ≤ lo := by
    rw [hlo]
    exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hhib : hi ≤ b ∧ hi ≤ d ∧ hi ≤ ℓ p + δ := by
    rw [hhi]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      min_le_right _ _⟩
  -- the two levels, off the vertex heights of `K`
  obtain ⟨c₀, hc₀, hc₀V⟩ := (Set.Ioo_infinite hlop).exists_notMem_finset
    ((finite_vertices_of_finite hKf).toFinset.image ℓ)
  obtain ⟨d₀, hd₀, hd₀V⟩ := (Set.Ioo_infinite hpih).exists_notMem_finset
    ((finite_vertices_of_finite hKf).toFinset.image ℓ)
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = min (min (c₀ - lo) (ℓ p - c₀)) (min (d₀ - ℓ p) (hi - d₀)) / 3 :=
    ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτ]
    refine div_pos (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) three_pos <;> linarith [hc₀.1, hc₀.2,
      hd₀.1, hd₀.2]
  have hτ1 : 3 * τ ≤ c₀ - lo ∧ 3 * τ ≤ ℓ p - c₀ ∧ 3 * τ ≤ d₀ - ℓ p ∧ 3 * τ ≤ hi - d₀ := by
    have h3 : 3 * τ = min (min (c₀ - lo) (ℓ p - c₀)) (min (d₀ - ℓ p) (hi - d₀)) := by
      rw [hτ]; ring
    rw [h3]
    exact ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hsing' : ∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → v = p := fun v hv hva =>
    hsing v hv p hp hva hpab
  rw [← hKS]
  refine exists_isPLBallFilling_of_measure_offLevel (H₀ := H) (c₀ := c₀) (d₀ := d₀) (τ := τ)
    hK₀f hK₀ hℓ hthin hτ0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hsing' hH
    (fun h hh hm => hHcd h hh ⟨by linarith [hm.1], by linarith [hm.2]⟩) _ K id H 𝓔 hKf
    (hKS ▸ ⟨φ⟩) (hKS ▸ hSab) (fun r _ => by simpa using hτ0) (fun r hr v hv he => ?_)
    (fun r hr hm => ?_) (fun h hh => Or.inl hh) (hKS ▸ h𝓔) (hKS ▸ hcov) rfl
  · have hv' : ℓ v ∈ (finite_vertices_of_finite hKf).toFinset.image ℓ :=
      Finset.mem_image_of_mem ℓ ((Set.Finite.mem_toFinset _).2 hv)
    rw [id_eq] at he
    rw [he] at hv'
    rcases Finset.mem_insert.1 hr with h | h
    · exact hc₀V (h ▸ hv')
    · exact hd₀V (Finset.mem_singleton.1 h ▸ hv')
  · rw [id_eq] at hm
    rcases Finset.mem_insert.1 hr with h | h
    · rw [h] at hm
      exact hHcd _ hm ⟨by linarith [hc₀.1], by linarith [hc₀.2]⟩
    · rw [Finset.mem_singleton.1 h] at hm
      exact hHcd _ hm ⟨by linarith [hd₀.1], by linarith [hd₀.2]⟩

/-- **Alexander's theorem from the thin pieces without caps at the vertex level.** -/
theorem ballFilling_three_of_thinOffLevelCase (hT : AlexanderThinOffLevelCase) : BallFilling 3 :=
  ballFilling_three_of_oneVertexCase (alexanderOneVertexCase_of_thinOffLevelCase hT)

/-- The thin-piece case without caps at the vertex level is equivalent to Alexander's theorem. -/
theorem alexanderThinOffLevelCase_iff : AlexanderThinOffLevelCase ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_thinOffLevelCase, fun h K₀ hKf hK₀ ℓ hℓ hinj p hp => by
    obtain ⟨δ, hδ, hthin⟩ := (alexanderThinPieceCase_iff.2 h) K₀ hKf hK₀ ℓ hℓ hinj p hp
    exact ⟨δ, hδ, alexanderThinOffLevelAt_of_thinPieceAt hthin⟩⟩

/-! ### The target left by the relaxed petal induction -/

/-- **The target left by the relaxed petal induction**: around every vertex, for some radius, the
petal-free relaxed thin pieces and the blocked relaxed thin pieces bound balls. -/
def AlexanderPetalBlockedReduction : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, ∃ δ > 0, PetalThinFreeAt K₀ ℓ p δ ∧ PetalThinBlockedAt K₀ ℓ p δ

/-- **The thin-piece case without caps at the vertex level from the relaxed petal reduction.** -/
theorem alexanderThinOffLevelCase_of_petalBlockedReduction (h : AlexanderPetalBlockedReduction) :
    AlexanderThinOffLevelCase := by
  intro K₀ hKf hK₀ ℓ hℓ hinj p hpK
  obtain ⟨δ, hδ, hfree, hblock⟩ := h K₀ hKf hK₀ ℓ hℓ hinj p hpK
  exact ⟨δ, hδ, alexanderThinOffLevelAt_of_petalThin hKf hK₀ hℓ hpK hfree hblock⟩

/-- **Alexander's theorem from the relaxed petal reduction.** -/
theorem ballFilling_three_of_petalBlockedReduction (h : AlexanderPetalBlockedReduction) :
    BallFilling 3 :=
  ballFilling_three_of_thinOffLevelCase (alexanderThinOffLevelCase_of_petalBlockedReduction h)

/-- The relaxed petal reduction holds (it is implied by Alexander's theorem). -/
theorem alexanderPetalBlockedReduction_iff : AlexanderPetalBlockedReduction ↔ BallFilling 3 := by
  refine ⟨ballFilling_three_of_petalBlockedReduction, fun hB K₀ _ _ ℓ _ _ p _ =>
    ⟨1, one_pos, ?_, ?_⟩⟩
  · exact fun _ _ _ _ _ S _ hI _ => hB hI.sphere
  · exact fun _ _ _ _ _ S _ _ _ hI _ _ _ _ _ => hB hI.sphere

end FCT.Geometry
