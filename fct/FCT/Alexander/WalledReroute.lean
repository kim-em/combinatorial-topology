module

public import FCT.Alexander.PetalWalled

/-!
# Rerouting a curve of a walled piece, and iterated free compressions

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10), for the walled
induction of the nested petals (`FCT.Alexander.PetalWalled`, W3 brief §39b, step 3a). When the
innermost disk `D` of a curve `C₀` contains caps hanging on `C₀`, the curve is not free. The
regions of `D` off the hanging caps are planar disks whose rims `C₁, …, C_k` are free curves of
`X`. Rerouting replaces `C₀` by them, which gives `N.card - 1 + k` curves. Compressing along all
`k` free disks one after the other leaves pieces with at most `N.card - 1` curves, so the
induction hypothesis of `WalledBlockedAt` applies even though rerouting first increases the count.

* **The free step with its pieces** (`exists_walled_free_step_filter`): `exists_walled_free_step`
  with the two pieces written out. They are `Dⱼ ∪ E` for the two sides `D₁ ∪ D₂ = X`,
  `D₁ ∩ D₂ = C₀`, with caps `insert E {E' ∈ 𝓔 | E' ⊆ Dⱼ}` and curves
  `(N.erase C₀).filter (· ⊆ Dⱼ)`. This is what iterating the step needs: another free disk,
  disjoint from `E`, stays free in the piece containing its rim.
* **Iterated free compressions** (`exists_isPLBallFilling_of_free_curves`): if the curves of a
  subset `F ⊆ N` bound pairwise disjoint free disks, `X` bounds a ball as soon as all walled pieces
  with level data of at most `N.card - F.card` curves do. Strong induction on `F`; the count
  `N'.card - F'.card` does not grow along the steps.
* **Rerouting** (`IsWalledLevelData.reroute`): a curve `C₀` of walled level data may be replaced by
  finitely many pairwise disjoint PL circles of `X` in levels of `R`, missing the other curves and
  meeting the caps only in their rims, as long as they and the caps cover `C₀`
  (`card_reroute_le`).
* **The rerouting step** (`exists_isPLBallFilling_of_reroute`): if such curves bound pairwise
  disjoint free disks, `X` bounds a ball as soon as all walled pieces with fewer curves than `N`
  do; this is the form of the induction hypothesis of `WalledBlockedAt`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Function

namespace FCT.Geometry

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {p : Fin 3 → ℝ} {𝓔 : Set (Set (Fin 3 → ℝ))}
  {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {δ a b : ℝ} {U W X : Set (Fin 3 → ℝ)}
  {R : Finset ℝ}

/-! ### The free step with its pieces -/

open Classical in
/-- **A free compression of a walled piece, with its pieces.** As `exists_walled_free_step`: for a
planar disk `E` at a level `r₀ ∈ R` with rim the curve `C₀` and `E ∩ X = C₀`, the sphere `X` is
the union of two disks `D₁`, `D₂` meeting in `C₀`. The pieces `Dⱼ ∪ E` are walled pieces, with
caps `E` and the caps of `𝓔` in `Dⱼ`, and with the curves of `N` other than `C₀` lying in `Dⱼ`;
`X` bounds a ball as soon as both pieces do. -/
theorem exists_walled_free_step_filter (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔)
    {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N) {C₀ : Set (Fin 3 → ℝ)}
    (hC₀ : C₀ ∈ N) {r₀ : ℝ} (hr₀ : r₀ ∈ R) {E : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
    (hE : E ⊆ {x | ℓ x = r₀}) (hrim : chartRim Ψ = C₀) (hEX : E ∩ X = C₀) :
    ∃ D₁ D₂ : Set (Fin 3 → ℝ), D₁ ∪ D₂ = X ∧ D₁ ∩ D₂ = C₀ ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₁ ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D₁}) ∧
      IsWalledLevelData (D₁ ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D₁}) ℓ R
        ((N.erase C₀).filter fun C => C ⊆ D₁) ∧
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D₂ ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D₂}) ∧
      IsWalledLevelData (D₂ ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D₂}) ℓ R
        ((N.erase C₀).filter fun C => C ⊆ D₂) ∧
      ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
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
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (D ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) ∧
        IsWalledLevelData (D ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) ℓ R
          ((N.erase C₀).filter fun C => C ⊆ D) := by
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
    refine ⟨⟨hI.heights, hI.levels, hI.le_a, hI.b_le,
      hI.a_lt, hI.lt_b, hI.unique, hsph, ?_, hcap, ?_⟩, ⟨fun C hC => hN.circle C (hN'mem C hC).1,
      fun C hC => hN.level C (hN'mem C hC).1,
      hN.pairwiseDisjoint.mono fun C hC => (hN'mem C hC).1,
      fun C hC => (hN'mem C hC).2.2.trans subset_union_left, ?_, ?_⟩⟩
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
  obtain ⟨hI₁, hN₁⟩ := piece D₁ D₂ hD₁c hD₂c hU hII h₁
  obtain ⟨hI₂, hN₂⟩ := piece D₂ D₁ hD₂c hD₁c (by rw [union_comm]; exact hU)
    (by rw [inter_comm]; exact hII) h₂
  exact ⟨D₁, D₂, hU, hII, hI₁, hN₁, hI₂, hN₂, hc.exists_isPLBallFilling φ⟩

/-! ### Iterated free compressions -/

open Classical in
/-- **Iterated free compressions.** Let `F ⊆ N` be curves of walled level data of a walled piece
`X`, bounding pairwise disjoint planar disks `Df C` of levels of `R` with `Df C ∩ X = C`. Then `X`
bounds a ball as soon as every walled piece (same slab, box, wall and levels) with walled level data
of at most `N.card - F.card` curves does. -/
theorem exists_isPLBallFilling_of_free_curves (hℓ : ℓ ≠ 0)
    (Df : Set (Fin 3 → ℝ) → Set (Fin 3 → ℝ)) (F : Finset (Set (Fin 3 → ℝ))) :
    ∀ {H : Finset ℝ} {X : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))}
      {N : Finset (Set (Fin 3 → ℝ))},
      IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔 → IsWalledLevelData X 𝓔 ℓ R N → F ⊆ N →
      (∀ C ∈ F, ∃ r ∈ R, Df C ⊆ {x | ℓ x = r} ∧
        (∃ Ψ : PLHomeo (Df C) (closedDisk 2), chartRim Ψ = C) ∧ Df C ∩ X = C) →
      (F : Set (Set (Fin 3 → ℝ))).Pairwise (Disjoint on Df) →
      (∀ H' X' 𝓔' (N' : Finset (Set (Fin 3 → ℝ))),
        IsWalledPieceInput K₀ ℓ p δ H' a b U W R X' 𝓔' → IsWalledLevelData X' 𝓔' ℓ R N' →
        N'.card + F.card ≤ N.card → ∃ B', IsPLBallFilling 3 X' B') →
      ∃ B, IsPLBallFilling 3 X B := by
  classical
  induction F using Finset.strongInduction with
  | H F IH =>
  intro H X 𝓔 N hI hN hFN hfree hdisj ih
  rcases F.eq_empty_or_nonempty with rfl | ⟨C, hC⟩
  · exact ih H X 𝓔 N hI hN (by simp)
  obtain ⟨r, hr, hDl, ⟨Ψ, hrim⟩, hDX⟩ := hfree C hC
  obtain ⟨D₁, D₂, hU, -, hI₁, hN₁, hI₂, hN₂, hglue⟩ :=
    exists_walled_free_step_filter hℓ hI hN (hFN hC) hr Ψ hDl hrim hDX
  have piece : ∀ Dj : Set (Fin 3 → ℝ), Dj ⊆ X →
      IsWalledPieceInput K₀ ℓ p δ H a b U W R (Dj ∪ Df C) (insert (Df C) {E' | E' ∈ 𝓔 ∧ E' ⊆ Dj}) →
      IsWalledLevelData (Dj ∪ Df C) (insert (Df C) {E' | E' ∈ 𝓔 ∧ E' ⊆ Dj}) ℓ R
        ((N.erase C).filter fun C' => C' ⊆ Dj) →
      ∃ B, IsPLBallFilling 3 (Dj ∪ Df C) B := by
    intro Dj hDjX hIj hNj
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
    refine IH Fj hFj hIj hNj hFjN (fun C' hC' => ?_) (hdisj.mono fun C' hC' => (hmem C' hC').1)
      fun H' X' 𝓔' N' hI' hN' hc' => ih H' X' 𝓔' N' hI' hN' (by omega)
    obtain ⟨hC'F, hC'C, hC'D⟩ := hmem C' hC'
    obtain ⟨r', hr', hDl', ⟨Ψ', hrim'⟩, hDX'⟩ := hfree C' hC'F
    refine ⟨r', hr', hDl', ⟨Ψ', hrim'⟩, Subset.antisymm ?_ fun z hz => ⟨?_, Or.inl (hC'D hz)⟩⟩
    · rintro z ⟨hz, hz' | hz'⟩
      · exact hDX'.subset ⟨hz, hDjX hz'⟩
      · exact (Set.disjoint_left.1 (hdisj hC'F hC hC'C) hz hz').elim
    · rw [← hrim'] at hz
      exact chartRim_subset Ψ' hz
  exact hglue (piece D₁ (hU ▸ subset_union_left) hI₁ hN₁) (piece D₂ (hU ▸ subset_union_right) hI₂ hN₂)

/-! ### Rerouting a curve -/

/-- **Rerouting a curve of walled level data.** A curve `C₀ ∈ N` may be replaced by finitely many
pairwise disjoint PL circles of `X`, in levels of `R`, missing the other curves and meeting the
caps only in their rims, provided they cover `C₀` together with the caps. -/
theorem IsWalledLevelData.reroute {N : Finset (Set (Fin 3 → ℝ))} (hN : IsWalledLevelData X 𝓔 ℓ R N)
    {C₀ : Set (Fin 3 → ℝ)} {F : Finset (Set (Fin 3 → ℝ))}
    (hcircle : ∀ C ∈ F, Nonempty (PLHomeo C (diskBoundary 2)))
    (hlevel : ∀ C ∈ F, ∃ r ∈ R, C ⊆ {x | ℓ x = r})
    (hpw : (F : Set (Set (Fin 3 → ℝ))).Pairwise Disjoint)
    (hdisj : ∀ C ∈ F, ∀ C' ∈ N, C' ≠ C₀ → Disjoint C C') (hsub : ∀ C ∈ F, C ⊆ X)
    (hrim : ∀ C ∈ F, ∀ E ∈ 𝓔, ∀ Ψ : PLHomeo E (closedDisk 2), C ∩ E ⊆ chartRim Ψ)
    (hcover : C₀ ⊆ ⋃₀ (F : Set (Set (Fin 3 → ℝ))) ∪
      ⋃₀ {E | E ∈ 𝓔 ∧ ∃ r, E ⊆ {x | ℓ x = r}}) :
    IsWalledLevelData X 𝓔 ℓ R (N.erase C₀ ∪ F) := by
  classical
  have hmem : ∀ C ∈ N.erase C₀ ∪ F, (C ∈ N ∧ C ≠ C₀) ∨ C ∈ F := fun C hC => by
    rcases Finset.mem_union.1 hC with h | h
    · exact Or.inl ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h⟩
    · exact Or.inr h
  refine ⟨fun C hC => ?_, fun C hC => ?_, ?_, fun C hC => ?_, fun C hC => ?_, fun r hr => ?_⟩
  · rcases hmem C hC with h | h
    · exact hN.circle C h.1
    · exact hcircle C h
  · rcases hmem C hC with h | h
    · exact hN.level C h.1
    · exact hlevel C h
  · intro C hC C' hC' hne
    rcases hmem C hC with h | h <;> rcases hmem C' hC' with h' | h'
    · exact hN.pairwiseDisjoint h.1 h'.1 hne
    · exact (hdisj C' h' C h.1 h.2).symm
    · exact hdisj C h C' h'.1 h'.2
    · exact hpw h h' hne
  · rcases hmem C hC with h | h
    · exact hN.subset C h.1
    · exact hsub C h
  · rcases hmem C hC with h | h
    · exact hN.rim C h.1
    · exact hrim C h
  · intro x hx
    rcases hN.slice r hr hx with h | h
    · exact Or.inl h
    obtain ⟨C, hC, hxC⟩ := mem_sUnion.1 h
    by_cases hCC₀ : C = C₀
    · subst hCC₀
      rcases hcover hxC with h' | h'
      · obtain ⟨C', hC', hxC'⟩ := mem_sUnion.1 h'
        exact Or.inr (mem_sUnion.2 ⟨C', Finset.mem_coe.2 (Finset.mem_union_right _ hC'), hxC'⟩)
      · obtain ⟨E, ⟨hE, r', hEr'⟩, hxE⟩ := mem_sUnion.1 h'
        have hrr : r' = r := (hEr' hxE).symm.trans hx.2
        exact Or.inl (mem_sUnion.2 ⟨E, ⟨hE, hrr ▸ hEr'⟩, hxE⟩)
    · exact Or.inr (mem_sUnion.2 ⟨C, Finset.mem_coe.2
        (Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hCC₀, hC⟩)), hxC⟩)

/-- Rerouting `C₀ ∈ N` along `F` gives at most `N.card - 1 + F.card` curves. -/
theorem card_reroute_le {N F : Finset (Set (Fin 3 → ℝ))} {C₀ : Set (Fin 3 → ℝ)} (hC₀ : C₀ ∈ N) :
    (N.erase C₀ ∪ F).card + 1 ≤ N.card + F.card := by
  classical
  have h1 := Finset.card_union_le (N.erase C₀) F
  have h2 := Finset.card_erase_of_mem hC₀
  have h3 := Finset.card_pos.2 ⟨C₀, hC₀⟩
  omega

/-- **The rerouting step.** Let `C₀ ∈ N` be a curve of walled level data of a walled piece `X`, and
`F` finitely many curves bounding pairwise disjoint free planar disks `Df C` (`Df C ∩ X = C`) of
levels of `R`, missing the curves other than `C₀`, meeting the caps only in their rims, and covering
`C₀` together with the caps. Then `X` bounds a ball as soon as every walled piece (same slab, box,
wall and levels) with walled level data of fewer curves than `N` does. -/
theorem exists_isPLBallFilling_of_reroute (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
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
  refine exists_isPLBallFilling_of_free_curves hℓ Df F hI hN' Finset.subset_union_right
    (fun C hC => by
      obtain ⟨r, hr, hDl, hΨ, hDX⟩ := hfree C hC
      exact ⟨r, hr, hDl, hΨ, hDX⟩) hpw fun H' X' 𝓔' N' hI' hN'' hc => ih H' X' 𝓔' N' hI' hN'' ?_
  have := card_reroute_le (F := F) hC₀
  omega

/-! ### Rerouting around the caps hanging in an innermost disk -/

/-- **Rerouting around hanging caps.** Let `D` be an innermost disk of the curve `C₀ ∈ N` at a level
`r ∈ R` (`IsWalledLevelData.exists_innermost`: points of `D ∩ X` off `C₀` lie in caps of the level
inside `D`), with no other curve meeting `D`. Let `𝓡` be finitely many planar disks covering `D`,
pairwise meeting only in their rims, with rims in `X`, such that every cap inside `D` is one of
them and the regions that are not caps are pairwise disjoint. Then the regions that are not caps
are free, their rims reroute `C₀`, and `X` bounds a ball as soon as every walled piece (same slab,
box, wall and levels) with fewer curves than `N` does. -/
theorem exists_isPLBallFilling_of_innermost_regions (hℓ : ℓ ≠ 0)
    (hI : IsWalledPieceInput K₀ ℓ p δ H a b U W R X 𝓔) {N : Finset (Set (Fin 3 → ℝ))}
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
  refine exists_isPLBallFilling_of_reroute hℓ hI hN hC₀ (F := F) Df ?_ ?_ ?_ ?_ ?_ ih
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

end FCT.Geometry
