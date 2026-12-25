module

public import FCT.Alexander.NecklaceLevel
public import FCT.Alexander.CapSide

/-!
# The side of the collar of a cap arc, and the gaps at its ends

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10):
the vertex condition at the ends of a cap arc `α ⊆ E ∩ γ` of the middle square `γ`.

The question was whether the two gaps of `γ` next to `α` can lie on opposite sides of the cut `T`
of the box boundary (a "Z": the sheet of `S` going up at one end of `α` and down at the other).
They cannot. By `IsPetalThinInput.exists_side`, the sphere leaves the flat cap `E` on one side
`ℓ' > ℓ' p` near every point `q ≠ p` of `E`, with one `ℓ' ∈ {ℓ, -ℓ}` for the whole cap (the side
is constant along the connected rim minus `p`). So near every point of `α` the cut `T` lies in
`ℓ' ≥ ℓ' p`, and the collar of `α` on the other side misses `T`. The gaps at the ends of `α` are
attached to that collar.

* **Abstract form** (**`exists_collar_side`**): for a cut `D₁ ∪ D₂` along `T = D₁ ∩ D₂`, a set
  `Γ` on a level `ψ = c` whose translates `w + t • v` (`0 < t < ε₀`, `ψ v < 0`) stay in
  `D₁ ∪ D₂`, and a compact preconnected `α ⊆ Γ` near which `T` lies in `ψ ≥ c`, there is one disk
  `D` that contains the collar `z + t • v` of `α` for small `t > 0`, and contains every segment
  `[j, u]` from a point `j ∈ α` whose open part lies in `Γ` off `T`.
  The collar `{z + t • v | z ∈ α, 0 < t < ε}` is preconnected and misses `T` (compactness); a gap
  segment near `j` together with its collar is preconnected, misses `T` and meets the collar of
  `α`.
* **The collar direction of the box** (`exists_collar_vector`): for a flat box chart, the vertical
  vector `v` with `ℓ' v < 0` moves the middle square along the walls.
* **The entry form** (**`IsPetalThinInput.exists_collar_side`**): for a flat cap `E` at the level
  of `p`, one vector `v` such that every compact preconnected nonempty `α ⊆ E ∩ ∂U` has a disk
  `D` of the cut with the collar of `α` and all gap segments at points of `α` in `D`. In
  particular the gaps at the two ends of a cap arc lie in the same disk
  (`IsPetalThinInput.segment_subset_of_collar`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### The collar side, abstract form -/

section Collar

variable {D₁ D₂ T : Set (Fin 3 → ℝ)}

/-- A set inside one of the two disks that shares a point off the cut with a set inside `D` lies
in `D`. -/
theorem subset_of_subset_or_subset (hII : D₁ ∩ D₂ = T) {D B : Set (Fin 3 → ℝ)}
    (hD : D = D₁ ∨ D = D₂) (hB : B ⊆ D₁ ∨ B ⊆ D₂) {x : Fin 3 → ℝ} (hxB : x ∈ B) (hxD : x ∈ D)
    (hxT : x ∉ T) : B ⊆ D := by
  rcases hD with rfl | rfl <;> rcases hB with h | h
  · exact h
  · exact (hxT (hII ▸ ⟨hxD, h hxB⟩)).elim
  · exact (hxT (hII ▸ ⟨h hxB, hxD⟩)).elim
  · exact h

/-- **The collar side of an arc of the cut.** Let the box boundary `D₁ ∪ D₂` be cut along
`T = D₁ ∩ D₂`. Let `Γ ⊆ D₁ ∪ D₂` lie on the level `ψ = c`, and let its translates `w + t • v` for
`0 < t < ε₀` stay in `D₁ ∪ D₂`, where `ψ v < 0`. If near every point of a compact preconnected
nonempty `α ⊆ Γ` the cut lies in `ψ ≥ c`, then one disk `D` contains the collar `z + t • v` of
`α` for small `t > 0` (off `T`), and every segment `[j, u]` from a point `j ∈ α` whose open part
lies in `Γ` off `T`. -/
theorem exists_collar_side (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (hII : D₁ ∩ D₂ = T) {Γ : Set (Fin 3 → ℝ)} (hΓU : Γ ⊆ D₁ ∪ D₂) {v : Fin 3 → ℝ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hΓ : ∀ w ∈ Γ, ∀ t, 0 < t → t < ε₀ → w + t • v ∈ D₁ ∪ D₂)
    (ψ : (Fin 3 → ℝ) →L[ℝ] ℝ) {c : ℝ} (hΓc : ∀ w ∈ Γ, ψ w = c) (hv : ψ v < 0)
    {α : Set (Fin 3 → ℝ)} (hαΓ : α ⊆ Γ) (hαc : IsCompact α) (hαp : IsPreconnected α)
    (hαn : α.Nonempty) (hloc : ∀ z ∈ α, ∀ᶠ x in 𝓝 z, x ∈ T → c ≤ ψ x) :
    ∃ D, (D = D₁ ∨ D = D₂) ∧ (∀ z ∈ α, ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ D \ T) ∧
      ∀ j ∈ α, ∀ u, openSegment ℝ j u ⊆ Γ \ T → segment ℝ j u ⊆ D := by
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  set W : Set (Fin 3 → ℝ) := {x | x ∈ T → c ≤ ψ x} with hW
  have hαW : α ⊆ interior W := fun z hz => mem_interior_iff_mem_nhds.2 (hloc z hz)
  obtain ⟨δ, hδ, hδW⟩ := hαc.exists_thickening_subset_open isOpen_interior hαW
  have hnv : 0 < ‖v‖ + 1 := by positivity
  -- points below the level near `α` are off the cut
  have hbelow : ∀ x ∈ interior W, ψ x < c → x ∉ T := fun x hx hxc hxT =>
    absurd (interior_subset hx hxT) (not_le.2 hxc)
  have hψ : ∀ w ∈ Γ, ∀ t : ℝ, 0 < t → ψ (w + t • v) < c := fun w hw t ht => by
    rw [map_add, map_smul, smul_eq_mul, hΓc w hw]
    linarith [mul_neg_of_pos_of_neg ht hv]
  have hdist : ∀ w t, dist (w + t • v) w = |t| * ‖v‖ := fun w t => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  set ε := min ε₀ (δ / (‖v‖ + 1)) with hε
  have hε0 : 0 < ε := lt_min hε₀ (div_pos hδ hnv)
  have hsmall : ∀ t : ℝ, 0 < t → t < δ / (‖v‖ + 1) → |t| * ‖v‖ < δ := fun t ht htδ => by
    rw [abs_of_pos ht]
    calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith
      _ < δ / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr
      _ = δ := div_mul_cancel₀ δ hnv.ne'
  set f : (Fin 3 → ℝ) × ℝ → Fin 3 → ℝ := fun z => z.1 + z.2 • v with hf
  have hfc : Continuous f := continuous_fst.add (continuous_snd.smul continuous_const)
  -- the collar of `α`
  set Q₀ := f '' (α ×ˢ Ioo 0 ε) with hQ₀
  have hQ₀p : IsPreconnected Q₀ := (hαp.prod isPreconnected_Ioo).image f hfc.continuousOn
  have hQ₀s : ∀ z ∈ α, ∀ t, 0 < t → t < ε → z + t • v ∈ (D₁ ∪ D₂) \ T := by
    intro z hz t ht htε
    refine ⟨hΓ z (hαΓ hz) t ht (htε.trans_le (min_le_left _ _)), hbelow _ (hδW ?_)
      (hψ z (hαΓ hz) t ht)⟩
    exact mem_thickening_iff.2 ⟨z, hz, by
      rw [hdist]; exact hsmall t ht (htε.trans_le (min_le_right _ _))⟩
  have hQ₀sub : Q₀ ⊆ (D₁ ∪ D₂) \ T := by
    rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
    exact hQ₀s z hz t ht.1 ht.2
  have hoff : ∀ A : Set (Fin 3 → ℝ), A ⊆ (D₁ ∪ D₂) \ T → A ∩ (D₁ ∩ D₂) = ∅ := fun A hA =>
    eq_empty_of_forall_notMem fun x ⟨hx, hxT⟩ => (hA hx).2 (hII ▸ hxT)
  obtain ⟨z₀, hz₀⟩ := hαn
  have hmid : z₀ + (ε / 2) • v ∈ Q₀ := ⟨(z₀, ε / 2), ⟨hz₀, by constructor <;> linarith⟩, rfl⟩
  obtain ⟨D, hD, hQ₀D⟩ : ∃ D, (D = D₁ ∨ D = D₂) ∧ Q₀ ⊆ D := by
    rcases subset_or_subset_of_sdiff d₁ d₂ hQ₀p (fun x hx => (hQ₀sub hx).1) (hoff Q₀ hQ₀sub) with
      h | h
    · exact ⟨D₁, Or.inl rfl, h⟩
    · exact ⟨D₂, Or.inr rfl, h⟩
  have hDc : IsClosed D := by rcases hD with rfl | rfl <;> assumption
  -- the closure of a collar
  have hlim : ∀ w : Fin 3 → ℝ, Tendsto (fun t : ℝ => w + t • v) (𝓝[>] 0) (𝓝 w) := fun w => by
    have hc : Continuous fun t : ℝ => w + t • v := continuous_const.add
      (continuous_id.smul continuous_const)
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hz₀D : ∀ z ∈ α, z ∈ D := fun z hz => by
    refine hDc.mem_of_tendsto (hlim z) ?_
    filter_upwards [Ioo_mem_nhdsGT hε0] with t ht using hQ₀D ⟨(z, t), ⟨hz, ht⟩, rfl⟩
  refine ⟨D, hD, fun z hz => ?_, fun j hj u hju => ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hε0] with t ht
    exact ⟨hQ₀D ⟨(z, t), ⟨hz, ht⟩, rfl⟩, (hQ₀s z hz t ht.1 ht.2).2⟩
  · by_cases hju' : j = u
    · subst hju'
      rw [segment_same]
      exact singleton_subset_iff.2 (hz₀D j hj)
    -- a short initial piece of the gap segment and its collar
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 isOpen_interior j (hαW hj)
    have hnu : 0 < dist j u + 1 := by positivity
    set s := min (1 / 2) (r / 2 / (dist j u + 1)) with hs
    have hs0 : 0 < s := lt_min (by norm_num) (div_pos (half_pos hr) hnu)
    have hs1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    set ε' := min ε (r / 2 / (‖v‖ + 1)) with hε'
    have hε'0 : 0 < ε' := lt_min hε0 (div_pos (half_pos hr) hnv)
    set g : ℝ × ℝ → Fin 3 → ℝ := fun z => AffineMap.lineMap j u z.1 + z.2 • v with hg
    have hlc : Continuous fun s : ℝ => AffineMap.lineMap j u s := AffineMap.lineMap_continuous
    have hgc : Continuous g := (hlc.comp continuous_fst).add
      (continuous_snd.smul continuous_const)
    set Q := g '' (Icc 0 s ×ˢ Ioo 0 ε') with hQ
    have hQp : IsPreconnected Q :=
      (isPreconnected_Icc.prod isPreconnected_Ioo).image g hgc.continuousOn
    have hline : ∀ s' ∈ Icc 0 s, AffineMap.lineMap j u s' ∈ Γ := by
      intro s' hs'
      rcases hs'.1.eq_or_lt with h | h
      · rw [← h, AffineMap.lineMap_apply_zero]; exact hαΓ hj
      · refine (hju ?_).1
        rw [openSegment_eq_image_lineMap]
        exact ⟨s', ⟨h, hs'.2.trans_lt hs1⟩, rfl⟩
    have hQsub : Q ⊆ (D₁ ∪ D₂) \ T := by
      rintro _ ⟨⟨s', t⟩, ⟨hs', ht⟩, rfl⟩
      have hl := hline s' hs'
      refine ⟨hΓ _ hl t ht.1 (ht.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
        hbelow _ (hrW ?_) (hψ _ hl t ht.1)⟩
      rw [mem_ball]
      calc dist (AffineMap.lineMap j u s' + t • v) j
          ≤ dist (AffineMap.lineMap j u s' + t • v) (AffineMap.lineMap j u s') +
            dist (AffineMap.lineMap j u s') j := dist_triangle _ _ _
        _ < r / 2 + r / 2 := by
            refine add_lt_add_of_lt_of_le ?_ ?_
            · rw [hdist, abs_of_pos ht.1]
              have ht' : t < r / 2 / (‖v‖ + 1) := ht.2.trans_le (min_le_right _ _)
              calc t * ‖v‖ ≤ t * (‖v‖ + 1) := by nlinarith [ht.1]
                _ < r / 2 / (‖v‖ + 1) * (‖v‖ + 1) := by gcongr
                _ = r / 2 := div_mul_cancel₀ _ hnv.ne'
            · rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg hs'.1]
              have hs'' : s' ≤ r / 2 / (dist j u + 1) := hs'.2.trans (min_le_right _ _)
              calc s' * dist j u ≤ s' * (dist j u + 1) := by nlinarith [hs'.1]
                _ ≤ r / 2 / (dist j u + 1) * (dist j u + 1) := by gcongr
                _ = r / 2 := div_mul_cancel₀ _ hnu.ne'
        _ = r := add_halves r
    have hcommon : j + (ε' / 2) • v ∈ Q ∩ Q₀ := by
      refine ⟨⟨(0, ε' / 2), ⟨⟨le_rfl, hs0.le⟩, by constructor <;> linarith⟩, ?_⟩,
        ⟨(j, ε' / 2), ⟨hj, by constructor <;> linarith [min_le_left ε (r / 2 / (‖v‖ + 1))]⟩,
          rfl⟩⟩
      simp only [hg, AffineMap.lineMap_apply_zero]
    have hQQ₀ : IsPreconnected (Q ∪ Q₀) := hQp.union _ hcommon.1 hcommon.2 hQ₀p
    have hQQ₀sub : Q ∪ Q₀ ⊆ (D₁ ∪ D₂) \ T := union_subset hQsub hQ₀sub
    have hQD : Q ∪ Q₀ ⊆ D := subset_of_subset_or_subset hII hD
      (subset_or_subset_of_sdiff d₁ d₂ hQQ₀ (fun x hx => (hQQ₀sub hx).1) (hoff _ hQQ₀sub))
      (Or.inr hmid) (hQ₀D hmid) (hQ₀sub hmid).2
    -- the point `lineMap j u s` of the open gap segment is in `D`
    set w₀ := AffineMap.lineMap j u s with hw₀
    have hw₀s : w₀ ∈ openSegment ℝ j u := by
      rw [openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1⟩, rfl⟩
    have hw₀D : w₀ ∈ D := by
      refine hDc.mem_of_tendsto (hlim w₀) ?_
      filter_upwards [Ioo_mem_nhdsGT hε'0] with t ht
      exact hQD (Or.inl ⟨(s, t), ⟨⟨hs0.le, le_rfl⟩, ht⟩, rfl⟩)
    have hjuU : openSegment ℝ j u ⊆ (D₁ ∪ D₂) \ T := fun x hx => ⟨hΓU (hju hx).1, (hju hx).2⟩
    exact subset_of_subset_or_subset hII hD (segment_subset_or_of_openSegment d₁ d₂ hII hjuU)
      (openSegment_subset_segment ℝ j u hw₀s) hw₀D (hju hw₀s).2

end Collar

/-! ### The collar direction of a flat box -/

section BoxCollar

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ : ℝ}

/-- **The vertical collar of the middle square.** For an affine chart `e` with first coordinate
`ℓ`, a radius `ρ > 0` and `ℓ' = ± ℓ`, there is a vector `v` with `ℓ' v < 0` that moves every point
of the middle square `e⁻¹' sphere (e p) ρ ∩ {ℓ = ℓ p}` along the box boundary for `0 ≤ t < ρ`. -/
theorem exists_collar_vector (he : ∀ x, e x 0 = ℓ x) {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ' : ℓ' = ℓ ∨ ℓ' = -ℓ) :
    ∃ v : Fin 3 → ℝ, ℓ' v < 0 ∧ ∀ w ∈ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p}, ∀ t : ℝ,
      0 ≤ t → t < ρ → w + t • v ∈ e ⁻¹' sphere (e p) ρ := by
  obtain ⟨σ, hσ, hσℓ⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ x, ℓ' x = σ * ℓ x := by
    rcases hℓ' with rfl | rfl
    · exact ⟨1, by simp, fun x => by simp⟩
    · exact ⟨-1, by simp, fun x => by simp⟩
  set v : Fin 3 → ℝ := e.symm (e 0 + Pi.single 0 (-σ)) with hv
  have hev : ∀ x : Fin 3 → ℝ, ∀ t : ℝ, e (x + t • v) = e x + t • Pi.single 0 (-σ) := by
    intro x t
    have h1 : e (x + t • v) = e.toAffineEquiv.linear (t • v) + e x := by
      have := e.toAffineEquiv.map_vadd x (t • v)
      simpa [vadd_eq_add, add_comm] using this
    have h2 : e.toAffineEquiv.linear v = Pi.single 0 (-σ) := by
      have := e.toAffineEquiv.map_vadd 0 v
      simp only [vadd_eq_add, add_zero] at this
      have h3 : e v = e 0 + Pi.single 0 (-σ) := by rw [hv]; exact e.apply_symm_apply _
      have h4 : e v = e.toAffineEquiv.linear v + e 0 := this
      rw [h3] at h4
      have := congrArg (· - e 0) h4
      simpa [add_sub_cancel_right, add_comm] using this.symm
    rw [h1, map_smul, h2, add_comm]
  have hℓv : ℓ v = -σ := by
    have h := he (0 + (1 : ℝ) • v)
    rw [hev] at h
    simp only [zero_add, one_smul, Pi.add_apply, Pi.single_eq_same] at h
    rw [← h, he 0, map_zero, zero_add]
  refine ⟨v, ?_, ?_⟩
  · rw [hσℓ, hℓv]
    have : σ * -σ = -(σ * σ) := by ring
    rw [this, ← abs_mul_abs_self, hσ]
    norm_num
  · rintro w ⟨hw, hwl⟩ t ht htρ
    rw [mem_preimage, mem_sphere, dist_eq_norm] at hw ⊢
    rw [hev]
    have hw0 : (e w - e p) 0 = 0 := by rw [Pi.sub_apply, he, he, hwl, sub_self]
    set y := e w - e p with hy
    have hyt : e w + t • Pi.single 0 (-σ) - e p = y + t • Pi.single 0 (-σ) := by
      rw [hy]; abel
    rw [hyt]
    have hρ0 : 0 ≤ ρ := hw ▸ norm_nonneg y
    have hcoord : ∀ k : Fin 3, k ≠ 0 →
        (y + t • (Pi.single (0 : Fin 3) (-σ) : Fin 3 → ℝ)) k = y k := fun k hk => by
      simp [Pi.single_eq_of_ne hk]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hρ0).2 fun k => ?_) ?_
    · by_cases hk : k = 0
      · subst hk
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, hw0, zero_add,
          Real.norm_eq_abs, abs_mul, abs_neg, hσ, mul_one, abs_of_nonneg ht]
        exact htρ.le
      · rw [hcoord k hk, ← hw]; exact norm_le_pi_norm y k
    · rw [← hw]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
      by_cases hk : k = 0
      · subst hk; rw [hw0, norm_zero]; exact norm_nonneg _
      · rw [← hcoord k hk]; exact norm_le_pi_norm _ k

end BoxCollar

/-! ### The entry form: the collar side of a flat cap -/

section EntryCollar

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
  {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {ρ : ℝ} {D₁ D₂ : Set (Fin 3 → ℝ)}

/-- **The collar side of a flat cap at the box.** Let `E` be a flat cap at the level of `p` of a
relaxed thin piece with level data, and let the boundary of a flat box of radius `ρ > 0` be cut
along the link `T = S ∩ ∂U` into planar PL disks `D₁`, `D₂`. Then there is one vertical vector
`v` such that every compact preconnected nonempty `α ⊆ E ∩ ∂U` has a disk `D` of the cut that
contains the collar `z + t • v` (small `t > 0`) of `α` and every segment `[j, u]` from a point
`j ∈ α` whose open part lies on the middle square off `T`. So the gaps at the two ends of a cap
arc lie in the same disk: there is no "Z". -/
theorem IsPetalThinInput.exists_collar_side (hℓ : ℓ ≠ 0)
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ)
    (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (hU : D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ) (hII : D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ) :
    ∃ v : Fin 3 → ℝ, ∀ α ⊆ E ∩ e ⁻¹' Metric.sphere (e p) ρ, IsCompact α → IsPreconnected α →
      α.Nonempty → ∃ D, (D = D₁ ∨ D = D₂) ∧
        (∀ z ∈ α, ∀ᶠ t in 𝓝[>] (0 : ℝ), z + t • v ∈ D \ (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) ∧
        ∀ j ∈ α, ∀ u, openSegment ℝ j u ⊆
          (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ (S ∩ e ⁻¹' Metric.sphere (e p) ρ) →
          segment ℝ j u ⊆ D := by
  obtain ⟨ℓ', hℓ', hside⟩ := hI.exists_side hℓ hD hE hEl
  obtain ⟨v, hv, hvU⟩ := exists_collar_vector (p := p) (ρ := ρ) he hℓ'
  have hℓ'eq : ∀ x, ℓ x = ℓ p → ℓ' x = ℓ' p := fun x hx => by
    rcases hℓ' with rfl | rfl
    · exact hx
    · simp [hx]
  refine ⟨v, fun α hα hαc hαp hαn => ?_⟩
  refine FCT.Geometry.exists_collar_side d₁ d₂ hII (Γ := e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p})
    (fun w hw => hU ▸ hw.1) hρ (fun w hw t ht htρ => hU ▸ hvU w hw t ht.le htρ) ℓ'
    (c := ℓ' p) (fun w hw => hℓ'eq w hw.2) hv
    (fun z hz => ⟨(hα hz).2, hEl (hα hz).1⟩) hαc hαp hαn fun z hz => ?_
  have hzp : z ≠ p := fun h => by
    have := (hα hz).2
    rw [h, mem_preimage, mem_sphere, dist_self] at this
    exact hρ.ne this
  filter_upwards [hside z (hα hz).1 hzp] with x hx hxT
  by_cases hxE : x ∈ E
  · exact (hℓ'eq x (hEl hxE)).ge
  · exact (hx hxT.1 hxE).le

/-- **No "Z" at a cap arc**: two gap segments starting at points of the same compact preconnected
part `α` of a flat cap on the box boundary lie in the same disk of the cut. -/
theorem IsPetalThinInput.segment_subset_of_collar (hℓ : ℓ ≠ 0)
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ)
    (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (hU : D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ) (hII : D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ)
    {α : Set (Fin 3 → ℝ)} (hα : α ⊆ E ∩ e ⁻¹' Metric.sphere (e p) ρ) (hαc : IsCompact α)
    (hαp : IsPreconnected α) {j j' u u' : Fin 3 → ℝ} (hj : j ∈ α) (hj' : j' ∈ α)
    (hu : openSegment ℝ j u ⊆
      (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ (S ∩ e ⁻¹' Metric.sphere (e p) ρ))
    (hu' : openSegment ℝ j' u' ⊆
      (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) :
    (segment ℝ j u ⊆ D₁ ∧ segment ℝ j' u' ⊆ D₁) ∨ (segment ℝ j u ⊆ D₂ ∧ segment ℝ j' u' ⊆ D₂) := by
  obtain ⟨v, hv⟩ := hI.exists_collar_side hℓ hD hE hEl he hρ d₁ d₂ hU hII
  obtain ⟨D, hDD, -, hseg⟩ := hv α hα hαc hαp ⟨j, hj⟩
  rcases hDD with rfl | rfl
  · exact Or.inl ⟨hseg j hj u hu, hseg j' hj' u' hu'⟩
  · exact Or.inr ⟨hseg j hj u hu, hseg j' hj' u' hu'⟩

end EntryCollar

end FCT.Geometry
