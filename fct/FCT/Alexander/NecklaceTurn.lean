module

public import FCT.Alexander.NecklaceEnds

/-!
# A polygon along the middle square goes straight through the points off the corners

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10):
the crossing lemma `IsPetalThinInput.subset_and_subset_or_of_petal` needs a crossing point `q`
of the middle square strictly between its two neighbours. For a simple polygon whose set lies in
the middle square `e⁻¹' sphere (e p) ρ ∩ {ℓ = ℓ p}`, this holds at every vertex off the corners of
the square.

* `chart_eq_lineMap_of_coord`: points of `ℝ³` agreeing in the chart off one coordinate.
* **`IsSimplePolygon.mem_openSegment_of_wall`**: near a vertex `q` off the corners the box
  boundary is a wall plane (`exists_wall_nbhd`), so both edges at `q` keep the wall coordinate and
  the level; the three points lie on a line, and since two edges of a simple polygon meet only in
  common ends, `q` lies strictly between its neighbours.
* `IsSimplePolygon.isSimplePath_of_cons`: dropping a vertex of a simple polygon leaves a simple
  path (for the petal arcs of `IsSimplePolygon.eventually_box_arc`).

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

section Turn

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
  {ρ : ℝ}

/-- Points whose chart coordinates agree off the coordinate `j`, with the `j`-th coordinate of `z`
on the line through those of `x` and `y`: `z` is the corresponding point of the line `xy`. -/
theorem chart_eq_lineMap_of_coord {x y z : Fin 3 → ℝ} {t : ℝ} {j : Fin 3}
    (h : ∀ k, k ≠ j → e x k = e y k ∧ e z k = e y k)
    (hj : e z j = e x j + t * (e y j - e x j)) : z = AffineMap.lineMap x y t := by
  apply e.injective
  funext k
  rw [chart_lineMap_apply]
  by_cases hk : k = j
  · subst hk; exact hj
  · obtain ⟨h1, h2⟩ := h k hk
    rw [h1, h2]
    ring

/-- **A simple polygon along the middle square goes straight through its vertices off the
corners.** If the set of a simple polygon lies in the middle square `e⁻¹' sphere (e p) ρ ∩
{ℓ = ℓ p}` of a flat box chart, and `(u, q)`, `(q, w)` are consecutive edges with `q` off the
corners, then `q` lies strictly between `u` and `w`. -/
theorem IsSimplePolygon.mem_openSegment_of_wall {g : List (Fin 3 → ℝ)} (hg : IsSimplePolygon g)
    (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ)
    (hgS : polygonSet g ⊆ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) {u q w : Fin 3 → ℝ}
    (hu : (u, q) ∈ cycleEdges g) (hw : (q, w) ∈ cycleEdges g)
    (hcorner : |e q 1 - e p 1| ≠ |e q 2 - e p 2|) : q ∈ openSegment ℝ u w := by
  have hsu : segment ℝ u q ⊆ polygonSet g := segment_subset_polygonSet hu
  have hsw : segment ℝ q w ⊆ polygonSet g := segment_subset_polygonSet hw
  have hq : q ∈ e ⁻¹' sphere (e p) ρ ∩ {x | ℓ x = ℓ p} := hgS (hsw (left_mem_segment ℝ q w))
  have huq : u ≠ q := hg.fst_ne_snd hu
  have hqw : q ≠ w := hg.fst_ne_snd hw
  obtain ⟨i, s, O, hi0, hs, hO, hqO, hwall⟩ := exists_wall_nbhd he hρ hq.1 hq.2 hcorner
  have hs0 : s ≠ 0 := fun h => by rw [h, abs_zero] at hs; exact zero_ne_one hs
  have hsq : s * (e q i - e p i) = ρ := by
    have : q ∈ e ⁻¹' sphere (e p) ρ ∩ O := ⟨hq.1, hqO⟩
    rw [hwall] at this
    exact this.1
  -- the wall coordinate is constant along the edges at `q`
  have hconst : ∀ v, segment ℝ q v ⊆ polygonSet g → e v i = e q i := by
    intro v hv
    have hcont : Continuous fun t : ℝ => AffineMap.lineMap q v t :=
      AffineMap.lineMap_continuous
    have hpre : ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap q v t ∈ O :=
      nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
        (by rw [AffineMap.lineMap_apply_zero]; exact hO.mem_nhds hqO))
    obtain ⟨t, htO, ht0, ht1⟩ := (hpre.and (Ioo_mem_nhdsGT one_pos)).exists
    have hxs : AffineMap.lineMap q v t ∈ segment ℝ q v := by
      rw [segment_eq_image_lineMap]; exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
    have hx : AffineMap.lineMap q v t ∈ e ⁻¹' sphere (e p) ρ ∩ O := ⟨(hgS (hv hxs)).1, htO⟩
    rw [hwall] at hx
    have h1 : s * (e (AffineMap.lineMap q v t) i - e p i) = ρ := hx.1
    rw [chart_lineMap_apply] at h1
    have h2 : s * t * (e v i - e q i) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (mul_ne_zero hs0 ht0.ne')
    · linarith
  have hui : e u i = e q i := hconst u (by rw [segment_symm]; exact hsu)
  have hwi : e w i = e q i := hconst w hsw
  have hlev : ∀ v, v ∈ polygonSet g → e v 0 = e q 0 := fun v hv => by
    rw [he, he, (hgS hv).2, hq.2]
  have hu0 : e u 0 = e q 0 := hlev u (hsu (left_mem_segment ℝ u q))
  have hw0 : e w 0 = e q 0 := hlev w (hsw (right_mem_segment ℝ q w))
  -- the remaining plane coordinate
  obtain ⟨j, hj0, hji, hk⟩ : ∃ j : Fin 3, j ≠ 0 ∧ j ≠ i ∧ ∀ k, k = 0 ∨ k = i ∨ k = j := by
    fin_cases i
    · exact absurd rfl hi0
    · exact ⟨2, by decide, by decide, by decide⟩
    · exact ⟨1, by decide, by decide, by decide⟩
  have hoff : ∀ v, e v 0 = e q 0 → e v i = e q i → ∀ k, k ≠ j → e v k = e q k := by
    intro v h0 hi k hkj
    rcases hk k with rfl | rfl | rfl
    · exact h0
    · exact hi
    · exact absurd rfl hkj
  have huo := hoff u hu0 hui
  have hwo := hoff w hw0 hwi
  set a := e u j - e q j with ha
  set c := e w j - e q j with hc
  have ha0 : a ≠ 0 := fun h => huq (e.injective (funext fun k => by
    by_cases hkj : k = j
    · subst hkj; linarith
    · exact huo k hkj))
  have hc0 : c ≠ 0 := fun h => hqw (e.injective (funext fun k => by
    by_cases hkj : k = j
    · subst hkj; linarith
    · exact (hwo k hkj).symm))
  have huw : u ≠ w := by
    rintro rfl
    have hne : (u, q) ≠ (q, u) := fun h => huq (Prod.mk.inj h).1
    have hsub := hg.segment_inter_subset _ hu _ hw hne
    rw [segment_symm ℝ q u, inter_self] at hsub
    exact huq (eq_of_segment_subset_pair fun x hx => (hsub hx).1)
  -- the neighbours lie on opposite sides of `q` along the line
  have hac : a * c < 0 := by
    by_contra hpos
    push Not at hpos
    have hpos' : 0 < a * c := lt_of_le_of_ne hpos (mul_ne_zero ha0 hc0).symm
    rcases le_or_gt |a| |c| with hle | hlt
    · -- `u` lies on the edge `[q, w]`
      have hu' : u = AffineMap.lineMap q w (a / c) := chart_eq_lineMap_of_coord
        (fun k hk => ⟨(hwo k hk).symm, (huo k hk).trans (hwo k hk).symm⟩) (by
          rw [← hc, div_mul_cancel₀ a hc0, ha]; ring)
      have hmem : u ∈ segment ℝ q w := by
        rw [segment_eq_image_lineMap]
        refine ⟨a / c, ⟨?_, ?_⟩, hu'.symm⟩
        · have : 0 < a / c := by
            have := div_pos_iff.2 (by
              rcases lt_or_gt_of_ne ha0 with h | h
              · exact Or.inr ⟨h, by nlinarith⟩
              · exact Or.inl ⟨h, by nlinarith⟩ : (0 < a ∧ 0 < c) ∨ (a < 0 ∧ c < 0))
            exact this
          exact this.le
        · have : |a / c| ≤ 1 := by
            rw [abs_div]; exact div_le_one_of_le₀ hle (abs_nonneg _)
          exact (le_abs_self _).trans this
      have := hg.segment_inter_subset _ hu _ hw (fun h => huq (Prod.mk.inj h).1)
        ⟨left_mem_segment ℝ u q, hmem⟩
      rcases this.2 with h | h
      · exact huq h
      · exact huw h
    · -- `w` lies on the edge `[u, q]`
      have hw' : w = AffineMap.lineMap q u (c / a) := chart_eq_lineMap_of_coord
        (fun k hk => ⟨(huo k hk).symm, (hwo k hk).trans (huo k hk).symm⟩) (by
          rw [← ha, div_mul_cancel₀ c ha0, hc]; ring)
      have hmem : w ∈ segment ℝ u q := by
        rw [segment_symm, segment_eq_image_lineMap]
        refine ⟨c / a, ⟨?_, ?_⟩, hw'.symm⟩
        · have : 0 < c / a := by
            have := div_pos_iff.2 (by
              rcases lt_or_gt_of_ne hc0 with h | h
              · exact Or.inr ⟨h, by nlinarith⟩
              · exact Or.inl ⟨h, by nlinarith⟩ : (0 < c ∧ 0 < a) ∨ (c < 0 ∧ a < 0))
            exact this
          exact this.le
        · have : |c / a| ≤ 1 := by
            rw [abs_div]; exact div_le_one_of_le₀ hlt.le (abs_nonneg _)
          exact (le_abs_self _).trans this
      have := hg.segment_inter_subset _ hu _ hw (fun h => huq (Prod.mk.inj h).1)
        ⟨hmem, right_mem_segment ℝ q w⟩
      rcases this.1 with h | h
      · exact huw h.symm
      · exact hqw h.symm
  -- so `q` is strictly between them
  have hac' : a - c ≠ 0 := fun h => by
    have : a = c := by linarith
    rw [this] at hac
    nlinarith [mul_self_nonneg c]
  have ht : 0 < a / (a - c) ∧ a / (a - c) < 1 := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · have hc' : 0 < c := by
        by_contra hc'; push Not at hc'; nlinarith
      have hd : a - c < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg h hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
    · have hc' : c < 0 := by
        by_contra hc'; push Not at hc'; nlinarith
      have hd : 0 < a - c := by linarith
      exact ⟨div_pos h hd, (div_lt_one hd).2 (by linarith)⟩
  rw [openSegment_eq_image_lineMap]
  refine ⟨a / (a - c), ht, (chart_eq_lineMap_of_coord
    (fun k hk => ⟨(huo k hk).trans (hwo k hk).symm, (hwo k hk).symm⟩) ?_).symm⟩
  have h1 : e u j = e q j + a := by rw [ha]; ring
  have h2 : e w j = e q j + c := by rw [hc]; ring
  rw [h1, h2]
  field_simp
  ring

end Turn

section Tail

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Dropping a vertex of a simple polygon leaves a simple path.** -/
theorem IsSimplePolygon.isSimplePath_of_cons {p : E} {l : List E}
    (h : IsSimplePolygon (p :: l)) : IsSimplePath l :=
  ⟨(List.nodup_cons.1 h.nodup).2, fun e he f hf hef =>
    h.segment_inter_subset e (mem_cycleEdges_cons_of_mem_pathEdges he) f
      (mem_cycleEdges_cons_of_mem_pathEdges hf) hef⟩

end Tail

end FCT.Geometry
