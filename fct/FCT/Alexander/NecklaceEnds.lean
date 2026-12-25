module

public import FCT.Alexander.NecklaceSlice

/-!
# The ends of the cap traces on the middle square

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10):
the caps of the level of `p` meet the middle square `γ = e⁻¹' sphere (e p) ρ ∩ {ℓ = ℓ p}` of a
small box in finitely many arcs and points, so with finitely many extra vertices every edge of a
polygon along `γ` lies in a cap or has its open part off the caps.

* **Finite traces of segment unions** (`eventually_finite_segment_inter_sphere`,
  **`IsSegmentUnion.eventually_finite_inter_sphere`**): a finite union of segments meets the
  boundary of the box `e⁻¹' closedBall (e p) ρ` in finitely many points for every small `ρ > 0`
  (a segment along which a coordinate of `e` is not constant meets each of the two walls of that
  coordinate at most once; a constant coordinate misses the walls once `ρ` differs from it).
* **Rim polygons of caps** (**`PLHomeo.isSegmentUnion_chartRim`**): the rim of a planar PL disk
  in a level is a finite union of segments (the image of a simple polygon of the plane under the
  lift `chartLift`).
* **Locally constant traces** (**`IsPreconnected.subset_or_disjoint_of_locally`**): a preconnected
  part of `Γ \ V` lies in `Z` or misses it, if every point of `Γ \ V` has a neighbourhood whose
  part in `Γ` lies in `Z` or which misses `Z`.
* **The level caps off their rims** (**`exists_open_levelCaps_of_notMem_chartRim`**): a point of
  the level on the rim of no cap has a neighbourhood whose part in the level lies in the caps, or
  which misses the caps.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Finite traces of segment unions on the box boundary -/

section FiniteTrace

variable {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {p : Fin 3 → ℝ}

/-- Every real number `c` is avoided by all small positive radii. -/
theorem eventually_nhdsGT_zero_ne (c : ℝ) : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ ≠ c := by
  by_cases hc : 0 < c
  · filter_upwards [Ioo_mem_nhdsGT hc] with ρ hρ using hρ.2.ne
  · filter_upwards [self_mem_nhdsWithin] with ρ hρ
    exact fun h => hc (h ▸ hρ)

/-- A coordinate of the chart along a segment is affine in the parameter. -/
theorem chart_lineMap_apply (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) (x y : Fin 3 → ℝ) (t : ℝ)
    (k : Fin 3) : e (AffineMap.lineMap x y t) k = e x k + t * (e y k - e x k) := by
  have h : e (AffineMap.lineMap x y t) = AffineMap.lineMap (e x) (e y) t :=
    e.toAffineEquiv.toAffineMap.apply_lineMap x y t
  rw [h, AffineMap.lineMap_apply_module]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A point of the boundary of the box `e⁻¹' closedBall (e p) ρ` has a coordinate at distance `ρ`
from that of `p`. -/
theorem exists_abs_eq_of_mem_sphere {x : Fin 3 → ℝ} {ρ : ℝ}
    (hx : x ∈ e ⁻¹' sphere (e p) ρ) : ∃ k : Fin 3, |e x k - e p k| = ρ := by
  have hx' : ‖e x - e p‖ = ρ := by rw [← dist_eq_norm]; exact hx
  have hle : ∀ k, |e x k - e p k| ≤ ρ := fun k => by
    rw [← Real.norm_eq_abs, ← hx', ← Pi.sub_apply]; exact norm_le_pi_norm _ k
  by_contra h
  push Not at h
  have hlt : ∀ k, |e x k - e p k| < ρ := fun k => lt_of_le_of_ne (hle k) (h k)
  have hρ : 0 < ρ := (abs_nonneg _).trans_lt (hlt 0)
  have : ‖e x - e p‖ < ρ := (pi_norm_lt_iff hρ).2 fun k => by
    rw [Real.norm_eq_abs, Pi.sub_apply]; exact hlt k
  exact this.ne hx'

/-- **A segment meets the boundary of a small box in finitely many points.** -/
theorem eventually_finite_segment_inter_sphere (x y : Fin 3 → ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (segment ℝ x y ∩ e ⁻¹' sphere (e p) ρ).Finite := by
  have hk : ∀ k : Fin 3, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      {z | z ∈ segment ℝ x y ∧ |e z k - e p k| = ρ}.Finite := by
    intro k
    by_cases hβ : e y k - e x k = 0
    · filter_upwards [eventually_nhdsGT_zero_ne |e x k - e p k|] with ρ hρ
      refine Set.Finite.subset finite_empty fun z ⟨hz, hzρ⟩ => hρ ?_
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, -, rfl⟩ := hz
      rw [chart_lineMap_apply, hβ, mul_zero, add_zero] at hzρ
      exact hzρ.symm
    · refine Eventually.of_forall fun ρ => ?_
      refine ((finite_singleton (AffineMap.lineMap x y ((e p k + ρ - e x k) / (e y k - e x k)))).insert
        (AffineMap.lineMap x y ((e p k - ρ - e x k) / (e y k - e x k)))).subset ?_
      rintro z ⟨hz, hzρ⟩
      rw [segment_eq_image_lineMap] at hz
      obtain ⟨t, -, rfl⟩ := hz
      rw [chart_lineMap_apply] at hzρ
      have hρ0 : 0 ≤ ρ := hzρ ▸ abs_nonneg _
      rcases (abs_eq hρ0).1 hzρ with h | h
      · refine Or.inr (mem_singleton_iff.2 ?_)
        congr 1
        field_simp
        linarith
      · refine Or.inl ?_
        congr 1
        field_simp
        linarith
  filter_upwards [eventually_all.2 hk] with ρ hρ
  refine (Set.finite_iUnion hρ).subset fun z ⟨hz, hzs⟩ => ?_
  obtain ⟨k, hk⟩ := exists_abs_eq_of_mem_sphere hzs
  exact mem_iUnion.2 ⟨k, hz, hk⟩

/-- **A finite union of segments meets the boundary of a small box in finitely many points.** -/
theorem IsSegmentUnion.eventually_finite_inter_sphere {K : Set (Fin 3 → ℝ)}
    (hK : IsSegmentUnion K) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (K ∩ e ⁻¹' sphere (e p) ρ).Finite := by
  obtain ⟨s, rfl⟩ := hK
  filter_upwards [(Finset.eventually_all (I := s)).2 fun σ _ =>
    eventually_finite_segment_inter_sphere (e := e) (p := p) σ.1 σ.2] with ρ hρ
  rw [iUnion₂_inter]
  exact Set.Finite.biUnion s.finite_toSet fun σ hσ => hρ σ hσ

end FiniteTrace

/-! ### Rim polygons of caps -/

section RimPolygon

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)}

/-- **The rim of a planar PL disk in a level is a finite union of segments.** -/
theorem PLHomeo.isSegmentUnion_chartRim (he : ∀ x, e x 0 = ℓ x) {E : Set (Fin 3 → ℝ)} {r : ℝ}
    (hE : E ⊆ {x | ℓ x = r}) (Ψ : PLHomeo E (closedDisk 2)) : IsSegmentUnion (chartRim Ψ) := by
  obtain ⟨φ⟩ := (Ψ.isPLBallFilling_chartTail he hE).nonempty_plHomeo_diskBoundary
  obtain ⟨l, -, hl⟩ := φ.exists_isSimplePolygon
  have h : chartLift e r '' (chartTail e '' chartRim Ψ) = chartRim Ψ := by
    rw [image_image]
    conv_rhs => rw [← image_id (chartRim Ψ)]
    exact image_congr fun x hx => chartLift_chartTail he (hE (chartRim_subset Ψ hx))
  rw [← h, ← hl]
  exact (isSegmentUnion_polygonSet l).image _

/-- **The rim of a planar PL disk in a level meets the boundary of a small box in finitely many
points.** -/
theorem PLHomeo.eventually_finite_chartRim_inter_sphere (he : ∀ x, e x 0 = ℓ x)
    {E : Set (Fin 3 → ℝ)} {r : ℝ} (hE : E ⊆ {x | ℓ x = r}) (Ψ : PLHomeo E (closedDisk 2))
    (p : Fin 3 → ℝ) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (chartRim Ψ ∩ e ⁻¹' sphere (e p) ρ).Finite :=
  (Ψ.isSegmentUnion_chartRim he hE).eventually_finite_inter_sphere

end RimPolygon

/-! ### Locally constant traces -/

section Locally

variable {α : Type*} [TopologicalSpace α]

/-- **A preconnected set on which `Z` is locally all or nothing lies in `Z` or misses it.** If
every point of `Γ \ V` has an open neighbourhood whose part in `Γ` lies in `Z`, or which misses
`Z`, then every preconnected `Q ⊆ Γ \ V` lies in `Z` or misses `Z`. -/
theorem IsPreconnected.subset_or_disjoint_of_locally {Z Γ V Q : Set α}
    (hloc : ∀ x ∈ Γ \ V, ∃ O, IsOpen O ∧ x ∈ O ∧ (O ∩ Γ ⊆ Z ∨ Disjoint O Z))
    (hQ : IsPreconnected Q) (hQΓ : Q ⊆ Γ \ V) : Q ⊆ Z ∨ Disjoint Q Z := by
  set U₁ := ⋃₀ {O | IsOpen O ∧ O ∩ Γ ⊆ Z} with hU₁
  set U₂ := ⋃₀ {O | IsOpen O ∧ Disjoint O Z} with hU₂
  have h1 : IsOpen U₁ := isOpen_sUnion fun O hO => hO.1
  have h2 : IsOpen U₂ := isOpen_sUnion fun O hO => hO.1
  have hcov : Q ⊆ U₁ ∪ U₂ := fun x hx => by
    obtain ⟨O, hO, hxO, h | h⟩ := hloc x (hQΓ hx)
    · exact Or.inl (mem_sUnion_of_mem hxO ⟨hO, h⟩)
    · exact Or.inr (mem_sUnion_of_mem hxO ⟨hO, h⟩)
  have hdisj : Q ∩ (U₁ ∩ U₂) = ∅ := by
    refine eq_empty_of_forall_notMem fun x ⟨hx, hx1, hx2⟩ => ?_
    obtain ⟨O₁, ⟨_, hO₁⟩, hxO₁⟩ := mem_sUnion.1 hx1
    obtain ⟨O₂, ⟨_, hO₂⟩, hxO₂⟩ := mem_sUnion.1 hx2
    exact Set.disjoint_left.1 hO₂ hxO₂ (hO₁ ⟨hxO₁, (hQΓ hx).1⟩)
  rcases isPreconnected_iff_subset_of_disjoint.1 hQ U₁ U₂ h1 h2 hcov hdisj with h | h
  · left
    intro x hx
    obtain ⟨O, ⟨_, hO⟩, hxO⟩ := mem_sUnion.1 (h hx)
    exact hO ⟨hxO, (hQΓ hx).1⟩
  · right
    refine Set.disjoint_left.2 fun x hx hxZ => ?_
    obtain ⟨O, ⟨_, hO⟩, hxO⟩ := mem_sUnion.1 (h hx)
    exact Set.disjoint_left.1 hO hxO hxZ

end Locally

/-! ### The level caps off their rims -/

section LevelCaps

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- The caps of a finite family of planar PL disks at the level of `p` form a closed set. -/
theorem isClosed_levelCaps (hf : 𝓔.Finite)
    (hdisk : ∀ E ∈ 𝓔, Nonempty (PLHomeo E (closedDisk 2))) : IsClosed (levelCaps 𝓔 ℓ p) := by
  unfold levelCaps
  exact (hf.subset (t := {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}}) fun E hE => hE.1).isClosed_sUnion
    fun E (hE : E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}) =>
      ((hdisk E hE.1).some.isCompact (isCompact_closedDisk 2)).isClosed

/-- **A point of the level on the rim of no cap**: some neighbourhood of it meets the level only
in the caps, or misses the caps. -/
theorem exists_open_levelCaps_of_notMem_chartRim (hℓ : ℓ ≠ 0) (hf : 𝓔.Finite)
    (hdisk : ∀ E ∈ 𝓔, Nonempty (PLHomeo E (closedDisk 2))) {x : Fin 3 → ℝ}
    (hrim : ∀ E ∈ 𝓔, E ⊆ {y | ℓ y = ℓ p} → ∀ Ψ : PLHomeo E (closedDisk 2), x ∉ chartRim Ψ) :
    ∃ O, IsOpen O ∧ x ∈ O ∧
      (O ∩ {y | ℓ y = ℓ p} ⊆ levelCaps 𝓔 ℓ p ∨ Disjoint O (levelCaps 𝓔 ℓ p)) := by
  by_cases hx : x ∈ levelCaps 𝓔 ℓ p
  · obtain ⟨E, ⟨hE, hEl⟩, hxE⟩ := mem_sUnion.1 hx
    obtain ⟨Ψ⟩ := hdisk E hE
    obtain ⟨ε, hε, hb⟩ := exists_ball_inter_level_subset hℓ Ψ hEl hxE (hrim E hE hEl Ψ)
    exact ⟨ball x ε, isOpen_ball, mem_ball_self hε, Or.inl fun y hy =>
      mem_sUnion_of_mem (hb hy) ⟨hE, hEl⟩⟩
  · exact ⟨(levelCaps 𝓔 ℓ p)ᶜ, (isClosed_levelCaps hf hdisk).isOpen_compl, hx,
      Or.inr disjoint_compl_left⟩

end LevelCaps

end FCT.Geometry
