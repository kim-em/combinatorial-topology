module

public import FCT.Alexander.PolygonCircle
public import FCT.Alexander.LocalCone
public import FCT.Alexander.Slice
public import Mathlib.Analysis.Normed.Module.Connected

/-!
# Links of points of polyhedral surfaces are PL circles

Let `S ⊆ ℝ³` be a compact polyhedral set that is locally planar (`IsLocallyPlanar`, e.g. a PL
2-sphere) and `x ∈ S`. For every small `δ > 0` the trace `S ∩ sphere x δ` of `S` on the boundary of
the cube of radius `δ` about `x` (sup norm) is a single simple polygon, hence a PL circle, and
`S ∩ closedBall x δ` is the cone from `x` over it (`IsLocallyPlanar.eventually_link`,
`IsLocallyPlanar.eventually_link_plHomeo`, `PLHomeo.eventually_link_plHomeo`). This is step B of
the collar plan for the cancellation lemma of the native Alexander theorem (PLAN §5.2 W3, step 10;
Hatcher, *Notes on Basic 3-Manifold Topology*, Lemma 1.3; Rourke–Sanderson, *Introduction to
Piecewise-Linear Topology*, Ch. 1–2, links in polyhedra and in combinatorial manifolds).

* **The trace is a disjoint union of simple polygons** (`exists_link_polygons`). The sup-norm
  sphere is not a level of a linear form, so the slice theorem (`IsLocallyPlanar.exists_slice_polygons`)
  is applied to the **lift** `y ↦ (‖y - x‖, y)` of `S` into `ℝ⁴`: the lift is PL, so a subdivision
  of a triangulation of `S` makes it affine on every simplex (Tau Ceti
  `IsPLOn.exists_isSubdivision_eqOn`); the image complex (Tau Ceti `SimplicialComplex.map`) is
  locally planar, and the level `δ` of its first coordinate misses all its vertices once `δ` is below
  the distances from `x` to the vertices other than `x`. Its slice polygons project to simple
  polygons in `ℝ³`.
* **The trace is connected** (`IsLocallyPlanar.isPreconnected_inter_sphere`): a planar chart at `x`
  carries a punctured closed disc (preconnected, `isPreconnected_closedBall_diff_singleton`) onto a
  punctured neighbourhood of `x` in `S`, and the radial projection onto the sphere maps it onto the
  whole trace, by the cone property. So exactly one polygon occurs.
* A simple polygon is a PL circle (`IsSimplePolygon.nonempty_plHomeo`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Punctured discs are preconnected -/

/-- A punctured closed disc in the plane is preconnected: it is the image of the punctured plane
under the radial retraction `z ↦ c + min 1 (ρ / ‖z - c‖) • (z - c)`. -/
theorem isPreconnected_closedBall_diff_singleton (c : Fin 2 → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (closedBall c ρ \ {c}) := by
  set f : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z => c + min 1 (ρ / ‖z - c‖) • (z - c) with hf
  have hrank : 1 < Module.rank ℝ (Fin 2 → ℝ) := by
    rw [rank_fin_fun]
    norm_num
  have hcon := (isConnected_compl_singleton_of_one_lt_rank hrank c).isPreconnected
  have hfc : ContinuousOn f {c}ᶜ := by
    refine continuousOn_const.add (ContinuousOn.smul (continuous_min.comp_continuousOn
      (continuousOn_const.prodMk (continuousOn_const.div (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
        fun z hz => norm_ne_zero_iff.2 (sub_ne_zero.2 hz)))) (continuous_id.sub
          continuous_const).continuousOn)
  have himg : f '' {c}ᶜ = closedBall c ρ \ {c} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hzc : 0 < ‖z - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
      have hpos : 0 < min 1 (ρ / ‖z - c‖) := lt_min one_pos (div_pos hρ hzc)
      have hnorm : ‖f z - c‖ = min 1 (ρ / ‖z - c‖) * ‖z - c‖ := by
        simp only [hf, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
      refine ⟨?_, ?_⟩
      · rw [mem_closedBall, dist_eq_norm, hnorm]
        calc min 1 (ρ / ‖z - c‖) * ‖z - c‖ ≤ ρ / ‖z - c‖ * ‖z - c‖ := by
              gcongr
              exact min_le_right _ _
          _ = ρ := div_mul_cancel₀ _ hzc.ne'
      · intro hw
        have : ‖f z - c‖ = 0 := by rw [mem_singleton_iff.1 hw, sub_self, norm_zero]
        rw [hnorm] at this
        exact (mul_pos hpos hzc).ne' this
    · rintro ⟨hw, hwc⟩
      refine ⟨w, hwc, ?_⟩
      have hwc' : 0 < ‖w - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hwc)
      have h1 : 1 ≤ ρ / ‖w - c‖ := by
        rw [le_div_iff₀ hwc', one_mul]
        rwa [mem_closedBall, dist_eq_norm] at hw
      simp only [hf, min_eq_left h1, one_smul, add_sub_cancel]
  rw [← himg]
  exact hcon.image f hfc

/-! ### Connectedness of the trace -/

/-- **The trace of a locally planar set on a small sphere is connected.** If `S` is locally planar
and a cone from `x ∈ S` within radius `δ > 0`, then `S ∩ sphere x δ` is nonempty and preconnected. -/
theorem IsLocallyPlanar.isPreconnected_inter_sphere {m : ℕ} {S : Set (Fin m → ℝ)}
    (hS : IsLocallyPlanar S) {x : Fin m → ℝ} (hx : x ∈ S) {δ : ℝ} (hδ : 0 < δ)
    (hcone : IsLocalCone S x δ) :
    (S ∩ sphere x δ).Nonempty ∧ IsPreconnected (S ∩ sphere x δ) := by
  obtain ⟨W, hW, hxW, χ, ψ, hχ, hψ, hU, hψχ⟩ := hS x hx
  set U := χ '' (S ∩ W) with hUdef
  set c := χ x with hcdef
  have hcU : c ∈ U := mem_image_of_mem χ ⟨hx, hxW⟩
  have hψc : ψ c = x := hψχ x ⟨hx, hxW⟩
  -- points of `U` other than `c` go to points of `S` other than `x`
  have hψS : ∀ z ∈ U, ψ z ∈ S ∧ ψ z ∈ W ∧ (z ≠ c → ψ z ≠ x) := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨by rw [hψχ y hy]; exact hy.1, by rw [hψχ y hy]; exact hy.2, fun hne h => hne ?_⟩
    rw [hψχ y hy] at h
    rw [h]
  -- a small closed disc about `c` inside `U` going into the closed `δ`-ball
  have hψat : ContinuousAt ψ c := hψ.continuousAt (hU.mem_nhds hcU)
  have hnb : U ∩ ψ ⁻¹' closedBall x δ ∈ 𝓝 c :=
    inter_mem (hU.mem_nhds hcU) (hψat.preimage_mem_nhds (by
      rw [hψc]
      exact closedBall_mem_nhds x hδ))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hnb
  set ρ := ε / 2 with hρ
  have hρ0 : 0 < ρ := half_pos hε
  have hBsub : closedBall c ρ ⊆ U ∩ ψ ⁻¹' closedBall x δ :=
    (closedBall_subset_ball (by linarith)).trans hεsub
  set P := closedBall c ρ \ {c} with hP
  have hPc : IsPreconnected P := isPreconnected_closedBall_diff_singleton c hρ0
  set D := ψ '' P with hD
  have hDc : IsPreconnected D := hPc.image ψ (hψ.mono fun z hz => (hBsub hz.1).1)
  -- the radial projection onto the sphere
  set proj : (Fin m → ℝ) → Fin m → ℝ := fun y => x + (δ / ‖y - x‖) • (y - x) with hproj
  have hprojc : ContinuousOn proj {x}ᶜ := by
    refine continuousOn_const.add (ContinuousOn.smul (continuousOn_const.div
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
        fun y hy => norm_ne_zero_iff.2 (sub_ne_zero.2 hy))
      (continuous_id.sub continuous_const).continuousOn)
  have hDx : D ⊆ {x}ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hψS z (hBsub hz.1).1).2.2 hz.2
  have hprojmem : ∀ y ∈ S, y ∈ closedBall x δ → y ≠ x → proj y ∈ S ∩ sphere x δ := by
    intro y hyS hyB hyx
    have hw : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    have hwδ : ‖y - x‖ ≤ δ := by rwa [mem_closedBall, dist_eq_norm] at hyB
    have hnorm : ‖(δ / ‖y - x‖) • (y - x)‖ = δ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hδ hw), div_mul_cancel₀ _ hw.ne']
    refine ⟨hcone (y - x) hwδ _ (div_pos hδ hw).le hnorm.le (by rwa [add_sub_cancel]), ?_⟩
    rw [mem_sphere, dist_eq_norm]
    simp only [hproj, add_sub_cancel_left, hnorm]
  have himg : proj '' D = S ∩ sphere x δ := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have h1 := hψS z (hBsub hz.1).1
      exact hprojmem _ h1.1 (hBsub hz.1).2 (h1.2.2 hz.2)
    · -- approach `x` along the ray through `p`
      have hpx : ‖p - x‖ = δ := by rw [← dist_eq_norm]; exact hp.2
      have hpx' : p ≠ x := fun h => by rw [h, sub_self, norm_zero] at hpx; exact hδ.ne' hpx.symm
      obtain ⟨η, hη, hηχ⟩ := Metric.continuousWithinAt_iff.1 (hχ x ⟨hx, hxW⟩) ρ hρ0
      obtain ⟨η', hη', hη'W⟩ := Metric.isOpen_iff.1 hW x hxW
      set t := min 1 (min η η' / (2 * δ)) with ht
      have ht0 : 0 < t := lt_min one_pos (div_pos (lt_min hη hη') (by positivity))
      have ht1 : t ≤ 1 := min_le_left _ _
      set y := x + t • (p - x) with hy
      have hdist : dist y x = t * δ := by
        rw [dist_eq_norm, hy, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          hpx]
      have htδ : t * δ < min η η' := by
        calc t * δ ≤ min η η' / (2 * δ) * δ := by gcongr; exact min_le_right _ _
          _ = min η η' / 2 := by field_simp
          _ < min η η' := half_lt_self (lt_min hη hη')
      have hyS : y ∈ S := by
        refine hcone (p - x) hpx.le t ht0.le ?_ (by rw [add_sub_cancel]; exact hp.1)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hpx]
        nlinarith
      have hyW : y ∈ W := hη'W (by rw [mem_ball, hdist]; exact htδ.trans_le (min_le_right _ _))
      have hyx : y ≠ x := by
        intro h
        have : dist y x = 0 := by rw [h, dist_self]
        rw [hdist] at this
        exact (mul_pos ht0 hδ).ne' this
      have hχy : dist (χ y) c < ρ :=
        hηχ ⟨hyS, hyW⟩ (by rw [hdist]; exact htδ.trans_le (min_le_left _ _))
      have hχyc : χ y ≠ c := fun h => hyx (by rw [← hψχ y ⟨hyS, hyW⟩, h, hψc])
      refine ⟨y, ⟨χ y, ⟨mem_closedBall.2 hχy.le, hχyc⟩, hψχ y ⟨hyS, hyW⟩⟩, ?_⟩
      simp only [hproj, hy, add_sub_cancel_left, smul_smul]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hpx,
        show δ / (t * δ) * t = 1 by field_simp, one_smul, add_sub_cancel]
  -- nonemptiness: the punctured disc is nonempty
  have hPne : P.Nonempty := by
    refine ⟨c + Pi.single 0 ρ, ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs,
        abs_of_pos hρ0]
    · intro h
      have := congrFun (mem_singleton_iff.1 h) 0
      simp only [Pi.add_apply, Pi.single_eq_same, add_eq_left] at this
      exact hρ0.ne' this
  rw [← himg]
  exact ⟨(hPne.image ψ).image proj, hDc.image proj (hprojc.mono hDx)⟩

/-! ### A finite disjoint union of closed sets is disconnected -/

/-- A preconnected finite disjoint union of nonempty closed sets has at most one piece. -/
theorem eq_of_isPreconnected_biUnion {X ι : Type*} [TopologicalSpace X] {L : Finset ι}
    {P : ι → Set X} (hcl : ∀ i ∈ L, IsClosed (P i)) (hne : ∀ i ∈ L, (P i).Nonempty)
    (hd : (L : Set ι).PairwiseDisjoint P) (hc : IsPreconnected (⋃ i ∈ L, P i)) {i j : ι}
    (hi : i ∈ L) (hj : j ∈ L) : i = j := by
  classical
  by_contra hij
  set B := ⋃ k ∈ L.erase i, P k with hB
  have hBc : IsClosed B := isClosed_biUnion_finset fun k hk => hcl k (Finset.mem_of_mem_erase hk)
  have hU : ⋃ k ∈ L, P k ⊆ P i ∪ B := by
    intro y hy
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.1 hy
    by_cases hki : k = i
    · exact Or.inl (hki ▸ hyk)
    · exact Or.inr (mem_iUnion₂.2 ⟨k, Finset.mem_erase.2 ⟨hki, hk⟩, hyk⟩)
  have hdisj : ∀ k ∈ L.erase i, Disjoint (P i) (P k) := fun k hk =>
    hd hi (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
  have hiB : P i ∩ B = ∅ := by
    ext y
    simp only [mem_inter_iff, hB, mem_iUnion₂, mem_empty_iff_false, iff_false, not_and,
      not_exists]
    intro hyi k hk hyk
    exact Set.disjoint_left.1 (hdisj k hk) hyi hyk
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc (P i) B (hcl i hi) hBc hU
    (eq_empty_of_subset_empty fun y hy => by rw [← hiB]; exact hy.2) with h | h
  · obtain ⟨y, hy⟩ := hne j hj
    have hyi := h (mem_iUnion₂.2 ⟨j, hj, hy⟩)
    exact Set.disjoint_left.1 (hd hi hj hij) hyi hy
  · obtain ⟨y, hy⟩ := hne i hi
    have hyB := h (mem_iUnion₂.2 ⟨i, hi, hy⟩)
    have : y ∈ P i ∩ B := ⟨hy, hyB⟩
    rw [hiB] at this
    exact this

/-! ### The lift into `ℝ⁴` -/

/-- The lift `y ↦ (‖y - x‖, y)` of `ℝ³` into `ℝ⁴`. -/
noncomputable def sphereLift (x : Fin 3 → ℝ) (y : Fin 3 → ℝ) : Fin 4 → ℝ :=
  Fin.cons ‖y - x‖ y

theorem sphereLift_zero (x y : Fin 3 → ℝ) : sphereLift x y 0 = ‖y - x‖ := rfl

theorem tail_sphereLift (x y : Fin 3 → ℝ) : Fin.tail (sphereLift x y) = y := rfl

theorem isPLOn_sphereLift (x : Fin 3 → ℝ) (s : Set (Fin 3 → ℝ)) :
    TauCeti.IsPLOn (sphereLift x) s := by
  refine isPLOn_pi_fin fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · refine ((isPLOn_norm_fin univ).comp (TauCeti.isPLOn_continuousAffineMap
      ((ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).toContinuousAffineMap -
        ContinuousAffineMap.const ℝ (Fin 3 → ℝ) x) s) (fun _ _ => mem_univ _)).congr
      fun y _ => ?_
    simp [sphereLift]
  · exact (isPLOn_apply j s).congr fun y _ => by simp [sphereLift]

/-- The projection `ℝ⁴ → ℝ³` forgetting the first coordinate, as an affine map. -/
noncomputable def liftTailAffine : (Fin 4 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin 3 → Fin 4)).toAffineMap

theorem liftTailAffine_apply (w : Fin 4 → ℝ) : liftTailAffine w = Fin.tail w := rfl

/-! ### The trace polygons -/

/-- **The trace of a locally planar polyhedral set on a small sphere is a finite disjoint union of
simple polygons.** For a compact polyhedral `S ⊆ ℝ³`, locally planar, and `x ∈ S`, for all small
`δ > 0`. -/
theorem IsLocallyPlanar.eventually_link_polygons {S : Set (Fin 3 → ℝ)} (hS : IsLocallyPlanar S)
    (hSp : IsPolyhedralSet S) (hSc : IsCompact S) (x : Fin 3 → ℝ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ L : Finset (List (Fin 4 → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
      (L : Set (List (Fin 4 → ℝ))).PairwiseDisjoint polygonSet ∧
      ⋃ l ∈ L, polygonSet l = sphereLift x '' (S ∩ sphere x δ) := by
  obtain ⟨K, hKf, hK⟩ := hSp.exists_simplicialComplex hSc
  obtain ⟨K', hK'K, hK'f, hA⟩ :=
    (isPLOn_sphereLift x K.space).exists_isSubdivision_eqOn hKf
  have hK'S : K'.space = S := hK'K.space_eq.trans hK
  have hinj : InjOn (sphereLift x) K'.space := fun y _ y' _ h => by
    rw [← tail_sphereLift x y, h, tail_sphereLift]
  have haff : ∀ s ∈ K'.faces, ∃ g : (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 4 → ℝ),
      EqOn (sphereLift x) g (convexHull ℝ (s : Set (Fin 3 → ℝ))) := fun s hs => by
    obtain ⟨A, hA⟩ := hA s hs
    exact ⟨A.toAffineMap, hA⟩
  set KG := K'.map (sphereLift x) hinj haff with hKG
  have hKGs : KG.space = sphereLift x '' S := by
    rw [hKG, _root_.Geometry.SimplicialComplex.space_map, hK'S]
  have hKGf : KG.faces.Finite := _root_.Geometry.SimplicialComplex.finite_faces_map_iff.2 hK'f
  -- the lift of `S` is homeomorphic to `S`
  have hcont : Continuous (sphereLift x) := by
    rw [← continuousOn_univ]
    exact (isPLOn_sphereLift x univ).continuousOn
  have hKGS : IsLocallyPlanar KG.space := by
    rw [hKGs]
    refine hS.of_homeomorph
      { toFun := fun w => ⟨Fin.tail w.1, by
          obtain ⟨y, hy, hw⟩ := w.2
          rw [← hw, tail_sphereLift]
          exact hy⟩
        invFun := fun y => ⟨sphereLift x y, mem_image_of_mem _ y.2⟩
        left_inv := fun w => Subtype.ext (by
          obtain ⟨y, -, hw⟩ := w.2
          change sphereLift x (Fin.tail w.1) = w.1
          rw [← hw, tail_sphereLift])
        right_inv := fun y => Subtype.ext (tail_sphereLift x y)
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact (LinearMap.funLeft ℝ ℝ (Fin.succ : Fin 3 → Fin 4)).continuous_of_finiteDimensional.comp
            continuous_subtypeVal
        continuous_invFun := (hcont.comp continuous_subtypeVal).subtype_mk _ }
  -- the level `δ` misses the vertex heights for small `δ`
  have hV : K'.vertices.Finite := finite_vertices_of_finite hK'f
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v ∈ K'.vertices, v ≠ x → δ < ‖v - x‖ := by
    refine (hV.eventually_all).2 fun v _ => ?_
    by_cases hvx : v = x
    · exact Eventually.of_forall fun _ h => absurd hvx h
    · have hpos : 0 < ‖v - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hvx)
      exact ((eventually_lt_nhds hpos).filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
  filter_upwards [hev, self_mem_nhdsWithin] with δ hδ (hδ0 : 0 < δ)
  set ℓ : (Fin 4 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0 with hℓ
  have hoff : ∀ w ∈ KG.vertices, ℓ w ≠ δ := by
    intro w hw
    rw [hKG, _root_.Geometry.SimplicialComplex.vertices_map] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    change ‖v - x‖ ≠ δ
    by_cases hvx : v = x
    · rw [hvx, sub_self, norm_zero]
      exact hδ0.ne
    · exact (hδ v hv hvx).ne'
  obtain ⟨L, hL, hLd, hLU⟩ := IsLocallyPlanar.exists_slice_polygons (by norm_num) hKGf hKGS hoff
  refine ⟨L, hL, hLd, ?_⟩
  rw [hLU, hKGs]
  ext w
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hw⟩
    exact ⟨y, ⟨hy, by rw [mem_sphere, dist_eq_norm]; exact hw⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hyδ⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, by rw [mem_sphere, dist_eq_norm] at hyδ; exact hyδ⟩

/-- **Links of locally planar polyhedral sets.** For a compact polyhedral set `S ⊆ ℝ³` that is
locally planar and `x ∈ S`, for all small `δ > 0`, `S` is a cone from `x` within radius `δ` and
its trace on the sphere `sphere x δ` (the boundary of a cube) is one simple polygon. -/
theorem IsLocallyPlanar.eventually_link {S : Set (Fin 3 → ℝ)} (hS : IsLocallyPlanar S)
    (hSp : IsPolyhedralSet S) (hSc : IsCompact S) {x : Fin 3 → ℝ} (hx : x ∈ S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsLocalCone S x δ ∧
      ∃ l : List (Fin 3 → ℝ), IsSimplePolygon l ∧ polygonSet l = S ∩ sphere x δ := by
  filter_upwards [hS.eventually_link_polygons hSp hSc x, hSp.eventually_cone hx,
    self_mem_nhdsWithin] with δ ⟨L, hL, hLd, hLU⟩ hcone (hδ : 0 < δ)
  refine ⟨hcone, ?_⟩
  obtain ⟨hne, hpc⟩ := hS.isPreconnected_inter_sphere hx hδ hcone
  have hcont : Continuous (sphereLift x) := by
    rw [← continuousOn_univ]
    exact (isPLOn_sphereLift x univ).continuousOn
  have hpc' : IsPreconnected (⋃ l ∈ L, polygonSet l) := by
    rw [hLU]
    exact hpc.image _ hcont.continuousOn
  have huniq := fun l hl l' hl' => eq_of_isPreconnected_biUnion
    (fun l _ => (isCompact_polygonSet l).isClosed)
    (fun l hl => ⟨_, mem_polygonSet_of_mem (List.head_mem (hL l hl).ne_nil)⟩) hLd hpc' (i := l)
    (j := l') hl hl'
  -- `L` is nonempty since the trace is
  obtain ⟨p, hp⟩ := hne
  have hpL : sphereLift x p ∈ ⋃ l ∈ L, polygonSet l := hLU ▸ mem_image_of_mem _ hp
  obtain ⟨l, hl, -⟩ := mem_iUnion₂.1 hpL
  have hLl : ⋃ l' ∈ L, polygonSet l' = polygonSet l := by
    ext w
    simp only [mem_iUnion₂, exists_prop]
    constructor
    · rintro ⟨l', hl', hw⟩
      rwa [huniq l' hl' l hl] at hw
    · exact fun hw => ⟨l, hl, hw⟩
  -- project back to `ℝ³`
  have hinj : InjOn liftTailAffine (polygonSet l) := by
    intro w hw w' hw' h
    rw [← hLl, hLU] at hw hw'
    obtain ⟨y, -, rfl⟩ := hw
    obtain ⟨y', -, rfl⟩ := hw'
    rw [liftTailAffine_apply, liftTailAffine_apply, tail_sphereLift, tail_sphereLift] at h
    rw [h]
  refine ⟨l.map liftTailAffine, (hL l hl).map_of_injOn liftTailAffine hinj, ?_⟩
  rw [polygonSet_map, ← hLl, hLU, image_image]
  simp only [liftTailAffine_apply, tail_sphereLift, image_id']

/-- **Links of locally planar polyhedral sets are PL circles**, and the set is the cone over its
link near `x`. -/
theorem IsLocallyPlanar.eventually_link_plHomeo {S : Set (Fin 3 → ℝ)} (hS : IsLocallyPlanar S)
    (hSp : IsPolyhedralSet S) (hSc : IsCompact S) {x : Fin 3 → ℝ} (hx : x ∈ S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (S ∩ sphere x δ)) ∧
        Nonempty (PLHomeo (S ∩ sphere x δ) (diskBoundary 2)) := by
  filter_upwards [hS.eventually_link hSp hSc hx, self_mem_nhdsWithin] with δ ⟨hcone, l, hl, hlS⟩
    (hδ : 0 < δ)
  refine ⟨hcone.inter_closedBall_eq hδ hx, ?_⟩
  rw [← hlS]
  exact hl.nonempty_plHomeo

/-- **Links of points of PL 2-spheres in `ℝ³` are PL circles in small cube boundaries.** -/
theorem PLHomeo.eventually_link_plHomeo {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    {x : Fin 3 → ℝ} (hx : x ∈ S) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      S ∩ closedBall x δ = insert x (convexJoin ℝ {x} (S ∩ sphere x δ)) ∧
        Nonempty (PLHomeo (S ∩ sphere x δ) (diskBoundary 2)) :=
  (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo).eventually_link_plHomeo
    φ.isPolyhedralSet_of_diskBoundary.1 φ.isPolyhedralSet_of_diskBoundary.2 hx

end FCT.Geometry
