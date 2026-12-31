module

public import FCT.Alexander.NecklaceSide

/-!
# The local structure of the sphere at a petal crossing

Part of the entry step of the walled induction for the nested petals (PLAN §5.2 W3, step 10):
the cut hypothesis of the half-disk argument `subset_and_subset_or_of_crossing` at a point `q` where
a petal crosses the middle square.

Let `q ≠ p` be a point of a relaxed thin piece `S` at the level of `p`, off the caps at that level,
and close enough to `p` that every simplex of `K₀` whose hull contains `q` contains `p`.

* **The triangle at `q`** (`IsPetalThinInput.exists_triangle_nbhd`): `q` lies in the hull of a
  triangle `σ ∋ p`, and near `q` the complex is that hull. A face `τ` whose hull contains `q` meets
  `σ` in a face whose hull contains `q`; the faces of `σ` with at most two points through `p` meet
  the level only in `p` (no edge at `p` is level), and those missing `p` are far from `q`. So
  `σ ⊆ τ`, and `τ = σ` since faces have at most three points.
* **The plane at `q`** (**`IsPetalThinInput.exists_plane_nbhd`**): a nonzero functional `f`
  vanishing on the edges of `σ` at `p` (the span of two vectors is not all of `ℝ³`), and an open
  `O ∋ q` with `S ∩ O = {f = f p} ∩ O`. Near `q` the piece misses the caps, so it lies in `|K₀|`,
  hence in the hull of `σ` and in the plane; invariance of domain
  (`IsLocallyPlanarAt.exists_open_inter_subset`) gives equality. On the level of `p`, the plane meets
  `O` only on the line through `p` and `q` (the hull of `σ` meets the level in a segment from `p`).
* **Transversality at the wall** (`IsPetalThinInput.apply_ne_of_wall`): an affine function `ψ`
  with `ψ p = 0 ≠ ψ q` (the wall coordinate) is not constant on the plane along the level: every
  `u ≠ q` of the level with `ψ u = ψ q` has `f u ≠ f p`.
* **The crossing hypotheses** (**`IsPetalThinInput.exists_crossing_cut`**): with the wall plane of
  `exists_wall_nbhd`, the cut `T = S ∩ ∂U` is `W ∩ O ∩ {φ = 0}` near `q` for an affine `φ`, and
  `φ u ≠ 0` for every other point `u` of the middle square on the wall. These are the hypotheses
  `hTO` and `hφu` of `subset_and_subset_or_of_crossing`.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology Module

namespace FCT.Geometry

section Crossing

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- On a relaxed thin piece, the hull of a face through `p` with at most two points meets the
level of `p` only in `p`. -/
theorem IsPetalThinInput.eq_of_mem_convexHull_of_card_le_two
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) {τ : Finset (Fin 3 → ℝ)} (hτ : τ ∈ K₀.faces)
    (hpτ : p ∈ τ) (hcard : τ.card ≤ 2) {x : Fin 3 → ℝ}
    (hx : x ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ))) (hxl : ℓ x = ℓ p) : x = p := by
  classical
  obtain ⟨v, hv, hτv⟩ : ∃ v ∈ τ, τ ⊆ {p, v} := by
    by_cases he : τ.erase p = ∅
    · refine ⟨p, hpτ, fun y hy => ?_⟩
      by_contra hyp
      have : y ∈ τ.erase p := Finset.mem_erase.2 ⟨fun h => hyp (by simp [h]), hy⟩
      rw [he] at this
      exact absurd this (Finset.notMem_empty y)
    · obtain ⟨v, hv⟩ := Finset.nonempty_of_ne_empty he
      have hc : (τ.erase p).card ≤ 1 := by
        rw [Finset.card_erase_of_mem hpτ]; omega
      refine ⟨v, Finset.mem_of_mem_erase hv, fun y hy => ?_⟩
      by_cases hyp : y = p
      · simp [hyp]
      · have hy' : y ∈ τ.erase p := Finset.mem_erase.2 ⟨hyp, hy⟩
        have := Finset.card_le_one.1 hc y hy' v hv
        simp [this]
  have hx' : x ∈ segment ℝ p v := by
    rw [← convexHull_pair]
    refine convexHull_mono ?_ hx
    intro y hy
    have := hτv (Finset.mem_coe.1 hy)
    simpa using this
  by_cases hvp : v = p
  · subst hvp
    rw [segment_same] at hx'
    exact hx'
  · have hℓv : ℓ v ≠ ℓ p := hI.apply_ne τ hτ hpτ v hv hvp
    rw [segment_eq_image_lineMap] at hx'
    obtain ⟨t, -, rfl⟩ := hx'
    have h : ℓ (AffineMap.lineMap p v t) = ℓ p + t * (ℓ v - ℓ p) := by
      rw [AffineMap.lineMap_apply_module]
      simp only [map_add, map_smul, smul_eq_mul]
      ring
    rw [h] at hxl
    have ht : t = 0 := by
      have : t * (ℓ v - ℓ p) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hℓv)
    rw [ht, AffineMap.lineMap_apply_zero]

/-- **The triangle at a point near `p`.** Let `q ≠ p` be a point of `|K₀|` at the level of `p`
such that every face whose hull contains `q` contains `p`. Then `q` lies in the hull of a triangle
`σ ∋ p`, and some open `V ∋ q` meets `|K₀|` only in the hull of `σ`. -/
theorem IsPetalThinInput.exists_triangle_nbhd (hKf : K₀.faces.Finite)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    {q : Fin 3 → ℝ} (hqK : q ∈ K₀.space) (hql : ℓ q = ℓ p) (hqp : q ≠ p)
    (hfar : ∀ σ ∈ K₀.faces, p ∉ σ → q ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ))) :
    ∃ σ ∈ K₀.faces, p ∈ σ ∧ σ.card = 3 ∧ q ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) ∧
      ∃ V : Set (Fin 3 → ℝ), IsOpen V ∧ q ∈ V ∧
        K₀.space ∩ V ⊆ convexHull ℝ (σ : Set (Fin 3 → ℝ)) := by
  classical
  obtain ⟨σ, hσ, hqσ⟩ := (Geometry.SimplicialComplex.mem_space_iff).1 hqK
  have hpσ : p ∈ σ := by
    by_contra h
    exact hfar σ hσ h hqσ
  have hcard : σ.card = 3 := by
    refine le_antisymm (hdim σ hσ) ?_
    by_contra h
    exact hqp (hI.eq_of_mem_convexHull_of_card_le_two hσ hpσ (by omega) hqσ hql)
  -- every face whose hull contains `q` is `σ`
  have hτ : ∀ τ ∈ K₀.faces, q ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ)) → τ = σ := by
    intro τ hτK hqτ
    have hqi : q ∈ convexHull ℝ ((τ ∩ σ : Finset (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
      have := K₀.inter_subset_convexHull hτK hσ ⟨hqτ, hqσ⟩
      simpa [Finset.coe_inter] using this
    have hne : (τ ∩ σ).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.coe_empty, convexHull_empty] at hqi
      exact hqi
    have hface : τ ∩ σ ∈ K₀.faces := K₀.down_closed hσ Finset.inter_subset_right hne
    have hpi : p ∈ τ ∩ σ := by
      by_contra h
      exact hfar _ hface h hqi
    have hci : 3 ≤ (τ ∩ σ).card := by
      by_contra h
      exact hqp (hI.eq_of_mem_convexHull_of_card_le_two hface hpi (by omega) hqi hql)
    have hsub : σ ⊆ τ := by
      have heq : τ ∩ σ = σ :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
      rw [← heq]; exact Finset.inter_subset_left
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hdim τ hτK)).symm
  set F : Set (Finset (Fin 3 → ℝ)) :=
    {τ | τ ∈ K₀.faces ∧ q ∉ convexHull ℝ (τ : Set (Fin 3 → ℝ))} with hF
  set Far : Set (Fin 3 → ℝ) := ⋃ τ ∈ F, convexHull ℝ (τ : Set (Fin 3 → ℝ)) with hFar
  have hFf : F.Finite := hKf.subset fun τ hτ => hτ.1
  have hFarc : IsClosed Far :=
    hFf.isClosed_biUnion fun τ _ => (τ.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hqFar : q ∉ Far := fun h => by
    obtain ⟨τ, ⟨-, hqτ⟩, hq⟩ := mem_iUnion₂.1 h
    exact hqτ hq
  refine ⟨σ, hσ, hpσ, hcard, hqσ, Farᶜ, hFarc.isOpen_compl, hqFar, fun x ⟨hxK, hxF⟩ => ?_⟩
  obtain ⟨τ, hτK, hxτ⟩ := (Geometry.SimplicialComplex.mem_space_iff).1 hxK
  by_cases hqτ : q ∈ convexHull ℝ (τ : Set (Fin 3 → ℝ))
  · rw [← hτ τ hτK hqτ]; exact hxτ
  · exact (hxF (mem_iUnion₂.2 ⟨τ, ⟨hτK, hqτ⟩, hxτ⟩)).elim

/-- **The plane at a point of the piece near `p`, off the caps.** Let `q ≠ p` be a point of a
relaxed thin piece `S` at the level of `p`, off the caps at that level, such that every face whose
hull contains `q` contains `p`. Then there are a nonzero functional `f` with `f q = f p` and an
open `O ∋ q` such that near `q` the piece is the plane `{f = f p}`, and on the level of `p` that
plane meets `O` only on the line through `p` and `q`. -/
theorem IsPetalThinInput.exists_plane_nbhd (hKf : K₀.faces.Finite)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    {q : Fin 3 → ℝ} (hqS : q ∈ S) (hql : ℓ q = ℓ p) (hqp : q ≠ p)
    (hqA : q ∉ levelCaps 𝓔 ℓ p)
    (hfar : ∀ σ ∈ K₀.faces, p ∉ σ → q ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ))) :
    ∃ (f : (Fin 3 → ℝ) →L[ℝ] ℝ) (O : Set (Fin 3 → ℝ)), f ≠ 0 ∧ IsOpen O ∧ q ∈ O ∧ f q = f p ∧
      S ∩ O = {x | f x = f p} ∩ O ∧
      ∀ x ∈ O, ℓ x = ℓ p → f x = f p → ∃ t : ℝ, x = AffineMap.lineMap p q t := by
  classical
  -- near `q` there are no caps
  have hcapc : IsClosed (⋃₀ 𝓔) := hI.caps.finite.isClosed_sUnion fun E hE => by
    obtain ⟨Ψ⟩ := hI.caps.disk E hE
    exact (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  have hqcap : q ∉ ⋃₀ 𝓔 := fun h => by
    obtain ⟨E, hE, hqE⟩ := mem_sUnion.1 h
    obtain ⟨r, -, hEr⟩ := hI.caps.level E hE
    have hr : r = ℓ p := (hEr hqE).symm.trans hql
    subst hr
    exact hqA (mem_sUnion.2 ⟨E, ⟨hE, hEr⟩, hqE⟩)
  have hSK : S ∩ (⋃₀ 𝓔)ᶜ ⊆ K₀.space := fun x ⟨hxS, hx⟩ =>
    (hI.cover hxS).resolve_right hx
  have hqK : q ∈ K₀.space := hSK ⟨hqS, hqcap⟩
  obtain ⟨σ, hσ, hpσ, hcard, hqσ, V, hV, hqV, hKV⟩ :=
    hI.exists_triangle_nbhd hKf hdim hqK hql hqp hfar
  -- the functional vanishing on the edges of `σ` at `p`
  set s : Finset (Fin 3 → ℝ) := (σ.erase p).image (· - p) with hs
  have hs2 : s.card ≤ 2 := by
    calc s.card ≤ (σ.erase p).card := Finset.card_image_le
      _ = 2 := by rw [Finset.card_erase_of_mem hpσ, hcard]
  have hlt : Submodule.span ℝ (s : Set (Fin 3 → ℝ)) < ⊤ := by
    refine lt_top_iff_ne_top.2 fun h => ?_
    have h1 : finrank ℝ (Submodule.span ℝ (s : Set (Fin 3 → ℝ))) ≤ 2 :=
      (finrank_span_finset_le_card s).trans hs2
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    omega
  obtain ⟨f₀, hf₀, hker⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
  set f : (Fin 3 → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f₀ with hfdef
  have hf : f ≠ 0 := fun h => hf₀ (LinearMap.ext fun x => by
    have := congrArg (fun g : (Fin 3 → ℝ) →L[ℝ] ℝ => g x) h
    simpa [hfdef] using this)
  have hfσ : convexHull ℝ (σ : Set (Fin 3 → ℝ)) ⊆ {x | f x = f p} := by
    refine convexHull_min (fun y hy => ?_) ?_
    · by_cases hyp : y = p
      · rw [hyp]; rfl
      · have hmem : y - p ∈ Submodule.span ℝ (s : Set (Fin 3 → ℝ)) :=
          Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image.2
            ⟨y, Finset.mem_erase.2 ⟨hyp, Finset.mem_coe.1 hy⟩, rfl⟩))
        have h0 : f₀ (y - p) = 0 := hker hmem
        show f y = f p
        have : f y - f p = 0 := by rw [← map_sub]; exact h0
        linarith
    · have : {x | f x = f p} = f ⁻¹' {f p} := rfl
      rw [this]
      exact (convex_singleton (f p)).linear_preimage f.toLinearMap
  -- invariance of domain between the piece and the plane
  obtain ⟨φS⟩ := hI.sphere
  have hSlp : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φS.homeo
  set V₁ := (⋃₀ 𝓔)ᶜ ∩ V with hV₁
  have hV₁o : IsOpen V₁ := hcapc.isOpen_compl.inter hV
  have hqV₁ : q ∈ V₁ := ⟨hqcap, hqV⟩
  have hSV₁ : S ∩ V₁ ⊆ convexHull ℝ (σ : Set (Fin 3 → ℝ)) := fun x ⟨hxS, hxc, hxV⟩ =>
    hKV ⟨hSK ⟨hxS, hxc⟩, hxV⟩
  have hfq : f q = f p := hfσ hqσ
  obtain ⟨O₃, hO₃, hqO₃, hO₃S⟩ := IsLocallyPlanarAt.exists_open_inter_subset (hSlp q hqS)
    (isLocallyPlanar_setOf_apply_eq hf (f p) q hfq) hqS hV₁o hqV₁ fun x hx => hfσ (hSV₁ hx)
  refine ⟨f, V₁ ∩ O₃, hf, hV₁o.inter hO₃, ⟨hqV₁, hqO₃⟩, hfq, ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hxS, hxV, hxO⟩
      exact ⟨hfσ (hSV₁ ⟨hxS, hxV⟩), hxV, hxO⟩
    · rintro ⟨hxf, hxV, hxO⟩
      exact ⟨hO₃S ⟨hxf, hxO⟩, hxV, hxO⟩
  · -- the hull of `σ` meets the level of `p` in a segment from `p`
    intro x ⟨hxV, hxO⟩ hxl hxf
    have hxσ : x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) := hSV₁ ⟨hO₃S ⟨hxf, hxO⟩, hxV⟩
    have hσins : (σ : Set (Fin 3 → ℝ)) = insert p ((σ.erase p : Finset _) : Set _) := by
      rw [Finset.coe_erase, insert_sdiff_singleton, insert_eq_of_mem (Finset.mem_coe.2 hpσ)]
    have hne : ((σ.erase p : Finset _) : Set (Fin 3 → ℝ)).Nonempty := by
      rw [Finset.coe_nonempty, ← Finset.card_pos, Finset.card_erase_of_mem hpσ, hcard]
      norm_num
    have hdec : ∀ y ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)), ℓ y = ℓ p → y ≠ p →
        ∃ z ∈ convexHull ℝ ((σ.erase p : Finset _) : Set (Fin 3 → ℝ)), ℓ z = ℓ p ∧
          ∃ t : ℝ, t ≠ 0 ∧ y = AffineMap.lineMap p z t := by
      intro y hy hyl hyp
      rw [hσins, convexHull_insert hne] at hy
      obtain ⟨p', hp', z, hz, hyz⟩ := mem_convexJoin.1 hy
      rw [mem_singleton_iff.1 hp', segment_eq_image_lineMap] at hyz
      obtain ⟨t, -, rfl⟩ := hyz
      have htz : t ≠ 0 := fun h => hyp (by rw [h, AffineMap.lineMap_apply_zero])
      have h : ℓ (AffineMap.lineMap p z t) = ℓ p + t * (ℓ z - ℓ p) := by
        rw [AffineMap.lineMap_apply_module]
        simp only [map_add, map_smul, smul_eq_mul]
        ring
      rw [h] at hyl
      have hz' : ℓ z = ℓ p := by
        have : t * (ℓ z - ℓ p) = 0 := by linarith
        linarith [(mul_eq_zero.1 this).resolve_left htz]
      exact ⟨z, hz, hz', t, htz, rfl⟩
    by_cases hxp : x = p
    · exact ⟨0, by rw [hxp, AffineMap.lineMap_apply_zero]⟩
    obtain ⟨z, hz, hzl, t, -, rfl⟩ := hdec x hxσ hxl hxp
    obtain ⟨z', hz', hz'l, t', ht', hq'⟩ := hdec q hqσ hql hqp
    have hsub := subsingleton_convexHull_inter_level (ℓ := ℓ) (s := σ.erase p)
      (by rw [Finset.card_erase_of_mem hpσ, hcard]) (r := ℓ p)
      (fun v hv => hI.apply_ne σ hσ hpσ v (Finset.mem_of_mem_erase hv)
        (Finset.ne_of_mem_erase hv))
    have hzz : z = z' := hsub ⟨hz, hzl⟩ ⟨hz', hz'l⟩
    refine ⟨t / t', ?_⟩
    rw [hq', ← hzz, AffineMap.lineMap_lineMap_right, div_mul_cancel₀ t ht']

/-- **Transversality of the plane at the wall.** In the situation of
`IsPetalThinInput.exists_plane_nbhd`, let `ψ` be an affine function with `ψ p = 0 ≠ ψ q` (the
wall coordinate). Then every point `u ≠ q` of the level of `p` with `ψ u = ψ q` is off the
plane: `f u ≠ f p`. -/
theorem apply_ne_of_wall {q : Fin 3 → ℝ} {f : (Fin 3 → ℝ) →L[ℝ] ℝ} {O : Set (Fin 3 → ℝ)}
    (hO : IsOpen O) (hqO : q ∈ O) (hfq : f q = f p) (hql : ℓ q = ℓ p)
    (hline : ∀ x ∈ O, ℓ x = ℓ p → f x = f p → ∃ t : ℝ, x = AffineMap.lineMap p q t)
    (ψ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ) (hψp : ψ p = 0) (hψq : ψ q ≠ 0) {u : Fin 3 → ℝ}
    (hul : ℓ u = ℓ p) (hψu : ψ u = ψ q) (huq : u ≠ q) : f u ≠ f p := by
  intro hfu
  -- a point of the segment from `q` to `u` close to `q`
  have hlim : Tendsto (fun t : ℝ => AffineMap.lineMap q u t) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous fun t : ℝ => AffineMap.lineMap q u t := AffineMap.lineMap_continuous
    have := hc.tendsto' 0 q (by simp)
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htO, ht⟩ := ((hlim.eventually (hO.mem_nhds hqO)).and self_mem_nhdsWithin).exists
  have ht0 : (0 : ℝ) < t := ht
  have hlin : ∀ g : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ, g (AffineMap.lineMap q u t) = g q + t * (g u - g q) :=
    fun g => by
      rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module]
      simp only [smul_eq_mul]
      ring
  have hl : ℓ (AffineMap.lineMap q u t) = ℓ p := by
    have := hlin ℓ.toLinearMap.toAffineMap
    simp only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] at this
    rw [this, hul, hql, sub_self, mul_zero, add_zero]
  have hf : f (AffineMap.lineMap q u t) = f p := by
    have := hlin f.toLinearMap.toAffineMap
    simp only [LinearMap.coe_toAffineMap, ContinuousLinearMap.coe_coe] at this
    rw [this, hfu, hfq, sub_self, mul_zero, add_zero]
  obtain ⟨s, hs⟩ := hline _ htO hl hf
  have hψ1 : ψ (AffineMap.lineMap q u t) = ψ q := by
    rw [hlin ψ, hψu, sub_self, mul_zero, add_zero]
  have hψ2 : ψ (AffineMap.lineMap p q s) = s * ψ q := by
    rw [AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hψp]
    simp only [smul_eq_mul]
    ring
  rw [hs, hψ2] at hψ1
  have hs1 : s = 1 := by
    have : (s - 1) * ψ q = 0 := by linarith
    linarith [(mul_eq_zero.1 this).resolve_right hψq]
  rw [hs1, AffineMap.lineMap_apply_one] at hs
  -- so the point of the segment is `q`, which forces `t = 0` or `u = q`
  have h0 : t • (u - q) = 0 := by
    have h1 := hs
    rw [AffineMap.lineMap_apply_module] at h1
    calc t • (u - q) = ((1 - t) • q + t • u) - q := by module
      _ = 0 := by rw [h1, sub_self]
  rcases smul_eq_zero.1 h0 with h | h
  · exact ht0.ne' h
  · exact huq (sub_eq_zero.1 h)

end Crossing

/-! ### The cut hypotheses at a petal crossing -/

section CrossingCut

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))} {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {ρ : ℝ}

/-- **The cut hypotheses of the half-disk argument at a petal crossing.** Let `q ≠ p` be a point of
a relaxed thin piece `S` on the middle square of a flat box of radius `ρ > 0`, off the caps and off
the corners, such that every face whose hull contains `q` contains `p`. Then there are an open
`O ∋ q`, a convex wall plane `W` and an affine `φ` such that near `q` the box boundary is `W`,
the cut `S ∩ ∂U` is `W ∩ O ∩ {φ = 0}`, and `φ u ≠ 0` for every point `u ≠ q` of the middle square
on `W`. These are the hypotheses `hWO`, `hTO` and `hφu` of `subset_and_subset_or_of_crossing`. -/
theorem IsPetalThinInput.exists_crossing_cut (hKf : K₀.faces.Finite)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) {q : Fin 3 → ℝ} (hqS : q ∈ S)
    (hq : q ∈ e ⁻¹' Metric.sphere (e p) ρ) (hql : ℓ q = ℓ p)
    (hcorner : |e q 1 - e p 1| ≠ |e q 2 - e p 2|) (hqA : q ∉ levelCaps 𝓔 ℓ p)
    (hfar : ∀ σ ∈ K₀.faces, p ∉ σ → q ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ))) :
    ∃ (O W : Set (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ), IsOpen O ∧ q ∈ O ∧ Convex ℝ W ∧
      e ⁻¹' Metric.sphere (e p) ρ ∩ O = W ∩ O ∧
      S ∩ e ⁻¹' Metric.sphere (e p) ρ ∩ O = W ∩ O ∩ {x | φ x = 0} ∧ φ q = 0 ∧
      ∀ u ∈ W, ℓ u = ℓ p → u ≠ q → φ u ≠ 0 := by
  have hqp : q ≠ p := fun h => by
    rw [h, mem_preimage, Metric.mem_sphere, dist_self] at hq
    exact hρ.ne hq
  obtain ⟨f, O₁, -, hO₁, hqO₁, hfq, hSO₁, hline⟩ :=
    hI.exists_plane_nbhd hKf hdim hqS hql hqp hqA hfar
  obtain ⟨i, s, O₂, -, -, hO₂, hqO₂, hwall⟩ := exists_wall_nbhd he hρ hq hql hcorner
  -- the wall coordinate, an affine function vanishing at `p`
  set ψ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    (s • ((LinearMap.proj i : (Fin 3 → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp e.toAffineMap) -
      AffineMap.const ℝ (Fin 3 → ℝ) (s * e p i)) with hψdef
  have hψ : ∀ x, ψ x = s * (e x i - e p i) := fun x => by
    simp [hψdef, mul_sub]
  have hqW : s * (e q i - e p i) = ρ := by
    have : q ∈ e ⁻¹' Metric.sphere (e p) ρ ∩ O₂ := ⟨hq, hqO₂⟩
    rw [hwall] at this
    exact this.1
  set W : Set (Fin 3 → ℝ) := {x | s * (e x i - e p i) = ρ} with hW
  have hWc : Convex ℝ W := by
    have : W = ψ ⁻¹' {ρ} := by ext x; simp [hW, hψ]
    rw [this]
    exact (convex_singleton ρ).affine_preimage ψ
  set φ : (Fin 3 → ℝ) →ᵃ[ℝ] ℝ :=
    f.toLinearMap.toAffineMap - AffineMap.const ℝ (Fin 3 → ℝ) (f p) with hφdef
  have hφ : ∀ x, φ x = f x - f p := fun x => by simp [hφdef]
  refine ⟨O₁ ∩ O₂, W, φ, hO₁.inter hO₂, ⟨hqO₁, hqO₂⟩, hWc, ?_, ?_, by rw [hφ, hfq, sub_self],
    fun u huW hul huq => ?_⟩
  · ext x
    constructor
    · rintro ⟨hxU, hxO₁, hxO₂⟩
      have h1 : x ∈ e ⁻¹' Metric.sphere (e p) ρ ∩ O₂ := ⟨hxU, hxO₂⟩
      rw [hwall] at h1
      exact ⟨h1.1, hxO₁, hxO₂⟩
    · rintro ⟨hxW, hxO₁, hxO₂⟩
      have h1 : x ∈ {x | s * (e x i - e p i) = ρ} ∩ O₂ := ⟨hxW, hxO₂⟩
      rw [← hwall] at h1
      exact ⟨h1.1, hxO₁, hxO₂⟩
  · ext x
    simp only [mem_inter_iff, mem_ofPred_eq, hφ, sub_eq_zero]
    constructor
    · rintro ⟨⟨hxS, hxU⟩, hxO₁, hxO₂⟩
      have h1 : x ∈ e ⁻¹' Metric.sphere (e p) ρ ∩ O₂ := ⟨hxU, hxO₂⟩
      rw [hwall] at h1
      have h2 : x ∈ S ∩ O₁ := ⟨hxS, hxO₁⟩
      rw [hSO₁] at h2
      exact ⟨⟨h1.1, hxO₁, hxO₂⟩, h2.1⟩
    · rintro ⟨⟨hxW, hxO₁, hxO₂⟩, hxf⟩
      have h1 : x ∈ {x | s * (e x i - e p i) = ρ} ∩ O₂ := ⟨hxW, hxO₂⟩
      rw [← hwall] at h1
      have h2 : x ∈ {x | f x = f p} ∩ O₁ := ⟨hxf, hxO₁⟩
      rw [← hSO₁] at h2
      exact ⟨⟨h2.1, h1.1⟩, hxO₁, hxO₂⟩
  · rw [hφ, sub_ne_zero]
    refine apply_ne_of_wall hO₁ hqO₁ hfq hql hline ψ (by rw [hψ, sub_self, mul_zero])
      (by rw [hψ, hqW]; exact hρ.ne') hul ?_ huq
    rw [hψ, hψ, hqW]
    exact huW

/-- **Opposite sides at a petal crossing.** In the situation of
`IsPetalThinInput.exists_crossing_cut`, let the box boundary be cut along `T = S ∩ ∂U` into planar
PL disks `D₁`, `D₂`. If `q` lies strictly between two points `u`, `w` such that the open segments
from `u` to `q` and from `q` to `w` lie on the middle square off `T`, then the closed segments
`[u, q]` and `[q, w]` lie in opposite disks. This is the vertex condition of the necklace pairing at
a petal crossing. -/
theorem IsPetalThinInput.subset_and_subset_or_of_petal_crossing (hKf : K₀.faces.Finite)
    (hdim : ∀ σ ∈ K₀.faces, σ.card ≤ 3) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (he : ∀ x, e x 0 = ℓ x) (hρ : 0 < ρ) {D₁ D₂ : Set (Fin 3 → ℝ)}
    (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2))
    (h₁ : chartRim d₁ = S ∩ e ⁻¹' Metric.sphere (e p) ρ)
    (h₂ : chartRim d₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ)
    (hU : D₁ ∪ D₂ = e ⁻¹' Metric.sphere (e p) ρ)
    (hII : D₁ ∩ D₂ = S ∩ e ⁻¹' Metric.sphere (e p) ρ) {q : Fin 3 → ℝ} (hqS : q ∈ S)
    (hq : q ∈ e ⁻¹' Metric.sphere (e p) ρ) (hql : ℓ q = ℓ p)
    (hcorner : |e q 1 - e p 1| ≠ |e q 2 - e p 2|) (hqA : q ∉ levelCaps 𝓔 ℓ p)
    (hfar : ∀ σ ∈ K₀.faces, p ∉ σ → q ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ)))
    {u w : Fin 3 → ℝ} (hquw : q ∈ openSegment ℝ u w)
    (hus : openSegment ℝ u q ⊆
      (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ (S ∩ e ⁻¹' Metric.sphere (e p) ρ))
    (hws : openSegment ℝ q w ⊆
      (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ (S ∩ e ⁻¹' Metric.sphere (e p) ρ)) :
    (segment ℝ u q ⊆ D₁ ∧ segment ℝ q w ⊆ D₂) ∨ (segment ℝ u q ⊆ D₂ ∧ segment ℝ q w ⊆ D₁) := by
  set T := S ∩ e ⁻¹' Metric.sphere (e p) ρ with hT
  have hqT : q ∈ T := ⟨hqS, hq⟩
  have hTD₁ : T ⊆ D₁ := fun x hx => (hII ▸ hx : x ∈ D₁ ∩ D₂).1
  have hTD₂ : T ⊆ D₂ := fun x hx => (hII ▸ hx : x ∈ D₁ ∩ D₂).2
  -- the degenerate case
  by_cases huq : u = q
  · subst huq
    have hw : u = w := left_mem_openSegment_iff.1 hquw
    subst hw
    rw [segment_same]
    exact Or.inl ⟨singleton_subset_iff.2 (hTD₁ hqT), singleton_subset_iff.2 (hTD₂ hqT)⟩
  have hwq : w ≠ q := fun h => by
    subst h
    exact huq (right_mem_openSegment_iff.1 hquw)
  obtain ⟨O, W, φ, hO, hqO, hW, hWO, hTO, -, hφ⟩ :=
    hI.exists_crossing_cut hKf hdim he hρ hqS hq hql hcorner hqA hfar
  have hoff : ∀ {A : Set (Fin 3 → ℝ)},
      A ⊆ (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ T → A ⊆ (D₁ ∪ D₂) \ T :=
    fun hA x hx => ⟨hU ▸ (hA hx).1.1, (hA hx).2⟩
  -- points of the two open segments close to `q`
  have hlim : ∀ y : Fin 3 → ℝ, Tendsto (fun t : ℝ => AffineMap.lineMap q y t) (𝓝[>] 0) (𝓝 q) :=
    fun y => by
      have hc : Continuous fun t : ℝ => AffineMap.lineMap q y t := AffineMap.lineMap_continuous
      have := hc.tendsto' 0 q (by simp)
      exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htu, htw, ht⟩ := (((hlim u).eventually (hO.mem_nhds hqO)).and
    (((hlim w).eventually (hO.mem_nhds hqO)).and (Ioo_mem_nhdsGT one_pos))).exists
  set u' := AffineMap.lineMap q u t with hu'
  set w' := AffineMap.lineMap q w t with hw'
  have hsub : ∀ y : Fin 3 → ℝ, openSegment ℝ (AffineMap.lineMap q y t) q ⊆ openSegment ℝ y q := by
    intro y x hx
    rw [openSegment_symm, openSegment_eq_image_lineMap] at hx ⊢
    obtain ⟨r, hr, rfl⟩ := hx
    exact ⟨r * t, ⟨mul_pos hr.1 ht.1, by nlinarith [hr.1, hr.2, ht.1, ht.2]⟩,
      (AffineMap.lineMap_lineMap_right q y t r).symm⟩
  have hmem : ∀ y : Fin 3 → ℝ, AffineMap.lineMap q y t ∈ openSegment ℝ y q := fun y => by
    rw [openSegment_symm, openSegment_eq_image_lineMap]
    exact ⟨t, ht, rfl⟩
  have hu'Γ := hus (hmem u)
  have hw'Γ : w' ∈ (e ⁻¹' Metric.sphere (e p) ρ ∩ {x | ℓ x = ℓ p}) \ T :=
    hws (by rw [openSegment_symm]; exact hmem w)
  have hinW : ∀ y, y ∈ e ⁻¹' Metric.sphere (e p) ρ → y ∈ O → y ∈ W := fun y hy hyO => by
    have : y ∈ e ⁻¹' Metric.sphere (e p) ρ ∩ O := ⟨hy, hyO⟩
    rw [hWO] at this
    exact this.1
  have hu'W : u' ∈ W := hinW u' hu'Γ.1.1 htu
  have hw'W : w' ∈ W := hinW w' hw'Γ.1.1 htw
  have hu'q : u' ≠ q := fun h => hu'Γ.2 (by rw [← hu', h]; exact hqT)
  have hq' : q ∈ openSegment ℝ u' w' := by
    rw [openSegment_eq_image_lineMap] at hquw ⊢
    obtain ⟨s, hs, hqs⟩ := hquw
    refine ⟨s, hs, ?_⟩
    rw [hu', hw', ← hqs]
    simp only [AffineMap.lineMap_apply_module]
    module
  have hus' : openSegment ℝ u' q ⊆ (D₁ ∪ D₂) \ T := hoff ((hsub u).trans hus)
  have hws' : openSegment ℝ q w' ⊆ (D₁ ∪ D₂) \ T := by
    rw [openSegment_symm]; exact hoff ((hsub w).trans (by rw [openSegment_symm]; exact hws))
  have hcross := subset_and_subset_or_of_crossing d₁ d₂ h₁ h₂ hII hqT hO hqO hW
    (by rw [hU]; exact hWO) φ (by rw [hT, ← hTO]) hu'W hw'W hq'
    (hφ u' hu'W hu'Γ.1.2 hu'q) hus' hws'
  -- extend from the short segments to the whole ones
  have hext : ∀ y, openSegment ℝ y q ⊆ (D₁ ∪ D₂) \ T →
      ∀ D, (D = D₁ ∨ D = D₂) → segment ℝ (AffineMap.lineMap q y t) q ⊆ D → segment ℝ y q ⊆ D := by
    intro y hy D hD hD'
    set x₀ := AffineMap.lineMap q (AffineMap.lineMap q y t) (1 / 2 : ℝ)
    have hx₀ : x₀ ∈ openSegment ℝ (AffineMap.lineMap q y t) q := by
      rw [openSegment_symm, openSegment_eq_image_lineMap]
      exact ⟨1 / 2, by norm_num, rfl⟩
    exact subset_of_subset_or_subset hII hD (segment_subset_or_of_openSegment d₁ d₂ hII hy)
      (openSegment_subset_segment ℝ y q (hsub y hx₀)) (hD' (openSegment_subset_segment ℝ _ q hx₀))
      (hy (hsub y hx₀)).2
  have hwq' : openSegment ℝ w q ⊆ (D₁ ∪ D₂) \ T := by
    rw [openSegment_symm]; exact hoff hws
  have hextw : ∀ D, (D = D₁ ∨ D = D₂) → segment ℝ q w' ⊆ D → segment ℝ q w ⊆ D :=
    fun D hD h => by
      rw [segment_symm] at h ⊢
      exact hext w hwq' D hD h
  rcases hcross with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hext u (hoff hus) D₁ (Or.inl rfl) h1, hextw D₂ (Or.inr rfl) h2⟩
  · exact Or.inr ⟨hext u (hoff hus) D₂ (Or.inr rfl) h1, hextw D₁ (Or.inl rfl) h2⟩

end CrossingCut

end FCT.Geometry
