module

public import FCT.Alexander.RimStack
public import FCT.Alexander.SaddleRelax

/-!
# Rim stacks end on a level cap

Part of the core of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10;
Hatcher, *Notes on Basic 3-Manifold Topology*, proof of Theorem 1.1, the saddle picture). The core
was reduced to the rim-stack case (`RimStackFillingZero`, `FCT.Alexander.RimStack`): a petal-free
thin piece `S` containing a stack over `[p₀, β]`, capped at the top, whose bottom polygon runs
through the vertex `p`. This file shows that the bottom of such a stack ends on a cap at the level
of `p`, and reduces the rim-stack case to that situation.

Work with the first coordinate as height, `p` the only vertex of `K` on its level.

* **Spokes** (`convexHull_inter_level_cases`): a face through `p` meets the level of `p` in `p`
  or in a segment from `p`; without `p` that is convex.
* **Finitely many petals** (`finite_petals_of_inter_subset`). The petal count is an `ncard`, so
  `petalCount = 0` also holds for infinitely many petals. Near `p`, the slice of `S` off `p` and
  the caps lies on the finitely many spokes. If `S` lies near `p` in `|K|` and one polyhedral
  cap `E₀`, each spoke near `p` lies in a petal or misses the slice: along the spoke `E₀`
  contains or misses an initial segment (`eventually_lineMap_mem_or_notMem`), and off `E₀` the
  spoke lies in `S` or misses it (invariance of domain). A spoke of `K` inside `S` off the caps is
  a petal (`petalCount_ne_zero_of_inter_eq`).
* **The vertex is on a level cap** (`IsRimStack.exists_levelCap`). If some edge of the rim stack
  does not start at `p`, the triangle between an edge at `p` and the next edge has a spoke at
  `p`. If `p` missed the caps, `S` would agree with `|K|` near `p` and that spoke would be a petal.
  So `p` lies on a cap `E₀` at its level, on the rim of every chart: the bottom polygon of the
  stack consists of limits of points of the stack above the level (`IsRimStack.mem_chartRim`).
  With `E₀` the only cap near `p`, the petal count vanishes only if there is no petal at all
  (`petals_eq_empty_of_levelCap`).
* **All edges at `p`** (`IsRimStack.exists_isPLBallFilling_of_forall`): the levels of the stack
  are homothetic images of the top polygon with centre `p`, so `S` is the cone from `p` over the
  top cap, and bounds it.
* **The reduction** (`RimCapFillingZero`, `rimStackFillingZero_of_rimCapFilling`): the rim-stack
  case follows from the rim-cap case, where in addition some edge does not start at `p`, `p` lies
  on the rim of a cap `E₀` at its level, and there is no petal. On the line of the relaxed caps,
  Alexander's theorem follows from the rim-cap case and the relaxed pieces at saddles
  (`AlexanderSaddleRimCapReduction`, `ballFilling_three_of_saddleRimCapReduction`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology Metric

namespace FCT.Geometry

/-! ### The slice of a face at a vertex on the level -/

section Spoke

variable {m : ℕ}

/-- A segment without its left end is convex. -/
theorem convex_segment_sdiff_left (x y : Fin m → ℝ) : Convex ℝ (segment ℝ x y \ {x}) := by
  by_cases hxy : x = y
  · subst hxy
    rw [segment_same, sdiff_self]
    exact convex_empty
  have h : segment ℝ x y \ {x} = AffineMap.lineMap x y '' Ioc (0 : ℝ) 1 := by
    rw [segment_eq_image_lineMap]
    ext z
    constructor
    · rintro ⟨⟨t, ht, rfl⟩, hz⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, ht.2⟩, rfl⟩
      rintro rfl
      exact hz (by simp)
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, Ioc_subset_Icc_self ht, rfl⟩, fun h => ?_⟩
      rcases AffineMap.lineMap_eq_left_iff.1 (mem_singleton_iff.1 h) with h | h
      · exact hxy h
      · exact ht.1.ne' h
  rw [h]
  exact (convex_Ioc 0 1).affine_image _

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ}
  {p : Fin m → ℝ}

/-- **The slice of a face through a vertex `p` on the level**, when no other vertex is on the
level: it is `{p}` (or empty), or a segment from `p` to another point. -/
theorem convexHull_inter_level_cases (hm : 1 < m) (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p)
    {σ : Finset (Fin m → ℝ)} (hσ : σ ∈ K.faces) (hpσ : p ∈ σ) :
    convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ {x | ℓ x = ℓ p} ⊆ {p} ∨
      ∃ q, q ≠ p ∧ convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ {x | ℓ x = ℓ p} = segment ℝ p q := by
  classical
  have hv : ∀ v ∈ σ, v ≠ p → ℓ v ≠ ℓ p := fun v hvσ hvp =>
    hoff v (K.down_closed hσ (Finset.singleton_subset_iff.2 hvσ) (by simp)) hvp
  have hle := hS.card_le_three hm hKf hσ
  have hpos := (K.nonempty_of_mem_faces hσ).card_pos
  interval_cases h : σ.card
  · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
    refine Or.inl fun x hx => ?_
    rw [Finset.coe_singleton, convexHull_singleton] at hx
    rw [Finset.mem_singleton.1 hpσ]
    exact hx.1
  · obtain ⟨u, w, huw, rfl⟩ := Finset.card_eq_two.1 h
    refine Or.inl fun x hx => ?_
    rw [Finset.coe_pair, convexHull_pair] at hx
    rcases Finset.mem_insert.1 hpσ with rfl | hpw
    · exact (subsingleton_segment_inter_level (hv w (by simp) (Ne.symm huw)))
        ⟨by rw [segment_symm]; exact hx.1, hx.2⟩ ⟨right_mem_segment ℝ w p, rfl⟩
    · have hpw' := Finset.mem_singleton.1 hpw
      subst hpw'
      exact (subsingleton_segment_inter_level (hv u (by simp) huw)) hx
        ⟨right_mem_segment ℝ u p, rfl⟩
  · obtain ⟨u, w, huw, hpu, hpw, rfl⟩ : ∃ u w, u ≠ w ∧ p ≠ u ∧ p ≠ w ∧ σ = {p, u, w} := by
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hpσ
      rcases hpσ with rfl | rfl | rfl
      · exact ⟨b, c, hbc, hab, hac, rfl⟩
      · exact ⟨a, c, hac, hab.symm, hbc, by ext; simp; tauto⟩
      · exact ⟨a, b, hab, hac.symm, hbc.symm, by ext; simp; tauto⟩
    have hu := hv u (by simp) (Ne.symm hpu)
    have hw := hv w (by simp) (Ne.symm hpw)
    have hcoe : ((({p, u, w} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) = {p, u, w} := by
      simp only [Finset.coe_insert, Finset.coe_singleton]
    rw [hcoe]
    rcases lt_or_gt_of_ne (mul_ne_zero (sub_ne_zero.2 hu) (sub_ne_zero.2 hw)) with hlt | hgt
    · refine Or.inr ⟨crossPoint ℓ (ℓ p) u w, fun hq => ?_, slice_triangle_vertex_mixed rfl hlt⟩
      -- the crossing point of `u w` lies in the open edge, which misses the vertex `p`
      have hne : ℓ w - ℓ u ≠ 0 := fun h0 => by
        have : ℓ w = ℓ u := by linarith
        rw [this] at hlt; nlinarith
      have hpe : p ∉ ({u, w} : Finset (Fin m → ℝ)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hpu, hpw⟩
      have hpK : p ∈ K.vertices :=
        K.down_closed hσ (Finset.singleton_subset_iff.2 (by simp)) (by simp)
      have hsub : ({u, w} : Finset (Fin m → ℝ)) ⊆ {p, u, w} := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        tauto
      have hpσ' : ({u, w} : Finset (Fin m → ℝ)) ∈ K.faces := K.down_closed hσ hsub (by simp)
      refine notMem_convexHull_of_notMem hpK hpσ' hpe ?_
      rw [Finset.coe_pair, convexHull_pair, ← hq]
      exact crossPoint_mem_segment hlt
    · exact Or.inl (slice_triangle_vertex_same_side rfl hgt)

/-- **The slice of a face through a vertex `p` on the level, without `p`, is convex**, when no
other vertex is on the level: it is empty or a segment from `p` without `p`. -/
theorem convex_convexHull_inter_level_sdiff (hm : 1 < m) (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p)
    {σ : Finset (Fin m → ℝ)} (hσ : σ ∈ K.faces) (hpσ : p ∈ σ) :
    Convex ℝ ((convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ {x | ℓ x = ℓ p}) \ {p}) := by
  rcases convexHull_inter_level_cases hm hKf hS hoff hσ hpσ with h | ⟨q, -, h⟩
  · rw [sdiff_eq_empty.2 h]
    exact convex_empty
  · rw [h]
    exact convex_segment_sdiff_left _ _

/-- **A polyhedral set along a segment from one of its points**: near the start, the segment lies
in the set, or misses it. -/
theorem eventually_lineMap_mem_or_notMem {Y : Set (Fin m → ℝ)} (hY : IsPolyhedralSet Y)
    (x q : Fin m → ℝ) : (∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap x q t ∈ Y) ∨
      ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap x q t ∉ Y := by
  classical
  obtain ⟨N, P, hP, rfl⟩ := hY
  have hcont : Continuous fun t : ℝ => AffineMap.lineMap x q t := AffineMap.lineMap_continuous
  by_cases hA : ∃ i, x ∈ P i ∧ ∃ t₀ : ℝ, 0 < t₀ ∧ AffineMap.lineMap x q t₀ ∈ P i
  · obtain ⟨i, hxi, t₀, ht₀, hti⟩ := hA
    refine Or.inl ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
    refine mem_iUnion.2 ⟨i, ?_⟩
    have := (hP i).convex.lineMap_mem hxi hti ⟨div_nonneg ht.1.le ht₀.le,
      (div_le_one ht₀).2 ht.2.le⟩
    rwa [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht₀.ne'] at this
  · push Not at hA
    refine Or.inr ?_
    have hall : ∀ i, ∀ᶠ t in 𝓝[>] (0 : ℝ), AffineMap.lineMap x q t ∉ P i := by
      intro i
      by_cases hxi : x ∈ P i
      · exact eventually_nhdsWithin_of_forall fun t ht => hA i hxi t ht
      · have h0 : Tendsto (fun t : ℝ => AffineMap.lineMap x q t) (𝓝[>] 0) (𝓝 x) := by
          have := hcont.tendsto 0
          rw [AffineMap.lineMap_apply_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        exact h0.eventually ((hP i).isClosed.isOpen_compl.mem_nhds hxi)
    filter_upwards [eventually_all.2 hall] with t ht
    simp only [mem_iUnion, not_exists]
    exact ht

end Spoke

/-! ### A spoke at `p` off the caps is a petal -/

section Petal

/-- **A spoke at `p` off the caps is a petal.** Let `p` be the only vertex of `K` on its level,
and let `S` agree with `|K|` near `p`, away from the set `A`. If some face of `K` through `p`
meets the level of `p` in a point other than `p`, then `S` has a petal at `p`; in particular the
petal count, an `ncard`, is not `0`: the components of the slice of `S` (off `p` and `A`) that
accumulate at `p` are the components of the finitely many spokes at `p`. -/
theorem petalCount_ne_zero_of_inter_eq {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hKS : IsLocallyPlanar K.space) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p)
    {S A O : Set (Fin 3 → ℝ)} (hO : IsOpen O) (hpO : p ∈ O) (hKO : K.space ∩ O ⊆ S)
    (hSO : S ∩ O ⊆ K.space) (hAO : Disjoint A O) {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K.faces)
    (hpσ : p ∈ σ) {y : Fin 3 → ℝ} (hy : y ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)))
    (hyl : ℓ y = ℓ p) (hyp : y ≠ p) : petalCount S A ℓ p ≠ 0 := by
  classical
  set V := vertexLevelRest S A ℓ p with hV
  -- a ball around `p` inside `O` missing the faces away from `p`
  set F := ⋃ τ ∈ {τ ∈ K.faces | p ∉ τ}, convexHull ℝ (τ : Set (Fin 3 → ℝ)) with hF
  have hFc : IsClosed F := (hKf.subset (sep_subset _ _)).isClosed_biUnion fun τ _ =>
    (show IsCompact (convexHull ℝ (τ : Set (Fin 3 → ℝ))) from
      τ.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hpF : p ∉ F := by
    simp only [hF, mem_iUnion, not_exists]
    exact fun τ hτ => notMem_convexHull_of_notMem hpK hτ.1 hτ.2
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hO.inter hFc.isOpen_compl) p ⟨hpO, hpF⟩
  set Z : Finset (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun τ =>
    ((convexHull ℝ (τ : Set (Fin 3 → ℝ)) ∩ {x | ℓ x = ℓ p}) \ {p}) ∩ ball p ρ with hZ
  have hZV : ∀ τ ∈ K.faces, Z τ ⊆ V := by
    rintro τ hτ x ⟨⟨⟨hxτ, hxl⟩, hxp⟩, hxb⟩
    have hxO := (hball hxb).1
    have hxK : x ∈ K.space := Geometry.SimplicialComplex.convexHull_subset_space hτ hxτ
    refine ⟨⟨hKO ⟨hxK, hxO⟩, hxl⟩, ?_⟩
    rintro (h | h)
    · exact hxp h
    · exact hAO.notMem_of_mem_left h hxO
  have hZc : ∀ τ ∈ K.faces, IsPreconnected (Z τ) := by
    intro τ hτ
    by_cases hpτ : p ∈ τ
    · exact ((convex_convexHull_inter_level_sdiff (by norm_num) hKf hKS hoff hτ hpτ).inter
        (convex_ball p ρ)).isPreconnected
    · have : Z τ = ∅ := eq_empty_of_forall_notMem fun x hx =>
        (hball hx.2).2 (mem_biUnion (show τ ∈ {τ ∈ K.faces | p ∉ τ} from ⟨hτ, hpτ⟩) hx.1.1.1)
      rw [this]
      exact isPreconnected_empty
  -- every petal is the component of a spoke
  have hcover : ∀ C ∈ {C ∈ componentsIn V | p ∈ closure C}, ∃ τ ∈ K.faces, ∃ z ∈ Z τ,
      C = connectedComponentIn V z := by
    rintro C ⟨⟨x₀, -, rfl⟩, hpC⟩
    obtain ⟨z, hzC, hzb⟩ := Metric.mem_closure_iff.1 hpC ρ hρ
    have hzV : z ∈ V := connectedComponentIn_subset _ _ hzC
    have hzb' : z ∈ ball p ρ := by rw [mem_ball, dist_comm]; exact hzb
    have hzK : z ∈ K.space := hSO ⟨hzV.1.1, (hball hzb').1⟩
    obtain ⟨τ, hτ, hzτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hzK
    exact ⟨τ, hτ, z, ⟨⟨⟨hzτ, hzV.1.2⟩, fun h => hzV.2 (Or.inl h)⟩, hzb'⟩,
      connectedComponentIn_eq hzC⟩
  have hfin : {C ∈ componentsIn V | p ∈ closure C}.Finite := by
    let g : Finset (Fin 3 → ℝ) → Set (Fin 3 → ℝ) := fun τ =>
      if h : (Z τ).Nonempty then connectedComponentIn V h.some else ∅
    refine (hKf.image g).subset fun C hC => ?_
    obtain ⟨τ, hτ, z, hz, rfl⟩ := hcover C hC
    have hne : (Z τ).Nonempty := ⟨z, hz⟩
    refine ⟨τ, hτ, ?_⟩
    simp only [g, hne, ↓reduceDIte]
    exact (connectedComponentIn_eq
      ((hZc τ hτ).subset_connectedComponentIn hz (hZV τ hτ) hne.some_mem)).symm
  -- the spoke through `y` accumulates at `p`
  have hZp : p ∈ closure (Z σ) := by
    have ht : Tendsto (fun s : ℝ => AffineMap.lineMap p y s) (𝓝[>] 0) (𝓝 p) := by
      have := (AffineMap.lineMap_continuous (p := p) (q := y) (R := ℝ)).tendsto 0
      rw [AffineMap.lineMap_apply_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [ht.eventually (isOpen_ball.mem_nhds (mem_ball_self hρ)),
      Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hsb hs
    refine ⟨⟨⟨(convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (Finset.mem_coe.2 hpσ))
      hy ⟨hs.1.le, hs.2.le⟩, ?_⟩, fun h => ?_⟩, hsb⟩
    · simp only [mem_ofPred_eq, AffineMap.lineMap_apply_module', map_add, map_smul, map_sub,
        hyl, sub_self, smul_zero, zero_add]
    · rcases AffineMap.lineMap_eq_left_iff.1 (mem_singleton_iff.1 h) with h | h
      · exact hyp h.symm
      · exact hs.1.ne' h
  obtain ⟨z, hz⟩ : (Z σ).Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, closure_empty] at hZp
    exact hZp
  have hne : {C ∈ componentsIn V | p ∈ closure C}.Nonempty :=
    ⟨connectedComponentIn V z, ⟨⟨z, hZV σ hσ hz, rfl⟩,
      closure_mono ((hZc σ hσ).subset_connectedComponentIn hz (hZV σ hσ)) hZp⟩⟩
  rw [petalCount]
  exact ((ncard_pos hfin).2 hne).ne'


/-- **Finitely many components accumulate at a point** when, near the point, the set is covered by
finitely many preconnected pieces, each inside the set or missing it. -/
theorem finite_componentsIn_mem_closure {X : Type*} [TopologicalSpace X] {V : Set X} {p : X}
    {ι : Type*} {s : Set ι} (hs : s.Finite) {Z : ι → Set X} (hZ : ∀ i ∈ s, IsPreconnected (Z i))
    (hZV : ∀ i ∈ s, (Z i ∩ V).Nonempty → Z i ⊆ V) {U : Set X} (hU : U ∈ 𝓝 p)
    (hcov : V ∩ U ⊆ ⋃ i ∈ s, Z i) : {C ∈ componentsIn V | p ∈ closure C}.Finite := by
  classical
  let g : ι → Set X := fun i =>
    if h : (Z i ∩ V).Nonempty then connectedComponentIn V h.some else ∅
  refine (hs.image g).subset ?_
  rintro C ⟨⟨x₀, -, rfl⟩, hpC⟩
  obtain ⟨z, hzU, hzC⟩ := mem_closure_iff_nhds.1 hpC U hU
  have hzV : z ∈ V := connectedComponentIn_subset _ _ hzC
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (hcov ⟨hzV, hzU⟩)
  have hne : (Z i ∩ V).Nonempty := ⟨z, hzi, hzV⟩
  have hsub := (hZ i hi).subset_connectedComponentIn hzi (hZV i hi hne)
  refine ⟨i, hi, ?_⟩
  simp only [g, hne, ↓reduceDIte]
  rw [connectedComponentIn_eq hzC]
  exact (connectedComponentIn_eq (hsub hne.some_mem.1)).symm

/-- **Finitely many petals at a vertex with one cap through it** (the `ncard` pitfall of the
petal count). Let `p` be the only vertex of `K` on its level, and let `S` lie, near `p`, in `|K|`
together with a closed polyhedral set `E₀` (the cap through `p`), the only part of `A` near `p`.
Then only finitely many components of the slice of `S` (off `p` and `A`) accumulate at `p`: near
`p` they are the spokes of `K` at `p` (finitely many segments from `p`) that lie in `S`, since along
each spoke `E₀` contains or misses an initial segment, and off `E₀` the spoke lies in `S` or
misses it (invariance of domain). -/
theorem finite_petals_of_inter_subset {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (hKS : IsLocallyPlanar K.space) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p)
    {S A E₀ O : Set (Fin 3 → ℝ)} (hSl : IsLocallyPlanar S) (hSc : IsClosed S)
    (hE₀ : IsPolyhedralSet E₀)
    (hE₀A : E₀ ⊆ A) (hO : IsOpen O) (hpO : p ∈ O) (hSO : S ∩ O ⊆ K.space ∪ E₀)
    (hAO : A ∩ O ⊆ E₀) :
    {C ∈ componentsIn (vertexLevelRest S A ℓ p) | p ∈ closure C}.Finite := by
  classical
  set V := vertexLevelRest S A ℓ p with hV
  have hE₀c : IsClosed E₀ := by
    obtain ⟨N, P, hP, rfl⟩ := hE₀
    exact isClosed_iUnion_of_finite fun i => (hP i).isClosed
  -- the faces away from `p`
  set F := ⋃ τ ∈ {τ ∈ K.faces | p ∉ τ}, convexHull ℝ (τ : Set (Fin 3 → ℝ)) with hF
  have hFc : IsClosed F := (hKf.subset (sep_subset _ _)).isClosed_biUnion fun τ _ =>
    (show IsCompact (convexHull ℝ (τ : Set (Fin 3 → ℝ))) from
      τ.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hpF : p ∉ F := by
    simp only [hF, mem_iUnion, not_exists]
    exact fun τ hτ => notMem_convexHull_of_notMem hpK hτ.1 hτ.2
  set s := {τ ∈ K.faces | p ∈ τ}
  have hs : s.Finite := hKf.subset (sep_subset _ _)
  set Z : Finset (Fin 3 → ℝ) → ℝ → Set (Fin 3 → ℝ) := fun τ ε =>
    ((convexHull ℝ (τ : Set (Fin 3 → ℝ)) ∩ {x | ℓ x = ℓ p}) \ {p}) ∩ ball p ε with hZ
  -- along each spoke, `E₀` contains or misses an initial segment
  have hgood : ∀ τ ∈ s, ∀ᶠ ε in 𝓝[>] (0 : ℝ), Z τ ε ⊆ E₀ ∨ Disjoint (Z τ ε) E₀ := by
    rintro τ ⟨hτ, hpτ⟩
    rcases convexHull_inter_level_cases (by norm_num) hKf hKS hoff hτ hpτ with h | ⟨q, hqp, h⟩
    · refine Filter.Eventually.of_forall fun ε => Or.inl fun x hx => ?_
      exact absurd (h hx.1.1) hx.1.2
    have hd : 0 < dist p q := dist_pos.2 hqp.symm
    have key : ∀ (P : (Fin 3 → ℝ) → Prop) (t₀ : ℝ), 0 < t₀ →
        (∀ t ∈ Ioo 0 t₀, P (AffineMap.lineMap p q t)) → ∀ x ∈ Z τ (t₀ * dist p q), P x := by
      intro P t₀ ht₀ hP x hx
      obtain ⟨⟨hxs, hxp⟩, hxb⟩ := hx
      rw [h, segment_eq_image_lineMap] at hxs
      obtain ⟨t, ht, rfl⟩ := hxs
      refine hP t ⟨lt_of_le_of_ne ht.1 fun h0 => hxp ?_, ?_⟩
      · rw [← h0, AffineMap.lineMap_apply_zero]; rfl
      · rw [mem_ball, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg ht.1] at hxb
        exact lt_of_mul_lt_mul_right hxb hd.le
    have hmono : ∀ ε ε', ε' ≤ ε → Z τ ε' ⊆ Z τ ε := fun ε ε' hle x hx =>
      ⟨hx.1, ball_subset_ball hle hx.2⟩
    rcases eventually_lineMap_mem_or_notMem hE₀ p q with hE | hE
    · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hE
      filter_upwards [Ioo_mem_nhdsGT (mul_pos (show (0 : ℝ) < u from hu) hd)] with ε hε
      exact Or.inl fun x hx => key (· ∈ E₀) u hu (fun t ht => hsub ht) x
        (hmono _ _ hε.2.le hx)
    · obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hE
      filter_upwards [Ioo_mem_nhdsGT (mul_pos (show (0 : ℝ) < u from hu) hd)] with ε hε
      exact Or.inr (Set.disjoint_left.2 fun x hx => key (· ∉ E₀) u hu (fun t ht => hsub ht) x
        (hmono _ _ hε.2.le hx))
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 (hO.inter hFc.isOpen_compl) p ⟨hpO, hpF⟩
  obtain ⟨ε, hεg, hε, hερ⟩ : ∃ ε : ℝ, (∀ τ ∈ s, Z τ ε ⊆ E₀ ∨ Disjoint (Z τ ε) E₀) ∧ 0 < ε ∧
      ε < ρ := by
    obtain ⟨ε, h1, h2⟩ := (((eventually_all_finite hs).2 hgood).and (Ioo_mem_nhdsGT hρ)).exists
    exact ⟨ε, h1, h2.1, h2.2⟩
  have hεb : ball p ε ⊆ O ∩ Fᶜ := (ball_subset_ball hερ.le).trans hball
  -- invariance of domain off `E₀`
  have hO' : IsOpen (O \ E₀) := hO.sdiff hE₀c
  have hSO' : S ∩ (O \ E₀) ⊆ K.space := fun x hx =>
    (hSO ⟨hx.1, hx.2.1⟩).resolve_right hx.2.2
  choose! W hW hxW hWS using fun x (hx : x ∈ S ∩ (O \ E₀)) =>
    hSl.exists_isOpen_inter_subset hKS hO' hSO' hx
  refine finite_componentsIn_mem_closure hs (Z := fun τ => Z τ ε) (U := ball p ε)
    (fun τ hτ => ((convex_convexHull_inter_level_sdiff (by norm_num) hKf hKS hoff hτ.1
      hτ.2).inter (convex_ball p ε)).isPreconnected) ?_ (ball_mem_nhds p hε) ?_
  · rintro τ hτ ⟨z₀, hz₀, hz₀V⟩
    have hZK : Z τ ε ⊆ K.space := fun x hx =>
      Geometry.SimplicialComplex.convexHull_subset_space hτ.1 hx.1.1.1
    rcases hεg τ hτ with hsub | hdisj
    · exact absurd (hsub hz₀) fun h => hz₀V.2 (Or.inr (hE₀A h))
    -- the spoke lies in `S`: it is preconnected, and `S` is clopen in it
    have hZS : Z τ ε ⊆ S := by
      have hpre := ((convex_convexHull_inter_level_sdiff (by norm_num) hKf hKS hoff hτ.1
        hτ.2).inter (convex_ball p ε)).isPreconnected
      have hmem : ∀ x ∈ Z τ ε ∩ S, x ∈ S ∩ (O \ E₀) := fun x hx =>
        ⟨hx.2, (hεb hx.1.2).1, Set.disjoint_left.1 hdisj hx.1⟩
      rcases isPreconnected_iff_subset_of_disjoint.1 hpre (⋃ x ∈ Z τ ε ∩ S, W x) Sᶜ
          (isOpen_biUnion fun x hx => hW x (hmem x hx)) hSc.isOpen_compl
          (fun z hz => by
            by_cases hzS : z ∈ S
            · exact Or.inl (mem_biUnion ⟨hz, hzS⟩ (hxW z (hmem z ⟨hz, hzS⟩)))
            · exact Or.inr hzS)
          (eq_empty_of_forall_notMem fun z ⟨hz, hzu, hzv⟩ => by
            obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzu
            exact hzv (hWS x (hmem x hx) ⟨hZK hz, hzx⟩)) with h | h
      · intro z hz
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (h hz)
        exact hWS x (hmem x hx) ⟨hZK hz, hzx⟩
      · exact absurd hz₀V.1.1 (h hz₀)
    intro z hz
    refine ⟨⟨hZS hz, hz.1.1.2⟩, ?_⟩
    rintro (h | h)
    · exact hz.1.2 h
    · exact Set.disjoint_left.1 hdisj hz (hAO ⟨h, (hεb hz.2).1⟩)
  · rintro z ⟨hzV, hzb⟩
    have hzO := hεb hzb
    have hzK : z ∈ K.space := (hSO ⟨hzV.1.1, hzO.1⟩).resolve_right fun h =>
      hzV.2 (Or.inr (hE₀A h))
    obtain ⟨τ, hτ, hzτ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hzK
    have hpτ : p ∈ τ := by
      by_contra hpτ
      exact hzO.2 (mem_biUnion (show τ ∈ {τ ∈ K.faces | p ∉ τ} from ⟨hτ, hpτ⟩) hzτ)
    exact mem_iUnion₂.2 ⟨τ, ⟨hτ, hpτ⟩, ⟨⟨hzτ, hzV.1.2⟩, fun h => hzV.2 (Or.inl h)⟩, hzb⟩

end Petal

/-! ### The rim of a rim stack lies on a level cap through `p` -/

section RimCap

theorem heightZero_ne_zero : heightZero ≠ 0 := fun h => by
  have := congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] ℝ => f (Pi.single 0 1)) h
  simp [heightZero_apply] at this

/-- In a cycle of `n` indices, a property holding at some index and failing at another holds at
an index whose cyclic successor fails it. -/
theorem exists_cycSucc_of_exists {n : ℕ} {P : ℕ → Prop} (h1 : ∃ i < n, P i)
    (h2 : ∃ j < n, ¬ P j) : ∃ i < n, P i ∧ ¬ P (cycSucc n i) := by
  by_contra hc
  push Not at hc
  obtain ⟨i₀, hi₀, hP₀⟩ := h1
  obtain ⟨j, hj, hPj⟩ := h2
  have hup : ∀ d, i₀ + d < n → P (i₀ + d) := by
    intro d
    induction d with
    | zero => intro _; exact hP₀
    | succ d ih =>
      intro hd
      have := hc (i₀ + d) (by omega) (ih (by omega))
      simpa [cycSucc, show i₀ + (d + 1) < n by omega, add_assoc] using this
  have hlast : P (n - 1) := by
    have := hup (n - 1 - i₀) (by omega)
    rwa [show i₀ + (n - 1 - i₀) = n - 1 by omega] at this
  have h0 : P 0 := by
    have := hc (n - 1) (by omega) hlast
    simpa [cycSucc, show ¬ (n - 1 + 1 < n) by omega] using this
  have hall : ∀ k, k < n → P k := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      have := hc k (by omega) (ih (by omega))
      simpa [cycSucc, hk] using this
  exact hPj (hall j hj)

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- The crossing points of the edges of a rim stack lie on its level polygons. -/
theorem IsRimStack.crossPoint_mem_stackLevel (h : IsRimStack K p b S 𝓔 n E β) {j : ℕ} (hj : j < n)
    (t : ℝ) : crossPoint heightZero t (E j).1 (E j).2 ∈
      stackLevel n (crossStackBase E) (crossStackDir E) t := by
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hne : heightZero (E j).1 ≠ heightZero (E j).2 := by
    have := (hE.isCrossEdge j hj).2.1; have := (hE.isCrossEdge j hj).2.2
    intro h'; linarith [h.lt_top, h.top_lt]
  refine ⟨FCT.Geometry.apply_crossPoint hne, ?_⟩
  rw [stackPolygon_crossStack, polygonSet_map]
  exact ⟨_, mem_polygonSet_of_mem (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩), rfl⟩

/-- The crossing points of the edges of a rim stack at the levels of the stack lie in `S`. -/
theorem IsRimStack.crossPoint_mem (h : IsRimStack K p b S 𝓔 n E β) {j : ℕ} (hj : j < n) {t : ℝ}
    (ht : t ∈ Icc (p 0) β) : crossPoint heightZero t (E j).1 (E j).2 ∈ S :=
  h.side (stackLevel_subset_stackSide ht (h.crossPoint_mem_stackLevel hj t))

theorem IsRimStack.mem (h : IsRimStack K p b S 𝓔 n E β) : p ∈ S :=
  h.side (stackLevel_subset_stackSide ⟨le_rfl, h.lt_top.le⟩ h.mem_stackLevel)

/-- **Points of a stack level move continuously with the level**: every point of the level-`s`
polygon of a stack is the value at `s` of a continuous curve through the level-`t` polygons. -/
theorem exists_continuous_mem_stackLevel {q w : ℕ → Fin 2 → ℝ} (hn : n ≠ 0) {s : ℝ}
    {y : Fin 3 → ℝ} (hy : y ∈ stackLevel n q w s) : ∃ γ : ℝ → Fin 3 → ℝ, Continuous γ ∧
      γ s = y ∧ ∀ t, γ t ∈ stackLevel n q w t := by
  obtain ⟨hy0, hyP⟩ := hy
  rw [stackPolygon, polygonSet_map_range _ hn] at hyP
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hyP
  rw [segment_eq_image_lineMap] at hyi
  obtain ⟨c, hcI, hc⟩ := hyi
  refine ⟨fun t => (Fin.cons t (AffineMap.lineMap (stackVertex q w t i)
    (stackVertex q w t (cycSucc n i)) c) : Fin 3 → ℝ), ?_, ?_, fun t => ⟨by simp, ?_⟩⟩
  · simp only [AffineMap.lineMap_apply_module', stackVertex]
    fun_prop
  · show (Fin.cons s _ : Fin 3 → ℝ) = y
    rw [hc, ← mem_singleton_iff.1 hy0, Fin.cons_self_tail]
  · rw [Fin.tail_cons, stackPolygon, polygonSet_map_range _ hn]
    refine mem_iUnion₂.2 ⟨i, hi, ?_⟩
    rw [segment_eq_image_lineMap]
    exact ⟨c, hcI, rfl⟩

/-- **The bottom polygon of a rim stack misses the open part of every planar disk of `S` at the
level of `p`**: its points are limits of points of the stack above the level. -/
theorem IsRimStack.mem_chartRim (h : IsRimStack K p b S 𝓔 n E β) (hSl : IsLocallyPlanar S)
    {D : Set (Fin 3 → ℝ)} (Ψ : PLHomeo D (closedDisk 2)) (hDS : D ⊆ S)
    (hDl : D ⊆ {x | x 0 = p 0}) {y : Fin 3 → ℝ}
    (hy : y ∈ stackLevel n (crossStackBase E) (crossStackDir E) (p 0)) (hyD : y ∈ D) :
    y ∈ chartRim Ψ := by
  by_contra hyr
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  obtain ⟨ε, hε, hball⟩ := exists_ball_inter_level_subset (ℓ := heightZero) heightZero_ne_zero Ψ
    (r := p 0) hDl hyD hyr
  have hy0 : y 0 = p 0 := hy.1
  obtain ⟨O', hO', hyO', hSO'⟩ := (isLocallyPlanar_level (p 0)).exists_isOpen_inter_subset hSl
    isOpen_ball (fun x hx => hDS (hball ⟨hx.2, hx.1⟩))
    (show y ∈ {x : Fin 3 → ℝ | x 0 = p 0} ∩ ball y ε from ⟨hy0, mem_ball_self hε⟩)
  obtain ⟨γ, hγc, hγy, hγ⟩ := exists_continuous_mem_stackLevel hE.ne_zero hy
  have ht : Tendsto γ (𝓝[>] (p 0)) (𝓝 y) := by
    have := hγc.tendsto (p 0)
    rw [hγy] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htO, htI⟩ := ((ht.eventually (hO'.mem_nhds hyO')).and
    (Ioo_mem_nhdsGT h.lt_top)).exists
  have hl := hSO' ⟨h.side (stackLevel_subset_stackSide ⟨htI.1.le, htI.2.le⟩ (hγ t)), htO⟩
  rw [mem_ofPred_eq, apply_zero_of_mem_stackLevel (hγ t)] at hl
  exact htI.1.ne' hl

/-- **The rim of a rim stack is on a level cap through `p`** (step (a) of the rim-stack case).
Let `p` be the only vertex of `K` with height in `[a, b]`, and let the rim stack have an edge not
starting at `p`. If `S` has no petal at `p`, then `p` lies in a cap `E₀` at the level of `p`, on
the rim of every chart of `E₀`. Otherwise `S` agrees with `|K|` near `p` (invariance of domain),
and the spoke at `p` of the triangle between an edge at `p` and the next edge of the cycle is a
petal (`petalCount_ne_zero_of_inter_eq`); and `p` is not inside `E₀`, since the stack has points
above the level arbitrarily close to `p`. -/
theorem IsRimStack.exists_levelCap (h : IsRimStack K p b S 𝓔 n E β) (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) (hpK : p ∈ K.vertices) {a : ℝ} (hap : a < p 0)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {H : Finset ℝ} (hSl : IsLocallyPlanar S)
    (h𝓔 : IsCapFamily heightZero H S 𝓔) (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔)
    (hpet : petalCount S (levelCaps 𝓔 heightZero p) heightZero p = 0)
    (hII : ∃ j < n, (E j).1 ≠ p) :
    ∃ E₀ ∈ 𝓔, E₀ ⊆ {x | x 0 = p 0} ∧ p ∈ E₀ ∧
      ∀ Ψ : PLHomeo E₀ (closedDisk 2), p ∈ chartRim Ψ := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hpb : p 0 < b := h.lt_top.trans h.top_lt
  have hpS : p ∈ S := h.mem
  obtain ⟨i, hi, hip, hi'p⟩ := exists_cycSucc_of_exists (P := fun j => (E j).1 = p) h.rim hII
  set i' := cycSucc n i
  have hi' : i' < n := cycSucc_lt hE.ne_zero
  obtain ⟨-, T, hT, -, h1, -, h1', h2'⟩ := hE.adj i hi
  have hq := hE.isCrossEdge i' hi'
  have hq1K : (E i').1 ∈ K.vertices := K.down_closed hq.1
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (by simp)
  have hq1 : (E i').1 0 < p 0 := by
    have h₁ : (E i').1 0 < β := hq.2.1
    by_contra hge
    exact hv _ hq1K hi'p ⟨by linarith, by linarith [h.top_lt]⟩
  have hq2 : p 0 < (E i').2 0 := by have : b < (E i').2 0 := hq.2.2; linarith
  -- the spoke at `p` of the triangle `T`
  set y := crossPoint heightZero (p 0) (E i').1 (E i').2
  have hmix : (heightZero (E i').1 - p 0) * (heightZero (E i').2 - p 0) < 0 :=
    mul_neg_of_neg_of_pos (by rw [heightZero_apply]; linarith)
      (by rw [heightZero_apply]; linarith)
  have hyseg : y ∈ segment ℝ (E i').1 (E i').2 := crossPoint_mem_segment hmix
  have hyT : y ∈ convexHull ℝ (T : Set (Fin 3 → ℝ)) :=
    segment_subset_convexHull (Finset.mem_coe.2 h1') (Finset.mem_coe.2 h2') hyseg
  have hpT : p ∈ T := hip ▸ h1
  have hyl : heightZero y = heightZero p :=
    FCT.Geometry.apply_crossPoint (by rw [heightZero_apply, heightZero_apply]; linarith)
  have hyp : y ≠ p := by
    intro hyp
    have hpe : p ∉ ({(E i').1, (E i').2} : Finset (Fin 3 → ℝ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h' => hi'p h'.symm, fun h' => by rw [← h'] at hq2; exact lt_irrefl _ hq2⟩
    refine notMem_convexHull_of_notMem hpK hq.1 hpe ?_
    rw [Finset.coe_pair, convexHull_pair, ← hyp]
    exact hyseg
  have hoff : ∀ v ∈ K.vertices, v ≠ p → heightZero v ≠ heightZero p := fun v hvK hvp hvl =>
    hv v hvK hvp (by rw [heightZero_apply, heightZero_apply] at hvl; rw [hvl]; exact
      ⟨hap.le, hpb.le⟩)
  -- `p` lies on a cap
  have hpC : p ∈ ⋃₀ 𝓔 := by
    by_contra hpC
    have hOc : IsOpen (⋃₀ 𝓔)ᶜ :=
      (h𝓔.finite.isClosed_sUnion fun E' hE' => h𝓔.isClosed hE').isOpen_compl
    have hSO : S ∩ (⋃₀ 𝓔)ᶜ ⊆ K.space := fun x hx => (hcov hx.1).resolve_right hx.2
    obtain ⟨O', hO', hpO', hKO'⟩ := hSl.exists_isOpen_inter_subset hKS hOc hSO ⟨hpS, hpC⟩
    refine petalCount_ne_zero_of_inter_eq hKf hKS hpK hoff (hOc.inter hO') ⟨hpC, hpO'⟩
      (fun x hx => hKO' ⟨hx.1, hx.2.2⟩) (fun x hx => hSO ⟨hx.1, hx.2.1⟩) ?_ hT hpT hyT hyl hyp
      hpet
    refine Set.disjoint_left.2 fun x hx hxO => hxO.1 ?_
    obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 hx
    exact mem_sUnion.2 ⟨E', hE'.1, hxE'⟩
  obtain ⟨E₀, hE₀, hpE₀⟩ := mem_sUnion.1 hpC
  obtain ⟨r, -, hEr⟩ := h𝓔.level E₀ hE₀
  have hr : p 0 = r := hEr hpE₀
  have hE₀l : E₀ ⊆ {x | x 0 = p 0} := fun x hx => by
    rw [mem_ofPred_eq, hr]; exact hEr hx
  exact ⟨E₀, hE₀, hE₀l, hpE₀, fun Ψ =>
    h.mem_chartRim hSl Ψ (h𝓔.subset E₀ hE₀) hE₀l h.mem_stackLevel hpE₀⟩

end RimCap

/-! ### Rim stacks at a local minimum -/

section ConeCase

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- The levels of a rim stack all of whose edges start at `p` are homothetic images of the top
level, with centre `p`. -/
theorem IsRimStack.stackPolygon_eq_map (h : IsRimStack K p b S 𝓔 n E β)
    (hall : ∀ j < n, (E j).1 = p) (s : ℝ) :
    stackPolygon n (crossStackBase E) (crossStackDir E) ((1 - s) * p 0 + s * β) =
      (stackPolygon n (crossStackBase E) (crossStackDir E) β).map
        (AffineMap.homothety (Fin.tail p) s) := by
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  rw [stackPolygon, stackPolygon, List.map_map]
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.1 hi
  have hv : p 0 < (E i).2 0 := by
    have : b < (E i).2 0 := (hE.isCrossEdge i hi').2.2
    linarith [h.lt_top, h.top_lt]
  have hne : (E i).2 0 - p 0 ≠ 0 := by linarith
  have hβ : β - p 0 ≠ 0 := by linarith [h.lt_top]
  simp only [Function.comp_apply, stackVertex_crossStack, crossPoint_eq, hall i hi',
    AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  have e1 : heightZero p = p 0 := rfl
  have e2 : heightZero (E i).2 = (E i).2 0 := rfl
  funext j
  simp only [Fin.tail, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, e1, e2]
  field_simp
  ring

/-- **A rim stack all of whose edges start at `p` is a capped cone**: `S` is the cone from `p`
over the planar disk of the top polygon, and bounds it. -/
theorem IsRimStack.exists_isPLBallFilling_of_forall (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0) {H : Finset ℝ}
    (φ : PLHomeo S (diskBoundary 3)) (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hall : ∀ j < n, (E j).1 = p) : ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSp := φ.isPreconnected_of_diskBoundary_three
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn := hE.ne_zero
  set q := crossStackBase E
  set w := crossStackDir E
  have hvs : ∀ v ∈ K.vertices, heightZero v ∉ Icc β b := fun v hvK hvI => by
    rw [heightZero_apply] at hvI
    by_cases hvp : v = p
    · rw [hvp] at hvI; linarith [hvI.1, h.lt_top]
    · exact hv v hvK hvp ⟨by linarith [hvI.1, h.lt_top], hvI.2⟩
  have hsimple := hE.isSimplePolygon_stack hvs ⟨le_rfl, h.top_lt.le⟩
  obtain ⟨Et, hEt, hPEt⟩ := IsPreconnected.exists_subset_of_subset_sUnion
    (isPreconnected_stackLevel (n := n) (p := q) (w := w) β) (stackLevel_nonempty hn β)
    h𝓔.finite (fun E hE => h𝓔.isClosed hE) h𝓔.disjoint h.top
  have hEt0 : ∀ y ∈ Et, y 0 = β := by
    obtain ⟨r, -, hEr⟩ := h𝓔.level Et hEt
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) β
    intro y hy
    have h1 : z 0 = r := hEr (hPEt hz)
    have h2 : y 0 = r := hEr hy
    rw [h2, ← h1, apply_zero_of_mem_stackLevel hz]
  obtain ⟨Db, hDb⟩ := hsimple.exists_isPLBallFilling
  obtain ⟨Ψt⟩ := h𝓔.disk Et hEt
  have htop : FCT.Geometry.prism {β} Db ⊆ Et := prism_subset_of_subset_disk Ψt hEt0 hDb hPEt
  have hQD := hDb.subset
  obtain ⟨-, Φ, hΦ⟩ := hDb
  have hrim := chartRim_levelPrism β Φ hΦ hQD
  have hB := isPLBallFilling_convexJoin_of_level (n := 2) heightZero (r := β)
    (L := FCT.Geometry.prism {β} Db) (fun x hx => mem_singleton_iff.1 hx.1)
    (by rw [heightZero_apply]; exact h.lt_top.ne) ((PLHomeo.levelPrism β Db).trans Φ)
  rw [chartBoundary_eq_chartRim, hrim] at hB
  have hcone : convexJoin ℝ {p} (stackLevel n q w β) ⊆ S := by
    intro z hz
    obtain ⟨x, hx, s, hs, rfl⟩ := mem_convexJoin_singleton_iff.1 hz
    have hx0 : x 0 = β := apply_zero_of_mem_stackLevel hx
    have hz0 : ((1 - s) • p + s • x) 0 = (1 - s) * p 0 + s * β := by
      simp [hx0]
    refine h.side ⟨?_, ?_⟩
    · rw [hz0]
      constructor <;> nlinarith [hs.1, hs.2, h.lt_top]
    · rw [hz0, h.stackPolygon_eq_map hall s, polygonSet_map]
      refine ⟨Fin.tail x, hx.2, ?_⟩
      funext j
      simp [AffineMap.homothety_apply, Fin.tail]
      ring
  have hYS : FCT.Geometry.prism {β} Db ∪ convexJoin ℝ {p} (stackLevel n q w β) ⊆ S :=
    union_subset (htop.trans (h𝓔.subset Et hEt)) hcone
  obtain ⟨x₀, hx₀⟩ := stackLevel_nonempty hn (p := q) (w := w) β
  have hpY : p ∈ FCT.Geometry.prism {β} Db ∪ convexJoin ℝ {p} (stackLevel n q w β) :=
    Or.inr (mem_convexJoin_singleton_iff.2 ⟨x₀, hx₀, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩)
  obtain ⟨ψ⟩ := hB.nonempty_plHomeo_diskBoundary
  have hYeq := (isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo).eq_of_subset hSl hYS
    (hB.frontier_eq ▸ isClosed_frontier) hSp ⟨p, hpY⟩
  exact ⟨_, hYeq ▸ hB⟩

end ConeCase

/-! ### No petals at a rim stack, and the reduction -/

section Reduction

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- PL disks are compact polyhedral sets. -/
theorem PLHomeo.isPolyhedralSet_of_closedDisk {m k : ℕ} {D : Set (Fin m → ℝ)}
    (Ψ : PLHomeo D (closedDisk k)) : IsPolyhedralSet D ∧ IsCompact D :=
  Ψ.symm.isPolyhedralSet (isSolidPolytope_closedDisk k).isConvexPolyhedron.isPolyhedralSet
    (isCompact_closedDisk k)

/-- **No petals at all**, once the petal count vanishes and one cap `E₀` passes through `p`: the
petals are finitely many (`finite_petals_of_inter_subset`), since near `p` the set `S` lies in
`|K| ∪ E₀` and `E₀` is the only cap. -/
theorem petals_eq_empty_of_levelCap (hKf : K.faces.Finite) (hKS : IsLocallyPlanar K.space)
    (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → v 0 ≠ p 0) {H : Finset ℝ}
    (hSl : IsLocallyPlanar S) (hSc : IsClosed S) (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔)
    (hpet : petalCount S (levelCaps 𝓔 heightZero p) heightZero p = 0) {E₀ : Set (Fin 3 → ℝ)}
    (hE₀ : E₀ ∈ 𝓔) (hE₀l : E₀ ⊆ {x | x 0 = p 0}) (hpE₀ : p ∈ E₀) :
    {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p) |
      p ∈ closure C} = ∅ := by
  classical
  obtain ⟨Ψ⟩ := h𝓔.disk E₀ hE₀
  set O := (⋃₀ (𝓔 \ {E₀}))ᶜ with hO
  have hOo : IsOpen O := ((h𝓔.finite.subset sdiff_subset).isClosed_sUnion fun E' hE' =>
    h𝓔.isClosed hE'.1).isOpen_compl
  have hcap : ∀ x ∈ O, x ∈ ⋃₀ 𝓔 → x ∈ E₀ := fun x hxO hx => by
    obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 hx
    by_contra hxE₀
    exact hxO (mem_sUnion.2 ⟨E', ⟨hE', fun h => hxE₀ (h ▸ hxE')⟩, hxE'⟩)
  have hpO : p ∈ O := fun hp => by
    obtain ⟨E', ⟨hE', hne⟩, hpE'⟩ := mem_sUnion.1 hp
    exact Set.disjoint_left.1 (h𝓔.disjoint hE' hE₀ hne) hpE' hpE₀
  have hfin := finite_petals_of_inter_subset hKf hKS hpK (ℓ := heightZero) hoff hSl hSc
    Ψ.isPolyhedralSet_of_closedDisk.1
    (show E₀ ⊆ levelCaps 𝓔 heightZero p from fun x hx => mem_sUnion.2 ⟨E₀, ⟨hE₀,
      fun y hy => hE₀l hy⟩, hx⟩) hOo hpO
    (fun x hx => (hcov hx.1).imp id (hcap x hx.2))
    (fun x hx => hcap x hx.2 (by
      obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 hx.1
      exact mem_sUnion.2 ⟨E', hE'.1, hxE'⟩))
  exact (ncard_eq_zero hfin).1 hpet

/-- **The rim-stack case with a cap at the vertex**: `RimStackFillingZero` with an edge of the
rim stack not starting at `p`, a cap `E₀` at the level of `p` with `p` on the rim of every chart,
and no petal at all at `p`. This is what remains of the rim-stack case: the rim of the stack lies
in `E₀` and is a simple polygon (one run of edges at `p`), and the thin stack between `E₀` and a
level above `p` bounds a ball. -/
def RimCapFillingZero : Prop :=
  ∀ (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (a b c d : ℝ) (H : Finset ℝ)
    (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ))) (n : ℕ)
    (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (β : ℝ) (E₀ : Set (Fin 3 → ℝ)),
    K.faces.Finite → Nonempty (PLHomeo K.space (diskBoundary 3)) → p ∈ K.vertices →
    (∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) → a < p 0 → p 0 < b →
    (∀ h ∈ H, h ≠ p 0 → ∀ v ∈ K.vertices, v 0 ≠ h) →
    c < p 0 → p 0 < d → (∀ h ∈ H, h ≠ p 0 → h ∉ Icc c d) →
    Nonempty (PLHomeo S (diskBoundary 3)) → (∀ x ∈ S, a < x 0 ∧ x 0 < b) →
    IsCapFamily heightZero H S 𝓔 → S ⊆ K.space ∪ ⋃₀ 𝓔 →
    {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p) |
      p ∈ closure C} = ∅ →
    S ⊆ vertexComponent K heightZero p a b ∪ ⋃₀ 𝓔 →
    IsRimStack K p b S 𝓔 n E β → (∃ j < n, (E j).1 ≠ p) →
    E₀ ∈ 𝓔 → E₀ ⊆ {x | x 0 = p 0} → p ∈ E₀ → (∀ Ψ : PLHomeo E₀ (closedDisk 2), p ∈ chartRim Ψ) →
    ∃ B, IsPLBallFilling 3 S B

theorem rimCapFillingZero_of_ballFilling (hB : BallFilling 3) : RimCapFillingZero :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ _ _ _ _ _ _ _ => hB hS

/-- **The rim-stack case from the rim-cap case.** A rim stack all of whose edges start at `p` is
a capped cone (`IsRimStack.exists_isPLBallFilling_of_forall`). Otherwise `p` lies on a level cap,
on the rim of its charts (`IsRimStack.exists_levelCap`), and there is no petal at all
(`petals_eq_empty_of_levelCap`). -/
theorem rimStackFillingZero_of_rimCapFilling (h : RimCapFillingZero) : RimStackFillingZero := by
  intro K p a b c d H S 𝓔 n E β hKf hK hpK hv hap hpb hheights hcp hpd hoffH hS hSab h𝓔 hcov hpet
    hN hR
  obtain ⟨φ⟩ := hS
  obtain ⟨ψ⟩ := hK
  have hKS : IsLocallyPlanar K.space := isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsClosed S := φ.isPolyhedralSet_of_diskBoundary.2.isClosed
  by_cases hall : ∀ j < n, (E j).1 = p
  · exact hR.exists_isPLBallFilling_of_forall hv hap φ h𝓔 hall
  push Not at hall
  obtain ⟨E₀, hE₀, hE₀l, hpE₀, hrim⟩ :=
    hR.exists_levelCap hKf hKS hpK hap hv hSl h𝓔 hcov hpet hall
  have hoff : ∀ v ∈ K.vertices, v ≠ p → v 0 ≠ p 0 := fun v hvK hvp hvl =>
    hv v hvK hvp (by rw [hvl]; exact ⟨hap.le, hpb.le⟩)
  exact h K p a b c d H S 𝓔 n E β E₀ hKf ⟨ψ⟩ hpK hv hap hpb hheights hcp hpd hoffH ⟨φ⟩ hSab h𝓔
    hcov (petals_eq_empty_of_levelCap hKf hKS hpK hoff hSl hSc h𝓔 hcov hpet hE₀ hE₀l hpE₀) hN hR
    hall hE₀ hE₀l hpE₀ hrim

/-- **Alexander's theorem from the rim-cap case** (with the level-cap step at saddles). -/
theorem ballFilling_three_of_rimCapFilling (h : RimCapFillingZero)
    (hstep : ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, ThinPieceLevelCapStepAt K₀ ℓ p δ) : BallFilling 3 :=
  ballFilling_three_of_saddleRimReduction ⟨rimStackFillingZero_of_rimCapFilling h, hstep⟩

end Reduction

/-! ### The bridge to the relaxed saddle reduction -/

section Relax

/-- **The rim-cap reduction at the saddle vertices** (the line of the relaxed caps): the rim-cap
case, and at every saddle vertex the relaxed petal-free pieces with touching caps and the blocked
pieces, each for some radius. The level-cap step is not needed. -/
def AlexanderSaddleRimCapReduction : Prop :=
  RimCapFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        (∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ) ∧ ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ

/-- The rim-cap reduction gives the relaxed saddle reduction: the core comes from the rim-cap case
(`exists_thinPieceCoreAt_of_rimStackFilling`). -/
theorem alexanderSaddleRelaxReduction_of_rimCapReduction (h : AlexanderSaddleRimCapReduction) :
    AlexanderSaddleRelaxReduction := fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi =>
  ⟨exists_thinPieceCoreAt_of_rimStackFilling (rimStackFillingZero_of_rimCapFilling h.1) hKf hK₀
    hℓ hinj hp, h.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi⟩

/-- **Alexander's theorem from the rim-cap reduction.** -/
theorem ballFilling_three_of_saddleRimCapReduction (h : AlexanderSaddleRimCapReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleRelaxReduction (alexanderSaddleRelaxReduction_of_rimCapReduction h)

/-- The rim-cap reduction is equivalent to Alexander's theorem. -/
theorem alexanderSaddleRimCapReduction_iff : AlexanderSaddleRimCapReduction ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_saddleRimCapReduction, fun hB => ⟨rimCapFillingZero_of_ballFilling hB,
    fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi =>
      (alexanderSaddleRelaxReduction_iff.2 hB K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi).2⟩⟩

end Relax

end FCT.Geometry
