module

public import FCT.Alexander.Measure

/-!
# Slice stability and the measure decrease of a compression

The height induction of the native Alexander theorem (PLAN §5.2 W3, step 10) follows Hatcher's proof
(*Notes on basic 3-manifold topology*, Theorem 1.1): the measure is the total number of slice
components at a finite set of levels (`levelMeasure`, Measure.lean), and a compression along an
innermost slice disk `E` at a level `r₀` must lower it for **each** of the two new spheres. The
compressed spheres `Dᵢ ∪ E` contain the planar disk `E`, so the level `r₀` is replaced by a nearby
level, and every other level is moved slightly so that it avoids any prescribed finite set of
heights (the vertex heights of a triangulation of the new sphere).

* **Slice stability** (`levelCount_eq_of_slab`). For a finite complex `K` and a closed slab
  `a ≤ ℓ ≤ b` containing no vertex height, every face meeting the slab crosses it from below `a` to
  above `b`. Hence the slab part of `K.space` is a finite union of convex pieces whose pairwise
  intersections meet every level of the slab, and the components of each slice are exactly the
  traces of the components of the slab part (`connectedComponentIn_biUnion_inter`). For a set
  `G ⊆ K.space` that is a union of components of the slab part, the slice counts of `G` are equal
  at all levels of the slab. The argument is a general statement on finite families of closed
  convex sets (`ncard_componentsIn_inter`); no local planarity of `K` is used.
* **The side lemma** (`exists_side`). Let `K.space = D₁ ∪ D₂` with `D₁`, `D₂` closed and
  `D₁ ∩ D₂` in the level `{ℓ = r₀}`, which contains no vertex, and let some point of `D₁ ∩ D₂` be a
  limit of points of `D₂ \ D₁`. Then on one side of `r₀`, at every level close to `r₀`, some slice
  component of `K.space` lies in `D₂ \ D₁`, so `D₁` has fewer slice components there than
  `K.space` has at `r₀`.
* **The measure decrease** (`exists_levels_decrease`, `exists_compression_decrease`). For a
  compression at `r₀ ∈ R` and any `η > 0` and finite set `H` of heights, the levels of `R` move by
  less than `η`, off `H`, to levels at which the measure of `D₁ ∪ E` is at least one less than the
  measure of `K.space` at `R`; likewise for `D₂ ∪ E`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

variable {m : ℕ}

/-! ### Components of finite unions of convex sets -/

section Family

variable {ι : Type*} {s : Finset ι} {P : ι → Set (Fin m → ℝ)} {Λ : Set (Fin m → ℝ)}

theorem subset_biUnion_finset {i : ι} (hi : i ∈ s) : P i ⊆ ⋃ j ∈ s, P j :=
  fun _ hx => mem_iUnion₂.2 ⟨i, hi, hx⟩

/-- Every component of a finite union of convex sets whose pieces meet `Λ` meets `Λ`. -/
theorem connectedComponentIn_biUnion_inter_nonempty (hconv : ∀ i ∈ s, Convex ℝ (P i))
    (hcross : ∀ i ∈ s, ∀ j ∈ s, (P i ∩ P j).Nonempty → (P i ∩ P j ∩ Λ).Nonempty) {x : Fin m → ℝ}
    (hx : x ∈ ⋃ i ∈ s, P i) : (connectedComponentIn (⋃ i ∈ s, P i) x ∩ Λ).Nonempty := by
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
  obtain ⟨z, ⟨hzi, -⟩, hzΛ⟩ := hcross i hi i hi ⟨x, hxi, hxi⟩
  exact ⟨z, (hconv i hi).isPreconnected.subset_connectedComponentIn hxi (subset_biUnion_finset hi)
    hzi, hzΛ⟩

/-- **Components of a slice.** Let `T` be a finite union of closed convex sets `P i` such that any
two pieces that meet also meet in the convex set `Λ`. Then the components of `T ∩ Λ` are the traces
on `Λ` of the components of `T`. -/
theorem connectedComponentIn_biUnion_inter (hconv : ∀ i ∈ s, Convex ℝ (P i))
    (hcl : ∀ i ∈ s, IsClosed (P i)) (hΛ : Convex ℝ Λ)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, (P i ∩ P j).Nonempty → (P i ∩ P j ∩ Λ).Nonempty) {x : Fin m → ℝ}
    (hx : x ∈ (⋃ i ∈ s, P i) ∩ Λ) :
    connectedComponentIn ((⋃ i ∈ s, P i) ∩ Λ) x = connectedComponentIn (⋃ i ∈ s, P i) x ∩ Λ := by
  classical
  refine Subset.antisymm (subset_inter (connectedComponentIn_mono x inter_subset_left)
    ((connectedComponentIn_subset _ _).trans inter_subset_right)) ?_
  -- a piece whose trace on `Λ` meets the component of `x` has its whole trace in it
  have hPY : ∀ i ∈ s, (P i ∩ Λ ∩ connectedComponentIn ((⋃ i ∈ s, P i) ∩ Λ) x).Nonempty →
      P i ∩ Λ ⊆ connectedComponentIn ((⋃ i ∈ s, P i) ∩ Λ) x := by
    rintro i hi ⟨z, hz, hzY⟩
    rw [connectedComponentIn_eq hzY]
    exact ((hconv i hi).inter hΛ).isPreconnected.subset_connectedComponentIn hz
      (inter_subset_inter_left _ (subset_biUnion_finset hi))
  set J := s.filter fun i => (P i ∩ Λ ∩ connectedComponentIn ((⋃ i ∈ s, P i) ∩ Λ) x).Nonempty
    with hJ
  set J' := s.filter fun i => ¬(P i ∩ Λ ∩ connectedComponentIn ((⋃ i ∈ s, P i) ∩ Λ) x).Nonempty
    with hJ'
  have hZ : IsClosed (⋃ i ∈ J, P i) :=
    isClosed_biUnion_finset fun i hi => hcl i (Finset.mem_filter.1 hi).1
  have hZ' : IsClosed (⋃ i ∈ J', P i) :=
    isClosed_biUnion_finset fun i hi => hcl i (Finset.mem_filter.1 hi).1
  have hcov : (⋃ i ∈ s, P i) ⊆ (⋃ i ∈ J, P i) ∪ ⋃ i ∈ J', P i := fun y hy => by
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    by_cases h : (P i ∩ Λ ∩ connectedComponentIn ((⋃ i ∈ s, P i) ∩ Λ) x).Nonempty
    · exact Or.inl (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, h⟩, hyi⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨hi, h⟩, hyi⟩)
  have hdisj : (⋃ i ∈ J, P i) ∩ ⋃ i ∈ J', P i = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun y ⟨hy, hy'⟩ => ?_
    obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
    obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy'
    obtain ⟨his, hiY⟩ := Finset.mem_filter.1 hi
    obtain ⟨hjs, hjY⟩ := Finset.mem_filter.1 hj
    obtain ⟨w, ⟨hwi, hwj⟩, hwΛ⟩ := hcross i his j hjs ⟨y, hyi, hyj⟩
    exact hjY ⟨w, ⟨hwj, hwΛ⟩, hPY i his hiY ⟨hwi, hwΛ⟩⟩
  have hxY : x ∈ connectedComponentIn ((⋃ i ∈ s, P i) ∩ Λ) x := mem_connectedComponentIn hx
  have hsub : connectedComponentIn (⋃ i ∈ s, P i) x ⊆ ⋃ i ∈ J, P i := by
    rcases (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn)
      _ _ hZ hZ' ((connectedComponentIn_subset _ _).trans hcov) (by rw [hdisj, inter_empty])
      with h | h
    · exact h
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn hx.1))
      exact absurd ⟨x, ⟨hxj, hx.2⟩, hxY⟩ (Finset.mem_filter.1 hj).2
  rintro y ⟨hy, hyΛ⟩
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (hsub hy)
  obtain ⟨his, hiY⟩ := Finset.mem_filter.1 hi
  exact hPY i his hiY ⟨hyi, hyΛ⟩

/-- **Slice components of a union of components.** In the situation of
`connectedComponentIn_biUnion_inter`, let `G` be a set whose trace on `Λ` lies in `T`, and which
contains the component in `T` of each of its points of `T`. The components of `G ∩ Λ` are the
traces on `Λ` of the components of `T` contained in `G`. -/
theorem componentsIn_inter_eq_image (hconv : ∀ i ∈ s, Convex ℝ (P i))
    (hcl : ∀ i ∈ s, IsClosed (P i)) (hΛ : Convex ℝ Λ)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, (P i ∩ P j).Nonempty → (P i ∩ P j ∩ Λ).Nonempty)
    {G : Set (Fin m → ℝ)} (hGΛ : G ∩ Λ ⊆ ⋃ i ∈ s, P i)
    (hG : ∀ x ∈ G ∩ ⋃ i ∈ s, P i, connectedComponentIn (⋃ i ∈ s, P i) x ⊆ G) :
    componentsIn (G ∩ Λ) =
      (· ∩ Λ) '' {A | A ∈ componentsIn (⋃ i ∈ s, P i) ∧ A ⊆ G} := by
  -- the component of a point of `G ∩ Λ` in `G ∩ Λ` is the trace of its component in `T`
  have key : ∀ y ∈ G ∩ Λ, connectedComponentIn (G ∩ Λ) y =
      connectedComponentIn (⋃ i ∈ s, P i) y ∩ Λ := fun y hy => by
    have hyT : y ∈ (⋃ i ∈ s, P i) ∩ Λ := ⟨hGΛ hy, hy.2⟩
    rw [← connectedComponentIn_biUnion_inter hconv hcl hΛ hcross hyT]
    refine Subset.antisymm (connectedComponentIn_mono y fun z hz => ⟨hGΛ hz, hz.2⟩) ?_
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hyT) ?_
    rw [connectedComponentIn_biUnion_inter hconv hcl hΛ hcross hyT]
    exact inter_subset_inter_left _ (hG y ⟨hy.1, hyT.1⟩)
  ext Q
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, ⟨⟨y, hGΛ hy, rfl⟩, hG y ⟨hy.1, hGΛ hy⟩⟩, (key y hy).symm⟩
  · rintro ⟨A, ⟨⟨x, hx, rfl⟩, hAG⟩, rfl⟩
    obtain ⟨z, hzA, hzΛ⟩ :=
      connectedComponentIn_biUnion_inter_nonempty (Λ := Λ) hconv hcross hx
    refine ⟨z, ⟨hAG hzA, hzΛ⟩, ?_⟩
    rw [key z ⟨hAG hzA, hzΛ⟩, connectedComponentIn_eq hzA]

/-- **Counting slice components.** In the situation of `componentsIn_inter_eq_image`, the number of
components of `G ∩ Λ` is the number of components of `T` contained in `G`; in particular it does
not depend on `Λ`. -/
theorem ncard_componentsIn_inter (hconv : ∀ i ∈ s, Convex ℝ (P i))
    (hcl : ∀ i ∈ s, IsClosed (P i)) (hΛ : Convex ℝ Λ)
    (hcross : ∀ i ∈ s, ∀ j ∈ s, (P i ∩ P j).Nonempty → (P i ∩ P j ∩ Λ).Nonempty)
    {G : Set (Fin m → ℝ)} (hGΛ : G ∩ Λ ⊆ ⋃ i ∈ s, P i)
    (hG : ∀ x ∈ G ∩ ⋃ i ∈ s, P i, connectedComponentIn (⋃ i ∈ s, P i) x ⊆ G) :
    (componentsIn (G ∩ Λ)).ncard = {A | A ∈ componentsIn (⋃ i ∈ s, P i) ∧ A ⊆ G}.ncard := by
  rw [componentsIn_inter_eq_image hconv hcl hΛ hcross hGΛ hG]
  refine Set.InjOn.ncard_image ?_
  rintro A ⟨⟨x, hx, rfl⟩, -⟩ A' ⟨⟨x', hx', rfl⟩, -⟩ hAA'
  obtain ⟨z, hzA, hzΛ⟩ := connectedComponentIn_biUnion_inter_nonempty (Λ := Λ) hconv hcross hx
  simp only at hAA'
  have hzA' : z ∈ connectedComponentIn (⋃ i ∈ s, P i) x' :=
    (show z ∈ connectedComponentIn (⋃ i ∈ s, P i) x' ∩ Λ from hAA' ▸ ⟨hzA, hzΛ⟩).1
  rw [connectedComponentIn_eq hzA, connectedComponentIn_eq hzA']

end Family

/-! ### Slabs of a finite complex -/

section Slab

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {a b : ℝ}

theorem convex_slab : Convex ℝ (ℓ ⁻¹' Icc a b) :=
  (convex_Icc a b).linear_preimage (ℓ : (Fin m → ℝ) →ₗ[ℝ] ℝ)

/-- A point of a convex hull has a generating point weakly below it. -/
theorem exists_apply_le_of_mem_convexHull {u : Set (Fin m → ℝ)} {y : Fin m → ℝ}
    (hy : y ∈ convexHull ℝ u) : ∃ v ∈ u, ℓ v ≤ ℓ y := by
  by_contra! h
  have : convexHull ℝ u ⊆ {x | ℓ y < ℓ x} :=
    convexHull_min (fun v hv => h v hv) (convex_halfSpace_gt ℓ.isLinear _)
  exact lt_irrefl _ (show ℓ y < ℓ y from this hy)

/-- A point of a convex hull has a generating point weakly above it. -/
theorem exists_le_apply_of_mem_convexHull {u : Set (Fin m → ℝ)} {y : Fin m → ℝ}
    (hy : y ∈ convexHull ℝ u) : ∃ v ∈ u, ℓ y ≤ ℓ v := by
  by_contra! h
  have : convexHull ℝ u ⊆ {x | ℓ x < ℓ y} :=
    convexHull_min (fun v hv => h v hv) (convex_halfSpace_lt ℓ.isLinear _)
  exact lt_irrefl _ (show ℓ y < ℓ y from this hy)

theorem mem_vertices_of_mem_face {σ : Finset (Fin m → ℝ)} (hσ : σ ∈ K.faces) {v : Fin m → ℝ}
    (hv : v ∈ σ) : v ∈ K.vertices :=
  K.down_closed hσ (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)

/-- **Faces cross vertex-free slabs.** If no vertex of `K` has height in `[a, b]`, two faces whose
hulls meet in the slab also meet at every level of the slab. -/
theorem convexHull_inter_level_nonempty (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b)
    {σ τ : Finset (Fin m → ℝ)} (hσ : σ ∈ K.faces) (hτ : τ ∈ K.faces)
    (hne : ((convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ ℓ ⁻¹' Icc a b) ∩
      (convexHull ℝ (τ : Set (Fin m → ℝ)) ∩ ℓ ⁻¹' Icc a b)).Nonempty) {t : ℝ} (ht : t ∈ Icc a b) :
    ((convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ ℓ ⁻¹' Icc a b) ∩
      (convexHull ℝ (τ : Set (Fin m → ℝ)) ∩ ℓ ⁻¹' Icc a b) ∩ {x | ℓ x = t}).Nonempty := by
  obtain ⟨y, ⟨hyσ, hyab⟩, hyτ, -⟩ := hne
  have hy : y ∈ convexHull ℝ ((σ : Set (Fin m → ℝ)) ∩ τ) := by
    rw [← K.convexHull_inter_convexHull hσ hτ]
    exact ⟨hyσ, hyτ⟩
  obtain ⟨v, hvst, hvy⟩ := exists_apply_le_of_mem_convexHull (ℓ := ℓ) hy
  obtain ⟨w, hwst, hwy⟩ := exists_le_apply_of_mem_convexHull (ℓ := ℓ) hy
  have hv' := hv v (mem_vertices_of_mem_face hσ hvst.1)
  have hw' := hv w (mem_vertices_of_mem_face hσ hwst.1)
  have hva : ℓ v < a := by
    by_contra h
    exact hv' ⟨not_lt.1 h, hvy.trans hyab.2⟩
  have hwb : b < ℓ w := by
    by_contra h
    exact hw' ⟨hyab.1.trans hwy, not_lt.1 h⟩
  have hprod : (ℓ v - t) * (ℓ w - t) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [ht.1]) (by linarith [ht.2])
  have hseg : segment ℝ v w ⊆ convexHull ℝ ((σ : Set (Fin m → ℝ)) ∩ τ) :=
    (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ hvst)
      (subset_convexHull ℝ _ hwst)
  have hc := hseg (crossPoint_mem_segment (ℓ := ℓ) (r := t) hprod)
  rw [← K.convexHull_inter_convexHull hσ hτ] at hc
  have hct : ℓ (crossPoint ℓ t v w) = t := apply_crossPoint (show ℓ v < ℓ w by linarith [ht.1, ht.2]).ne
  have hcab : crossPoint ℓ t v w ∈ ℓ ⁻¹' Icc a b := by
    change ℓ (crossPoint ℓ t v w) ∈ Icc a b
    rw [hct]
    exact ht
  exact ⟨_, ⟨⟨hc.1, hcab⟩, hc.2, hcab⟩, hct⟩

/-- The slab part of `K.space` as a finite union of convex pieces. -/
theorem space_inter_slab_eq (hKf : K.faces.Finite) :
    K.space ∩ ℓ ⁻¹' Icc a b =
      ⋃ σ ∈ hKf.toFinset, convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ ℓ ⁻¹' Icc a b := by
  ext x
  simp only [mem_inter_iff, mem_iUnion, Set.Finite.mem_toFinset, exists_prop,
    Geometry.SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨⟨σ, hσ, hx⟩, hab⟩
    exact ⟨σ, hσ, hx, hab⟩
  · rintro ⟨σ, hσ, hx, hab⟩
    exact ⟨⟨σ, hσ, hx⟩, hab⟩

theorem space_inter_level_eq {t : ℝ} (ht : t ∈ Icc a b) :
    K.space ∩ {x | ℓ x = t} = K.space ∩ ℓ ⁻¹' Icc a b ∩ {x | ℓ x = t} := by
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage]
  constructor
  · rintro ⟨hx, hxt⟩
    exact ⟨⟨hx, hxt ▸ ht⟩, hxt⟩
  · rintro ⟨⟨hx, -⟩, hxt⟩
    exact ⟨hx, hxt⟩

/-- Every component of the slab part of `K.space` meets every level of the slab. -/
theorem connectedComponentIn_slab_inter_level_nonempty (hKf : K.faces.Finite)
    (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b) {x : Fin m → ℝ} (hx : x ∈ K.space ∩ ℓ ⁻¹' Icc a b)
    {t : ℝ} (ht : t ∈ Icc a b) :
    (connectedComponentIn (K.space ∩ ℓ ⁻¹' Icc a b) x ∩ {x | ℓ x = t}).Nonempty := by
  rw [space_inter_slab_eq hKf] at hx ⊢
  refine connectedComponentIn_biUnion_inter_nonempty (fun σ _ => (convex_convexHull ℝ _).inter
    convex_slab) (fun σ hσ τ hτ hne => ?_) hx
  exact convexHull_inter_level_nonempty hv (hKf.mem_toFinset.1 hσ) (hKf.mem_toFinset.1 hτ) hne ht

/-- **Slice stability.** Let `K` be a finite complex with no vertex height in `[a, b]`, and
`G ⊆ K.space` a set containing the component in the slab part of `K.space` of each of its points of
the slab. Then `G` has the same number of slice components at all levels of the slab. -/
theorem levelCount_eq_of_slab (hKf : K.faces.Finite) (hv : ∀ v ∈ K.vertices, ℓ v ∉ Icc a b)
    {G : Set (Fin m → ℝ)} (hGK : G ⊆ K.space)
    (hG : ∀ x ∈ G, ℓ x ∈ Icc a b → connectedComponentIn (K.space ∩ ℓ ⁻¹' Icc a b) x ⊆ G)
    {t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) :
    levelCount G ℓ t = levelCount G ℓ t' := by
  have hconv : ∀ σ ∈ hKf.toFinset,
      Convex ℝ (convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ ℓ ⁻¹' Icc a b) := fun σ _ =>
    (convex_convexHull ℝ _).inter convex_slab
  have hcl : ∀ σ ∈ hKf.toFinset,
      IsClosed (convexHull ℝ (σ : Set (Fin m → ℝ)) ∩ ℓ ⁻¹' Icc a b) := fun σ _ =>
    ((σ.finite_toSet.isClosed_convexHull (𝕜 := ℝ))).inter (isClosed_Icc.preimage ℓ.continuous)
  have hcount : ∀ t ∈ Icc a b, levelCount G ℓ t =
      {A | A ∈ componentsIn (K.space ∩ ℓ ⁻¹' Icc a b) ∧ A ⊆ G}.ncard := fun t ht => by
    rw [levelCount, space_inter_slab_eq hKf]
    refine ncard_componentsIn_inter hconv hcl (convex_hyperplane ℓ.isLinear t)
      (fun σ hσ τ hτ hne => convexHull_inter_level_nonempty hv (hKf.mem_toFinset.1 hσ)
        (hKf.mem_toFinset.1 hτ) hne ht) ?_ ?_
    · rw [← space_inter_slab_eq hKf]
      rintro x ⟨hxG, hxt⟩
      exact ⟨hGK hxG, show ℓ x ∈ Icc a b from (hxt : ℓ x = t) ▸ ht⟩
    · rw [← space_inter_slab_eq hKf]
      rintro x ⟨hxG, -, hxab⟩
      exact hG x hxG hxab
  rw [hcount t ht, hcount t' ht']

end Slab

/-! ### The side lemma -/

section Side

/-- A preconnected subset of `D₁ ∪ D₂` (both closed) missing `D₁ ∩ D₂` and meeting `D₁` lies in
`D₁`. -/
theorem subset_left_of_isPreconnected {X : Type*} [TopologicalSpace X] {D₁ D₂ A : Set X}
    (h₁ : IsClosed D₁) (h₂ : IsClosed D₂) (hA : IsPreconnected A) (hAD : A ⊆ D₁ ∪ D₂)
    (hAI : A ∩ (D₁ ∩ D₂) = ∅) {x : X} (hxA : x ∈ A) (hx : x ∈ D₁) : A ⊆ D₁ := by
  rcases (isPreconnected_iff_subset_of_disjoint_closed.1 hA) _ _ h₁ h₂ hAD hAI with h | h
  · exact h
  · exact absurd (show x ∈ A ∩ (D₁ ∩ D₂) from ⟨hxA, hx, h hxA⟩) (hAI ▸ notMem_empty x)

variable {ℓ : (Fin m → ℝ) →L[ℝ] ℝ}

/-- Off the level containing `D₁ ∩ D₂`, the slice components of `D₁` are slice components of
`D₁ ∪ D₂`. -/
theorem componentsIn_inter_level_subset {D₁ D₂ : Set (Fin m → ℝ)} (h₁ : IsClosed D₁)
    (h₂ : IsClosed D₂) {r₀ t : ℝ} (hI : D₁ ∩ D₂ ⊆ {x | ℓ x = r₀}) (ht : t ≠ r₀) :
    componentsIn (D₁ ∩ {x | ℓ x = t}) ⊆ componentsIn ((D₁ ∪ D₂) ∩ {x | ℓ x = t}) := by
  rintro Q ⟨y, hy, rfl⟩
  refine ⟨y, ⟨Or.inl hy.1, hy.2⟩, Subset.antisymm ?_
    (connectedComponentIn_mono y (inter_subset_inter_left _ subset_union_left))⟩
  have hAI : connectedComponentIn ((D₁ ∪ D₂) ∩ {x | ℓ x = t}) y ∩ (D₁ ∩ D₂) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z ⟨hz, hzI⟩ => ht ?_
    exact ((connectedComponentIn_subset _ _ hz).2 : ℓ z = t).symm.trans (hI hzI)
  have hsub := subset_left_of_isPreconnected h₁ h₂ isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans inter_subset_left) hAI
    (mem_connectedComponentIn ⟨Or.inl hy.1, hy.2⟩) hy.1
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨Or.inl hy.1, hy.2⟩)
    (subset_inter hsub ((connectedComponentIn_subset _ _).trans inter_subset_right))

/-- Off the level containing `D₁ ∩ D₂`, `D₁` has at most as many slice components as `D₁ ∪ D₂`
(when the latter has finitely many). -/
theorem levelCount_le_of_union {D₁ D₂ : Set (Fin m → ℝ)} (h₁ : IsClosed D₁) (h₂ : IsClosed D₂)
    {r₀ t : ℝ} (hI : D₁ ∩ D₂ ⊆ {x | ℓ x = r₀}) (ht : t ≠ r₀)
    (hf : (componentsIn ((D₁ ∪ D₂) ∩ {x | ℓ x = t})).Finite) :
    levelCount D₁ ℓ t ≤ levelCount (D₁ ∪ D₂) ℓ t :=
  ncard_le_ncard (componentsIn_inter_level_subset h₁ h₂ hI ht) hf

/-- A finite set of reals avoids a closed interval around each point outside it. -/
theorem exists_pos_forall_notMem_Icc {V : Set ℝ} (hV : V.Finite) {r : ℝ} (hr : r ∉ V) :
    ∃ ε > 0, ∀ v ∈ V, v ∉ Icc (r - ε) (r + ε) := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hV.isClosed.isOpen_compl r hr
  refine ⟨δ / 2, half_pos hδ, fun v hv hvI => hball ?_ hv⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hvI.1, hvI.2]

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)}

/-- Points of `K.space` off a vertex-free level are dense near the level: every open set meeting
`K.space` meets it off the level. -/
theorem exists_mem_space_apply_ne {r₀ : ℝ} (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r₀) {N : Set (Fin m → ℝ)}
    (hN : IsOpen N) {y : Fin m → ℝ} (hyN : y ∈ N) (hyK : y ∈ K.space) :
    ∃ y' ∈ N ∩ K.space, ℓ y' ≠ r₀ := by
  by_cases hy : ℓ y = r₀
  · obtain ⟨σ, hσ, hyσ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hyK
    obtain ⟨w, hw⟩ := Geometry.SimplicialComplex.nonempty_of_mem_faces hσ
    have hwr := hoff w (mem_vertices_of_mem_face hσ hw)
    have hcont : Continuous fun c : ℝ => AffineMap.lineMap y w c :=
      AffineMap.lineMap_continuous
    have h1 : ∀ᶠ c in 𝓝 (0 : ℝ), AffineMap.lineMap y w c ∈ N :=
      (hcont.tendsto' 0 y (by simp)).eventually (hN.mem_nhds hyN)
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), AffineMap.lineMap y w c ∈ N ∧ c ∈ Ioo (0 : ℝ) 1 :=
      (h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT one_pos)
    obtain ⟨c, hcN, hc0, hc1⟩ := hev.exists
    have hseg : AffineMap.lineMap y w c ∈ convexHull ℝ (σ : Set (Fin m → ℝ)) :=
      (convex_convexHull ℝ _).lineMap_mem hyσ (subset_convexHull ℝ _ hw) ⟨hc0.le, hc1.le⟩
    refine ⟨_, ⟨hcN, Geometry.SimplicialComplex.convexHull_subset_space hσ hseg⟩, ?_⟩
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul, hy]
    intro h
    have : c * (ℓ w - r₀) = 0 := by linarith
    rcases mul_eq_zero.1 this with h0 | h0
    · exact hc0.ne' h0
    · exact hwr (sub_eq_zero.1 h0)
  · exact ⟨y, ⟨hyN, hyK⟩, hy⟩

/-- **The side lemma.** Let `K` triangulate a PL sphere, `{ℓ = r₀}` a level with no vertex, and
`K.space = D₁ ∪ D₂` with `D₁`, `D₂` closed and `D₁ ∩ D₂` in the level. If some point of `D₁ ∩ D₂`
is a limit of points of `D₂ \ D₁`, then on one side of `r₀`, at every level close to `r₀`, the
set `D₁` has fewer slice components than `K.space` has at `r₀`. -/
theorem exists_side {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite) (h : K.space ≃ₜ diskBoundary 3)
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {r₀ : ℝ} (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r₀)
    {D₁ D₂ : Set (Fin 3 → ℝ)} (h₁ : IsClosed D₁) (h₂ : IsClosed D₂) (hU : D₁ ∪ D₂ = K.space)
    (hI : D₁ ∩ D₂ ⊆ {x | ℓ x = r₀}) {x₀ : Fin 3 → ℝ} (hx₀ : x₀ ∈ D₁ ∩ D₂)
    (hcl : x₀ ∈ closure (D₂ \ D₁)) :
    ∃ ε > 0, (∀ t ∈ Ioo r₀ (r₀ + ε), levelCount D₁ ℓ t + 1 ≤ levelCount K.space ℓ r₀) ∨
      ∀ t ∈ Ioo (r₀ - ε) r₀, levelCount D₁ ℓ t + 1 ≤ levelCount K.space ℓ r₀ := by
  -- a vertex-free slab around `r₀`
  have hV : (ℓ '' K.vertices).Finite := (finite_vertices_of_finite hKf).image _
  have hr₀V : r₀ ∉ ℓ '' K.vertices := fun ⟨v, hv, hvr⟩ => hoff v hv hvr
  obtain ⟨ε, hε, hεV⟩ := exists_pos_forall_notMem_Icc hV hr₀V
  have hvab : ∀ v ∈ K.vertices, ℓ v ∉ Icc (r₀ - ε) (r₀ + ε) := fun v hv =>
    hεV _ (mem_image_of_mem ℓ hv)
  have hr₀ab : r₀ ∈ Icc (r₀ - ε) (r₀ + ε) := ⟨by linarith, by linarith⟩
  -- a point `y'` of `D₂ \ D₁` in the open slab, off the level
  have hO : IsOpen (ℓ ⁻¹' Ioo (r₀ - ε) (r₀ + ε)) := isOpen_Ioo.preimage ℓ.continuous
  have hx₀O : x₀ ∈ ℓ ⁻¹' Ioo (r₀ - ε) (r₀ + ε) := by
    change ℓ x₀ ∈ Ioo (r₀ - ε) (r₀ + ε)
    rw [hI hx₀]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨y, hyO, hyD⟩ := mem_closure_iff.1 hcl _ hO hx₀O
  obtain ⟨y', ⟨⟨hy'O, hy'D₁⟩, hy'K⟩, hy'r⟩ := exists_mem_space_apply_ne hoff
    (hO.inter h₁.isOpen_compl) ⟨hyO, hyD.2⟩ (hU ▸ Or.inr hyD.1)
  have hy'D₂ : y' ∈ D₂ := by
    rw [← hU] at hy'K
    exact hy'K.resolve_left hy'D₁
  have hlev : ∀ z ∈ D₁ ∩ D₂, ℓ z = r₀ := fun z hz => hI hz
  -- propagation: at any slab level on the side of `y'`, a slice component avoids `D₁`
  have key : ∀ t ∈ Icc (r₀ - ε) (r₀ + ε), r₀ ∉ uIcc t (ℓ y') →
      levelCount D₁ ℓ t + 1 ≤ levelCount K.space ℓ r₀ := fun t ht htr => by
    have hJ : uIcc t (ℓ y') ⊆ Icc (r₀ - ε) (r₀ + ε) :=
      uIcc_subset_Icc ht ⟨hy'O.1.le, hy'O.2.le⟩
    have hvJ : ∀ v ∈ K.vertices, ℓ v ∉ Icc (min t (ℓ y')) (max t (ℓ y')) := fun v hv hvJ =>
      hvab v hv (hJ hvJ)
    have hy'J : y' ∈ K.space ∩ ℓ ⁻¹' Icc (min t (ℓ y')) (max t (ℓ y')) :=
      ⟨hy'K, right_mem_uIcc⟩
    obtain ⟨z, hzB, hzt⟩ := connectedComponentIn_slab_inter_level_nonempty hKf hvJ hy'J
      (left_mem_uIcc : t ∈ uIcc t (ℓ y'))
    have hzt' : ℓ z = t := hzt
    have hBI : connectedComponentIn (K.space ∩ ℓ ⁻¹' Icc (min t (ℓ y')) (max t (ℓ y'))) y' ∩
        (D₁ ∩ D₂) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun w ⟨hw, hwI⟩ => htr ?_
      have hw' : ℓ w ∈ uIcc t (ℓ y') := (connectedComponentIn_subset _ _ hw).2
      rwa [hlev w hwI] at hw'
    have hBD₂ := subset_left_of_isPreconnected h₂ h₁ isPreconnected_connectedComponentIn
      (((connectedComponentIn_subset _ _).trans inter_subset_left).trans (hU ▸ union_comm _ _ ▸
        Subset.rfl)) (by rw [inter_comm D₂]; exact hBI) (mem_connectedComponentIn hy'J) hy'D₂
    have hzD₂ : z ∈ D₂ := hBD₂ hzB
    have htr₀ : t ≠ r₀ := fun h' => htr (h' ▸ left_mem_uIcc)
    have hzD₁ : z ∉ D₁ := fun hz => htr₀ (hzt'.symm.trans (hlev z ⟨hz, hzD₂⟩))
    have hzK : z ∈ K.space := (connectedComponentIn_subset _ _ hzB).1
    -- the slice component of `z` lies in `D₂ \ D₁`
    set P := connectedComponentIn (K.space ∩ {x | ℓ x = t}) z with hP
    have hzP : z ∈ P := mem_connectedComponentIn ⟨hzK, hzt'⟩
    have hPI : P ∩ (D₁ ∩ D₂) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 fun w ⟨hw, hwI⟩ => htr₀ ?_
      exact ((connectedComponentIn_subset _ _ hw).2 : ℓ w = t).symm.trans (hlev w hwI)
    have hPD₂ : P ⊆ D₂ := subset_left_of_isPreconnected h₂ h₁ isPreconnected_connectedComponentIn
      (((connectedComponentIn_subset _ _).trans inter_subset_left).trans (by rw [← hU, union_comm]))
      (by rw [inter_comm D₂]; exact hPI) hzP hzD₂
    have hPmem : P ∈ componentsIn (K.space ∩ {x | ℓ x = t}) := ⟨z, ⟨hzK, hzt'⟩, rfl⟩
    have hsub : componentsIn (D₁ ∩ {x | ℓ x = t}) ⊆
        componentsIn (K.space ∩ {x | ℓ x = t}) \ {P} := by
      intro Q hQ
      refine ⟨hU ▸ componentsIn_inter_level_subset h₁ h₂ hI htr₀ hQ, fun hQP => ?_⟩
      obtain ⟨q, hq, rfl⟩ := hQ
      have hqP : q ∈ P := (mem_singleton_iff.1 hQP) ▸ mem_connectedComponentIn hq
      exact htr₀ ((hq.2 : ℓ q = t).symm.trans (hlev q ⟨hq.1, hPD₂ hqP⟩))
    have hfin : (componentsIn (K.space ∩ {x | ℓ x = t})).Finite :=
      finite_componentsIn_of_homeomorph hKf h ℓ fun v hv hvt => hvab v hv (hvt ▸ ht)
    have hle := ncard_le_ncard hsub hfin.sdiff
    have h2 := ncard_sdiff_singleton_add_one hPmem hfin
    have hst := levelCount_eq_of_slab hKf hvab (G := K.space) Subset.rfl
      (fun x _ _ => (connectedComponentIn_subset _ _).trans inter_subset_left) ht hr₀ab
    unfold levelCount at hst ⊢
    omega
  refine ⟨ε, hε, ?_⟩
  rcases lt_or_gt_of_ne hy'r with hlt | hgt
  · refine Or.inr fun t ht => key t ⟨ht.1.le, by linarith [ht.2]⟩ fun h => ?_
    rw [mem_uIcc] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [ht.2]
  · refine Or.inl fun t ht => key t ⟨by linarith [ht.1], ht.2.le⟩ fun h => ?_
    rw [mem_uIcc] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith [ht.1]

end Side

/-! ### The measure decrease -/

section Decrease

/-- **The measure decrease of one compressed sphere.** Let `K` triangulate a PL sphere, `R` a
finite set of levels with no vertex, `r₀ ∈ R`, and `K.space = D₁ ∪ D₂` with `D₁`, `D₂` closed,
`D₁ ∩ D₂` and `E` in the level `{ℓ = r₀}`, some point of `D₁ ∩ D₂` being a limit of points of
`D₂ \ D₁`. For any `η > 0` and finite set `H` of heights, the levels of `R` can be moved by less
than `η`, off `H`, so that the measure of `D₁ ∪ E` at the moved levels is at least one less than
the measure of `K.space` at `R`. -/
theorem exists_levels_decrease {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (h : K.space ≃ₜ diskBoundary 3) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {R : Finset ℝ} (hoff : ∀ r ∈ R, ∀ v ∈ K.vertices, ℓ v ≠ r) {r₀ : ℝ} (hr₀ : r₀ ∈ R)
    {D₁ D₂ E : Set (Fin 3 → ℝ)} (h₁ : IsClosed D₁) (h₂ : IsClosed D₂) (hU : D₁ ∪ D₂ = K.space)
    (hI : D₁ ∩ D₂ ⊆ {x | ℓ x = r₀}) (hE : E ⊆ {x | ℓ x = r₀}) {x₀ : Fin 3 → ℝ}
    (hx₀ : x₀ ∈ D₁ ∩ D₂) (hcl : x₀ ∈ closure (D₂ \ D₁)) {η : ℝ} (hη : 0 < η) (H : Finset ℝ) :
    ∃ f : ℝ → ℝ, (∀ r ∈ R, |f r - r| < η ∧ f r ∉ H) ∧
      levelMeasure (D₁ ∪ E) ℓ (R.image f) + 1 ≤ levelMeasure K.space ℓ R := by
  obtain ⟨ε, hε, hside⟩ := exists_side hKf h (hoff r₀ hr₀) h₁ h₂ hU hI hx₀ hcl
  have hpick : ∀ {c d : ℝ}, c < d → ∃ t ∈ Ioo c d, t ∉ H := fun hcd =>
    (Ioo_infinite hcd).exists_notMem_finite H.finite_toSet
  have hfin : ∀ r ∈ R, (componentsIn ((D₁ ∪ D₂) ∩ {x | ℓ x = r})).Finite := fun r hr => by
    rw [hU]
    exact finite_componentsIn_of_homeomorph hKf h ℓ (hoff r hr)
  have key : ∀ r ∈ R, ∃ t, (|t - r| < η ∧ t ∉ H) ∧
      levelCount (D₁ ∪ E) ℓ t + (if r = r₀ then 1 else 0) ≤ levelCount K.space ℓ r := by
    intro r hr
    split_ifs with hrr
    · rw [hrr]
      have hm : 0 < min ε η := lt_min hε hη
      rcases hside with hs | hs
      · obtain ⟨t, ht, htH⟩ := hpick (show r₀ < r₀ + min ε η by linarith)
        refine ⟨t, ⟨?_, htH⟩, ?_⟩
        · rw [abs_lt]
          constructor <;> linarith [ht.1, ht.2, min_le_right ε η]
        · rw [levelCount_union_of_subset hE ht.1.ne']
          exact hs t ⟨ht.1, by linarith [ht.2, min_le_left ε η]⟩
      · obtain ⟨t, ht, htH⟩ := hpick (show r₀ - min ε η < r₀ by linarith)
        refine ⟨t, ⟨?_, htH⟩, ?_⟩
        · rw [abs_lt]
          constructor <;> linarith [ht.1, ht.2, min_le_right ε η]
        · rw [levelCount_union_of_subset hE ht.2.ne]
          exact hs t ⟨by linarith [ht.1, min_le_left ε η], ht.2⟩
    · simp only [add_zero]
      have hV : (ℓ '' K.vertices ∪ {r₀}).Finite :=
        ((finite_vertices_of_finite hKf).image _).union (finite_singleton r₀)
      have hrV : r ∉ ℓ '' K.vertices ∪ {r₀} := by
        rintro (⟨v, hv, hvr⟩ | hr')
        · exact hoff r hr v hv hvr
        · exact hrr hr'
      obtain ⟨ρ, hρ, hρV⟩ := exists_pos_forall_notMem_Icc hV hrV
      obtain ⟨t, ht, htH⟩ := hpick (show r < r + min ρ η by linarith [lt_min hρ hη])
      have htρ : t ≤ r + ρ := by linarith [ht.2, min_le_left ρ η]
      have hsub : Icc r t ⊆ Icc (r - ρ) (r + ρ) := Icc_subset_Icc (by linarith) htρ
      have hvJ : ∀ v ∈ K.vertices, ℓ v ∉ Icc r t := fun v hv hvJ =>
        hρV _ (Or.inl (mem_image_of_mem ℓ hv)) (hsub hvJ)
      have hr₀J : r₀ ∉ Icc r t := fun hJ => hρV r₀ (Or.inr rfl) (hsub hJ)
      have htr₀ : t ≠ r₀ := fun h' => hr₀J (h' ▸ right_mem_Icc.2 ht.1.le)
      refine ⟨t, ⟨?_, htH⟩, ?_⟩
      · rw [abs_lt]
        constructor <;> linarith [ht.1, ht.2, min_le_right ρ η]
      rw [levelCount_union_of_subset hE htr₀]
      have hD₁K : D₁ ⊆ K.space := hU ▸ subset_union_left
      have hst := levelCount_eq_of_slab hKf hvJ hD₁K (fun x hx hxJ => by
          refine subset_left_of_isPreconnected h₁ h₂ isPreconnected_connectedComponentIn
            ((connectedComponentIn_subset _ _).trans (inter_subset_left.trans hU.symm.subset)) ?_
            (mem_connectedComponentIn ⟨hD₁K hx, hxJ⟩) hx
          refine eq_empty_iff_forall_notMem.2 fun w ⟨hw, hwI⟩ => hr₀J ?_
          have hwJ : ℓ w ∈ Icc r t := (connectedComponentIn_subset _ _ hw).2
          rwa [show ℓ w = r₀ from hI hwI] at hwJ)
        (right_mem_Icc.2 ht.1.le) (left_mem_Icc.2 ht.1.le)
      rw [hst, ← hU]
      exact levelCount_le_of_union h₁ h₂ hI hrr (hfin r hr)
  choose! f hf using key
  refine ⟨f, fun r hr => (hf r hr).1, ?_⟩
  calc levelMeasure (D₁ ∪ E) ℓ (R.image f) + 1
      ≤ ∑ r ∈ R, levelCount (D₁ ∪ E) ℓ (f r) + ∑ r ∈ R, (if r = r₀ then 1 else 0) := by
        rw [Finset.sum_ite_eq' R r₀ (fun _ => 1)]
        simp only [hr₀, ↓reduceIte]
        rw [levelMeasure]
        exact Nat.add_le_add_right (Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _) 1
    _ = ∑ r ∈ R, (levelCount (D₁ ∪ E) ℓ (f r) + if r = r₀ then 1 else 0) :=
        Finset.sum_add_distrib.symm
    _ ≤ levelMeasure K.space ℓ R := Finset.sum_le_sum fun r hr => (hf r hr).2

/-- The rim of a disk chart is nonempty. -/
theorem chartRim_nonempty {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)) :
    (chartRim d).Nonempty := by
  obtain ⟨y, hy⟩ := (NormedSpace.sphere_nonempty (x := (0 : Fin 2 → ℝ))).2 zero_le_one
  refine ⟨(d.homeo.symm ⟨y, Metric.sphere_subset_closedBall hy⟩ : D), Subtype.coe_prop _, ?_⟩
  rw [Subtype.coe_eta, Homeomorph.apply_symm_apply]
  exact hy

/-- The rim of a disk chart lies in the closure of the chart interior. -/
theorem chartRim_subset_closure {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2)) :
    chartRim d ⊆ closure (D \ chartRim d) := by
  rintro x ⟨hx, -⟩
  have hball : (Subtype.val '' {z : closedDisk 2 | (z : Fin 2 → ℝ) ∉ diskBoundary 2}) =
      Metric.ball 0 1 := by
    ext y
    simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      closedDisk, diskBoundary, Metric.mem_closedBall, Metric.mem_sphere, Metric.mem_ball]
    constructor
    · rintro ⟨hy1, hy2⟩
      exact lt_of_le_of_ne hy1 hy2
    · intro hy
      exact ⟨hy.le, hy.ne⟩
  have hdense : Dense {z : closedDisk 2 | (z : Fin 2 → ℝ) ∉ diskBoundary 2} := by
    rw [Subtype.dense_iff, hball, closure_ball 0 one_ne_zero]
    exact Subset.rfl
  have hmem : (⟨x, hx⟩ : D) ∈
      closure (d.homeo ⁻¹' {z : closedDisk 2 | (z : Fin 2 → ℝ) ∉ diskBoundary 2}) := by
    rw [(hdense.preimage d.homeo.isOpenMap).closure_eq]
    exact mem_univ _
  refine closure_mono ?_ (image_closure_subset_closure_image continuous_subtypeVal ⟨_, hmem, rfl⟩)
  rintro _ ⟨⟨w, hw⟩, hwI, rfl⟩
  exact ⟨hw, fun ⟨_, hb⟩ => hwI hb⟩

/-- **Compression lowers the measure of each new sphere.** Let `K` triangulate a PL sphere, `R` a
finite set of levels with no vertex, and `r₀ ∈ R` a level meeting `K.space`. The compression along
an innermost slice disk `E` at `r₀` (`exists_compression_disks`) gives PL disks `D₁`, `D₂` with
common rim `C = E ∩ K.space`, and PL spheres `D₁ ∪ E`, `D₂ ∪ E`. For each of them, any `η > 0`
and any finite set `H` of heights, the levels of `R` can be moved by less than `η`, off `H`, so
that the measure of the new sphere at the moved levels is less than the measure of `K.space` at
`R`. (In the induction `H` holds the vertex heights of a triangulation of the new sphere, and `η`
keeps each level in its original vertex-free gap.) -/
theorem exists_compression_decrease {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (Rh : PLHomeo K.space (diskBoundary 3)) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) {R : Finset ℝ} (hoff : ∀ r ∈ R, ∀ v ∈ K.vertices, ℓ v ≠ r) {r₀ : ℝ}
    (hr₀ : r₀ ∈ R) (hne : (K.space ∩ {x | ℓ x = r₀}).Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ))
      (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
      E ⊆ {x | ℓ x = r₀} ∧ E ∩ K.space = chartRim Ψ ∧ chartRim d₁ = chartRim Ψ ∧
        chartRim d₂ = chartRim Ψ ∧ D₁ ∪ D₂ = K.space ∧ D₁ ∩ D₂ = chartRim Ψ ∧
          Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
            Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) ∧
              ∀ η > 0, ∀ H : Finset ℝ,
                (∃ f : ℝ → ℝ, (∀ r ∈ R, |f r - r| < η ∧ f r ∉ H) ∧
                  levelMeasure (D₁ ∪ E) ℓ (R.image f) + 1 ≤ levelMeasure K.space ℓ R) ∧
                ∃ f : ℝ → ℝ, (∀ r ∈ R, |f r - r| < η ∧ f r ∉ H) ∧
                  levelMeasure (D₂ ∪ E) ℓ (R.image f) + 1 ≤ levelMeasure K.space ℓ R := by
  obtain ⟨E, Ψ, D₁, D₂, d₁, d₂, hE, hEK, hd₁, hd₂, hU, hI, hS₁, hS₂⟩ :=
    exists_compression_disks hKf Rh hℓ (hoff r₀ hr₀) hne
  refine ⟨E, Ψ, D₁, D₂, d₁, d₂, hE, hEK, hd₁, hd₂, hU, hI, hS₁, hS₂, fun η hη H => ?_⟩
  have h₁ : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have h₂ : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hIl : D₁ ∩ D₂ ⊆ {x | ℓ x = r₀} := hI ▸ (hEK ▸ inter_subset_left).trans hE
  have hcl : ∀ (D D' : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)), chartRim d = D' ∩ D →
      chartRim d ⊆ closure (D \ D') := fun D D' d hd => by
    refine (chartRim_subset_closure d).trans (closure_mono fun x ⟨hxD, hxr⟩ => ⟨hxD, fun hx => ?_⟩)
    exact hxr (hd ▸ ⟨hx, hxD⟩)
  obtain ⟨x₀, hx₀⟩ := chartRim_nonempty Ψ
  have hx₀I : x₀ ∈ D₁ ∩ D₂ := hI ▸ hx₀
  have hk := Rh.homeo
  refine ⟨exists_levels_decrease hKf hk hoff hr₀ h₁ h₂ hU hIl hE hx₀I
    (hcl D₂ D₁ d₂ (hd₂.trans hI.symm) (hd₂ ▸ hx₀)) hη H, ?_⟩
  exact exists_levels_decrease hKf hk hoff hr₀ h₂ h₁ (union_comm D₂ D₁ ▸ hU)
    (inter_comm D₂ D₁ ▸ hIl) hE ⟨hx₀I.2, hx₀I.1⟩
    (hcl D₁ D₂ d₁ (hd₁.trans (hI.symm.trans (inter_comm _ _))) (hd₁ ▸ hx₀)) hη H

end Decrease

end FCT.Geometry
