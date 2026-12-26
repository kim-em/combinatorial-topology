module

public import FCT.Alexander.SphereCut
public import FCT.Alexander.Slice

/-!
# Innermost slice disks

Among finitely many disjoint PL circles in a plane, the one bounding a minimal disk is
**innermost**: its disk meets no other circle (`exists_innermost`). The proof is the nesting
lemma `IsPLBallFilling.subset_sdiff_of_inter_nonempty`: a circle disjoint from `P` and meeting the
filling `B` of `P` lies in the inside of `P` (it is connected), so by Tau Ceti's Jordan curve
theorem its whole filling lies there too.

In `ℝ³` the slice of a triangulated PL sphere `K.space` at a level `{ℓ = r}` containing no vertex is
a disjoint union of planar polygons (`exists_slice_polygons_of_homeomorph`), each bounding a planar
disk (`IsSimplePolygon.exists_isPLDisk_of_level`). An innermost one gives a planar disk `E` with
`E ∩ K.space = ∂E` (`exists_innermost_slice_disk`), and the cutting lemma splits the sphere along
it into two PL spheres (`exists_compression`; `exists_compression_disks` also records the two
disk charts): the compression step of the height induction of the
native Alexander theorem (PLAN §5.2 W3, step 10).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

/-! ### Nesting of planar fillings -/

/-- A filling of a PL circle of the plane, moved to `ℂ`, is the filled hull of the circle. -/
theorem IsPLBallFilling.filledHull_eq {P B : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 P B)
    (φ : PLHomeo P (diskBoundary 2)) :
    filledHull (planeEquiv.toHomeomorph '' P) = planeEquiv.toHomeomorph '' B := by
  let e := planeEquiv.toHomeomorph
  have hJ' : IsJordanCurve (frontier (e '' B)) := by
    rw [← e.image_frontier, h.frontier_eq]; exact φ.isJordanCurve.image_homeomorph e
  rw [← h.frontier_eq, e.image_frontier]
  refine hJ'.filledHull_frontier_eq (h.isCompact.image e.continuous) ?_
  rw [← e.image_interior]
  exact h.interior_nonempty.image _

/-- **Nesting.** If `B` fills the PL circle `P` of the plane and a PL circle `P'` disjoint from `P`
meets `B`, then the filling `B'` of `P'` lies in `B \ P`. -/
theorem IsPLBallFilling.subset_sdiff_of_inter_nonempty {P B P' B' : Set (Fin 2 → ℝ)}
    (h : IsPLBallFilling 2 P B) (φ : PLHomeo P (diskBoundary 2))
    (h' : IsPLBallFilling 2 P' B') (φ' : PLHomeo P' (diskBoundary 2))
    (hdisj : Disjoint P P') (hne : (P' ∩ B).Nonempty) : B' ⊆ B \ P := by
  let e := planeEquiv.toHomeomorph
  have hBc : IsClosed B := h.isCompact.isClosed
  have hint : interior B = B \ P := by rw [← h.frontier_eq, self_sdiff_frontier]
  have hP'int : P' ⊆ interior B := by
    refine φ'.isJordanCurve.isConnected.isPreconnected.subset_left_of_subset_union isOpen_interior
      hBc.isOpen_compl (disjoint_compl_right.mono_left interior_subset) (fun x hx => ?_) ?_
    · by_cases hxB : x ∈ B
      · left
        rw [hint]
        exact ⟨hxB, fun hxP => Set.disjoint_left.1 hdisj hxP hx⟩
      · exact Or.inr hxB
    · obtain ⟨x, hxP', hxB⟩ := hne
      refine ⟨x, hxP', ?_⟩
      rw [hint]
      exact ⟨hxB, fun hxP => Set.disjoint_left.1 hdisj hxP hxP'⟩
  have hJ := φ.isJordanCurve.image_homeomorph e
  have hsub : e '' P' ⊆ filledHull (e '' P) \ e '' P := by
    rw [h.filledHull_eq φ, ← image_sdiff e.injective, ← hint]
    exact image_mono hP'int
  have := hJ.filledHull_subset_filledHull_sdiff hsub
  rw [h'.filledHull_eq φ', h.filledHull_eq φ, ← image_sdiff e.injective] at this
  exact (image_subset_image_iff e.injective).1 this

/-- **Innermost circles.** Among finitely many pairwise disjoint PL circles of the plane, one has a
filling meeting none of the others. -/
theorem exists_innermost {ι : Type*} (s : Finset ι) (hs : s.Nonempty) {P B : ι → Set (Fin 2 → ℝ)}
    (hB : ∀ i ∈ s, IsPLBallFilling 2 (P i) (B i))
    (hφ : ∀ i ∈ s, Nonempty (PLHomeo (P i) (diskBoundary 2)))
    (hdisj : (s : Set ι).PairwiseDisjoint P) :
    ∃ i ∈ s, ∀ j ∈ s, j ≠ i → Disjoint (P j) (B i) := by
  obtain ⟨i, his, hmin⟩ := s.exists_minimalFor B hs
  refine ⟨i, his, fun j hjs hji => ?_⟩
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  intro hne
  obtain ⟨φi⟩ := hφ i his
  obtain ⟨φj⟩ := hφ j hjs
  have hsub := (hB i his).subset_sdiff_of_inter_nonempty φi (hB j hjs) φj
    (hdisj his hjs hji.symm) hne
  have hle : B i ⊆ B j := hmin hjs (hsub.trans sdiff_subset)
  obtain ⟨x, hx⟩ := φi.isJordanCurve.isConnected.nonempty
  exact (hsub (hle ((hB i his).subset hx))).2 hx

/-! ### Innermost disks in a level of `ℝ³` -/

/-- A level `{ℓ = r}` of `ℝ³` is bi-PL homeomorphic to the plane. -/
theorem exists_plHomeo_level {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (r : ℝ) :
    Nonempty (PLHomeo {x : Fin 3 → ℝ | ℓ x = r} (univ : Set (Fin 2 → ℝ))) := by
  obtain ⟨e, he⟩ := exists_affineEquiv_level ℓ hℓ r
  refine ⟨PLHomeo.ofIsPLOn (fun x => Fin.tail (e.symm x)) (fun z => e (levelMap 0 z))
    ((isPLOn_tail univ).comp (TauCeti.isPLOn_continuousAffineMap e.symm.toContinuousAffineMap _)
      fun _ _ => mem_univ _)
    ((TauCeti.isPLOn_continuousAffineMap e.toContinuousAffineMap univ).comp (isPLOn_levelMap 0 _)
      fun _ _ => mem_univ _)
    (fun _ _ => mem_univ _) (fun z _ => ?_) (fun x hx => ?_) (fun z _ => ?_)⟩
  · change ℓ (e (levelMap 0 z)) = r
    rw [← he, ContinuousAffineEquiv.symm_apply_apply]
    rfl
  · have h0 : e.symm x 0 = 0 := (he x).2 hx
    change e (Fin.cons 0 (Fin.tail (e.symm x))) = x
    rw [← h0, Fin.cons_self_tail, ContinuousAffineEquiv.apply_symm_apply]
  · change Fin.tail (e.symm (e (Fin.cons 0 z))) = z
    rw [ContinuousAffineEquiv.symm_apply_apply, Fin.tail_cons]

/-- **Innermost disks in a level.** Among finitely many planar PL disks in a level `{ℓ = r}` of
`ℝ³` with pairwise disjoint rims, one meets none of the other rims. -/
theorem exists_innermost_level {ι : Type*} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {r : ℝ}
    (s : Finset ι) (hs : s.Nonempty) {D : ι → Set (Fin 3 → ℝ)}
    (Ψ : ∀ i, PLHomeo (D i) (closedDisk 2)) (hD : ∀ i ∈ s, D i ⊆ {x | ℓ x = r})
    (hdisj : (s : Set ι).PairwiseDisjoint fun i => chartRim (Ψ i)) :
    ∃ i ∈ s, ∀ j ∈ s, j ≠ i → Disjoint (chartRim (Ψ j)) (D i) := by
  obtain ⟨Λ⟩ := exists_plHomeo_level hℓ r
  have hfill : ∀ i ∈ s,
      IsPLBallFilling 2 (Λ.imageSet (chartRim (Ψ i))) (Λ.imageSet (D i)) := by
    intro i hi
    refine isPLBallFilling_iff.2 ⟨Λ.imageSet_mono (chartRim_subset _),
      Λ.transport (hD i hi) (Ψ i), fun y => ?_⟩
    obtain ⟨y, hyT, hyD⟩ := y
    rw [PLHomeo.transport_apply]
    exact ⟨fun hy => ⟨hyT, hyD, hy⟩, fun ⟨_, _, hy⟩ => hy⟩
  have hcirc : ∀ i ∈ s, Nonempty (PLHomeo (Λ.imageSet (chartRim (Ψ i))) (diskBoundary 2)) :=
    fun i hi => (hfill i hi).nonempty_plHomeo_diskBoundary
  have hdisj' : (s : Set ι).PairwiseDisjoint fun i => Λ.imageSet (chartRim (Ψ i)) := by
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun y hyi hyj => ?_
    exact Set.disjoint_left.1 (hdisj hi hj hij) hyi.2 hyj.2
  obtain ⟨i, hi, hmin⟩ := exists_innermost s hs hfill hcirc hdisj'
  refine ⟨i, hi, fun j hj hji => Set.disjoint_left.2 fun x hxj hxi => ?_⟩
  have hx : x ∈ {x | ℓ x = r} := hD i hi hxi
  exact Set.disjoint_left.1 (hmin j hj hji) ((Λ.mem_imageSet _ ⟨x, hx⟩).2 hxj)
    ((Λ.mem_imageSet _ ⟨x, hx⟩).2 hxi)

/-! ### Innermost slice disks of a triangulated sphere -/

/-- **Innermost slice disks.** Let `K` be a finite complex in `ℝ³` whose space is homeomorphic to
the cube boundary, and `{ℓ = r}` a level containing no vertex of `K` and meeting `K.space`. Then
some planar PL disk `E` in the level meets `K.space` exactly in the rim of its chart. -/
theorem exists_innermost_slice_disk {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (h : K.space ≃ₜ diskBoundary 3) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) {r : ℝ} (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    (hne : (K.space ∩ {x | ℓ x = r}).Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} ∧ E ∩ K.space = chartRim Ψ := by
  obtain ⟨L, hLs, hLd, hLU⟩ := exists_slice_polygons_of_homeomorph hKf h ℓ hoff
  have hlev : ∀ l ∈ L, polygonSet l ⊆ K.space ∩ {x | ℓ x = r} := fun l hl =>
    hLU ▸ subset_biUnion_of_mem (u := polygonSet) (Finset.mem_coe.2 hl)
  have hdisk : ∀ l : L, ∃ D, (polygonSet l.1 ⊆ D ∧ D ⊆ {x | ℓ x = r}) ∧
      ∃ Ψ : PLHomeo D (closedDisk 2), chartRim Ψ = polygonSet l.1 := by
    rintro ⟨l, hl⟩
    obtain ⟨-, D, hγD, hD, Ψ, hΨ⟩ :=
      (hLs l hl).exists_isPLDisk_of_level hℓ ((hlev l hl).trans inter_subset_right)
    refine ⟨D, ⟨hγD, hD⟩, Ψ, ?_⟩
    ext x
    exact ⟨fun ⟨hx, h⟩ => (hΨ ⟨x, hx⟩).1 h, fun hx => ⟨hγD hx, (hΨ ⟨x, hγD hx⟩).2 hx⟩⟩
  choose D hD Ψ hΨ using hdisk
  have hmem : ∀ x ∈ K.space ∩ {x | ℓ x = r}, ∃ l : L, x ∈ polygonSet l.1 := fun x hx => by
    rw [← hLU] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨l, hl, hxl⟩ := hx
    exact ⟨⟨l, hl⟩, hxl⟩
  have hs : (Finset.univ : Finset L).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨l, -⟩ := hmem x hx
    exact ⟨l, Finset.mem_univ _⟩
  have hdisj : ((Finset.univ : Finset L) : Set L).PairwiseDisjoint fun i => chartRim (Ψ i) := by
    intro i _ j _ hij
    change Disjoint (chartRim (Ψ i)) (chartRim (Ψ j))
    rw [hΨ i, hΨ j]
    exact hLd i.2 j.2 fun h => hij (Subtype.ext h)
  obtain ⟨i, -, hi⟩ := exists_innermost_level hℓ Finset.univ hs Ψ (fun i _ => (hD i).2) hdisj
  refine ⟨D i, Ψ i, (hD i).2, Subset.antisymm (fun x ⟨hxD, hxK⟩ => ?_)
    fun x hx => ⟨chartRim_subset _ hx, ?_⟩⟩
  · obtain ⟨l, hxl⟩ := hmem x ⟨hxK, (hD i).2 hxD⟩
    by_cases hli : l = i
    · rw [hΨ i, ← hli]
      exact hxl
    · refine absurd hxD (Set.disjoint_left.1 (hi l (Finset.mem_univ _) hli) ?_)
      rw [hΨ l]
      exact hxl
  · rw [hΨ i] at hx
    exact (hlev i.1 i.2 hx).1

/-- **Compression along an innermost slice disk, with the disk charts.** Let `K` be a finite
complex in `ℝ³` whose space is bi-PL homeomorphic to the cube boundary, and `{ℓ = r}` a level
containing no vertex of `K` and meeting `K.space`. Then a planar PL disk `E` in the level meets
`K.space` exactly in the rim `C` of its chart, and `K.space = D₁ ∪ D₂` with `D₁ ∩ D₂ = C`, both PL
disks with rim `C`, and `D₁ ∪ E`, `D₂ ∪ E` PL spheres. -/
theorem exists_compression_disks {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) (R : PLHomeo K.space (diskBoundary 3)) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) {r : ℝ} (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    (hne : (K.space ∩ {x | ℓ x = r}).Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ))
      (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
      E ⊆ {x | ℓ x = r} ∧ E ∩ K.space = chartRim Ψ ∧ chartRim d₁ = chartRim Ψ ∧
        chartRim d₂ = chartRim Ψ ∧ D₁ ∪ D₂ = K.space ∧ D₁ ∩ D₂ = chartRim Ψ ∧
          Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
            Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) := by
  obtain ⟨E, Ψ, hE, hEK⟩ := exists_innermost_slice_disk hKf R.homeo hℓ hoff hne
  -- a vertex of `K` lies off the level
  obtain ⟨x, hxK, -⟩ := hne
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hxK
  obtain ⟨v, hv⟩ : (t : Set (Fin 3 → ℝ)).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, convexHull_empty] at hxt
    exact hxt
  have hvK : v ∈ K.space := K.subset_space ht hv
  have hvC : v ∉ chartRim Ψ := fun h' =>
    apply_of_mem_vertices hoff ht hv (hE (chartRim_subset Ψ h'))
  obtain ⟨D₁, D₂, d₁, d₂, hd₁, hd₂, hU, hI, h₁, h₂⟩ := R.exists_split Ψ hEK hvK hvC
  exact ⟨E, Ψ, D₁, D₂, d₁, d₂, hE, hEK, hd₁, hd₂, hU, hI, h₁, h₂⟩

/-- **Compression along an innermost slice disk.** Let `K` be a finite complex in `ℝ³` whose space
is bi-PL homeomorphic to the cube boundary, and `{ℓ = r}` a level containing no vertex of `K` and
meeting `K.space`. Then a planar PL disk `E` in the level meets `K.space` exactly in the rim `C` of
its chart, and `K.space = D₁ ∪ D₂` with `D₁ ∩ D₂ = C` and `D₁ ∪ E`, `D₂ ∪ E` PL spheres. -/
theorem exists_compression {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (R : PLHomeo K.space (diskBoundary 3)) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {r : ℝ}
    (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) (hne : (K.space ∩ {x | ℓ x = r}).Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ)),
      E ⊆ {x | ℓ x = r} ∧ E ∩ K.space = chartRim Ψ ∧ D₁ ∪ D₂ = K.space ∧
        D₁ ∩ D₂ = chartRim Ψ ∧ Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
          Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) := by
  obtain ⟨E, Ψ, D₁, D₂, -, -, hE, hEK, -, -, hU, hI, h₁, h₂⟩ :=
    exists_compression_disks hKf R hℓ hoff hne
  exact ⟨E, Ψ, D₁, D₂, hE, hEK, hU, hI, h₁, h₂⟩

end FCT.Geometry
