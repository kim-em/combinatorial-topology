module

public import FCT.Alexander.VertexSliceLocal
public import FCT.Alexander.Innermost
public import FCT.Alexander.CompressionSide
public import FCT.Alexander.CapBase

/-!
# Petal compressions: compressing a sphere at the level through a vertex

Step S2 of the saddle vertex model of the native Alexander theorem (PLAN §5.2 W3, step 10),
first part. At the level `ℓ = r` through one vertex `p`, the slice of a PL sphere `S` is `p`,
disjoint simple polygons missing `p`, and *petals*, simple polygons through `p` meeting each other
exactly in `p` (`FCT.Alexander.VertexSlice`, `FCT.Alexander.VertexSliceLocal`). The circles may now
touch at `p`, so the innermost choice of `FCT.Alexander.Innermost` is redone:

* **Innermost circles that may touch at one point** (`exists_innermost_touching`, in the plane):
  among finitely many PL circles any two of which meet at most in `q`, consider those whose open
  disk misses `q`; one with a minimal filling meets every other circle only in its own rim. A
  circle `P'` meeting the open disk of `P` lies, apart from `q`, inside it (`P' \ {q}` is connected,
  Tau Ceti `IsJordanCurve.isPathConnected_sdiff_singleton`), so its filling lies in the filling of
  `P` (`IsPLBallFilling.subset_of_subset`, monotonicity and idempotence of Tau Ceti's
  `filledHull`), and it is again a candidate.
* The same in a level of `ℝ³` (`exists_innermost_level_touching`), and for the slice through `p`
  as soon as there is a petal (`exists_innermost_vertex_slice_disk`): a planar PL disk `E` of the
  level meeting `S` exactly in the rim of its chart, which is a petal or one of the polygons.
* **The petal compression** (`exists_petal_compression`): the cutting lemma
  (`PLHomeo.exists_split`) splits `S` along `E` into PL spheres `D₁ ∪ E`, `D₂ ∪ E`, this is an
  `IsCompression` (`FCT.Alexander.CompressionSide`), and `S` bounds a ball as soon as both
  pieces do (`IsCompression.exists_isPLBallFilling`, union or cancellation). The compression
  machinery never used that the level is free of vertices.

* **The one-vertex case form** (`exists_vertex_slice_polygons_of_capFamily`): the vertex slice
  with the hypotheses of `AlexanderOneVertexCase` (`FCT.Alexander.CapInduction`), where `S` lies in
  `K₀.space` and the caps of a cap family (`IsCapFamily`) at heights off `[c, d]`.

The measure of the petal induction (a count of petals that does not depend on the triangulation)
is not part of this file.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

/-! ### Innermost circles touching at one point -/

/-- **Nested circles have nested fillings**: if a PL circle `P'` of the plane lies in the filling
`B` of a PL circle `P`, its filling lies in `B`. -/
theorem IsPLBallFilling.subset_of_subset {P B P' B' : Set (Fin 2 → ℝ)}
    (h : IsPLBallFilling 2 P B) (φ : PLHomeo P (diskBoundary 2))
    (h' : IsPLBallFilling 2 P' B') (φ' : PLHomeo P' (diskBoundary 2)) (hsub : P' ⊆ B) :
    B' ⊆ B := by
  let e := planeEquiv.toHomeomorph
  have hbd : Bornology.IsBounded (e '' P) :=
    (h.isCompact.image e.continuous).isBounded.subset (image_mono h.subset)
  have hidem : filledHull (filledHull (e '' P)) = filledHull (e '' P) := by
    have hrank : 1 < Module.rank ℝ ℂ := by
      rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two
    refine filledHull_eq_self (isConnected_compl_filledHull hrank hbd).isPreconnected fun hb => ?_
    have hfb : Bornology.IsBounded (filledHull (e '' P)) := by
      rw [h.filledHull_eq φ]
      exact (h.isCompact.image e.continuous).isBounded
    exact NormedSpace.unbounded_univ ℝ ℂ (by simpa using hfb.union hb)
  have h1 := filledHull_mono (image_mono hsub : e '' P' ⊆ e '' B)
  rw [h'.filledHull_eq φ', ← h.filledHull_eq φ, hidem, h.filledHull_eq φ] at h1
  exact (image_subset_image_iff e.injective).1 h1

/-- **Innermost circles touching at one point.** Among finitely many PL circles of the plane, any
two of which meet at most in `q`, some of which have open disks missing `q`, one with open disk
missing `q` meets every other circle only in its own rim. -/
theorem exists_innermost_touching {ι : Type*} (s : Finset ι) {P B : ι → Set (Fin 2 → ℝ)}
    (q : Fin 2 → ℝ) (hB : ∀ i ∈ s, IsPLBallFilling 2 (P i) (B i))
    (hφ : ∀ i ∈ s, Nonempty (PLHomeo (P i) (diskBoundary 2)))
    (htouch : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i ∩ P j ⊆ {q})
    (hs : ∃ i ∈ s, q ∉ B i \ P i) :
    ∃ i ∈ s, q ∉ B i \ P i ∧ ∀ j ∈ s, j ≠ i → Disjoint (P j) (B i \ P i) := by
  classical
  set s' := s.filter fun i => q ∉ B i \ P i
  have hs' : s'.Nonempty := by
    obtain ⟨i, hi, hq⟩ := hs
    exact ⟨i, Finset.mem_filter.2 ⟨hi, hq⟩⟩
  obtain ⟨i, his', hmin⟩ := s'.exists_minimalFor B hs'
  obtain ⟨his, hqi⟩ := Finset.mem_filter.1 his'
  refine ⟨i, his, hqi, fun j hjs hji => Set.disjoint_left.2 fun x hxj hxi => ?_⟩
  obtain ⟨φi⟩ := hφ i his
  obtain ⟨φj⟩ := hφ j hjs
  have hBi := hB i his
  have hBj := hB j hjs
  have hint : interior (B i) = B i \ P i := hBi.interior_eq
  have hBic : IsClosed (B i) := hBi.isCompact.isClosed
  have hxq : x ≠ q := fun h => hqi (h ▸ hxi)
  have hxint : x ∈ interior (B i) := by rw [hint]; exact hxi
  have hdisj : Disjoint (interior (B i)) (B i)ᶜ := disjoint_compl_right.mono_left interior_subset
  -- the circle `P j` lies in `B i`
  have hPj : P j ⊆ B i := by
    by_cases hqB : q ∈ B i
    · have hcover : P j \ {q} ⊆ interior (B i) ∪ (B i)ᶜ := fun y ⟨hy, hyq⟩ => by
        by_cases hyB : y ∈ B i
        · left
          rw [hint]
          exact ⟨hyB, fun hyP => hyq (htouch i his j hjs hji.symm ⟨hyP, hy⟩)⟩
        · exact Or.inr hyB
      have hpre : IsPreconnected (P j \ {q}) :=
        (φj.isJordanCurve.isPathConnected_sdiff_singleton q).isConnected.isPreconnected
      have hsub := hpre.subset_left_of_subset_union isOpen_interior hBic.isOpen_compl hdisj
        hcover ⟨x, ⟨hxj, hxq⟩, hxint⟩
      intro y hy
      by_cases hyq : y = q
      · exact hyq ▸ hqB
      · exact interior_subset (hsub ⟨hy, hyq⟩)
    · have hcover : P j ⊆ interior (B i) ∪ (B i)ᶜ := fun y hy => by
        by_cases hyB : y ∈ B i
        · left
          rw [hint]
          refine ⟨hyB, fun hyP => ?_⟩
          have := htouch i his j hjs hji.symm ⟨hyP, hy⟩
          rw [mem_singleton_iff] at this
          exact hqB (this ▸ hyB)
        · exact Or.inr hyB
      exact (φj.isJordanCurve.isConnected.isPreconnected.subset_left_of_subset_union
        isOpen_interior hBic.isOpen_compl hdisj hcover ⟨x, hxj, hxint⟩).trans interior_subset
  have hBji : B j ⊆ B i := hBi.subset_of_subset φi hBj φj hPj
  -- `j` is again a candidate, so its filling is `B i`, and then `P j = P i`
  have hqj : q ∉ B j \ P j := by
    intro hq
    rw [← hBj.interior_eq] at hq
    exact hqi (hint ▸ interior_mono hBji hq)
  have hBij : B i ⊆ B j := hmin (Finset.mem_filter.2 ⟨hjs, hqj⟩) hBji
  have hPeq : P j = P i := by
    rw [← hBj.frontier_eq, ← hBi.frontier_eq, Subset.antisymm hBji hBij]
  exact hxi.2 (hPeq ▸ hxj)

/-- **Innermost disks touching at one point, in a level of `ℝ³`.** Among finitely many planar PL
disks of a level whose rims meet pairwise at most in the point `q` of the level, some of which miss
`q` off their rims, one missing `q` off its rim meets every other rim only in its own rim. -/
theorem exists_innermost_level_touching {ι : Type*} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {r : ℝ} (s : Finset ι) {D : ι → Set (Fin 3 → ℝ)} (Ψ : ∀ i, PLHomeo (D i) (closedDisk 2))
    (hD : ∀ i ∈ s, D i ⊆ {x | ℓ x = r}) {q : Fin 3 → ℝ} (hq : ℓ q = r)
    (htouch : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → chartRim (Ψ i) ∩ chartRim (Ψ j) ⊆ {q})
    (hs : ∃ i ∈ s, q ∈ D i → q ∈ chartRim (Ψ i)) :
    ∃ i ∈ s, (q ∈ D i → q ∈ chartRim (Ψ i)) ∧
      ∀ j ∈ s, j ≠ i → ∀ x ∈ chartRim (Ψ j), x ∈ D i → x ∈ chartRim (Ψ i) := by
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
  set q' : Fin 2 → ℝ := (Λ.homeo ⟨q, hq⟩ : Fin 2 → ℝ)
  have hmem : ∀ (X : Set (Fin 3 → ℝ)) {x : Fin 3 → ℝ} (hx : ℓ x = r),
      (Λ.homeo ⟨x, hx⟩ : Fin 2 → ℝ) ∈ Λ.imageSet X ↔ x ∈ X := fun X x hx =>
    Λ.mem_imageSet X ⟨x, hx⟩
  have htouch' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      Λ.imageSet (chartRim (Ψ i)) ∩ Λ.imageSet (chartRim (Ψ j)) ⊆ {q'} := by
    rintro i hi j hj hij y ⟨⟨hy, hyi⟩, ⟨hy', hyj⟩⟩
    have hx := htouch i hi j hj hij ⟨hyi, hyj⟩
    rw [mem_singleton_iff] at hx ⊢
    have : Λ.homeo.symm ⟨y, hy⟩ = ⟨q, hq⟩ := Subtype.ext hx
    rw [show q' = (Λ.homeo ⟨q, hq⟩ : Fin 2 → ℝ) from rfl, ← this, Homeomorph.apply_symm_apply]
  have hcand : ∀ i, (q ∈ D i → q ∈ chartRim (Ψ i)) ↔
      q' ∉ Λ.imageSet (D i) \ Λ.imageSet (chartRim (Ψ i)) := fun i => by
    rw [mem_sdiff, hmem _ hq, hmem _ hq, not_and, not_not]
  obtain ⟨i, hi, hqi, hmin⟩ := exists_innermost_touching s q' hfill hcirc htouch'
    (by obtain ⟨i, hi, h⟩ := hs; exact ⟨i, hi, (hcand i).1 h⟩)
  refine ⟨i, hi, (hcand i).2 hqi, fun j hj hji x hxj hxi => ?_⟩
  have hx : ℓ x = r := hD i hi hxi
  by_contra hxC
  exact Set.disjoint_left.1 (hmin j hj hji) ((hmem _ hx).2 hxj)
    ⟨(hmem _ hx).2 hxi, fun h => hxC ((hmem _ hx).1 h)⟩

/-! ### Innermost disks at the vertex level -/

/-- **Innermost disks at the level through a vertex.** Let the slice of `S` at the level `ℓ = r`
through `p` be `p` together with disjoint simple polygons `L` missing `p` and petals `P` through
`p` meeting pairwise exactly in `p`. If there is a petal, some planar PL disk `E` of the level
meets `S` exactly in the rim of its chart, and this rim is one of the polygons or petals. -/
theorem exists_innermost_vertex_slice_disk {S : Set (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) {r : ℝ} {p : Fin 3 → ℝ} (hp : ℓ p = r) {L P : Finset (List (Fin 3 → ℝ))}
    (hL : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l)
    (hP : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLP : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l'))
    (hPP : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p})
    (hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = r})
    (hne : P.Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = r} ∧ E ∩ S = chartRim Ψ ∧ ∃ l ∈ L ∪ P, chartRim Ψ = polygonSet l := by
  classical
  have hsimple : ∀ l ∈ L ∪ P, IsSimplePolygon l := fun l hl => by
    rcases Finset.mem_union.1 hl with h | h
    · exact (hL l h).1
    · exact (hP l h).1
  have hsub : ∀ l ∈ L ∪ P, polygonSet l ⊆ S ∩ {x | ℓ x = r} := fun l hl => by
    rw [← hslice]
    intro x hx
    refine Or.inr ?_
    rcases Finset.mem_union.1 hl with h | h
    · exact Or.inl (mem_biUnion (Finset.mem_coe.2 h) hx)
    · exact Or.inr (mem_biUnion (Finset.mem_coe.2 h) hx)
  have hdisk : ∀ l : (L ∪ P : Finset (List (Fin 3 → ℝ))), ∃ D, (polygonSet l.1 ⊆ D ∧
      D ⊆ {x | ℓ x = r}) ∧ ∃ Ψ : PLHomeo D (closedDisk 2), chartRim Ψ = polygonSet l.1 := by
    rintro ⟨l, hl⟩
    obtain ⟨-, D, hγD, hD, Ψ, hΨ⟩ :=
      (hsimple l hl).exists_isPLDisk_of_level hℓ ((hsub l hl).trans inter_subset_right)
    refine ⟨D, ⟨hγD, hD⟩, Ψ, ?_⟩
    ext x
    exact ⟨fun ⟨hx, h⟩ => (hΨ ⟨x, hx⟩).1 h, fun hx => ⟨hγD hx, (hΨ ⟨x, hγD hx⟩).2 hx⟩⟩
  choose D hD Ψ hΨ using hdisk
  -- any two of the circles meet at most in `p`
  have htouch : ∀ i ∈ (Finset.univ : Finset (L ∪ P : Finset (List (Fin 3 → ℝ)))),
      ∀ j ∈ (Finset.univ : Finset (L ∪ P : Finset (List (Fin 3 → ℝ)))), i ≠ j →
        chartRim (Ψ i) ∩ chartRim (Ψ j) ⊆ {p} := by
    intro i _ j _ hij x ⟨hxi, hxj⟩
    rw [hΨ] at hxi hxj
    have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    rcases Finset.mem_union.1 i.2 with hi | hi <;> rcases Finset.mem_union.1 j.2 with hj | hj
    · exact absurd hxj (Set.disjoint_left.1 (hLd (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hij')
        hxi)
    · exact absurd hxj (Set.disjoint_left.1 (hLP _ hi _ hj) hxi)
    · exact absurd hxi (Set.disjoint_left.1 (hLP _ hj _ hi) hxj)
    · rw [← hPP _ hi _ hj hij']; exact ⟨hxi, hxj⟩
  obtain ⟨l₀, hl₀⟩ := hne
  have hl₀' : l₀ ∈ L ∪ P := Finset.mem_union_right _ hl₀
  have hs : ∃ i ∈ (Finset.univ : Finset (L ∪ P : Finset (List (Fin 3 → ℝ)))),
      p ∈ D i → p ∈ chartRim (Ψ i) :=
    ⟨⟨l₀, hl₀'⟩, Finset.mem_univ _, fun _ => by rw [hΨ]; exact (hP l₀ hl₀).2⟩
  obtain ⟨i, -, hpi, hi⟩ := exists_innermost_level_touching hℓ Finset.univ Ψ
    (fun i _ => (hD i).2) hp htouch hs
  refine ⟨D i, Ψ i, (hD i).2, Subset.antisymm (fun x ⟨hxD, hxS⟩ => ?_)
    fun x hx => ⟨chartRim_subset _ hx, ?_⟩, i.1, i.2, hΨ i⟩
  · have hx : x ∈ insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) :=
      hslice ▸ ⟨hxS, (hD i).2 hxD⟩
    rcases hx with rfl | hx
    · exact hpi hxD
    · obtain ⟨l, hl, hxl⟩ : ∃ l ∈ L ∪ P, x ∈ polygonSet l := by
        rcases hx with hx | hx <;> obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
        · exact ⟨l, Finset.mem_union_left _ hl, hxl⟩
        · exact ⟨l, Finset.mem_union_right _ hl, hxl⟩
      by_cases hli : (⟨l, hl⟩ : (L ∪ P : Finset (List (Fin 3 → ℝ)))) = i
      · rw [← hli, hΨ]; exact hxl
      · exact hi ⟨l, hl⟩ (Finset.mem_univ _) hli x (by rw [hΨ]; exact hxl) hxD
  · rw [hΨ i] at hx
    exact (hsub i.1 i.2 hx).1

/-- **The petal compression.** Let `S` be a PL sphere whose slice at the level `ℓ = r` through `p`
is `p`, disjoint simple polygons `L` missing `p`, and petals `P` meeting pairwise exactly in `p`,
with at least one petal, and let some point of `S` lie off the level. Then `S` has a compression
(`IsCompression`) along a planar disk `E` of the level whose rim is one of the polygons or petals,
into PL spheres `D₁ ∪ E`, `D₂ ∪ E`, and `S` bounds a PL ball as soon as both of them do. -/
theorem exists_petal_compression {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {r : ℝ} {p : Fin 3 → ℝ} (hp : ℓ p = r)
    {L P : Finset (List (Fin 3 → ℝ))}
    (hL : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l)
    (hP : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLP : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l'))
    (hPP : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p})
    (hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = r})
    (hne : P.Nonempty) {q : Fin 3 → ℝ} (hqS : q ∈ S) (hqr : ℓ q ≠ r) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ))
      (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
      IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂ ∧ (∃ l ∈ L ∪ P, chartRim Ψ = polygonSet l) ∧
        Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
        Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) ∧
        ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
          ∃ B, IsPLBallFilling 3 S B) := by
  obtain ⟨E, Ψ, hE, hES, hrim⟩ :=
    exists_innermost_vertex_slice_disk hℓ hp hL hP hLd hLP hPP hslice hne
  have hqC : q ∉ chartRim Ψ := fun h => hqr (hE (chartRim_subset Ψ h))
  obtain ⟨D₁, D₂, d₁, d₂, hd₁, hd₂, hU, hI, h₁, h₂⟩ := φ.exists_split Ψ hES hqS hqC
  have hc : IsCompression ℓ r S E D₁ D₂ Ψ d₁ d₂ := ⟨hℓ, hE, hES, hd₁, hd₂, hU, hI⟩
  exact ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, hrim, h₁, h₂, hc.exists_isPLBallFilling φ⟩

/-! ### The one-vertex case form of the vertex slice -/

/-- The caps of a cap family lie at the cap heights. -/
theorem IsCapFamily.sUnion_subset {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ}
    {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily ℓ H S 𝓔) :
    ⋃₀ 𝓔 ⊆ {x | ℓ x ∈ H} := by
  rintro x ⟨E, hE, hxE⟩
  obtain ⟨h, hH, hEh⟩ := h𝓔.level E hE
  have : ℓ x = h := hEh hxE
  show ℓ x ∈ H
  rw [this]; exact hH

/-- **The vertex slice with the hypotheses of `AlexanderOneVertexCase`**: `K₀.space` and `S` are
PL spheres, `S` lies in `K₀.space` and the caps of a cap family at heights off `[c, d] ∋ ℓ p`, and
`p ∈ S` is the only vertex of `K₀` at its level. -/
theorem exists_vertex_slice_polygons_of_capFamily
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (H : Finset ℝ) {c d : ℝ} (hH : ∀ h ∈ H, h ∉ Icc c d) {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) {𝓔 : Set (Set (Fin 3 → ℝ))}
    (h𝓔 : IsCapFamily ℓ H S 𝓔) (hSK : S ⊆ K₀.space ∪ ⋃₀ 𝓔)
    {p : Fin 3 → ℝ} (hpK : p ∈ K₀.vertices) (hpS : p ∈ S) (hcp : c < ℓ p) (hpd : ℓ p < d)
    (hoff : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ≠ ℓ p) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces ⊆ K₀.faces ∧ K.faces.Finite ∧
      p ∈ K.vertices ∧
      S ∩ {x | c < ℓ x ∧ ℓ x < d} = K.space ∩ {x | c < ℓ x ∧ ℓ x < d} ∧
      ∃ L P : Finset (List (Fin 3 → ℝ)),
        (∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l) ∧
        (∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) ∧
        (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
        (∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l')) ∧
        (∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}) ∧
        insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = ℓ p} ∧
        2 * P.card = {y | y ∈ slicePoints K ℓ (ℓ p) ∧ y ≠ p ∧ ∃ t ∈ K.faces, t.card = 3 ∧
          p ∈ t ∧ y ∈ convexHull ℝ (t : Set (Fin 3 → ℝ))}.ncard :=
  exists_vertex_slice_polygons_of_baseCase hKf hK₀ ℓ H hH hS
    (hSK.trans (union_subset_union_right _ h𝓔.sUnion_subset)) hpK hpS hcp hpd hoff

end FCT.Geometry
