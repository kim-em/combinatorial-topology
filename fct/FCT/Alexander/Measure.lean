module

public import FCT.Alexander.Innermost

/-!
# The height measure of the Alexander induction

The induction of the native Alexander theorem (PLAN §5.2 W3, step 10) follows Hatcher's proof
(*Notes on basic 3-manifold topology*, Theorem 1.1): fix a linear height `ℓ` and finitely many
levels `R` containing no vertex of the triangulated sphere, compress along innermost slice disks,
and induct on the **total number of slice circles at the fixed levels**.

This file defines that measure intrinsically, as a count of connected components, so that it does
not depend on a triangulation of the pieces produced by the compressions:

* `componentsIn A`: the connected components of a set `A`, as subsets of the ambient space. For two
  disjoint closed sets they are the components of either set (`componentsIn_union`), and for a
  finite family of disjoint closed preconnected nonempty sets they are the sets of the family
  (`componentsIn_biUnion`, `ncard_componentsIn_biUnion`).
* `levelCount S ℓ r`: the number of components of `S ∩ {ℓ = r}`, and
  `levelMeasure S ℓ R = ∑ r ∈ R, levelCount S ℓ r`.
* For a triangulated PL sphere at a level containing no vertex the components are exactly the
  slice polygons (`levelCount_eq_card_of_homeomorph`); there are finitely many, and at least one
  when the level meets the sphere (`one_le_levelCount_of_homeomorph`). The measure vanishes
  exactly when the sphere misses every level (`levelMeasure_eq_zero_iff`).
* **Additivity under compression** (`levelMeasure_union_eq_add`, `exists_compression_measure`):
  if `S = D₁ ∪ D₂` with `D₁ ∩ D₂` in the level `{ℓ = r₀}` and `E ⊆ {ℓ = r₀}`, then at every other
  level the slices of `D₁ ∪ E` and `D₂ ∪ E` share out the slice components of `S`. So the two
  spheres of a compression at `r₀ ∈ R` have total measure over `R.erase r₀` equal to
  `levelMeasure S ℓ R - levelCount S ℓ r₀`, at most `levelMeasure S ℓ R - 1`.

The level `r₀` itself is not transversal for the new spheres (they contain the planar disk `E`);
in the induction it is replaced by a nearby level, see the W3 brief.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

/-! ### Connected components of a set -/

section Components

variable {X : Type*} [TopologicalSpace X]

/-- The **connected components** of a set `A`, as subsets of the ambient space. -/
noncomputable def componentsIn (A : Set X) : Set (Set X) := connectedComponentIn A '' A

theorem mem_componentsIn {A C : Set X} :
    C ∈ componentsIn A ↔ ∃ x ∈ A, connectedComponentIn A x = C := Iff.rfl

theorem componentsIn_eq_empty_iff {A : Set X} : componentsIn A = ∅ ↔ A = ∅ := image_eq_empty

/-- In a union of two disjoint closed sets, the component of a point of the first set is its
component in the first set. -/
theorem connectedComponentIn_union_of_isClosed {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) {x : X} (hx : x ∈ A) :
    connectedComponentIn (A ∪ B) x = connectedComponentIn A x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x subset_union_left)
  have hc : IsPreconnected (connectedComponentIn (A ∪ B) x) := isPreconnected_connectedComponentIn
  have hxc : x ∈ connectedComponentIn (A ∪ B) x := mem_connectedComponentIn (Or.inl hx)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc A B hA hB
      (connectedComponentIn_subset _ _) (by rw [hAB.inter_eq, inter_empty]) with h | h
  · exact hc.subset_connectedComponentIn hxc h
  · exact absurd (h hxc) (disjoint_left.1 hAB hx)

/-- The components of a union of two disjoint closed sets are those of either set. -/
theorem componentsIn_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    componentsIn (A ∪ B) = componentsIn A ∪ componentsIn B := by
  have hB' : ∀ {x}, x ∈ B → connectedComponentIn (A ∪ B) x = connectedComponentIn B x :=
    fun hx => by
      rw [union_comm]
      exact connectedComponentIn_union_of_isClosed hB hA hAB.symm hx
  ext C
  simp only [componentsIn, mem_image, mem_union]
  constructor
  · rintro ⟨x, hx | hx, rfl⟩
    · exact Or.inl ⟨x, hx, (connectedComponentIn_union_of_isClosed hA hB hAB hx).symm⟩
    · exact Or.inr ⟨x, hx, (hB' hx).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨x, Or.inl hx, connectedComponentIn_union_of_isClosed hA hB hAB hx⟩
    · exact ⟨x, Or.inr hx, hB' hx⟩

/-- Components of disjoint sets are different. -/
theorem disjoint_componentsIn {A B : Set X} (hAB : Disjoint A B) :
    Disjoint (componentsIn A) (componentsIn B) := by
  rw [Set.disjoint_left]
  rintro C ⟨x, hx, rfl⟩ ⟨y, -, hxy⟩
  have : x ∈ connectedComponentIn B y := hxy ▸ mem_connectedComponentIn hx
  exact disjoint_left.1 hAB hx (connectedComponentIn_subset _ _ this)

/-- The number of components of a union of two disjoint closed sets is the sum. -/
theorem ncard_componentsIn_union {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hf : (componentsIn (A ∪ B)).Finite) :
    (componentsIn (A ∪ B)).ncard = (componentsIn A).ncard + (componentsIn B).ncard := by
  rw [componentsIn_union hA hB hAB] at hf ⊢
  exact ncard_union_eq (disjoint_componentsIn hAB) (hf.subset subset_union_left)
    (hf.subset subset_union_right)

/-- The components of a finite disjoint union of closed preconnected nonempty sets are the sets
of the family. -/
theorem componentsIn_biUnion {ι : Type*} {s : Finset ι} {P : ι → Set X}
    (hc : ∀ i ∈ s, IsClosed (P i)) (hp : ∀ i ∈ s, IsPreconnected (P i))
    (hn : ∀ i ∈ s, (P i).Nonempty) (hd : (s : Set ι).PairwiseDisjoint P) :
    componentsIn (⋃ i ∈ s, P i) = P '' s := by
  classical
  have key : ∀ i ∈ s, ∀ x ∈ P i, connectedComponentIn (⋃ j ∈ s, P j) x = P i := by
    intro i hi x hx
    have hU : (⋃ j ∈ s, P j) = P i ∪ ⋃ j ∈ s.erase i, P j := by
      conv_lhs => rw [← Finset.insert_erase hi]
      rw [Finset.set_biUnion_insert]
    have hdisj : Disjoint (P i) (⋃ j ∈ s.erase i, P j) := by
      rw [disjoint_iUnion₂_right]
      intro j hj
      exact hd hi (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
    rw [hU, connectedComponentIn_union_of_isClosed (hc i hi)
      (isClosed_biUnion_finset fun j hj => hc j (Finset.mem_of_mem_erase hj)) hdisj hx,
      (hp i hi).connectedComponentIn hx]
  ext C
  simp only [componentsIn, mem_image, mem_iUnion, exists_prop, Finset.mem_coe]
  constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, rfl⟩
    exact ⟨i, hi, (key i hi x hx).symm⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨x, hx⟩ := hn i hi
    exact ⟨x, ⟨i, hi, hx⟩, key i hi x hx⟩

/-- A finite disjoint union of closed preconnected nonempty sets has as many components as sets. -/
theorem ncard_componentsIn_biUnion {ι : Type*} {s : Finset ι} {P : ι → Set X}
    (hc : ∀ i ∈ s, IsClosed (P i)) (hp : ∀ i ∈ s, IsPreconnected (P i))
    (hn : ∀ i ∈ s, (P i).Nonempty) (hd : (s : Set ι).PairwiseDisjoint P) :
    (componentsIn (⋃ i ∈ s, P i)).ncard = s.card := by
  rw [componentsIn_biUnion hc hp hn hd, Set.InjOn.ncard_image, ncard_coe_finset]
  intro i hi j hj hij
  by_contra hne
  obtain ⟨x, hx⟩ := hn i hi
  exact disjoint_left.1 (hd hi hj hne) hx (hij ▸ hx)

end Components

/-! ### Polygons are connected -/

section Polygon

variable {m : ℕ}

theorem mem_pathSet_cons_self (p : Fin m → ℝ) : ∀ l : List (Fin m → ℝ), p ∈ pathSet (p :: l)
  | [] => mem_singleton p
  | q :: l => by
    rw [pathSet_cons_cons]
    exact Or.inl (left_mem_segment ℝ p q)

theorem isPreconnected_pathSet : ∀ l : List (Fin m → ℝ), IsPreconnected (pathSet l)
  | [] => isPreconnected_empty
  | [p] => isPreconnected_singleton
  | p :: q :: l => by
    rw [pathSet_cons_cons]
    exact (convex_segment p q).isPreconnected.union q (right_mem_segment ℝ p q)
      (mem_pathSet_cons_self q l) (isPreconnected_pathSet (q :: l))

theorem isPreconnected_polygonSet : ∀ l : List (Fin m → ℝ), IsPreconnected (polygonSet l)
  | [] => isPreconnected_empty
  | p :: l => isPreconnected_pathSet (p :: (l ++ [p]))

theorem polygonSet_nonempty {l : List (Fin m → ℝ)} (hl : l ≠ []) : (polygonSet l).Nonempty := by
  match l, hl with
  | p :: l, _ => exact ⟨p, mem_pathSet_cons_self p (l ++ [p])⟩

theorem IsSimplePolygon.polygonSet_nonempty {l : List (Fin m → ℝ)} (hl : IsSimplePolygon l) :
    (polygonSet l).Nonempty :=
  FCT.Geometry.polygonSet_nonempty fun h => by
    have := hl.three_le_length
    rw [h] at this
    simp at this

end Polygon

/-! ### Level counts and the height measure -/

section Measure

variable {m : ℕ}

/-- The **level count**: the number of connected components of the slice `S ∩ {ℓ = r}` (`0` if
there are infinitely many). -/
noncomputable def levelCount (S : Set (Fin m → ℝ)) (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ) : ℕ :=
  (componentsIn (S ∩ {x | ℓ x = r})).ncard

/-- The **height measure** of `S` at the levels `R`: the total number of slice components. -/
noncomputable def levelMeasure (S : Set (Fin m → ℝ)) (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (R : Finset ℝ) :
    ℕ :=
  ∑ r ∈ R, levelCount S ℓ r

theorem isClosed_level (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ) : IsClosed {x : Fin m → ℝ | ℓ x = r} :=
  isClosed_eq ℓ.continuous continuous_const

/-- The level count vanishes exactly when the slice is empty (for finitely many components). -/
theorem levelCount_eq_zero_iff {S : Set (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ}
    (hf : (componentsIn (S ∩ {x | ℓ x = r})).Finite) :
    levelCount S ℓ r = 0 ↔ S ∩ {x | ℓ x = r} = ∅ := by
  rw [levelCount, ncard_eq_zero hf, componentsIn_eq_empty_iff]

/-- The height measure vanishes exactly when `S` misses every level (for finitely many slice
components at each level). -/
theorem levelMeasure_eq_zero_iff {S : Set (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {R : Finset ℝ}
    (hf : ∀ r ∈ R, (componentsIn (S ∩ {x | ℓ x = r})).Finite) :
    levelMeasure S ℓ R = 0 ↔ ∀ r ∈ R, S ∩ {x | ℓ x = r} = ∅ := by
  rw [levelMeasure, Finset.sum_eq_zero_iff]
  exact forall₂_congr fun r hr => levelCount_eq_zero_iff (hf r hr)

/-- The slice of a union is the union of the slices. -/
theorem union_inter_level (D₁ D₂ : Set (Fin m → ℝ)) (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ) :
    (D₁ ∪ D₂) ∩ {x | ℓ x = r} = (D₁ ∩ {x | ℓ x = r}) ∪ (D₂ ∩ {x | ℓ x = r}) :=
  union_inter_distrib_right _ _ _

/-- **Splitting the slice.** If two closed sets meet off the level `{ℓ = r}`, the slice
components of their union are those of either set. -/
theorem componentsIn_union_level {D₁ D₂ : Set (Fin m → ℝ)} (h₁ : IsClosed D₁) (h₂ : IsClosed D₂)
    {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ} (hr : D₁ ∩ D₂ ∩ {x | ℓ x = r} = ∅) :
    componentsIn ((D₁ ∪ D₂) ∩ {x | ℓ x = r}) =
      componentsIn (D₁ ∩ {x | ℓ x = r}) ∪ componentsIn (D₂ ∩ {x | ℓ x = r}) := by
  rw [union_inter_level]
  refine componentsIn_union (h₁.inter (isClosed_level ℓ r)) (h₂.inter (isClosed_level ℓ r)) ?_
  rw [Set.disjoint_iff_inter_eq_empty, ← hr]
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq]
  tauto

/-- **Splitting the level count.** -/
theorem levelCount_union {D₁ D₂ : Set (Fin m → ℝ)} (h₁ : IsClosed D₁) (h₂ : IsClosed D₂)
    {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ} (hr : D₁ ∩ D₂ ∩ {x | ℓ x = r} = ∅)
    (hf : (componentsIn ((D₁ ∪ D₂) ∩ {x | ℓ x = r})).Finite) :
    levelCount (D₁ ∪ D₂) ℓ r = levelCount D₁ ℓ r + levelCount D₂ ℓ r := by
  have hd : Disjoint (D₁ ∩ {x | ℓ x = r}) (D₂ ∩ {x | ℓ x = r}) := by
    rw [Set.disjoint_iff_inter_eq_empty, ← hr]
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto
  unfold levelCount
  rw [union_inter_level] at hf ⊢
  exact ncard_componentsIn_union (h₁.inter (isClosed_level ℓ r)) (h₂.inter (isClosed_level ℓ r))
    hd hf

/-- Adding a set contained in another level does not change the slice. -/
theorem union_inter_level_of_subset {D E : Set (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r₀ r : ℝ}
    (hE : E ⊆ {x | ℓ x = r₀}) (hr : r ≠ r₀) :
    (D ∪ E) ∩ {x | ℓ x = r} = D ∩ {x | ℓ x = r} := by
  rw [union_inter_level, union_eq_left]
  rintro x ⟨hxE, hx⟩
  exact absurd ((hx : ℓ x = r).symm.trans (hE hxE)) hr

theorem levelCount_union_of_subset {D E : Set (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r₀ r : ℝ}
    (hE : E ⊆ {x | ℓ x = r₀}) (hr : r ≠ r₀) : levelCount (D ∪ E) ℓ r = levelCount D ℓ r := by
  rw [levelCount, union_inter_level_of_subset hE hr, levelCount]

/-- **Additivity of the measure under compression.** Let `S = D₁ ∪ D₂` with `D₁`, `D₂` closed,
`D₁ ∩ D₂` and `E` in the level `{ℓ = r₀}`, and `r₀ ∉ R`. Then the slice components of `S` at the
levels `R` are shared out between `D₁ ∪ E` and `D₂ ∪ E`. -/
theorem levelMeasure_union_eq_add {S D₁ D₂ E : Set (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ}
    {r₀ : ℝ} {R : Finset ℝ} (hS : D₁ ∪ D₂ = S) (h₁ : IsClosed D₁) (h₂ : IsClosed D₂)
    (hI : D₁ ∩ D₂ ⊆ {x | ℓ x = r₀}) (hE : E ⊆ {x | ℓ x = r₀}) (hR : r₀ ∉ R)
    (hf : ∀ r ∈ R, (componentsIn (S ∩ {x | ℓ x = r})).Finite) :
    levelMeasure S ℓ R = levelMeasure (D₁ ∪ E) ℓ R + levelMeasure (D₂ ∪ E) ℓ R := by
  rw [levelMeasure, levelMeasure, levelMeasure, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr₀ : r ≠ r₀ := fun h => hR (h ▸ hr)
  rw [levelCount_union_of_subset hE hr₀, levelCount_union_of_subset hE hr₀, ← hS]
  refine levelCount_union h₁ h₂ ?_ (hS ▸ hf r hr)
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro h₁₂ hx
  exact hr₀ (hx.symm.trans (hI h₁₂))

/-- The measure at `R` splits off the count at one of its levels. -/
theorem levelMeasure_eq_add_erase {S : Set (Fin m → ℝ)} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r₀ : ℝ}
    {R : Finset ℝ} (h : r₀ ∈ R) :
    levelMeasure S ℓ R = levelCount S ℓ r₀ + levelMeasure S ℓ (R.erase r₀) := by
  rw [levelMeasure, levelMeasure, Finset.add_sum_erase _ _ h]

end Measure

/-! ### Level counts of triangulated spheres -/

section Sphere

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- **Slice components of a triangulated PL sphere** at a level containing no vertex are the slice
polygons: there are finitely many, and the level count is their number. -/
theorem levelCount_eq_card_of_homeomorph (hKf : K.faces.Finite) (h : K.space ≃ₜ diskBoundary 3)
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {r : ℝ} (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    ∃ L : Finset (List (Fin 3 → ℝ)), (∀ l ∈ L, IsSimplePolygon l) ∧
      (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
      ⋃ l ∈ L, polygonSet l = K.space ∩ {x | ℓ x = r} ∧
      componentsIn (K.space ∩ {x | ℓ x = r}) = polygonSet '' L ∧
      levelCount K.space ℓ r = L.card := by
  obtain ⟨L, hLs, hLd, hLU⟩ := exists_slice_polygons_of_homeomorph hKf h ℓ hoff
  have hc : ∀ l ∈ L, IsClosed (polygonSet l) := fun l _ => (isCompact_polygonSet l).isClosed
  have hp : ∀ l ∈ L, IsPreconnected (polygonSet l) := fun l _ => isPreconnected_polygonSet l
  have hn : ∀ l ∈ L, (polygonSet l).Nonempty := fun l hl => (hLs l hl).polygonSet_nonempty
  refine ⟨L, hLs, hLd, hLU, ?_, ?_⟩
  · rw [← hLU]
    exact componentsIn_biUnion hc hp hn hLd
  · rw [levelCount, ← hLU]
    exact ncard_componentsIn_biUnion hc hp hn hLd

/-- A triangulated PL sphere has finitely many slice components at a level with no vertex. -/
theorem finite_componentsIn_of_homeomorph (hKf : K.faces.Finite) (h : K.space ≃ₜ diskBoundary 3)
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {r : ℝ} (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    (componentsIn (K.space ∩ {x | ℓ x = r})).Finite := by
  obtain ⟨L, -, -, -, hc, -⟩ := levelCount_eq_card_of_homeomorph hKf h ℓ hoff
  rw [hc]
  exact L.finite_toSet.image _

/-- A triangulated PL sphere meeting a level with no vertex has at least one slice component
there. -/
theorem one_le_levelCount_of_homeomorph (hKf : K.faces.Finite) (h : K.space ≃ₜ diskBoundary 3)
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {r : ℝ} (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r)
    (hne : (K.space ∩ {x | ℓ x = r}).Nonempty) : 1 ≤ levelCount K.space ℓ r := by
  rw [Nat.one_le_iff_ne_zero, Ne, levelCount_eq_zero_iff
    (finite_componentsIn_of_homeomorph hKf h ℓ hoff)]
  exact hne.ne_empty

/-- **Compression lowers the measure.** Let `K` triangulate a PL sphere, `R` a finite set of
levels containing no vertex, and `r₀ ∈ R` a level meeting `K.space`. The compression along an
innermost slice disk `E` at `r₀` (`exists_compression`) gives PL spheres `D₁ ∪ E`, `D₂ ∪ E`
whose measures at the other levels add up to the measure of `K.space` at those levels, which is
at least one less than its measure at `R`. -/
theorem exists_compression_measure (hKf : K.faces.Finite) (Rh : PLHomeo K.space (diskBoundary 3))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {R : Finset ℝ}
    (hoff : ∀ r ∈ R, ∀ v ∈ K.vertices, ℓ v ≠ r) {r₀ : ℝ} (hr₀ : r₀ ∈ R)
    (hne : (K.space ∩ {x | ℓ x = r₀}).Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ)),
      E ⊆ {x | ℓ x = r₀} ∧ E ∩ K.space = chartRim Ψ ∧ D₁ ∪ D₂ = K.space ∧
        D₁ ∩ D₂ = chartRim Ψ ∧ Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
          Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) ∧
          levelMeasure (D₁ ∪ E) ℓ (R.erase r₀) + levelMeasure (D₂ ∪ E) ℓ (R.erase r₀) =
            levelMeasure K.space ℓ (R.erase r₀) ∧
          levelMeasure K.space ℓ (R.erase r₀) + 1 ≤ levelMeasure K.space ℓ R := by
  obtain ⟨E, Ψ, D₁, D₂, hE, hEK, hU, hI, ⟨S₁⟩, ⟨S₂⟩⟩ :=
    exists_compression hKf Rh hℓ (hoff r₀ hr₀) hne
  -- the two halves are closed: `Dᵢ = (Dᵢ ∪ E) ∩ K.space`
  have hK : IsClosed K.space := (Rh.isCompact (isCompact_diskBoundary 3)).isClosed
  have hcl : ∀ D : Set (Fin 3 → ℝ), D ⊆ K.space → chartRim Ψ ⊆ D →
      Nonempty (PLHomeo (D ∪ E) (diskBoundary 3)) → IsClosed D := by
    rintro D hDK hCD ⟨T⟩
    have hD : D = (D ∪ E) ∩ K.space := by
      refine Subset.antisymm (fun x hx => ⟨Or.inl hx, hDK hx⟩) ?_
      rintro x ⟨hx | hx, hxK⟩
      · exact hx
      · exact hCD (hEK ▸ ⟨hx, hxK⟩)
    rw [hD]
    exact (T.isCompact (isCompact_diskBoundary 3)).isClosed.inter hK
  have h₁ : IsClosed D₁ := hcl D₁ (hU ▸ subset_union_left) (hI ▸ inter_subset_left) ⟨S₁⟩
  have h₂ : IsClosed D₂ := hcl D₂ (hU ▸ subset_union_right) (hI ▸ inter_subset_right) ⟨S₂⟩
  have hIl : D₁ ∩ D₂ ⊆ {x | ℓ x = r₀} := hI ▸ (hEK ▸ inter_subset_left).trans hE
  have hf : ∀ r ∈ R.erase r₀, (componentsIn (K.space ∩ {x | ℓ x = r})).Finite := fun r hr =>
    finite_componentsIn_of_homeomorph hKf Rh.homeo ℓ (hoff r (Finset.mem_of_mem_erase hr))
  refine ⟨E, Ψ, D₁, D₂, hE, hEK, hU, hI, ⟨S₁⟩, ⟨S₂⟩,
    (levelMeasure_union_eq_add hU h₁ h₂ hIl hE (Finset.notMem_erase r₀ R) hf).symm, ?_⟩
  rw [levelMeasure_eq_add_erase hr₀, add_comm]
  exact Nat.add_le_add_right (one_le_levelCount_of_homeomorph hKf Rh.homeo ℓ (hoff r₀ hr₀) hne) _

end Sphere

end FCT.Geometry
