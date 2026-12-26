module

public import FCT.Alexander.PetalCount

/-!
# Relaxed cap families and free compressions at the vertex level

Step S2 of the saddle vertex model of the native Alexander theorem (PLAN §5.2 W3, step 10),
third part. The petal induction of `FCT.Alexander.PetalCount` compresses a thin piece along a planar
disk `E` of the level `ℓ = ℓ p` through the vertex `p`, and `E` stays in both new spheres as a cap
at that level. Repeating the compression meets three problems (W3 brief, session 20a): the vertex
slice of `FCT.Alexander.VertexSliceLocal` is no longer available, the innermost disk may contain an
earlier cap, and two caps through `p` are not disjoint, so `IsCapFamily` cannot hold them. This
file deals with the first and the third, and isolates the second.

* **Relaxed cap families** (`IsPetalCapFamily`): as `IsCapFamily`, but two caps at the height
  `ℓ p` may meet, in at most `p`. Every cap family is one (`IsCapFamily.isPetalCapFamily`), and
  a relaxed family with no cap at the level of `p` is a cap family
  (`IsPetalCapFamily.isCapFamily_of_not_subset`). The thin pieces of `AlexanderThinPieceAt` with
  relaxed caps are `IsPetalThinInput`; the relaxed statement `AlexanderPetalThinAt` implies
  `AlexanderThinPieceAt` (`alexanderThinPieceAt_of_petalThinAt`).
* **Vertex level data** (`IsVertexLevelData S A ℓ p L P`): the slice of `S` at the level of `p`
  is, up to `p`, the set `A` (the caps at that level) together with disjoint simple polygons `L`
  missing `p` and petals `P` through `p` meeting pairwise exactly in `p`, each meeting `A` in at
  most `p`. This is the S1 slice carried along the induction instead of recomputed: for a piece
  without caps at the level of `p` it is S1 (`IsVertexLevelData.of_slice`), and it passes to both
  pieces of a compression. The counts of `FCT.Alexander.PetalCount` are `(L ∪ P).card` and
  `P.card` (`IsVertexLevelData.levelPieceCount_eq`, `IsVertexLevelData.petalCount_eq`).
* **Free compressions** (`exists_petalThin_free_step`): if the planar disk `E` of one of the
  circles meets `S` only in its rim, compressing along `E` gives two relaxed thin pieces with level
  data and smaller count. Caps and circles of `S` go to one side each
  (`subset_or_subset_of_chartInterior`, `chartInterior_inter_eq_empty_of_level`,
  `polygonSet_subset_or_subset`), and `E` meets the old caps at the level of `p` in at most `p`
  (`IsPetalCapFamily.compress_vertexLevel`).
* **The induction** (`exists_isPLBallFilling_of_petalThin`): strong induction on `thinPieceCount`
  reduces every relaxed thin piece with level data to two named Props: the petal-free pieces
  (`PetalThinFreeAt`) and the **blocked** pieces (`PetalThinBlockedAt`), where the planar disk of
  every circle meets `S` in more than its rim. Blocked pieces have a cap at the level of `p`
  (without one, the innermost disk of `FCT.Alexander.PetalCompression` is free).
* **Pieces without caps at the level of `p`** (`alexanderThinOffLevelAt_of_petalThin`): the
  form `AlexanderThinOffLevelAt` of `AlexanderThinPieceAt` with `ℓ p ∉ H`, which is all that the
  reduction of the one-vertex case uses (`FCT.Alexander.ThinOffLevel`), follows from the two Props.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

/-! ### Relaxed cap families -/

/-- **A relaxed cap family**: as `IsCapFamily`, but two caps at the height `ℓ p` of the vertex `p`
may meet, in at most `p`. -/
structure IsPetalCapFamily (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (p : Fin 3 → ℝ)
    (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ))) : Prop where
  finite : 𝓔.Finite
  subset : ∀ E ∈ 𝓔, E ⊆ S
  level : ∀ E ∈ 𝓔, ∃ h ∈ H, E ⊆ {x | ℓ x = h}
  disk : ∀ E ∈ 𝓔, Nonempty (PLHomeo E (closedDisk 2))
  touch : 𝓔.Pairwise fun E E' => Disjoint E E' ∨
    (E ⊆ {x | ℓ x = ℓ p} ∧ E' ⊆ {x | ℓ x = ℓ p} ∧ E ∩ E' ⊆ {p})

variable {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {H : Finset ℝ} {p : Fin 3 → ℝ} {S X : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

/-- A cap family is a relaxed cap family. -/
theorem IsCapFamily.isPetalCapFamily (h : IsCapFamily ℓ H S 𝓔) (p : Fin 3 → ℝ) :
    IsPetalCapFamily ℓ H p S 𝓔 :=
  ⟨h.finite, h.subset, h.level, h.disk, fun _ hE _ hE' hne => Or.inl (h.disjoint hE hE' hne)⟩

namespace IsPetalCapFamily

/-- A relaxed cap family with no cap at the level of `p` is a cap family. -/
theorem isCapFamily_of_not_subset (h : IsPetalCapFamily ℓ H p S 𝓔)
    (hn : ∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p}) : IsCapFamily ℓ H S 𝓔 :=
  ⟨h.finite, h.subset, h.level, h.disk, fun E hE _ hE' hne =>
    (h.touch hE hE' hne).resolve_right fun h' => hn E hE h'.1⟩

theorem mono_heights (h : IsPetalCapFamily ℓ H p S 𝓔) {H' : Finset ℝ} (hH : H ⊆ H') :
    IsPetalCapFamily ℓ H' p S 𝓔 :=
  ⟨h.finite, h.subset, fun E hE => by
    obtain ⟨r, hr, hEr⟩ := h.level E hE
    exact ⟨r, hH hr, hEr⟩, h.disk, h.touch⟩

/-- **Relaxed caps under a compression at the vertex level.** Let `S = D ∪ D'` with
`D ∩ D' = C`, every cap of `S` on one side, and `E` a PL disk in the level of `p` with
`C ⊆ E` and `E ∩ S ⊆ C`, where `C` meets the caps at the level of `p` in at most `p`. Then the caps
in `D` together with `E` form a relaxed cap family of `D ∪ E`, covering its part off `X` if the
caps of `S` cover the part of `S` off `X`. -/
theorem compress_vertexLevel (h : IsPetalCapFamily ℓ H p S 𝓔) (hcov : S ⊆ X ∪ ⋃₀ 𝓔)
    {D D' E C : Set (Fin 3 → ℝ)} (hDD' : D ∪ D' = S) (hI : D ∩ D' = C)
    (Ψ : PLHomeo E (closedDisk 2)) (hE : E ⊆ {x | ℓ x = ℓ p}) (hCE : C ⊆ E) (hES : E ∩ S ⊆ C)
    (hside : ∀ E' ∈ 𝓔, E' ⊆ D ∨ E' ⊆ D')
    (hCcap : ∀ E' ∈ 𝓔, E' ⊆ {x | ℓ x = ℓ p} → C ∩ E' ⊆ {p}) :
    IsPetalCapFamily ℓ (insert (ℓ p) H) p (D ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) ∧
      D ∪ E ⊆ X ∪ ⋃₀ insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D} := by
  classical
  have hEE' : ∀ E' ∈ 𝓔, Disjoint E E' ∨
      (E ⊆ {x | ℓ x = ℓ p} ∧ E' ⊆ {x | ℓ x = ℓ p} ∧ E ∩ E' ⊆ {p}) := by
    intro E' hE'
    obtain ⟨r, -, hE'r⟩ := h.level E' hE'
    by_cases hr : r = ℓ p
    · subst hr
      exact Or.inr ⟨hE, hE'r, fun x ⟨hxE, hxE'⟩ =>
        hCcap E' hE' hE'r ⟨hES ⟨hxE, h.subset E' hE' hxE'⟩, hxE'⟩⟩
    · refine Or.inl (Set.disjoint_left.2 fun x hxE hxE' => hr ?_)
      have h1 : ℓ x = r := hE'r hxE'
      have h2 : ℓ x = ℓ p := hE hxE
      exact h1.symm.trans h2
  have hsymm : ∀ E' ∈ 𝓔, Disjoint E' E ∨
      (E' ⊆ {x | ℓ x = ℓ p} ∧ E ⊆ {x | ℓ x = ℓ p} ∧ E' ∩ E ⊆ {p}) := by
    intro E' hE'
    rcases hEE' E' hE' with hd | ⟨h1, h2, h3⟩
    · exact Or.inl hd.symm
    · exact Or.inr ⟨h2, h1, inter_comm E' E ▸ h3⟩
  refine ⟨⟨(h.finite.subset fun E' (hE' : E' ∈ {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) => hE'.1).insert E, ?_, ?_,
    ?_, ?_⟩, ?_⟩
  · rintro E' (rfl | hE')
    · exact subset_union_right
    · exact hE'.2.trans subset_union_left
  · rintro E' (rfl | hE')
    · exact ⟨ℓ p, Finset.mem_insert_self _ H, hE⟩
    · obtain ⟨s, hs, hE's⟩ := h.level E' hE'.1
      exact ⟨s, Finset.mem_insert_of_mem hs, hE's⟩
  · rintro E' (rfl | hE')
    · exact ⟨Ψ⟩
    · exact h.disk E' hE'.1
  · refine (h.touch.mono fun E' (hE' : E' ∈ {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) => hE'.1).insert
      fun E' hE' _ => ⟨hEE' E' hE'.1, hsymm E' hE'.1⟩
  · rintro x (hx | hx)
    · rcases hcov (hDD' ▸ subset_union_left hx) with hxX | hxC
      · exact Or.inl hxX
      · obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 hxC
        rcases hside E' hE' with hD | hD'
        · exact Or.inr (mem_sUnion.2 ⟨E', Or.inr ⟨hE', hD⟩, hxE'⟩)
        · exact Or.inr (mem_sUnion.2 ⟨E, Or.inl rfl, hCE (hI ▸ ⟨hx, hD' hxE'⟩)⟩)
    · exact Or.inr (mem_sUnion.2 ⟨E, Or.inl rfl, hx⟩)

end IsPetalCapFamily

/-! ### Sides of disks and circles -/

/-- A PL disk covered by two closed sets whose intersection misses the open part of its chart lies
in one of them. -/
theorem subset_or_subset_of_chartInterior {E D D' : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
    (hDc : IsClosed D) (hD'c : IsClosed D') (hsub : E ⊆ D ∪ D')
    (hI : chartInterior Ψ ∩ (D ∩ D') = ∅) : E ⊆ D ∨ E ⊆ D' := by
  have hIE : chartInterior Ψ ⊆ E := fun _ ⟨hx, _⟩ => hx
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_chartInterior Ψ) D D' hDc
      hD'c (hIE.trans hsub) hI with h | h
  · exact Or.inl ((subset_closure_chartInterior Ψ).trans (closure_minimal h hDc))
  · exact Or.inr ((subset_closure_chartInterior Ψ).trans (closure_minimal h hD'c))

/-- **A planar disk and a curve of its plane meeting it in at most one point** `q`, which is not
isolated on the curve: the curve misses the open part of the disk. -/
theorem chartInterior_inter_eq_empty_of_level (hℓ : ℓ ≠ 0) {E C : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) {r : ℝ} (hE : E ⊆ {x | ℓ x = r}) (hC : C ⊆ {x | ℓ x = r})
    {q : Fin 3 → ℝ} (hEC : E ∩ C ⊆ {q}) (hq : q ∈ C → q ∈ closure (C \ {q})) :
    chartInterior Ψ ∩ C = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨⟨hxE, hxb⟩, hxC⟩ => ?_
  have hxq : x = q := hEC ⟨hxE, hxC⟩
  have hxr : x ∉ chartRim Ψ := fun ⟨_, h'⟩ => hxb h'
  obtain ⟨ε, hε, hball⟩ := exists_ball_inter_level_subset hℓ Ψ hE hxE hxr
  subst hxq
  obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 (hq hxC) ε hε
  have hyE : y ∈ E := hball ⟨by rw [Metric.mem_ball, dist_comm]; exact hyx, hC hy.1⟩
  exact hy.2 (hEC ⟨hyE, hy.1⟩)

/-- A point of a simple polygon is in the closure of the rest of the polygon. -/
theorem mem_closure_polygonSet_sdiff {l : List (Fin 3 → ℝ)} (hl : IsSimplePolygon l)
    {q : Fin 3 → ℝ} (hq : q ∈ polygonSet l) : q ∈ closure (polygonSet l \ {q}) := by
  obtain ⟨φ⟩ := hl.nonempty_plHomeo
  exact mem_closure_sdiff_singleton_of_plHomeo φ hq

/-- A simple polygon covered by two closed sets meeting on it in at most one point lies in one of
them. -/
theorem polygonSet_subset_or_subset {l : List (Fin 3 → ℝ)} (hl : IsSimplePolygon l)
    {D D' : Set (Fin 3 → ℝ)} (hDc : IsClosed D) (hD'c : IsClosed D') (hsub : polygonSet l ⊆ D ∪ D')
    {q : Fin 3 → ℝ} (hI : polygonSet l ∩ (D ∩ D') ⊆ {q}) :
    polygonSet l ⊆ D ∨ polygonSet l ⊆ D' := by
  obtain ⟨φ⟩ := hl.nonempty_plHomeo
  have hpre : IsPreconnected (polygonSet l \ {q}) :=
    (φ.isJordanCurve.isPathConnected_sdiff_singleton q).isConnected.isPreconnected
  have hcl : polygonSet l ⊆ closure (polygonSet l \ {q}) := fun x hx => by
    by_cases hxq : x = q
    · subst hxq
      exact mem_closure_sdiff_singleton_of_plHomeo φ hx
    · exact subset_closure ⟨hx, hxq⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre D D' hDc hD'c (sdiff_subset.trans hsub)
      (eq_empty_of_forall_notMem fun x ⟨hx, hxI⟩ => hx.2 (hI ⟨hx.1, hxI⟩)) with h | h
  · exact Or.inl (hcl.trans (closure_minimal h hDc))
  · exact Or.inr (hcl.trans (closure_minimal h hD'c))

/-! ### Vertex level data -/

/-- **Vertex level data.** The slice of `S` at the level of `p` is, up to `p`, the set `A` (the
caps at that level) together with disjoint simple polygons `L` missing `p` and petals `P` through
`p` meeting pairwise exactly in `p`; the circles lie in `S` and meet `A` in at most `p`. -/
structure IsVertexLevelData (S A : Set (Fin 3 → ℝ)) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ)
    (L P : Finset (List (Fin 3 → ℝ))) : Prop where
  polygons : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l
  petals : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l
  pairwiseDisjoint : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet
  disjoint_petals : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l')
  petals_inter : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}
  inter_caps : ∀ l ∈ L ∪ P, polygonSet l ∩ A ⊆ {p}
  subset : ∀ l ∈ L ∪ P, polygonSet l ⊆ S
  slice : insert p (A ∪ ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) =
    insert p (S ∩ {x | ℓ x = ℓ p})

namespace IsVertexLevelData

variable {A : Set (Fin 3 → ℝ)} {L P : Finset (List (Fin 3 → ℝ))}

theorem simple (hD : IsVertexLevelData S A ℓ p L P) : ∀ l ∈ L ∪ P, IsSimplePolygon l :=
  fun l hl => by
    rcases Finset.mem_union.1 hl with h | h
    · exact (hD.polygons l h).1
    · exact (hD.petals l h).1

theorem touch (hD : IsVertexLevelData S A ℓ p L P) :
    ∀ l ∈ L ∪ P, ∀ l' ∈ L ∪ P, l ≠ l' → polygonSet l ∩ polygonSet l' ⊆ {p} :=
  slice_touch hD.pairwiseDisjoint hD.disjoint_petals hD.petals_inter

theorem mem_slice {l : List (Fin 3 → ℝ)} (hl : l ∈ L ∪ P) {x : Fin 3 → ℝ}
    (hx : x ∈ polygonSet l) :
    x ∈ insert p (A ∪ ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) := by
  rcases Finset.mem_union.1 hl with h | h
  · exact Or.inr (Or.inr (Or.inl (mem_iUnion₂.2 ⟨l, h, hx⟩)))
  · exact Or.inr (Or.inr (Or.inr (mem_iUnion₂.2 ⟨l, h, hx⟩)))

/-- The circles lie in the level of `p`. -/
theorem polygonSet_subset_level (hD : IsVertexLevelData S A ℓ p L P) {l : List (Fin 3 → ℝ)}
    (hl : l ∈ L ∪ P) : polygonSet l ⊆ {x | ℓ x = ℓ p} := by
  intro x hx
  have hmem := mem_slice (p := p) (A := A) hl hx
  rw [hD.slice] at hmem
  rcases hmem with h | h
  · show ℓ x = ℓ p
    rw [h]
  · exact h.2

/-- The slice off `p` and off the caps is the union of the punctured circles. -/
theorem vertexLevelRest_eq (hD : IsVertexLevelData S A ℓ p L P) :
    vertexLevelRest S A ℓ p = ⋃ l ∈ L ∪ P, polygonSet l \ {p} := by
  ext x
  constructor
  · rintro ⟨⟨hxS, hxl⟩, hx⟩
    have hxp : x ≠ p := fun h => hx (Or.inl h)
    have hxA : x ∉ A := fun h => hx (Or.inr h)
    have hmem : x ∈ insert p (A ∪ ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) := by
      rw [hD.slice]
      exact Or.inr ⟨hxS, hxl⟩
    rcases hmem with h | h | h | h
    · exact absurd h hxp
    · exact absurd h hxA
    · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨l, Finset.mem_union_left _ hl, hxl', hxp⟩
    · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 h
      exact mem_iUnion₂.2 ⟨l, Finset.mem_union_right _ hl, hxl', hxp⟩
  · intro hx
    obtain ⟨l, hl, hxl, hxp⟩ := mem_iUnion₂.1 hx
    refine ⟨⟨hD.subset l hl hxl, hD.polygonSet_subset_level hl hxl⟩, ?_⟩
    rintro (h | h)
    · exact hxp h
    · exact hxp (hD.inter_caps l hl ⟨hxl, h⟩)

/-- **The level piece count from the level data** is the number of circles. -/
theorem levelPieceCount_eq (hD : IsVertexLevelData S A ℓ p L P) :
    levelPieceCount S A ℓ p = (L ∪ P).card := by
  rw [levelPieceCount, hD.vertexLevelRest_eq, (componentsIn_slice_pieces hD.polygons hD.petals
    hD.pairwiseDisjoint hD.disjoint_petals hD.petals_inter subset_rfl).1]

/-- **The petal count from the level data** is the number of petals. -/
theorem petalCount_eq (hD : IsVertexLevelData S A ℓ p L P) : petalCount S A ℓ p = P.card := by
  classical
  rw [petalCount, hD.vertexLevelRest_eq, (componentsIn_slice_pieces hD.polygons hD.petals
    hD.pairwiseDisjoint hD.disjoint_petals hD.petals_inter subset_rfl).2.2]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]
  exact Or.inr

/-- **The S1 slice is level data** with no caps. -/
theorem of_slice (hL : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l)
    (hP : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLP : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l'))
    (hPP : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p})
    (hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = ℓ p}) :
    IsVertexLevelData S ∅ ℓ p L P := by
  have hpS : p ∈ S ∩ {x | ℓ x = ℓ p} := by
    rw [← hslice]; exact mem_insert _ _
  refine ⟨hL, hP, hLd, hLP, hPP, fun l _ => by rw [inter_empty]; exact empty_subset _,
    fun l hl x hx => ?_, ?_⟩
  · have hmem := mem_slice (p := p) (A := ∅) hl hx
    rw [empty_union, hslice] at hmem
    exact hmem.1
  · rw [empty_union, hslice, insert_eq_of_mem hpS]

end IsVertexLevelData

/-! ### Relaxed thin pieces -/

/-- The hypotheses of `AlexanderThinPieceAt` on one sphere `S` with **relaxed** caps `𝓔`. -/
structure IsPetalThinInput (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) (H : Finset ℝ) (a b c d : ℝ)
    (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ))) : Prop where
  heights : ∀ h ∈ H, h ≠ ℓ p → ∀ v ∈ K₀.vertices, ℓ v ≠ h
  le_a : ℓ p - δ ≤ a
  b_le : b ≤ ℓ p + δ
  a_lt : a < ℓ p
  lt_b : ℓ p < b
  unique : ∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → v = p
  c_lt : c < ℓ p
  lt_d : ℓ p < d
  off : ∀ h ∈ H, h ≠ ℓ p → h ∉ Icc c d
  sphere : Nonempty (PLHomeo S (diskBoundary 3))
  slab : S ⊆ {x | a < ℓ x ∧ ℓ x < b}
  caps : IsPetalCapFamily ℓ H p S 𝓔
  cover : S ⊆ K₀.space ∪ ⋃₀ 𝓔

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {δ : ℝ} {a b c d : ℝ}

theorem IsThinPieceInput.isPetalThinInput (hI : IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔) :
    IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 :=
  ⟨hI.heights, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hI.c_lt, hI.lt_d, hI.off, hI.sphere,
    hI.slab, hI.caps.isPetalCapFamily p, hI.cover⟩

/-- **The relaxed thin-piece statement**: every thin piece with relaxed caps bounds a PL ball. -/
def AlexanderPetalThinAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔, IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 → ∃ B, IsPLBallFilling 3 S B

/-- **The relaxed thin-piece statement implies the thin-piece statement.** -/
theorem alexanderThinPieceAt_of_petalThinAt (h : AlexanderPetalThinAt K₀ ℓ p δ) :
    AlexanderThinPieceAt K₀ ℓ p δ :=
  alexanderThinPieceAt_iff.2 fun H a b c d S 𝓔 hI => h H a b c d S 𝓔 hI.isPetalThinInput

/-- The relaxed thin-piece statement at every vertex, for some radius. -/
def AlexanderPetalThinCase : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, ∃ δ > 0, AlexanderPetalThinAt K₀ ℓ p δ

theorem alexanderThinPieceCase_of_petalThinCase (h : AlexanderPetalThinCase) :
    AlexanderThinPieceCase := by
  intro K₀ hKf hK₀ ℓ hℓ hinj p hpK
  obtain ⟨δ, hδ, hδ'⟩ := h K₀ hKf hK₀ ℓ hℓ hinj p hpK
  exact ⟨δ, hδ, alexanderThinPieceAt_of_petalThinAt hδ'⟩

/-- **The relaxed thin-piece case is equivalent to Alexander's theorem**, hence to the thin-piece
case. -/
theorem alexanderPetalThinCase_iff : AlexanderPetalThinCase ↔ BallFilling 3 :=
  ⟨fun h => ballFilling_three_of_thinPieceCase (alexanderThinPieceCase_of_petalThinCase h),
    fun hB _ _ _ _ _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ _ hI => hB hI.sphere⟩⟩

/-! ### Free compressions -/

/-- **A free compression at the vertex level.** Let `S` be a relaxed thin piece with level data,
and `E` a planar disk of the level of `p` whose rim is one of the circles `l₀` and which meets `S`
only in its rim. Compressing along `E` gives two relaxed thin pieces `D₁ ∪ E`, `D₂ ∪ E` with
level data and smaller `thinPieceCount`, and `S` bounds a ball as soon as both do. -/
theorem exists_petalThin_free_step (hℓ : ℓ ≠ 0) (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    {L P : Finset (List (Fin 3 → ℝ))} (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P)
    {l₀ : List (Fin 3 → ℝ)} (hl₀ : l₀ ∈ L ∪ P) {E : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) (hE : E ⊆ {x | ℓ x = ℓ p}) (hrim : chartRim Ψ = polygonSet l₀)
    (hES : E ∩ S = chartRim Ψ) :
    ∃ (D₁ D₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ)))
      (L₁ P₁ L₂ P₂ : Finset (List (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D₁ ∪ E) 𝓔₁ ∧
      IsVertexLevelData (D₁ ∪ E) (levelCaps 𝓔₁ ℓ p) ℓ p L₁ P₁ ∧
      IsPetalThinInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D₂ ∪ E) 𝓔₂ ∧
      IsVertexLevelData (D₂ ∪ E) (levelCaps 𝓔₂ ℓ p) ℓ p L₂ P₂ ∧
      thinPieceCount (D₁ ∪ E) 𝓔₁ ℓ p < thinPieceCount S 𝓔 ℓ p ∧
      thinPieceCount (D₂ ∪ E) 𝓔₂ ℓ p < thinPieceCount S 𝓔 ℓ p ∧
      ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
        ∃ B, IsPLBallFilling 3 S B) := by
  classical
  obtain ⟨φ⟩ := hI.sphere
  obtain ⟨q, hqS, hqr⟩ := φ.exists_mem_apply_ne hℓ (ℓ p)
  have hqC : q ∉ chartRim Ψ := fun h => hqr (hE (chartRim_subset Ψ h))
  obtain ⟨D₁, D₂, d₁, d₂, hd₁, hd₂, hU, hII, h₁, h₂⟩ := φ.exists_split Ψ hES hqS hqC
  have hc : IsCompression ℓ (ℓ p) S E D₁ D₂ Ψ d₁ d₂ := ⟨hℓ, hE, hES, hd₁, hd₂, hU, hII⟩
  have hCE : chartRim Ψ ⊆ E := chartRim_subset Ψ
  have hCl : chartRim Ψ ⊆ {x | ℓ x = ℓ p} := hCE.trans hE
  have hsimple := hD.simple
  have htouch := hD.touch
  have hpcl : p ∈ chartRim Ψ → p ∈ closure (chartRim Ψ \ {p}) := fun h => by
    rw [hrim] at h ⊢
    exact mem_closure_polygonSet_sdiff (hsimple l₀ hl₀) h
  -- the rim meets the caps at the level of `p` in at most `p`
  have hrimcap : ∀ E' ∈ 𝓔, E' ⊆ {x | ℓ x = ℓ p} → chartRim Ψ ∩ E' ⊆ {p} :=
    fun E' hE' hE'l x ⟨hxC, hxE'⟩ =>
      hD.inter_caps l₀ hl₀ ⟨hrim ▸ hxC, ⟨E', ⟨hE', hE'l⟩, hxE'⟩⟩
  -- every cap lies on one side
  have hcapside : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = S → D ∩ D' = chartRim Ψ → IsClosed D →
      IsClosed D' → ∀ E' ∈ 𝓔, E' ⊆ D ∨ E' ⊆ D' := by
    intro D D' hDD' hDI hDc hD'c E' hE'
    obtain ⟨Ψ'⟩ := hI.caps.disk E' hE'
    refine subset_or_subset_of_chartInterior Ψ' hDc hD'c (hDD' ▸ hI.caps.subset E' hE') ?_
    rw [hDI]
    obtain ⟨r, -, hE'r⟩ := hI.caps.level E' hE'
    by_cases hr : r = ℓ p
    · subst hr
      exact chartInterior_inter_eq_empty_of_level hℓ Ψ' hE'r hCl
        (fun x ⟨hxE', hxC⟩ => hrimcap E' hE' hE'r ⟨hxC, hxE'⟩) hpcl
    · refine eq_empty_of_forall_notMem fun x ⟨⟨hxE', _⟩, hxC⟩ => hr ?_
      have h1 : ℓ x = r := hE'r hxE'
      have h2 : ℓ x = ℓ p := hCl hxC
      exact h1.symm.trans h2
  -- every other circle lies on one side
  have hcircside : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = S → D ∩ D' = chartRim Ψ → IsClosed D →
      IsClosed D' → ∀ l ∈ L ∪ P, l ≠ l₀ → polygonSet l ⊆ D ∨ polygonSet l ⊆ D' := by
    intro D D' hDD' hDI hDc hD'c l hl hll₀
    refine polygonSet_subset_or_subset (hsimple l hl) hDc hD'c (hDD' ▸ hD.subset l hl) (q := p) ?_
    rw [hDI, hrim]
    exact htouch l hl l₀ hl₀ hll₀
  -- the two pieces
  have piece : ∀ D D' : Set (Fin 3 → ℝ), D ∪ D' = S → D ∩ D' = chartRim Ψ → IsClosed D →
      IsClosed D' → Nonempty (PLHomeo (D ∪ E) (diskBoundary 3)) →
      ∃ (𝓔' : Set (Set (Fin 3 → ℝ))) (L' P' : Finset (List (Fin 3 → ℝ))),
        IsPetalThinInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D ∪ E) 𝓔' ∧
        IsVertexLevelData (D ∪ E) (levelCaps 𝓔' ℓ p) ℓ p L' P' ∧ L' ∪ P' ⊆ (L ∪ P).erase l₀ := by
    intro D D' hDD' hDI hDc hD'c hsph
    have hcs := hcapside D D' hDD' hDI hDc hD'c
    have hls := hcircside D D' hDD' hDI hDc hD'c
    obtain ⟨hcap, hcov⟩ := hI.caps.compress_vertexLevel hI.cover hDD' hDI Ψ hE hCE hES.subset hcs
      hrimcap
    have hDS : D ⊆ S := hDD' ▸ subset_union_left
    set L' := (L.erase l₀).filter fun l => polygonSet l ⊆ D with hL'
    set P' := (P.erase l₀).filter fun l => polygonSet l ⊆ D with hP'
    have hmem' : ∀ l ∈ L' ∪ P', l ∈ L ∪ P ∧ l ≠ l₀ ∧ polygonSet l ⊆ D := by
      intro l hl
      rcases Finset.mem_union.1 hl with h | h
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        exact ⟨Finset.mem_union_left _ (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1, h2⟩
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
        exact ⟨Finset.mem_union_right _ (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1,
          h2⟩
    have hL'L : ∀ l ∈ L', l ∈ L := fun l hl =>
      Finset.mem_of_mem_erase (Finset.mem_filter.1 hl).1
    have hP'P : ∀ l ∈ P', l ∈ P := fun l hl =>
      Finset.mem_of_mem_erase (Finset.mem_filter.1 hl).1
    have hEcap : E ∈ insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D} := Or.inl rfl
    refine ⟨insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}, L', P', ⟨fun h hh hhp => hI.heights h
      ((Finset.mem_insert.1 hh).resolve_left hhp) hhp, hI.le_a, hI.b_le, hI.a_lt, hI.lt_b,
      hI.unique, hI.c_lt, hI.lt_d, fun h hh hhp => hI.off h ((Finset.mem_insert.1 hh).resolve_left
      hhp) hhp, hsph, ?_, hcap, hcov⟩, ⟨fun l hl => hD.polygons l (hL'L l hl),
      fun l hl => hD.petals l (hP'P l hl),
      hD.pairwiseDisjoint.subset fun l hl => Finset.mem_coe.2 (hL'L l (Finset.mem_coe.1 hl)),
      fun l hl l' hl' => hD.disjoint_petals l (hL'L l hl) l' (hP'P l' hl'),
      fun l hl l' hl' => hD.petals_inter l (hP'P l hl) l' (hP'P l' hl'), ?_,
      fun l hl => (hmem' l hl).2.2.trans subset_union_left, ?_⟩,
      fun l hl => Finset.mem_erase.2 ⟨(hmem' l hl).2.1, (hmem' l hl).1⟩⟩
    · rintro x (hx | hx)
      · exact hI.slab (hDS hx)
      · have : ℓ x = ℓ p := hE hx
        exact ⟨this ▸ hI.a_lt, this ▸ hI.lt_b⟩
    · -- the circles meet the new caps at the level of `p` in at most `p`
      intro l hl x ⟨hxl, E'', ⟨hE'', hE''l⟩, hxE''⟩
      obtain ⟨hlLP, hll₀, -⟩ := hmem' l hl
      rcases hE'' with rfl | hE''
      · have hxC : x ∈ chartRim Ψ := hES ▸ ⟨hxE'', hD.subset l hlLP hxl⟩
        rw [hrim] at hxC
        exact htouch l hlLP l₀ hl₀ hll₀ ⟨hxl, hxC⟩
      · exact hD.inter_caps l hlLP ⟨hxl, E'', ⟨hE''.1, hE''l⟩, hxE''⟩
    · -- the slice of the new sphere
      ext x
      constructor
      · rintro (rfl | hx)
        · exact Or.inl rfl
        · right
          rcases hx with ⟨E'', ⟨hE'', hE''l⟩, hxE''⟩ | hxL | hxP
          · rcases hE'' with rfl | hE''
            · exact ⟨Or.inr hxE'', hE''l hxE''⟩
            · exact ⟨Or.inl (hE''.2 hxE''), hE''l hxE''⟩
          · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxL
            have := hmem' l (Finset.mem_union_left _ hl)
            exact ⟨Or.inl (this.2.2 hxl), hD.polygonSet_subset_level this.1 hxl⟩
          · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hxP
            have := hmem' l (Finset.mem_union_right _ hl)
            exact ⟨Or.inl (this.2.2 hxl), hD.polygonSet_subset_level this.1 hxl⟩
      · rintro (rfl | ⟨hxDE, hxl⟩)
        · exact Or.inl rfl
        have hinE : x ∈ E → x ∈ insert p (levelCaps (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) ℓ p ∪
            ((⋃ l ∈ L', polygonSet l) ∪ ⋃ l ∈ P', polygonSet l)) :=
          fun hxE => Or.inr (Or.inl ⟨E, ⟨hEcap, hE⟩, hxE⟩)
        rcases hxDE with hxD | hxE
        · have hx : x ∈ insert p (levelCaps 𝓔 ℓ p ∪
              ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) := by
            rw [hD.slice]
            exact Or.inr ⟨hDS hxD, hxl⟩
          rcases hx with h | ⟨E', ⟨hE', hE'l⟩, hxE'⟩ | hxL | hxP
          · exact Or.inl h
          · rcases hcs E' hE' with hE'D | hE'D'
            · exact Or.inr (Or.inl ⟨E', ⟨Or.inr ⟨hE', hE'D⟩, hE'l⟩, hxE'⟩)
            · exact hinE (hCE (hDI ▸ ⟨hxD, hE'D' hxE'⟩))
          · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 hxL
            by_cases hll₀ : l = l₀
            · subst hll₀
              exact hinE (hCE (hrim ▸ hxl'))
            rcases hls l (Finset.mem_union_left _ hl) hll₀ with hlD | hlD'
            · exact Or.inr (Or.inr (Or.inl (mem_iUnion₂.2 ⟨l, Finset.mem_filter.2
                ⟨Finset.mem_erase.2 ⟨hll₀, hl⟩, hlD⟩, hxl'⟩)))
            · exact hinE (hCE (hDI ▸ ⟨hxD, hlD' hxl'⟩))
          · obtain ⟨l, hl, hxl'⟩ := mem_iUnion₂.1 hxP
            by_cases hll₀ : l = l₀
            · subst hll₀
              exact hinE (hCE (hrim ▸ hxl'))
            rcases hls l (Finset.mem_union_right _ hl) hll₀ with hlD | hlD'
            · exact Or.inr (Or.inr (Or.inr (mem_iUnion₂.2 ⟨l, Finset.mem_filter.2
                ⟨Finset.mem_erase.2 ⟨hll₀, hl⟩, hlD⟩, hxl'⟩)))
            · exact hinE (hCE (hDI ▸ ⟨hxD, hlD' hxl'⟩))
        · exact hinE hxE
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨𝓔₁, L₁, P₁, hI₁, hD₁, hsub₁⟩ := piece D₁ D₂ hU hII hD₁c hD₂c h₁
  obtain ⟨𝓔₂, L₂, P₂, hI₂, hD₂, hsub₂⟩ := piece D₂ D₁ (by rw [union_comm]; exact hU)
    (by rw [inter_comm]; exact hII) hD₂c hD₁c h₂
  have hlt : ∀ s ⊆ (L ∪ P).erase l₀, s.card < (L ∪ P).card := fun s hs =>
    (Finset.card_le_card hs).trans_lt (Finset.card_erase_lt_of_mem hl₀)
  refine ⟨D₁, D₂, 𝓔₁, 𝓔₂, L₁, P₁, L₂, P₂, hI₁, hD₁, hI₂, hD₂, ?_, ?_, hc.exists_isPLBallFilling φ⟩
  · rw [thinPieceCount, hD₁.levelPieceCount_eq, thinPieceCount, hD.levelPieceCount_eq]
    exact hlt _ hsub₁
  · rw [thinPieceCount, hD₂.levelPieceCount_eq, thinPieceCount, hD.levelPieceCount_eq]
    exact hlt _ hsub₂

/-! ### The induction with relaxed caps -/

/-- **The petal-free relaxed thin pieces**: the relaxed thin pieces whose slice at the level of
`p`, off `p` and off the caps at that level, has no component accumulating at `p`. -/
def PetalThinFreeAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔, IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0 → ∃ B, IsPLBallFilling 3 S B

/-- **The blocked relaxed thin pieces.** A relaxed thin piece with level data, a petal and a cap at
the level of `p`, in which the planar disk of every circle meets `S` in more than its rim, bounds a
PL ball as soon as every relaxed thin piece with level data and a smaller `thinPieceCount`, in the
same slab `(a, b)` (any cap heights and window), does. -/
def PetalThinBlockedAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P → P.Nonempty →
    (∃ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p}) →
    (∀ l ∈ L ∪ P, ∀ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
      E ⊆ {x | ℓ x = ℓ p} → chartRim Ψ = polygonSet l → E ∩ S ≠ chartRim Ψ) →
    (∀ H' c' d' S' 𝓔' (L' P' : Finset (List (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' →
      IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L' P' →
      thinPieceCount S' 𝓔' ℓ p < thinPieceCount S 𝓔 ℓ p → ∃ B', IsPLBallFilling 3 S' B') →
    ∃ B, IsPLBallFilling 3 S B

/-- **The induction with relaxed caps.** Strong induction on `thinPieceCount`: a relaxed thin
piece with level data either has no petal (`PetalThinFreeAt`), or has a circle whose planar disk
meets it only in its rim (`exists_petalThin_free_step`), or is blocked (`PetalThinBlockedAt`; then
it has a cap at the level of `p`, by the innermost disk of `exists_innermost_vertex_slice_disk`). -/
theorem exists_isPLBallFilling_of_petalThin (hℓ : ℓ ≠ 0) (hfree : PetalThinFreeAt K₀ ℓ p δ)
    (hblock : PetalThinBlockedAt K₀ ℓ p δ) :
    ∀ (H : Finset ℝ) (a b c d : ℝ) (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ)))
      (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
      IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P → ∃ B, IsPLBallFilling 3 S B := by
  suffices h : ∀ n : ℕ, ∀ (H : Finset ℝ) (a b c d : ℝ) (S : Set (Fin 3 → ℝ))
      (𝓔 : Set (Set (Fin 3 → ℝ))) (L P : Finset (List (Fin 3 → ℝ))),
      IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 → IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
      thinPieceCount S 𝓔 ℓ p = n → ∃ B, IsPLBallFilling 3 S B from
    fun H a b c d S 𝓔 L P hI hD => h _ H a b c d S 𝓔 L P hI hD rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H a b c d S 𝓔 L P hI hD hn
    have ih' : ∀ H' a' b' c' d' S' 𝓔' (L' P' : Finset (List (Fin 3 → ℝ))),
        IsPetalThinInput K₀ ℓ p δ H' a' b' c' d' S' 𝓔' →
        IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L' P' →
        thinPieceCount S' 𝓔' ℓ p < thinPieceCount S 𝓔 ℓ p → ∃ B', IsPLBallFilling 3 S' B' :=
      fun H' a' b' c' d' S' 𝓔' L' P' hI' hD' hlt =>
        ih _ (hn ▸ hlt) H' a' b' c' d' S' 𝓔' L' P' hI' hD' rfl
    by_cases hpet : petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0
    · exact hfree H a b c d S 𝓔 hI hpet
    have hP : P.Nonempty := by
      rw [← Finset.card_pos, ← hD.petalCount_eq]
      exact Nat.pos_of_ne_zero hpet
    by_cases hfr : ∃ l ∈ L ∪ P, ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)),
        E ⊆ {x | ℓ x = ℓ p} ∧ chartRim Ψ = polygonSet l ∧ E ∩ S = chartRim Ψ
    · obtain ⟨l₀, hl₀, E, Ψ, hE, hrim, hES⟩ := hfr
      obtain ⟨D₁, D₂, 𝓔₁, 𝓔₂, L₁, P₁, L₂, P₂, hI₁, hD₁, hI₂, hD₂, hlt₁, hlt₂, hball⟩ :=
        exists_petalThin_free_step hℓ hI hD hl₀ Ψ hE hrim hES
      exact hball (ih' _ _ _ _ _ _ _ _ _ hI₁ hD₁ hlt₁) (ih' _ _ _ _ _ _ _ _ _ hI₂ hD₂ hlt₂)
    push Not at hfr
    refine hblock H a b c d S 𝓔 L P hI hD hP ?_ hfr
      fun H' c' d' S' 𝓔' L' P' hI' hD' hlt => ih' H' a b c' d' S' 𝓔' L' P' hI' hD' hlt
    -- without a cap at the level of `p`, the innermost disk is free
    by_contra hno
    push Not at hno
    have hA : levelCaps 𝓔 ℓ p = ∅ := levelCaps_eq_empty hno
    have hslice0 := hD.slice
    rw [hA] at hslice0
    obtain ⟨l, hl⟩ := hP
    have hpS : p ∈ S := hD.subset l (Finset.mem_union_right _ hl) (hD.petals l hl).2
    have hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) =
        S ∩ {x | ℓ x = ℓ p} := by
      rwa [empty_union, insert_eq_of_mem (show p ∈ S ∩ {x | ℓ x = ℓ p} from ⟨hpS, rfl⟩)]
        at hslice0
    obtain ⟨E, Ψ, hE, hES, l₀, hl₀, hrim⟩ := exists_innermost_vertex_slice_disk hℓ rfl hD.polygons
      hD.petals hD.pairwiseDisjoint hD.disjoint_petals hD.petals_inter hslice ⟨l, hl⟩
    exact hfr l₀ hl₀ E Ψ hE hrim hES

/-- The petal-free relaxed thin pieces include the petal-free thin pieces. -/
theorem thinPiecePetalFreeAt_of_petalThinFreeAt (h : PetalThinFreeAt K₀ ℓ p δ) :
    ThinPiecePetalFreeAt K₀ ℓ p δ :=
  fun H a b c d S 𝓔 hI hpet => h H a b c d S 𝓔 hI.isPetalThinInput hpet

/-! ### Thin pieces without caps at the vertex level -/

/-- **The thin pieces without caps at the vertex level**: `AlexanderThinPieceAt` for cap heights
`H` not containing `ℓ p`. This is all that the reduction of the one-vertex case uses
(`FCT.Alexander.ThinOffLevel`). -/
def AlexanderThinOffLevelAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ (H : Finset ℝ), ℓ p ∉ H → (∀ h ∈ H, h ≠ ℓ p → ∀ v ∈ K₀.vertices, ℓ v ≠ h) →
  ∀ (a b c d : ℝ), ℓ p - δ ≤ a → b ≤ ℓ p + δ → a < ℓ p → ℓ p < b →
    (∀ v ∈ K₀.vertices, ℓ v ∈ Ioo a b → v = p) →
    c < ℓ p → ℓ p < d → (∀ h ∈ H, h ≠ ℓ p → h ∉ Icc c d) →
  ∀ (S : Set (Fin 3 → ℝ)), Nonempty (PLHomeo S (diskBoundary 3)) →
    S ⊆ {x | a < ℓ x ∧ ℓ x < b} →
  ∀ (𝓔 : Set (Set (Fin 3 → ℝ))), IsCapFamily ℓ H S 𝓔 → S ⊆ K₀.space ∪ ⋃₀ 𝓔 →
    ∃ B, IsPLBallFilling 3 S B

theorem alexanderThinOffLevelAt_iff :
    AlexanderThinOffLevelAt K₀ ℓ p δ ↔ ∀ H a b c d S 𝓔,
      IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔 → ℓ p ∉ H → ∃ B, IsPLBallFilling 3 S B := by
  constructor
  · intro h H a b c d S 𝓔 hI hpH
    exact h H hpH hI.heights a b c d hI.le_a hI.b_le hI.a_lt hI.lt_b hI.unique hI.c_lt hI.lt_d
      hI.off S hI.sphere hI.slab 𝓔 hI.caps hI.cover
  · intro h H hpH h1 a b c d h2 h3 h4 h5 h6 h7 h8 h9 S h10 h11 𝓔 h12 h13
    exact h H a b c d S 𝓔 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ hpH

theorem alexanderThinOffLevelAt_of_thinPieceAt (h : AlexanderThinPieceAt K₀ ℓ p δ) :
    AlexanderThinOffLevelAt K₀ ℓ p δ :=
  alexanderThinOffLevelAt_iff.2 fun H a b c d S 𝓔 hI _ =>
    alexanderThinPieceAt_iff.1 h H a b c d S 𝓔 hI

/-- **The thin pieces without caps at the vertex level from the two relaxed Props.** If `p ∉ S`
there is no petal. Otherwise S1 (`exists_vertex_slice_polygons_of_capFamily`) gives level data
with no caps, and `exists_isPLBallFilling_of_petalThin` applies. -/
theorem alexanderThinOffLevelAt_of_petalThin (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0) (hpK : p ∈ K₀.vertices)
    (hfree : PetalThinFreeAt K₀ ℓ p δ) (hblock : PetalThinBlockedAt K₀ ℓ p δ) :
    AlexanderThinOffLevelAt K₀ ℓ p δ := by
  rw [alexanderThinOffLevelAt_iff]
  intro H a b c d S 𝓔 hI hpH
  have hcap : ∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p} := fun E hE hEl => by
    obtain ⟨r, hr, hEr⟩ := hI.caps.level E hE
    obtain ⟨Ψ⟩ := hI.caps.disk E hE
    obtain ⟨x, hx, -⟩ := chartInterior_nonempty Ψ
    have h1 : ℓ x = r := hEr hx
    have h2 : ℓ x = ℓ p := hEl hx
    exact hpH ((h1.symm.trans h2) ▸ hr)
  have hA : levelCaps 𝓔 ℓ p = ∅ := levelCaps_eq_empty hcap
  have hI' := hI.isPetalThinInput
  obtain ⟨φ⟩ := hI.sphere
  have hSc : IsClosed S := φ.isPolyhedralSet_of_diskBoundary.2.isClosed
  by_cases hpS : p ∈ S
  swap
  · exact hfree H a b c d S 𝓔 hI' (petalCount_eq_zero_of_notMem hSc _ ℓ hpS)
  have hH : ∀ h ∈ H, h ∉ Icc c d := fun h hh => hI.off h hh fun e => hpH (e ▸ hh)
  have hoff : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ≠ ℓ p := fun v hv hvp hvl =>
    hvp (hI.unique v hv ⟨hvl ▸ hI.a_lt, hvl ▸ hI.lt_b⟩)
  obtain ⟨-, -, -, -, -, L, P, hL, hP, hLd, hLP, hPP, hslice, -⟩ :=
    exists_vertex_slice_polygons_of_capFamily hKf hK₀ ℓ H hH hI.sphere hI.caps hI.cover hpK hpS
      hI.c_lt hI.lt_d hoff
  refine exists_isPLBallFilling_of_petalThin hℓ hfree hblock H a b c d S 𝓔 L P hI' ?_
  rw [hA]
  exact IsVertexLevelData.of_slice hL hP hLd hLP hPP hslice

end FCT.Geometry
