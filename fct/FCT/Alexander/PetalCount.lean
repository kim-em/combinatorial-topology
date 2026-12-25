module

public import FCT.Alexander.PetalCompression
public import FCT.Alexander.ThinPiece

/-!
# The petal count and the petal induction in the thin piece

Step S2 of the saddle vertex model of the native Alexander theorem (PLAN §5.2 W3, step 10),
second part. At the level `ℓ = ℓ p` through the one vertex `p` of a thin piece, the slice of the
sphere `S` is `p`, disjoint simple polygons `L` missing `p`, and *petals* `P`, simple polygons
through `p` meeting pairwise exactly in `p` (`FCT.Alexander.VertexSliceLocal`). The petal
compression (`FCT.Alexander.PetalCompression`) cuts `S` along a planar disk `E` of that level,
leaving `E` as a cap at the level of `p` in both new spheres.

* **Counts without a triangulation.** For a set `A` (the caps at the level of `p`),
  `vertexLevelRest S A ℓ p` is the slice `S ∩ {ℓ = ℓ p}` with `p` and `A` removed.
  `levelPieceCount S A ℓ p` is the number of its connected components and `petalCount S A ℓ p`
  the number of those whose closure contains `p`. For the slice data of S1 they are
  `L.card + P.card` and `P.card` (`levelPieceCount_eq_card`, `petalCount_eq_card`): every polygon
  with `p` removed is a component (a circle minus a point is connected), and its closure contains `p`
  exactly for petals. If `p ∉ S` there are no petals (`petalCount_eq_zero_of_notMem`).
* **The counts drop under a petal compression** (`exists_petal_compression_count`): the two new
  spheres `D₁ ∪ E`, `D₂ ∪ E`, counted off the cap `E`, share out the pieces of `S` other than the
  rim of `E`, so their piece counts add up to `L.card + P.card - 1` and their petal counts to at
  most `P.card`. In particular each piece count drops strictly. The petal count alone need not
  drop on either side when the rim of `E` is one of the polygons of `L`.
* **The thin-piece step** (`exists_thinPiece_petal_step`): a thin piece in the sense of
  `AlexanderThinPieceAt` (`FCT.Alexander.ThinPiece`, bundled as `IsThinPieceInput`) with no cap
  at the level of `p` and with a petal compresses into two thin pieces, each with the cap `E` at the
  level of `p` and a smaller count `thinPieceCount`.
* **The petal induction** (`alexanderThinPieceAt_of_petalFree_of_levelCapStep`): strong induction
  on `thinPieceCount` reduces `AlexanderThinPieceAt` to two named Props, the petal-free thin
  pieces (`ThinPiecePetalFreeAt`) and one compression step for thin pieces that already carry a cap
  at the level of `p` (`ThinPieceLevelCapStepAt`). The second is needed because a later compression
  disk at the level of `p` may contain an earlier cap there (nested petals, or a polygon around the
  rim of an earlier cap), and then it meets the new sphere in more than its rim.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti

namespace FCT.Geometry

/-! ### Components under a closed cover -/

section Components

variable {X : Type*} [TopologicalSpace X]

/-- If a set `Y` is covered by two closed sets `F`, `G` that do not meet on `Y`, the component in
`Y` of a point of `F` is its component in `Y ∩ F`. -/
theorem connectedComponentIn_eq_inter_of_isClosed {Y F G : Set X} (hF : IsClosed F)
    (hG : IsClosed G) (hY : Y ⊆ F ∪ G) (hd : Y ∩ (F ∩ G) = ∅) {x : X} (hx : x ∈ Y)
    (hxF : x ∈ F) : connectedComponentIn Y x = connectedComponentIn (Y ∩ F) x := by
  refine Subset.antisymm ?_ (connectedComponentIn_mono x inter_subset_left)
  have hc : IsPreconnected (connectedComponentIn Y x) := isPreconnected_connectedComponentIn
  have hxc : x ∈ connectedComponentIn Y x := mem_connectedComponentIn hx
  have hsub : connectedComponentIn Y x ⊆ Y := connectedComponentIn_subset _ _
  have hd' : connectedComponentIn Y x ∩ (F ∩ G) = ∅ :=
    eq_empty_of_subset_empty (hd ▸ inter_subset_inter_left _ hsub)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hc F G hF hG (hsub.trans hY) hd' with h | h
  · exact hc.subset_connectedComponentIn hxc (subset_inter hsub h)
  · exact absurd (show x ∈ Y ∩ (F ∩ G) from ⟨hx, hxF, h hxc⟩) (hd ▸ notMem_empty x)

/-- The components of a set covered by two closed sets not meeting on it are those of its two
parts. -/
theorem componentsIn_eq_union_of_isClosed {Y F G : Set X} (hF : IsClosed F) (hG : IsClosed G)
    (hY : Y ⊆ F ∪ G) (hd : Y ∩ (F ∩ G) = ∅) :
    componentsIn Y = componentsIn (Y ∩ F) ∪ componentsIn (Y ∩ G) := by
  have hY' : Y ⊆ G ∪ F := union_comm F G ▸ hY
  have hd' : Y ∩ (G ∩ F) = ∅ := inter_comm F G ▸ hd
  ext C
  constructor
  · rintro ⟨x, hx, rfl⟩
    rcases hY hx with hxF | hxG
    · exact Or.inl ⟨x, ⟨hx, hxF⟩, (connectedComponentIn_eq_inter_of_isClosed hF hG hY hd hx hxF).symm⟩
    · exact Or.inr ⟨x, ⟨hx, hxG⟩,
        (connectedComponentIn_eq_inter_of_isClosed hG hF hY' hd' hx hxG).symm⟩
  · rintro (⟨x, ⟨hx, hxF⟩, rfl⟩ | ⟨x, ⟨hx, hxG⟩, rfl⟩)
    · exact ⟨x, hx, connectedComponentIn_eq_inter_of_isClosed hF hG hY hd hx hxF⟩
    · exact ⟨x, hx, connectedComponentIn_eq_inter_of_isClosed hG hF hY' hd' hx hxG⟩

omit [TopologicalSpace X] in
theorem disjoint_inter_of_inter_inter_eq_empty {Y F G : Set X} (hd : Y ∩ (F ∩ G) = ∅) :
    Disjoint (Y ∩ F) (Y ∩ G) :=
  Set.disjoint_left.2 fun x hxF hxG => (hd ▸ notMem_empty x) ⟨hxF.1, hxF.2, hxG.2⟩

/-- **The components satisfying a property add up** over a closed cover by two sets not meeting
on `Y`. -/
theorem ncard_sep_componentsIn_of_isClosed (q : Set X → Prop) {Y F G : Set X} (hF : IsClosed F)
    (hG : IsClosed G) (hY : Y ⊆ F ∪ G) (hd : Y ∩ (F ∩ G) = ∅) (hf : (componentsIn Y).Finite) :
    {C ∈ componentsIn Y | q C}.ncard =
      {C ∈ componentsIn (Y ∩ F) | q C}.ncard + {C ∈ componentsIn (Y ∩ G) | q C}.ncard := by
  rw [componentsIn_eq_union_of_isClosed hF hG hY hd] at hf ⊢
  rw [show {C | C ∈ componentsIn (Y ∩ F) ∪ componentsIn (Y ∩ G) ∧ q C} =
      {C | C ∈ componentsIn (Y ∩ F) ∧ q C} ∪ {C | C ∈ componentsIn (Y ∩ G) ∧ q C} by
    ext C; simp only [mem_union, mem_ofPred_eq, or_and_right]]
  exact ncard_union_eq ((disjoint_componentsIn (disjoint_inter_of_inter_inter_eq_empty hd)).mono
      (sep_subset _ _) (sep_subset _ _))
    (hf.subset ((sep_subset _ _).trans subset_union_left))
    (hf.subset ((sep_subset _ _).trans subset_union_right))

/-- **The number of components adds up** over a closed cover by two sets not meeting on `Y`. -/
theorem ncard_componentsIn_of_isClosed {Y F G : Set X} (hF : IsClosed F) (hG : IsClosed G)
    (hY : Y ⊆ F ∪ G) (hd : Y ∩ (F ∩ G) = ∅) (hf : (componentsIn Y).Finite) :
    (componentsIn Y).ncard = (componentsIn (Y ∩ F)).ncard + (componentsIn (Y ∩ G)).ncard := by
  rw [componentsIn_eq_union_of_isClosed hF hG hY hd] at hf ⊢
  exact ncard_union_eq (disjoint_componentsIn (disjoint_inter_of_inter_inter_eq_empty hd))
    (hf.subset subset_union_left) (hf.subset subset_union_right)

/-- **Components of a union of relatively closed pieces.** Let `Y` be the union of finitely many
nonempty preconnected sets `Q i = Y ∩ F i`, with `F i` closed and no two of them meeting on `Y`.
Then the components of `Y` are the sets `Q i`, and different indices give different sets. -/
theorem componentsIn_eq_image_of_pieces {ι : Type*} {s : Finset ι} {Q F : ι → Set X} {Y : Set X}
    (hY : Y = ⋃ i ∈ s, Q i) (hF : ∀ i ∈ s, IsClosed (F i)) (hQF : ∀ i ∈ s, Y ∩ F i = Q i)
    (hFF : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Y ∩ (F i ∩ F j) = ∅) (hp : ∀ i ∈ s, IsPreconnected (Q i))
    (hn : ∀ i ∈ s, (Q i).Nonempty) :
    componentsIn Y = Q '' s ∧ InjOn Q s := by
  classical
  have hQsub : ∀ i ∈ s, Q i ⊆ F i := fun i hi => hQF i hi ▸ inter_subset_right
  have key : ∀ i ∈ s, ∀ x ∈ Q i, connectedComponentIn Y x = Q i := by
    intro i hi x hx
    set G := ⋃ j ∈ s.erase i, F j
    have hG : IsClosed G := isClosed_biUnion_finset fun j hj => hF j (Finset.mem_of_mem_erase hj)
    have hcov : Y ⊆ F i ∪ G := by
      intro y hy
      rw [hY] at hy
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hy
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hQsub j hj hyj)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, Finset.mem_erase.2 ⟨hji, hj⟩, hQsub j hj hyj⟩)
    have hd : Y ∩ (F i ∩ G) = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨hyY, hyi, hyG⟩ => ?_
      obtain ⟨j, hj, hyj⟩ := mem_iUnion₂.1 hyG
      have := hFF i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm
      exact (this ▸ notMem_empty y) ⟨hyY, hyi, hyj⟩
    have hxY : x ∈ Y := hY ▸ mem_iUnion₂.2 ⟨i, hi, hx⟩
    rw [connectedComponentIn_eq_inter_of_isClosed (hF i hi) hG hcov hd hxY (hQsub i hi hx),
      hQF i hi, (hp i hi).connectedComponentIn hx]
  refine ⟨?_, fun i hi j hj hij => ?_⟩
  · ext C
    simp only [componentsIn, mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hY] at hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact ⟨i, hi, (key i hi x hxi).symm⟩
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨x, hx⟩ := hn i hi
      exact ⟨x, hY ▸ mem_iUnion₂.2 ⟨i, hi, hx⟩, key i hi x hx⟩
  · by_contra hne
    obtain ⟨x, hx⟩ := hn i (Finset.mem_coe.1 hi)
    have hxj : x ∈ Q j := hij ▸ hx
    have := hFF i hi j hj hne
    exact (this ▸ notMem_empty x)
      ⟨hY ▸ mem_iUnion₂.2 ⟨i, hi, hx⟩, hQsub i hi hx, hQsub j hj hxj⟩

end Components

/-! ### The counts at the level of a vertex -/

/-- The slice of `S` at the level of `p`, with `p` and the set `A` (the caps at that level)
removed. -/
def vertexLevelRest (S A : Set (Fin 3 → ℝ)) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) :
    Set (Fin 3 → ℝ) :=
  (S ∩ {x | ℓ x = ℓ p}) \ insert p A

/-- **The level piece count**: the number of components of the slice of `S` at the level of `p`,
off `p` and off `A`. -/
noncomputable def levelPieceCount (S A : Set (Fin 3 → ℝ)) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (p : Fin 3 → ℝ) : ℕ :=
  (componentsIn (vertexLevelRest S A ℓ p)).ncard

/-- **The petal count**: the number of components of the slice of `S` at the level of `p`, off `p`
and off `A`, whose closure contains `p`. -/
noncomputable def petalCount (S A : Set (Fin 3 → ℝ)) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (p : Fin 3 → ℝ) : ℕ :=
  {C ∈ componentsIn (vertexLevelRest S A ℓ p) | p ∈ closure C}.ncard

/-- A closed set missing `p` has no petals at `p`. -/
theorem petalCount_eq_zero_of_notMem {S : Set (Fin 3 → ℝ)} (hS : IsClosed S) (A : Set (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {p : Fin 3 → ℝ} (hp : p ∉ S) : petalCount S A ℓ p = 0 := by
  have : {C ∈ componentsIn (vertexLevelRest S A ℓ p) | p ∈ closure C} = ∅ := by
    refine eq_empty_of_forall_notMem fun C ⟨⟨x, hx, hC⟩, hpC⟩ => hp ?_
    have hCS : C ⊆ S := hC ▸ (connectedComponentIn_subset _ _).trans
      (sdiff_subset.trans inter_subset_left)
    exact closure_minimal hCS hS hpC
  rw [petalCount, this, ncard_empty]

/-- A point of a PL circle is in the closure of the rest of the circle. -/
theorem mem_closure_sdiff_singleton_of_plHomeo {m : ℕ} {C : Set (Fin m → ℝ)}
    (φ : PLHomeo C (diskBoundary 2)) {p : Fin m → ℝ} (hp : p ∈ C) : p ∈ closure (C \ {p}) := by
  by_contra h
  have hpc := φ.isJordanCurve.isPathConnected_sdiff_singleton p
  obtain ⟨y, hy⟩ := hpc.nonempty
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 φ.isJordanCurve.isConnected.isPreconnected
      {p} (closure (C \ {p})) isClosed_singleton isClosed_closure
      (fun z hz => by
        by_cases hzp : z = p
        · exact Or.inl hzp
        · exact Or.inr (subset_closure ⟨hz, hzp⟩))
      (eq_empty_of_forall_notMem fun z ⟨_, hz, hz'⟩ => h ((mem_singleton_iff.1 hz) ▸ hz')) with
    hs | hs
  · exact hy.2 (hs hy.1)
  · exact h (hs hp)

section Slice

variable {S : Set (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ}
  {L P : Finset (List (Fin 3 → ℝ))}

/-- Distinct slice circles meet at most in `p`. -/
theorem slice_touch (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLP : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l'))
    (hPP : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p}) :
    ∀ l ∈ L ∪ P, ∀ l' ∈ L ∪ P, l ≠ l' → polygonSet l ∩ polygonSet l' ⊆ {p} := by
  intro l hl l' hl' hll' x ⟨hx, hx'⟩
  rcases Finset.mem_union.1 hl with hl | hl <;> rcases Finset.mem_union.1 hl' with hl' | hl'
  · exact absurd hx' (Set.disjoint_left.1 (hLd (Finset.mem_coe.2 hl) (Finset.mem_coe.2 hl') hll')
      hx)
  · exact absurd hx' (Set.disjoint_left.1 (hLP _ hl _ hl') hx)
  · exact absurd hx (Set.disjoint_left.1 (hLP _ hl' _ hl) hx')
  · rw [← hPP _ hl _ hl' hll']; exact ⟨hx, hx'⟩

/-- **The slice pieces are the components.** For any subfamily `s` of the slice circles, the
components of the union of the circles of `s` with `p` removed are these punctured circles. Their
number is `s.card`, and those whose closure contains `p` come from the petals of `s`. -/
theorem componentsIn_slice_pieces
    (hL : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l)
    (hP : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLP : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l'))
    (hPP : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p})
    {s : Finset (List (Fin 3 → ℝ))} (hs : s ⊆ L ∪ P) :
    (componentsIn (⋃ l ∈ s, polygonSet l \ {p})).ncard = s.card ∧
      (componentsIn (⋃ l ∈ s, polygonSet l \ {p})).Finite ∧
      {C ∈ componentsIn (⋃ l ∈ s, polygonSet l \ {p}) | p ∈ closure C}.ncard =
        (s.filter (· ∈ P)).card := by
  classical
  have htouch := slice_touch hLd hLP hPP
  have hsimple : ∀ l ∈ s, IsSimplePolygon l := fun l hl => by
    rcases Finset.mem_union.1 (hs hl) with h | h
    · exact (hL l h).1
    · exact (hP l h).1
  set Y := ⋃ l ∈ s, polygonSet l \ {p}
  have hQF : ∀ l ∈ s, Y ∩ polygonSet l = polygonSet l \ {p} := by
    intro l hl
    refine Subset.antisymm (fun y ⟨hyY, hyl⟩ => ?_) fun y hy => ⟨mem_iUnion₂.2 ⟨l, hl, hy⟩, hy.1⟩
    obtain ⟨j, hj, hyj, hyp⟩ := mem_iUnion₂.1 hyY
    refine ⟨hyl, hyp⟩
  have hFF : ∀ l ∈ s, ∀ j ∈ s, l ≠ j → Y ∩ (polygonSet l ∩ polygonSet j) = ∅ := by
    intro l hl j hj hlj
    refine eq_empty_of_forall_notMem fun y ⟨hyY, hyl, hyj⟩ => ?_
    obtain ⟨k, -, -, hyp⟩ := mem_iUnion₂.1 hyY
    exact hyp (htouch l (hs hl) j (hs hj) hlj ⟨hyl, hyj⟩)
  have hpc : ∀ l ∈ s, IsPathConnected (polygonSet l \ {p}) := fun l hl => by
    obtain ⟨φ⟩ := (hsimple l hl).nonempty_plHomeo
    exact φ.isJordanCurve.isPathConnected_sdiff_singleton p
  obtain ⟨hC, hinj⟩ := componentsIn_eq_image_of_pieces (F := polygonSet) rfl
    (fun l _ => (isCompact_polygonSet l).isClosed) hQF hFF
    (fun l hl => (hpc l hl).isConnected.isPreconnected) (fun l hl => (hpc l hl).nonempty)
  have hcl : ∀ l ∈ s, (p ∈ closure (polygonSet l \ {p}) ↔ l ∈ P) := by
    intro l hl
    constructor
    · intro h
      rcases Finset.mem_union.1 (hs hl) with hlL | hlP
      · exact absurd (closure_minimal sdiff_subset (isCompact_polygonSet l).isClosed h) (hL l hlL).2
      · exact hlP
    · intro hlP
      obtain ⟨φ⟩ := (hsimple l hl).nonempty_plHomeo
      exact mem_closure_sdiff_singleton_of_plHomeo φ (hP l hlP).2
  have hsep : {C ∈ componentsIn Y | p ∈ closure C} =
      (fun l => polygonSet l \ {p}) '' ↑(s.filter (· ∈ P)) := by
    rw [hC]
    ext C
    simp only [mem_image, Finset.coe_filter, mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨⟨l, hl, rfl⟩, h⟩
      exact ⟨l, ⟨hl, (hcl l hl).1 h⟩, rfl⟩
    · rintro ⟨l, ⟨hl, hlP⟩, rfl⟩
      exact ⟨⟨l, hl, rfl⟩, (hcl l hl).2 hlP⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hC, hinj.ncard_image, ncard_coe_finset]
  · rw [hC]; exact (Finset.finite_toSet s).image _
  · rw [hsep, (hinj.mono (by simp [Set.subset_def]; tauto)).ncard_image, ncard_coe_finset]

/-- The slice off `p` is the union of the punctured circles. -/
theorem vertexLevelRest_empty_eq
    (hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = ℓ p}) :
    vertexLevelRest S ∅ ℓ p = ⋃ l ∈ L ∪ P, polygonSet l \ {p} := by
  classical
  rw [vertexLevelRest, ← hslice, insert_empty_eq]
  ext x
  simp only [mem_sdiff, mem_insert_iff, mem_union, mem_iUnion, mem_singleton_iff, Finset.mem_union,
    exists_prop]
  constructor
  · rintro ⟨(h | ⟨l, hl, hx⟩ | ⟨l, hl, hx⟩), hxp⟩
    · exact absurd h hxp
    · exact ⟨l, Or.inl hl, hx, hxp⟩
    · exact ⟨l, Or.inr hl, hx, hxp⟩
  · rintro ⟨l, hl | hl, hx, hxp⟩
    · exact ⟨Or.inr (Or.inl ⟨l, hl, hx⟩), hxp⟩
    · exact ⟨Or.inr (Or.inr ⟨l, hl, hx⟩), hxp⟩

theorem card_union_of_slice (hL : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l)
    (hP : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l) : (L ∪ P).card = L.card + P.card :=
  Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun l hlL hlP => (hL l hlL).2 (hP l hlP).2)

/-- **The level piece count of the slice data** is the number of polygons and petals. -/
theorem levelPieceCount_eq_card (hL : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l)
    (hP : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLP : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l'))
    (hPP : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p})
    (hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = ℓ p}) :
    levelPieceCount S ∅ ℓ p = L.card + P.card := by
  rw [levelPieceCount, vertexLevelRest_empty_eq hslice,
    (componentsIn_slice_pieces hL hP hLd hLP hPP subset_rfl).1, card_union_of_slice hL hP]

/-- **The petal count of the slice data** is the number of petals. -/
theorem petalCount_eq_card (hL : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l)
    (hP : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLP : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l'))
    (hPP : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p})
    (hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = ℓ p}) :
    petalCount S ∅ ℓ p = P.card := by
  classical
  rw [petalCount, vertexLevelRest_empty_eq hslice,
    (componentsIn_slice_pieces hL hP hLd hLP hPP subset_rfl).2.2]
  congr 1
  ext l
  simp only [Finset.mem_filter, Finset.mem_union, and_iff_right_iff_imp]
  exact Or.inr

end Slice

/-! ### The counts under a petal compression -/

/-- A PL sphere of `ℝ³` does not lie in a level. -/
theorem PLHomeo.exists_mem_apply_ne {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (r : ℝ) : ∃ q ∈ S, ℓ q ≠ r := by
  by_contra h
  push Not at h
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ hℓ
  have hT : IsLocallyPlanar (A '' S) :=
    isLocallyPlanar_of_homeomorph_diskBoundary
      ((A.toHomeomorph.image S).symm.trans φ.homeo)
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  refine not_subset_level hT (hSc.image A.continuous) (φ.nonempty_of_diskBoundary_three.image _) r
    ?_
  rintro _ ⟨y, hy, rfl⟩
  show A y 0 = r
  rw [hA, h y hy]

/-- **The counts drop under a petal compression.** In the situation of `exists_petal_compression`
at the level `ℓ = ℓ p`, the piece and petal counts of `S` are `L.card + P.card` and `P.card`, and
the two new spheres `D₁ ∪ E`, `D₂ ∪ E`, counted off the cap `E`, have piece counts adding up to
`L.card + P.card - 1` and petal counts adding up to at most `P.card`. -/
theorem exists_petal_compression_count {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) {p : Fin 3 → ℝ}
    {L P : Finset (List (Fin 3 → ℝ))}
    (hL : ∀ l ∈ L, IsSimplePolygon l ∧ p ∉ polygonSet l)
    (hP : ∀ l ∈ P, IsSimplePolygon l ∧ p ∈ polygonSet l)
    (hLd : (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet)
    (hLP : ∀ l ∈ L, ∀ l' ∈ P, Disjoint (polygonSet l) (polygonSet l'))
    (hPP : ∀ l ∈ P, ∀ l' ∈ P, l ≠ l' → polygonSet l ∩ polygonSet l' = {p})
    (hslice : insert p ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l) = S ∩ {x | ℓ x = ℓ p})
    (hne : P.Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ))
      (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
      IsCompression ℓ (ℓ p) S E D₁ D₂ Ψ d₁ d₂ ∧ (∃ l ∈ L ∪ P, chartRim Ψ = polygonSet l) ∧
        Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
        Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) ∧
        ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
          ∃ B, IsPLBallFilling 3 S B) ∧
        levelPieceCount S ∅ ℓ p = L.card + P.card ∧ petalCount S ∅ ℓ p = P.card ∧
        levelPieceCount (D₁ ∪ E) E ℓ p + levelPieceCount (D₂ ∪ E) E ℓ p + 1 =
          L.card + P.card ∧
        petalCount (D₁ ∪ E) E ℓ p + petalCount (D₂ ∪ E) E ℓ p ≤ P.card := by
  classical
  obtain ⟨q, hqS, hqr⟩ := φ.exists_mem_apply_ne hℓ (ℓ p)
  obtain ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, ⟨l₀, hl₀, hrim⟩, h₁, h₂, hball⟩ :=
    exists_petal_compression φ hℓ rfl hL hP hLd hLP hPP hslice hne hqS hqr
  refine ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, ⟨l₀, hl₀, hrim⟩, h₁, h₂, hball,
    levelPieceCount_eq_card hL hP hLd hLP hPP hslice,
    petalCount_eq_card hL hP hLd hLP hPP hslice, ?_⟩
  have htouch := slice_touch hLd hLP hPP
  set s := (L ∪ P).erase l₀
  have hs : s ⊆ L ∪ P := Finset.erase_subset _ _
  obtain ⟨hcard, hfin, hpet⟩ := componentsIn_slice_pieces hL hP hLd hLP hPP hs
  set Y := ⋃ l ∈ s, polygonSet l \ {p}
  have hrest := vertexLevelRest_empty_eq (S := S) (ℓ := ℓ) hslice
  -- points of the pieces other than the rim are in `S`, off `E`
  have hYS : Y ⊆ S := fun y hy => by
    have : y ∈ vertexLevelRest S ∅ ℓ p := by
      rw [hrest]
      obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 hy
      exact mem_iUnion₂.2 ⟨l, hs hl, hyl⟩
    exact this.1.1
  have hYE : ∀ y ∈ Y, y ∉ E := fun y hy hyE => by
    obtain ⟨l, hl, hyl, hyp⟩ := mem_iUnion₂.1 hy
    have hyrim : y ∈ polygonSet l₀ := hrim ▸ (hc.inter_eq ▸ ⟨hyE, hYS hy⟩ : y ∈ chartRim Ψ)
    exact hyp (htouch l (hs hl) l₀ hl₀ (Finset.ne_of_mem_erase hl) ⟨hyl, hyrim⟩)
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hcov : Y ⊆ D₁ ∪ D₂ := hc.union_eq ▸ hYS
  have hd : Y ∩ (D₁ ∩ D₂) = ∅ := by
    refine eq_empty_of_forall_notMem fun y ⟨hyY, hyI⟩ => hYE y hyY ?_
    rw [hc.disks_inter] at hyI
    exact chartRim_subset Ψ hyI
  -- the rest of each new sphere is the part of `Y` on its side
  have hside : ∀ D : Set (Fin 3 → ℝ), D ⊆ S → vertexLevelRest (D ∪ E) E ℓ p = Y ∩ D := by
    intro D hDS
    ext y
    constructor
    · rintro ⟨⟨hyD | hyE, hyl⟩, hy⟩
      · have hyp : y ≠ p := fun h => hy (Or.inl h)
        have hyE : y ∉ E := fun h => hy (Or.inr h)
        have : y ∈ vertexLevelRest S ∅ ℓ p := ⟨⟨hDS hyD, hyl⟩, by simpa using hyp⟩
        rw [hrest] at this
        obtain ⟨l, hl, hyl', hyp'⟩ := mem_iUnion₂.1 this
        refine ⟨mem_iUnion₂.2 ⟨l, Finset.mem_erase.2 ⟨fun h => hyE ?_, hl⟩, hyl', hyp'⟩, hyD⟩
        rw [h, ← hrim] at hyl'
        exact chartRim_subset Ψ hyl'
      · exact absurd (Or.inr hyE) hy
    · rintro ⟨hyY, hyD⟩
      obtain ⟨l, hl, hyl, hyp⟩ := mem_iUnion₂.1 hyY
      have hyS : y ∈ vertexLevelRest S ∅ ℓ p := by
        rw [hrest]; exact mem_iUnion₂.2 ⟨l, hs hl, hyl, hyp⟩
      refine ⟨⟨Or.inl hyD, hyS.1.2⟩, ?_⟩
      rintro (h | h)
      · exact hyp h
      · exact hYE y hyY h
  have hS₁ : vertexLevelRest (D₁ ∪ E) E ℓ p = Y ∩ D₁ := hside D₁ (hc.union_eq ▸ subset_union_left)
  have hS₂ : vertexLevelRest (D₂ ∪ E) E ℓ p = Y ∩ D₂ :=
    hside D₂ (hc.union_eq ▸ subset_union_right)
  have hsc : s.card + 1 = L.card + P.card := by
    rw [← card_union_of_slice hL hP]; exact Finset.card_erase_add_one hl₀
  refine ⟨?_, ?_⟩
  · rw [levelPieceCount, levelPieceCount, hS₁, hS₂,
      ← ncard_componentsIn_of_isClosed hD₁c hD₂c hcov hd hfin, hcard, hsc]
  · rw [petalCount, petalCount, hS₁, hS₂,
      ← ncard_sep_componentsIn_of_isClosed (fun C => p ∈ closure C) hD₁c hD₂c hcov hd hfin, hpet]
    calc (s.filter (· ∈ P)).card ≤ ((L ∪ P).filter (· ∈ P)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ hs)
      _ ≤ P.card := Finset.card_le_card fun l hl => (Finset.mem_filter.1 hl).2

/-! ### The petal induction in the thin piece -/

/-- The caps of a cap family at the level of `p`. -/
def levelCaps (𝓔 : Set (Set (Fin 3 → ℝ))) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) :
    Set (Fin 3 → ℝ) :=
  ⋃₀ {E | E ∈ 𝓔 ∧ E ⊆ {x | ℓ x = ℓ p}}

/-- **The measure of the petal induction**: the level piece count of `S` at `p`, off the caps at
the level of `p`. -/
noncomputable def thinPieceCount (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ)))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) : ℕ :=
  levelPieceCount S (levelCaps 𝓔 ℓ p) ℓ p

/-- The hypotheses of `AlexanderThinPieceAt` on one sphere `S` with caps `𝓔`. -/
structure IsThinPieceInput (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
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
  caps : IsCapFamily ℓ H S 𝓔
  cover : S ⊆ K₀.space ∪ ⋃₀ 𝓔

theorem alexanderThinPieceAt_iff {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {δ : ℝ} :
    AlexanderThinPieceAt K₀ ℓ p δ ↔ ∀ H a b c d S 𝓔, IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔 →
      ∃ B, IsPLBallFilling 3 S B := by
  constructor
  · intro h H a b c d S 𝓔 hI
    exact h H hI.heights a b c d hI.le_a hI.b_le hI.a_lt hI.lt_b hI.unique hI.c_lt hI.lt_d hI.off
      S hI.sphere hI.slab 𝓔 hI.caps hI.cover
  · intro h H h1 a b c d h2 h3 h4 h5 h6 h7 h8 h9 S h10 h11 𝓔 h12 h13
    exact h H a b c d S 𝓔 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **The petal-free thin pieces**: the thin pieces whose slice at the level of `p`, off `p` and
off the caps at that level, has no component accumulating at `p`. -/
def ThinPiecePetalFreeAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔, IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔 →
    petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0 → ∃ B, IsPLBallFilling 3 S B

/-- **One petal step for thin pieces with a cap at the level of `p`**: such a thin piece with a
petal bounds a ball as soon as every thin piece with a smaller `thinPieceCount` (same slab and
window) does. -/
def ThinPieceLevelCapStepAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔, IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔 →
    (∃ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p}) → petalCount S (levelCaps 𝓔 ℓ p) ℓ p ≠ 0 →
    (∀ H' S' 𝓔', IsThinPieceInput K₀ ℓ p δ H' a b c d S' 𝓔' →
      thinPieceCount S' 𝓔' ℓ p < thinPieceCount S 𝓔 ℓ p → ∃ B', IsPLBallFilling 3 S' B') →
    ∃ B, IsPLBallFilling 3 S B

section ThinStep

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
  {𝓔 : Set (Set (Fin 3 → ℝ))}

theorem levelCaps_eq_empty (h : ∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p}) : levelCaps 𝓔 ℓ p = ∅ := by
  refine sUnion_eq_empty.2 fun E hE => ?_
  exact absurd hE.2 (h E hE.1)

/-- Without caps at the level of `p`, a cap family of a thin piece lives at heights off `[c, d]`. -/
theorem IsCapFamily.erase_of_not_subset (h𝓔 : IsCapFamily ℓ H S 𝓔)
    (h : ∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p}) : IsCapFamily ℓ (H.erase (ℓ p)) S 𝓔 := by
  refine ⟨h𝓔.finite, h𝓔.subset, fun E hE => ?_, h𝓔.disk, h𝓔.disjoint⟩
  obtain ⟨r, hr, hEr⟩ := h𝓔.level E hE
  refine ⟨r, Finset.mem_erase.2 ⟨fun hrp => h E hE ?_, hr⟩, hEr⟩
  exact hrp ▸ hEr

/-- **The thin-piece petal step.** A thin piece with no cap at the level of `p`, with `p` a vertex
of `K₀` and with a petal at `p`, compresses along a planar disk `E` of the level of `p` into two
thin pieces with the cap `E` at that level, each with a smaller `thinPieceCount`, and `S` bounds a
ball as soon as both do. -/
theorem exists_thinPiece_petal_step (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0) (hpK : p ∈ K₀.vertices)
    (hI : IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔) (hcap : ∀ E ∈ 𝓔, ¬ E ⊆ {x | ℓ x = ℓ p})
    (hpet : petalCount S (levelCaps 𝓔 ℓ p) ℓ p ≠ 0) :
    ∃ (E D₁ D₂ : Set (Fin 3 → ℝ)) (𝓔₁ 𝓔₂ : Set (Set (Fin 3 → ℝ))),
      E ∈ 𝓔₁ ∧ E ∈ 𝓔₂ ∧ E ⊆ {x | ℓ x = ℓ p} ∧
      IsThinPieceInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D₁ ∪ E) 𝓔₁ ∧
      IsThinPieceInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D₂ ∪ E) 𝓔₂ ∧
      thinPieceCount (D₁ ∪ E) 𝓔₁ ℓ p < thinPieceCount S 𝓔 ℓ p ∧
      thinPieceCount (D₂ ∪ E) 𝓔₂ ℓ p < thinPieceCount S 𝓔 ℓ p ∧
      thinPieceCount (D₁ ∪ E) 𝓔₁ ℓ p + thinPieceCount (D₂ ∪ E) 𝓔₂ ℓ p + 1 =
        thinPieceCount S 𝓔 ℓ p ∧
      petalCount (D₁ ∪ E) (levelCaps 𝓔₁ ℓ p) ℓ p + petalCount (D₂ ∪ E) (levelCaps 𝓔₂ ℓ p) ℓ p ≤
        petalCount S (levelCaps 𝓔 ℓ p) ℓ p ∧
      ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
        ∃ B, IsPLBallFilling 3 S B) := by
  classical
  obtain ⟨φ⟩ := hI.sphere
  rw [levelCaps_eq_empty hcap] at hpet
  have hSc : IsClosed S := φ.isPolyhedralSet_of_diskBoundary.2.isClosed
  have hpS : p ∈ S := by
    by_contra hpS
    exact hpet (petalCount_eq_zero_of_notMem hSc ∅ ℓ hpS)
  have h𝓔' := hI.caps.erase_of_not_subset hcap
  have hH' : ∀ h ∈ H.erase (ℓ p), h ∉ Icc c d := fun h hh =>
    hI.off h (Finset.mem_of_mem_erase hh) (Finset.ne_of_mem_erase hh)
  have hoff : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ≠ ℓ p := fun v hv hvp hvl =>
    hvp (hI.unique v hv ⟨hvl ▸ hI.a_lt, hvl ▸ hI.lt_b⟩)
  obtain ⟨-, -, -, -, -, L, P, hL, hP, hLd, hLP, hPP, hslice, -⟩ :=
    exists_vertex_slice_polygons_of_capFamily hKf hK₀ ℓ (H.erase (ℓ p)) hH' hI.sphere h𝓔'
      hI.cover hpK hpS hI.c_lt hI.lt_d hoff
  have hne : P.Nonempty := by
    rw [← Finset.card_pos, ← petalCount_eq_card hL hP hLd hLP hPP hslice]
    exact Nat.pos_of_ne_zero hpet
  obtain ⟨E, Ψ, D₁, D₂, d₁, d₂, hc, -, ⟨φ₁⟩, ⟨φ₂⟩, hball, hpc, hpp, hpc', hpp'⟩ :=
    exists_petal_compression_count φ hℓ hL hP hLd hLP hPP hslice hne
  have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hDI : D₁ ∩ D₂ ⊆ {x | ℓ x = ℓ p} := by
    rw [hc.disks_inter]; exact (chartRim_subset Ψ).trans hc.level
  have hr : ℓ p ∉ H.erase (ℓ p) := Finset.notMem_erase _ _
  obtain ⟨hcap₁, hcov₁⟩ :=
    h𝓔'.compress hI.cover hr hc.union_eq hDI hD₁c hD₂c Ψ hc.level
  obtain ⟨hcap₂, hcov₂⟩ :=
    h𝓔'.compress hI.cover hr ((union_comm D₂ D₁).trans hc.union_eq) (inter_comm D₂ D₁ ▸ hDI)
      hD₂c hD₁c Ψ hc.level
  have hHsub : insert (ℓ p) (H.erase (ℓ p)) ⊆ insert (ℓ p) H :=
    Finset.insert_subset_insert _ (Finset.erase_subset _ _)
  -- the caps at the level of `p` of a new family are just `E`
  have hlev : ∀ D : Set (Fin 3 → ℝ),
      levelCaps (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) ℓ p = E := by
    intro D
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨E, ⟨Or.inl rfl, hc.level⟩, hx⟩
    obtain ⟨E', ⟨hE' | hE', hE'l⟩, hxE'⟩ := hx
    · exact hE' ▸ hxE'
    · exact absurd hE'l (hcap E' hE'.1)
  have hSD : ∀ D : Set (Fin 3 → ℝ), D ⊆ S → D ∪ E ⊆ {x | a < ℓ x ∧ ℓ x < b} := by
    intro D hDS x hx
    rcases hx with hx | hx
    · exact hI.slab (hDS hx)
    · have : ℓ x = ℓ p := hc.level hx
      exact ⟨this ▸ hI.a_lt, this ▸ hI.lt_b⟩
  have hinput : ∀ D : Set (Fin 3 → ℝ), D ⊆ S → Nonempty (PLHomeo (D ∪ E) (diskBoundary 3)) →
      IsCapFamily ℓ (insert (ℓ p) (H.erase (ℓ p))) (D ∪ E) (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) →
      D ∪ E ⊆ K₀.space ∪ ⋃₀ insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D} →
      IsThinPieceInput K₀ ℓ p δ (insert (ℓ p) H) a b c d (D ∪ E)
        (insert E {E' | E' ∈ 𝓔 ∧ E' ⊆ D}) := by
    intro D hDS hsph hcapD hcovD
    refine ⟨fun h hh hhp => hI.heights h ((Finset.mem_insert.1 hh).resolve_left hhp) hhp,
      hI.le_a, hI.b_le, hI.a_lt, hI.lt_b, hI.unique, hI.c_lt, hI.lt_d,
      fun h hh hhp => hI.off h ((Finset.mem_insert.1 hh).resolve_left hhp) hhp, hsph, hSD D hDS,
      hcapD.mono_heights hHsub, hcovD⟩
  have hD₁S : D₁ ⊆ S := hc.union_eq ▸ subset_union_left
  have hD₂S : D₂ ⊆ S := hc.union_eq ▸ subset_union_right
  have hcount : thinPieceCount S 𝓔 ℓ p = L.card + P.card := by
    rw [thinPieceCount, levelCaps_eq_empty hcap, hpc]
  have hpcount : petalCount S (levelCaps 𝓔 ℓ p) ℓ p = P.card := by
    rw [levelCaps_eq_empty hcap, hpp]
  refine ⟨E, D₁, D₂, _, _, Or.inl rfl, Or.inl rfl, hc.level,
    hinput D₁ hD₁S ⟨φ₁⟩ hcap₁ hcov₁, hinput D₂ hD₂S ⟨φ₂⟩ hcap₂ hcov₂, ?_, ?_, ?_, ?_, hball⟩
  · rw [hcount, thinPieceCount, hlev]; omega
  · rw [hcount, thinPieceCount, hlev]; omega
  · rw [hcount, thinPieceCount, thinPieceCount, hlev, hlev]; exact hpc'
  · rw [hpcount, hlev, hlev]; exact hpp'

/-- **The petal induction.** Strong induction on `thinPieceCount` reduces `AlexanderThinPieceAt`
to the petal-free thin pieces and one compression step for thin pieces that already have a cap at
the level of `p`: a thin piece without such caps and with a petal is compressed by
`exists_thinPiece_petal_step` into thin pieces of smaller count. -/
theorem alexanderThinPieceAt_of_petalFree_of_levelCapStep (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0) (hpK : p ∈ K₀.vertices)
    (hfree : ThinPiecePetalFreeAt K₀ ℓ p δ) (hstep : ThinPieceLevelCapStepAt K₀ ℓ p δ) :
    AlexanderThinPieceAt K₀ ℓ p δ := by
  rw [alexanderThinPieceAt_iff]
  intro H a b c d
  suffices h : ∀ n : ℕ, ∀ H S 𝓔, IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔 →
      thinPieceCount S 𝓔 ℓ p = n → ∃ B, IsPLBallFilling 3 S B from
    fun S 𝓔 hI => h _ H S 𝓔 hI rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H S 𝓔 hI hn
    have ih' : ∀ H' S' 𝓔', IsThinPieceInput K₀ ℓ p δ H' a b c d S' 𝓔' →
        thinPieceCount S' 𝓔' ℓ p < thinPieceCount S 𝓔 ℓ p → ∃ B', IsPLBallFilling 3 S' B' :=
      fun H' S' 𝓔' hI' hlt => ih _ (hn ▸ hlt) H' S' 𝓔' hI' rfl
    by_cases hpet : petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0
    · exact hfree H a b c d S 𝓔 hI hpet
    by_cases hcap : ∃ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p}
    · exact hstep H a b c d S 𝓔 hI hcap hpet ih'
    push Not at hcap
    obtain ⟨E, D₁, D₂, 𝓔₁, 𝓔₂, -, -, -, hI₁, hI₂, hlt₁, hlt₂, -, -, hball⟩ :=
      exists_thinPiece_petal_step hKf hK₀ hℓ hpK hI hcap hpet
    exact hball (ih' _ _ _ hI₁ hlt₁) (ih' _ _ _ hI₂ hlt₂)

end ThinStep

/-- **The target left by the petal induction**: around every vertex, for some radius, the
petal-free thin pieces bound balls and the petal step holds for thin pieces with a cap at the
level of the vertex. -/
def AlexanderPetalReduction : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, ∃ δ > 0, ThinPiecePetalFreeAt K₀ ℓ p δ ∧ ThinPieceLevelCapStepAt K₀ ℓ p δ

/-- **The thin-piece case from the petal reduction.** -/
theorem alexanderThinPieceCase_of_petalReduction (h : AlexanderPetalReduction) :
    AlexanderThinPieceCase := by
  intro K₀ hKf hK₀ ℓ hℓ hinj p hpK
  obtain ⟨δ, hδ, hfree, hstep⟩ := h K₀ hKf hK₀ ℓ hℓ hinj p hpK
  exact ⟨δ, hδ, alexanderThinPieceAt_of_petalFree_of_levelCapStep hKf hK₀ hℓ hpK hfree hstep⟩

/-- **Alexander's theorem from the petal reduction.** -/
theorem ballFilling_three_of_petalReduction (h : AlexanderPetalReduction) : BallFilling 3 :=
  ballFilling_three_of_thinPieceCase (alexanderThinPieceCase_of_petalReduction h)

/-- The petal reduction holds (it is implied by Alexander's theorem). -/
theorem alexanderPetalReduction_iff : AlexanderPetalReduction ↔ BallFilling 3 := by
  refine ⟨ballFilling_three_of_petalReduction, fun hB K₀ _ _ ℓ _ _ p _ => ⟨1, one_pos, ?_, ?_⟩⟩
  · exact fun _ _ _ _ _ S _ hI _ => hB hI.sphere
  · exact fun _ _ _ _ _ S _ hI _ _ _ => hB hI.sphere

end FCT.Geometry
