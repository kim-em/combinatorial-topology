module

public import FCT.Alexander.ExtremalPiece
public import FCT.Alexander.PetalCount

/-!
# The thin piece at a saddle vertex: the bridge and the components off the vertex

Part of the base case of the height induction of the native Alexander theorem (PLAN §5.2 W3,
step 10; Hatcher, *Notes on Basic 3-Manifold Topology*, proof of Theorem 1.1). Two lines of work
meet here. The thin piece at a vertex `p` (`AlexanderThinPieceAt`, `FCT.Alexander.ThinPiece`) was
discharged at local extrema (`FCT.Alexander.ExtremalPiece`), which leaves the saddle vertices
(`AlexanderSaddlePieceCase`), and it was reduced by the petal induction
(`FCT.Alexander.PetalCount`) to the petal-free thin pieces (`ThinPiecePetalFreeAt`) and one step for
thin pieces with a cap at the level of `p` (`ThinPieceLevelCapStepAt`).

* **The bridge** (`AlexanderSaddlePetalReduction`, `alexanderSaddlePieceCase_of_saddlePetalReduction`,
  `ballFilling_three_of_saddlePetalReduction`): both Props are monotone in the radius
  (`ThinPiecePetalFreeAt.mono`, `ThinPieceLevelCapStepAt.mono`), so Alexander's theorem follows
  from the two Props at the saddle vertices, each for its own radius.
* **The components of the slab off the vertex are stacks** (`offComplex`,
  `exists_stack_of_slab_offComplex`). Let `p` be the only vertex of `K` with height in `[a, b]`,
  and `N` the component of `p` in the slab part `|K| ∩ {a ≤ ℓ ≤ b}` (`vertexComponent`). The faces
  of `K` missing `N` form a subcomplex whose slab part is the rest of the slab, and which satisfies
  the edge condition `IsSurfaceEdgeAt` wherever `K` does (`isSurfaceEdgeAt_offComplex`), so every
  other component of the slab is a stack (`exists_stack_of_slab_of_edge`).
* **A thin piece with a point off the caps and off `N` bounds a ball**
  (`exists_isPLBallFilling_of_notMem_vertexComponent`): the stack through that point, followed up
  and down by the tube argument (`IsLevelFamily`), ends in two caps, and the capped stack is `S`.
* **The core of the saddle case** (`ThinPieceCoreAt`): the petal-free thin pieces that meet the
  level of `p` and lie in `N ∪ ⋃ 𝓔`. It gives `ThinPiecePetalFreeAt` for some radius
  (`exists_thinPiecePetalFreeAt_of_core`; the pieces missing the level are vertex-free), and with
  the level-cap step Alexander's theorem (`AlexanderSaddleCoreReduction`,
  `ballFilling_three_of_saddleCoreReduction`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

/-! ### Monotonicity in the radius and the bridge -/

section Bridge

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ δ' : ℝ}

/-- A thin-piece input for a radius is one for every larger radius. -/
theorem IsThinPieceInput.mono {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hI : IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔) (h : δ ≤ δ') :
    IsThinPieceInput K₀ ℓ p δ' H a b c d S 𝓔 :=
  { hI with le_a := by linarith [hI.le_a], b_le := by linarith [hI.b_le] }

/-- With the slab fixed, the radius of a thin-piece input can be changed to any radius whose
window contains the slab. -/
theorem IsThinPieceInput.of_slab {H H' : Finset ℝ} {a b c d : ℝ} {S S' : Set (Fin 3 → ℝ)}
    {𝓔 𝓔' : Set (Set (Fin 3 → ℝ))} (hI : IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔)
    (hI' : IsThinPieceInput K₀ ℓ p δ' H' a b c d S' 𝓔') :
    IsThinPieceInput K₀ ℓ p δ H' a b c d S' 𝓔' :=
  { hI' with le_a := hI.le_a, b_le := hI.b_le }

/-- The petal-free thin pieces for a radius include those for any smaller radius. -/
theorem ThinPiecePetalFreeAt.mono (hf : ThinPiecePetalFreeAt K₀ ℓ p δ) (h : δ' ≤ δ) :
    ThinPiecePetalFreeAt K₀ ℓ p δ' :=
  fun H a b c d S 𝓔 hI hpet => hf H a b c d S 𝓔 (hI.mono h) hpet

/-- The level-cap step for a radius gives it for any smaller radius: the inductive hypothesis
only concerns the fixed slab. -/
theorem ThinPieceLevelCapStepAt.mono (hs : ThinPieceLevelCapStepAt K₀ ℓ p δ) (h : δ' ≤ δ) :
    ThinPieceLevelCapStepAt K₀ ℓ p δ' :=
  fun H a b c d S 𝓔 hI hcap hpet ih => hs H a b c d S 𝓔 (hI.mono h) hcap hpet
    fun H' S' 𝓔' hI' hlt => ih H' S' 𝓔' (hI.of_slab hI') hlt

/-- From the two Props of the petal induction, each for its own radius, to the thin piece. -/
theorem exists_alexanderThinPieceAt_of_petalFree_of_levelCapStep (hKf : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) (hℓ : ℓ ≠ 0) (hpK : p ∈ K₀.vertices)
    (hfree : ∃ δ > 0, ThinPiecePetalFreeAt K₀ ℓ p δ)
    (hstep : ∃ δ > 0, ThinPieceLevelCapStepAt K₀ ℓ p δ) :
    ∃ δ > 0, AlexanderThinPieceAt K₀ ℓ p δ := by
  obtain ⟨δ₁, hδ₁, hf⟩ := hfree
  obtain ⟨δ₂, hδ₂, hs⟩ := hstep
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, alexanderThinPieceAt_of_petalFree_of_levelCapStep hKf hK₀ hℓ
    hpK (hf.mono (min_le_left _ _)) (hs.mono (min_le_right _ _))⟩

end Bridge

/-- **The petal reduction at the saddle vertices**: at every vertex with a neighbour below and a
neighbour above, the petal-free thin pieces bound balls for some radius, and the level-cap step
holds for some radius. -/
def AlexanderSaddlePetalReduction : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
      (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
      (∃ δ > 0, ThinPiecePetalFreeAt K₀ ℓ p δ) ∧ ∃ δ > 0, ThinPieceLevelCapStepAt K₀ ℓ p δ

/-- **The bridge**: the petal reduction at the saddle vertices gives the saddle-piece case. -/
theorem alexanderSaddlePieceCase_of_saddlePetalReduction (h : AlexanderSaddlePetalReduction) :
    AlexanderSaddlePieceCase := by
  intro K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
  obtain ⟨hfree, hstep⟩ := h K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
  exact exists_alexanderThinPieceAt_of_petalFree_of_levelCapStep hKf hK₀ hℓ hp hfree hstep

/-- **Alexander's theorem from the petal reduction at the saddle vertices.** -/
theorem ballFilling_three_of_saddlePetalReduction (h : AlexanderSaddlePetalReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddlePieceCase (alexanderSaddlePieceCase_of_saddlePetalReduction h)

/-- The petal reduction at the saddle vertices is equivalent to Alexander's theorem. -/
theorem alexanderSaddlePetalReduction_iff : AlexanderSaddlePetalReduction ↔ BallFilling 3 := by
  refine ⟨ballFilling_three_of_saddlePetalReduction, fun hB K₀ hKf hK₀ ℓ hℓ hinj p hp _ _ => ?_⟩
  obtain ⟨δ, hδ, hf, hs⟩ := alexanderPetalReduction_iff.2 hB K₀ hKf hK₀ ℓ hℓ hinj p hp
  exact ⟨⟨δ, hδ, hf⟩, ⟨δ, hδ, hs⟩⟩

/-! ### The faces off the component of the vertex -/

section Off

variable {m : ℕ}

/-- The subcomplex of the faces of `K` whose convex hulls miss the set `N`. -/
def offComplex (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (N : Set (Fin m → ℝ)) :
    Geometry.SimplicialComplex ℝ (Fin m → ℝ) where
  faces := {s | s ∈ K.faces ∧ Disjoint (convexHull ℝ (s : Set (Fin m → ℝ))) N}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hN⟩
    exact ⟨K.nonempty_of_mem_faces hs, fun u hus hu =>
      ⟨K.down_closed hs hus hu, hN.mono_left (convexHull_mono (Finset.coe_subset.2 hus))⟩⟩
  indep hs := K.indep hs.1
  inter_subset_convexHull hs ht := K.inter_subset_convexHull hs.1 ht.1

variable {K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)} {N : Set (Fin m → ℝ)}

theorem mem_offComplex_faces {s : Finset (Fin m → ℝ)} :
    s ∈ (offComplex K N).faces ↔ s ∈ K.faces ∧ Disjoint (convexHull ℝ (s : Set (Fin m → ℝ))) N :=
  Iff.rfl

theorem finite_offComplex_faces (hKf : K.faces.Finite) : (offComplex K N).faces.Finite :=
  hKf.subset fun _ hs => hs.1

theorem space_offComplex_subset : (offComplex K N).space ⊆ K.space := by
  intro x hx
  rw [Geometry.SimplicialComplex.mem_space_iff] at hx ⊢
  obtain ⟨σ, hσ, hxσ⟩ := hx
  exact ⟨σ, hσ.1, hxσ⟩

/-- The component of a vertex `p` in the slab part `|K| ∩ {a ≤ ℓ ≤ b}`. -/
noncomputable def vertexComponent (K : Geometry.SimplicialComplex ℝ (Fin m → ℝ)) (ℓ : (Fin m → ℝ) →L[ℝ] ℝ)
    (p : Fin m → ℝ) (a b : ℝ) : Set (Fin m → ℝ) :=
  connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc a b}) p

variable {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {p : Fin m → ℝ} {a b : ℝ}

/-- **A face through a point of the slab off the component of `p` misses that component**: its
slab part is convex, so it lies in the component of the point. -/
theorem disjoint_convexHull_vertexComponent {σ : Finset (Fin m → ℝ)} (hσ : σ ∈ K.faces)
    {y : Fin m → ℝ} (hyσ : y ∈ convexHull ℝ (σ : Set (Fin m → ℝ))) (hy : ℓ y ∈ Icc a b)
    (hyN : y ∉ vertexComponent K ℓ p a b) :
    Disjoint (convexHull ℝ (σ : Set (Fin m → ℝ))) (vertexComponent K ℓ p a b) := by
  rw [Set.disjoint_left]
  intro z hzσ hzN
  set F := K.space ∩ {y | ℓ y ∈ Icc a b}
  have hzF : z ∈ F := connectedComponentIn_subset _ _ hzN
  have hconv : Convex ℝ {y : Fin m → ℝ | ℓ y ∈ Icc a b} :=
    (convex_Icc a b).linear_preimage ℓ.toLinearMap
  have hseg : segment ℝ y z ⊆ F := by
    intro w hw
    refine ⟨Geometry.SimplicialComplex.mem_space_iff.2
      ⟨σ, hσ, (convex_convexHull ℝ _).segment_subset hyσ hzσ hw⟩, ?_⟩
    exact hconv.segment_subset hy hzF.2 hw
  have hyz : segment ℝ y z ⊆ connectedComponentIn F y :=
    (convex_segment y z).isPreconnected.subset_connectedComponentIn (left_mem_segment ℝ y z) hseg
  have h1 : connectedComponentIn F y = connectedComponentIn F z :=
    connectedComponentIn_eq (hyz (right_mem_segment ℝ y z))
  have h2 : connectedComponentIn F p = connectedComponentIn F z := connectedComponentIn_eq hzN
  have hyF : y ∈ F := hseg (left_mem_segment ℝ y z)
  exact hyN (show y ∈ connectedComponentIn F p from h2 ▸ h1 ▸ mem_connectedComponentIn hyF)

/-- The slab part of `|K|` off the component of `p` lies in the faces off that component. -/
theorem mem_space_offComplex {x : Fin m → ℝ} (hx : x ∈ K.space) (hxI : ℓ x ∈ Icc a b)
    (hxN : x ∉ vertexComponent K ℓ p a b) :
    x ∈ (offComplex K (vertexComponent K ℓ p a b)).space := by
  obtain ⟨σ, hσ, hxσ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  exact Geometry.SimplicialComplex.mem_space_iff.2
    ⟨σ, ⟨hσ, disjoint_convexHull_vertexComponent hσ hxσ hxI hxN⟩, hxσ⟩

/-- **Off the component of `p`, the slab components of `K` and of the faces off it agree.** -/
theorem connectedComponentIn_eq_offComplex {x : Fin m → ℝ} (hx : x ∈ K.space)
    (hxI : ℓ x ∈ Icc a b) (hxN : x ∉ vertexComponent K ℓ p a b) :
    connectedComponentIn (K.space ∩ {y | ℓ y ∈ Icc a b}) x =
      connectedComponentIn
        ((offComplex K (vertexComponent K ℓ p a b)).space ∩ {y | ℓ y ∈ Icc a b}) x := by
  set F := K.space ∩ {y | ℓ y ∈ Icc a b}
  refine Subset.antisymm ?_ (connectedComponentIn_mono x
    (inter_subset_inter_left _ space_offComplex_subset))
  refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn ⟨hx, hxI⟩) fun y hy => ?_
  have hyF : y ∈ F := connectedComponentIn_subset _ _ hy
  have hyN : y ∉ vertexComponent K ℓ p a b := by
    intro hyN
    have h1 : connectedComponentIn F x = connectedComponentIn F y := connectedComponentIn_eq hy
    have h2 : connectedComponentIn F p = connectedComponentIn F y := connectedComponentIn_eq hyN
    exact hxN (show x ∈ connectedComponentIn F p from
      h2 ▸ h1 ▸ mem_connectedComponentIn ⟨hx, hxI⟩)
  exact ⟨mem_space_offComplex hyF.1 hyF.2 hyN, hyF.2⟩

/-- **The faces off the component of `p` satisfy the edge condition** at every level of the slab
where `K` does: the two triangles at an edge crossing the level contain its crossing point, which
lies off the component. -/
theorem isSurfaceEdgeAt_offComplex {t : ℝ} (ht : t ∈ Icc a b) (hK : IsSurfaceEdgeAt K ℓ t) :
    IsSurfaceEdgeAt (offComplex K (vertexComponent K ℓ p a b)) ℓ t := by
  rintro u v huv ⟨he, hdis⟩ hcross
  obtain ⟨c, d, hcu, hcv, hdu, hdv, hcd, hc, hd, hall⟩ := hK u v huv he hcross
  have hne : ℓ u ≠ ℓ v := fun h => by rw [h] at hcross; nlinarith [sq_nonneg (ℓ v - t)]
  set y := crossPoint ℓ t u v
  have hyseg : y ∈ segment ℝ u v := crossPoint_mem_segment hcross
  have hyuv : y ∈ convexHull ℝ ((({u, v} : Finset (Fin m → ℝ))) : Set (Fin m → ℝ)) := by
    rw [Finset.coe_pair, convexHull_pair]
    exact hyseg
  have hyt : ℓ y = t := apply_crossPoint hne
  have hyN : y ∉ vertexComponent K ℓ p a b := fun h => disjoint_left.1 hdis hyuv h
  have htri : ∀ w, ({u, v, w} : Finset (Fin m → ℝ)) ∈ K.faces →
      ({u, v, w} : Finset (Fin m → ℝ)) ∈ (offComplex K (vertexComponent K ℓ p a b)).faces := by
    intro w hw
    refine ⟨hw, disjoint_convexHull_vertexComponent hw ?_ (hyt ▸ ht) hyN⟩
    refine convexHull_mono (fun z hz => ?_) hyuv
    simp only [Finset.coe_pair, mem_insert_iff, mem_singleton_iff] at hz
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    tauto
  exact ⟨c, d, hcu, hcv, hdu, hdv, hcd, htri c hc, htri d hd, fun s hs hes => hall s hs.1 hes⟩

/-- A vertex of the faces off the component of `p` is a vertex of `K` other than `p`, when `p`
lies in the slab. -/
theorem mem_vertices_of_mem_offComplex (hpK : p ∈ K.space) (hpI : ℓ p ∈ Icc a b) {v : Fin m → ℝ}
    (hv : v ∈ (offComplex K (vertexComponent K ℓ p a b)).vertices) : v ∈ K.vertices ∧ v ≠ p := by
  refine ⟨hv.1, fun h => ?_⟩
  have hpN : p ∈ vertexComponent K ℓ p a b := mem_connectedComponentIn ⟨hpK, hpI⟩
  have := hv.2
  rw [Finset.coe_singleton, convexHull_singleton, h, disjoint_singleton_left] at this
  exact this hpN

end Off

/-- **The components of the slab off the component of the vertex are stacks.** Let `p` be the
only vertex of `K` with first coordinate in `[a, b]`, lying in the slab, and let `K` satisfy the
edge condition at every level of the slab (for instance `|K|` locally planar). Then the component
in `|K| ∩ {a ≤ x₀ ≤ b}` of every point off the component of `p` is the side of a planar stack,
simple at every level. -/
theorem exists_stack_of_slab_offComplex {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hKf : K.faces.Finite) {a b : ℝ} (hedge : ∀ t ∈ Icc a b, IsSurfaceEdgeAt K heightZero t)
    {p : Fin 3 → ℝ} (hpK : p ∈ K.space) (hpI : p 0 ∈ Icc a b)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {x : Fin 3 → ℝ} (hx : x ∈ K.space)
    (hxI : x 0 ∈ Icc a b) (hxN : x ∉ vertexComponent K heightZero p a b) :
    ∃ n q w, IsStackPlanar n q w ∧ (∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n q w t)) ∧
      connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x = stackSide n q w a b := by
  have hab : a ≤ b := hpI.1.trans hpI.2
  have hc := connectedComponentIn_eq_offComplex (ℓ := heightZero) hx hxI hxN
  have hx' := mem_space_offComplex (ℓ := heightZero) hx hxI hxN
  have hc' : connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x =
      connectedComponentIn
        ((offComplex K (vertexComponent K heightZero p a b)).space ∩ {y | y 0 ∈ Icc a b}) x := hc
  rw [hc']
  exact exists_stack_of_slab_of_edge (finite_offComplex_faces hKf)
    (fun t ht => isSurfaceEdgeAt_offComplex ht (hedge t ht))
    (fun v hv' => hv v (mem_vertices_of_mem_offComplex hpK hpI hv').1
      (mem_vertices_of_mem_offComplex hpK hpI hv').2) hab hx' hxI

/-! ### A thin piece reaching off the component of the vertex -/

/-- **A sphere with a point off the caps and off the component of the vertex bounds a ball**, with
the first coordinate as height. Let `|K|` be locally planar, `p` the only vertex of `K` with height
in `[a, b]`, and `S` a PL sphere in the slab `a < x₀ < b` with a cap family `𝓔` (at any heights)
and `S ⊆ |K| ∪ ⋃ 𝓔`. If some point of `S` off the caps lies off the component of `p` in the slab,
its component is a stack; a nearby point of `S` on the stack, off the cap heights, starts the tube
argument, whose good levels end in caps on both sides, and the capped stack is `S`. -/
theorem exists_isPLBallFilling_of_notMem_vertexComponent_zero
    {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} {a b : ℝ} (hpK : p ∈ K.space)
    (hpI : p 0 ∈ Icc a b) (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {H : Finset ℝ}
    {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b)
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔) {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxC : x ∉ ⋃₀ 𝓔)
    (hxN : x ∉ vertexComponent K heightZero p a b) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsCompact S := φ.isPolyhedralSet_of_diskBoundary.2
  have hxK : x ∈ K.space := (hcov hxS).resolve_right hxC
  have hxab := hSab x hxS
  have hxI : x 0 ∈ Icc a b := ⟨hxab.1.le, hxab.2.le⟩
  obtain ⟨n, q, w, hpl, hsimple, hC⟩ := exists_stack_of_slab_offComplex hKf
    (fun t _ => hKS.isSurfaceEdgeAt (by norm_num) hKf) hpK hpI hv hxK hxI hxN
  have hn : n ≠ 0 := by
    have := (hsimple _ hxI).three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  have hCK : stackSide n q w a b ⊆ K.space := by
    rw [← hC]
    exact (connectedComponentIn_subset _ _).trans inter_subset_left
  have hP := (IsLevelFamily.stackLevel (u := a) (t := b) (p := q) (w := w) hn).mono_set hCK
  have hxC' : x ∈ connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x :=
    mem_connectedComponentIn ⟨hxK, hxI⟩
  rw [hC] at hxC'
  have hxP : x ∈ stackLevel n q w (x 0) := mem_stackLevel_of_mem_stackSide hxC'
  -- a nearby point of `S` on the stack, off the cap heights
  obtain ⟨O, hO, hxO, hOS⟩ := hSl.exists_isOpen_inter_subset hKS h𝓔.isClosed_sUnion.isOpen_compl
    (fun z hz => (hcov hz.1).resolve_right hz.2) ⟨hxS, hxC⟩
  obtain ⟨γ, hγc, hγs, hγP⟩ := hP.curve (x 0) hxI x hxP
  have hev : ∀ᶠ s' in 𝓝 (x 0), γ s' ∈ O :=
    hγc.continuousAt.preimage_mem_nhds (by rw [hγs]; exact hO.mem_nhds hxO)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨s', hs', hs'H⟩ := (Set.Ioo_infinite (show x 0 < min (x 0 + ε) b from
    lt_min (by linarith) hxab.2)).exists_notMem_finset H
  have hs'I : s' ∈ Icc a b := ⟨by linarith [hs'.1], hs'.2.le.trans (min_le_right _ _)⟩
  have hyP : γ s' ∈ stackLevel n q w s' := hγP s' hs'I
  have hyS : γ s' ∈ S := by
    refine hOS ⟨hP.subset s' hs'I hyP, hball ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hs'.1, hs'.2, min_le_left (x 0 + ε) b]
  have hy0 : γ s' 0 = s' := apply_zero_of_mem_stackLevel hyP
  set y := γ s' with hydef
  have hyH : y 0 ∉ H := hy0 ▸ hs'H
  have hyI : y 0 ∈ Icc a b := hy0 ▸ hs'I
  have hyP' : y ∈ stackLevel n q w (y 0) := hy0 ▸ hyP
  obtain hall | ⟨β, hβ, hβS, hβC⟩ :=
    hP.exists_good_above hKS hSl hSc.isClosed h𝓔 hcov hyS hyP' hyH hyI
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) b
    have hzS := hall b ⟨hyI.2, le_rfl⟩ hz
    have : z 0 = b := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).2]
  obtain hall | ⟨α, hα, hαS, hαC⟩ :=
    hP.exists_good_below hKS hSl hSc.isClosed h𝓔 hcov hyS hyP' hyH hyI
  · exfalso
    obtain ⟨z, hz⟩ := stackLevel_nonempty hn (p := q) (w := w) a
    have hzS := hall a ⟨le_rfl, hyI.1⟩ hz
    have : z 0 = a := apply_zero_of_mem_stackLevel hz
    linarith [(hSab z hzS).1]
  have hαβ : α < β := hα.2.trans hβ.1
  refine exists_isPLBallFilling_of_cappedStack φ h𝓔 hαβ
    (fun s hs => hsimple s ⟨hα.1.le.trans hs.1, hs.2.trans hβ.2.le⟩) hpl (fun z hz => ?_) hαC hβC
  have hzP : z ∈ stackLevel n q w (z 0) := mem_stackLevel_of_mem_stackSide hz
  rcases le_or_gt (z 0) (y 0) with h | h
  · exact hαS (z 0) ⟨hz.1.1, h⟩ hzP
  · exact hβS (z 0) ⟨h.le, hz.1.2⟩ hzP

/-- **A sphere with a point off the caps and off the component of the vertex bounds a ball**
(general height). Let `K₀` triangulate a PL 2-sphere, `ℓ ≠ 0`, and `p` the only vertex of `K₀`
with height in `[a, b]`. Every PL sphere `S` in the slab `a < ℓ < b` with a cap family `𝓔` and
`S ⊆ |K₀| ∪ ⋃ 𝓔`, with a point off the caps and off the component `vertexComponent K₀ ℓ p a b` of
`p` in `|K₀| ∩ {a ≤ ℓ ≤ b}`, bounds a PL ball. -/
theorem exists_isPLBallFilling_of_notMem_vertexComponent
    {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {a b : ℝ} (hpI : ℓ p ∈ Icc a b)
    (hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Icc a b) {H : Finset ℝ} {S : Set (Fin 3 → ℝ)}
    (hS : Nonempty (PLHomeo S (diskBoundary 3))) (hSab : S ⊆ {x | a < ℓ x ∧ ℓ x < b})
    {𝓔 : Set (Set (Fin 3 → ℝ))} (h𝓔 : IsCapFamily ℓ H S 𝓔) (hcov : S ⊆ K₀.space ∪ ⋃₀ 𝓔)
    {x : Fin 3 → ℝ} (hxS : x ∈ S) (hxC : x ∉ ⋃₀ 𝓔) (hxN : x ∉ vertexComponent K₀ ℓ p a b) :
    ∃ B, IsPLBallFilling 3 S B := by
  classical
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ hℓ
  set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) := A.toContinuousAffineEquiv
  have he : ∀ x, e x 0 = ℓ x := fun x => hA x
  set K := K₀.map e e.injective.injOn fun _ _ => ⟨e.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hKs : K.space = e '' K₀.space := Geometry.SimplicialComplex.space_map
  have hKv : K.vertices = e '' K₀.vertices := Geometry.SimplicialComplex.vertices_map
  have hKS : IsLocallyPlanar K.space := by
    obtain ⟨ψ⟩ := (nonempty_plHomeo_image_iff e).2 hK₀
    rw [hKs]
    exact isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  obtain ⟨φ⟩ := (nonempty_plHomeo_image_iff e (S := S)).2 hS
  have hcap : IsCapFamily heightZero H (e '' S) ((fun E => e '' E) '' 𝓔) := by
    refine ⟨h𝓔.finite.image _, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨E, hE, rfl⟩
      exact image_mono (h𝓔.subset E hE)
    · rintro _ ⟨E, hE, rfl⟩
      obtain ⟨r, hr, hEr⟩ := h𝓔.level E hE
      refine ⟨r, hr, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_ofPred_eq, heightZero_apply, he]
      exact hEr hy
    · rintro _ ⟨E, hE, rfl⟩
      obtain ⟨Ψ⟩ := h𝓔.disk E hE
      exact ⟨(PLHomeo.ofContinuousAffineEquiv e E).symm.trans Ψ⟩
    · rintro _ ⟨E₁, hE₁, rfl⟩ _ ⟨E₂, hE₂, rfl⟩ hne
      have h12 : E₁ ≠ E₂ := fun h => hne (h ▸ rfl)
      exact (Set.disjoint_image_iff e.injective).2 (h𝓔.disjoint hE₁ hE₂ h12)
  have hcov' : e '' S ⊆ K.space ∪ ⋃₀ ((fun E => e '' E) '' 𝓔) := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hcov hy with h | h
    · exact Or.inl (hKs ▸ mem_image_of_mem e h)
    · obtain ⟨E, hE, hyE⟩ := mem_sUnion.1 h
      exact Or.inr (mem_sUnion.2 ⟨e '' E, mem_image_of_mem _ hE, mem_image_of_mem e hyE⟩)
  have hv' : ∀ v' ∈ K.vertices, v' ≠ e p → v' 0 ∉ Icc a b := by
    rw [hKv]
    rintro _ ⟨v, hv'', rfl⟩ hvp
    rw [he]
    exact hv v hv'' fun h => hvp (h ▸ rfl)
  have hpK : p ∈ K₀.space :=
    Geometry.SimplicialComplex.mem_space_iff.2 ⟨{p}, hp, by simp⟩
  have hpK' : e p ∈ K.space := hKs ▸ mem_image_of_mem e hpK
  have hxC' : e x ∉ ⋃₀ ((fun E => e '' E) '' 𝓔) := by
    intro h
    obtain ⟨_, ⟨E, hE, rfl⟩, hxE⟩ := mem_sUnion.1 h
    obtain ⟨y, hyE, hyx⟩ := hxE
    exact hxC (mem_sUnion.2 ⟨E, hE, e.injective hyx ▸ hyE⟩)
  have hxN' : e x ∉ vertexComponent K heightZero (e p) a b := by
    intro h
    have hsub : e.symm '' (K.space ∩ {y | heightZero y ∈ Icc a b}) ⊆
        K₀.space ∩ {y | ℓ y ∈ Icc a b} := by
      rintro _ ⟨y, ⟨hyK, hyI⟩, rfl⟩
      rw [hKs] at hyK
      obtain ⟨z, hz, rfl⟩ := hyK
      rw [e.symm_apply_apply]
      refine ⟨hz, ?_⟩
      have : heightZero (e z) = ℓ z := by rw [heightZero_apply, he]
      rw [mem_ofPred_eq, ← this]
      exact hyI
    have h1 := e.symm.continuous.continuousOn.image_connectedComponentIn_subset
      (s := K.space ∩ {y | heightZero y ∈ Icc a b})
      (⟨hpK', by rw [mem_ofPred_eq, heightZero_apply, he]; exact hpI⟩ :
        e p ∈ K.space ∩ {y | heightZero y ∈ Icc a b})
    rw [e.symm_apply_apply] at h1
    have h2 := h1.trans (connectedComponentIn_mono p hsub) (mem_image_of_mem e.symm h)
    rw [e.symm_apply_apply] at h2
    exact hxN h2
  obtain ⟨B, hB⟩ := exists_isPLBallFilling_of_notMem_vertexComponent_zero hKf hKS hpK'
    (by rw [he]; exact hpI) hv' φ (by
      rintro _ ⟨y, hy, rfl⟩
      simp only [he]
      exact hSab hy) hcap hcov' (mem_image_of_mem e hxS) hxC' hxN'
  refine ⟨e.symm '' B, ?_⟩
  have := hB.image e.symm
  rwa [image_image, show (fun x => e.symm (e x)) = id from funext e.symm_apply_apply,
    image_id] at this

/-! ### The core of the saddle case -/

/-- **The core of the thin piece at `p`**: the petal-free thin pieces that meet the level of `p`
and lie in the component of `p` in the slab together with their caps. Every other petal-free thin
piece bounds a ball for a small radius (`exists_thinPiecePetalFreeAt_of_core`). -/
def ThinPieceCoreAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔, IsThinPieceInput K₀ ℓ p δ H a b c d S 𝓔 →
    petalCount S (levelCaps 𝓔 ℓ p) ℓ p = 0 → (S ∩ {x | ℓ x = ℓ p}).Nonempty →
    S ⊆ vertexComponent K₀ ℓ p a b ∪ ⋃₀ 𝓔 → ∃ B, IsPLBallFilling 3 S B

theorem ThinPieceCoreAt.mono {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {δ δ' : ℝ} (hc : ThinPieceCoreAt K₀ ℓ p δ)
    (h : δ' ≤ δ) : ThinPieceCoreAt K₀ ℓ p δ' :=
  fun H a b c d S 𝓔 hI hpet hlev hN => hc H a b c d S 𝓔 (hI.mono h) hpet hlev hN

/-- **The petal-free thin pieces from the core.** For a radius below the core radius and below half
the gaps from `ℓ p` to the other vertex heights, `p` is the only vertex with height in the closed
slab. A petal-free thin piece missing the level of `p` lies in a vertex-free slab
(`exists_isPLBallFilling_of_vertexFree`), one with a point off the caps and off the component of
`p` bounds a ball by `exists_isPLBallFilling_of_notMem_vertexComponent`, and the rest is the
core. -/
theorem exists_thinPiecePetalFreeAt_of_core {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ}
    (hp : p ∈ K₀.vertices) (hcore : ∃ δ > 0, ThinPieceCoreAt K₀ ℓ p δ) :
    ∃ δ > 0, ThinPiecePetalFreeAt K₀ ℓ p δ := by
  classical
  obtain ⟨δ₀, hδ₀, hc⟩ := hcore
  obtain ⟨η, hη, hηle⟩ := exists_pos_forall_le
    ((finite_vertices_of_finite hK₀f).toFinset.filter fun v => v ≠ p)
    (fun v => |ℓ v - ℓ p| / 2) fun v hv => by
      have hv' := Finset.mem_filter.1 hv
      have hvK : v ∈ K₀.vertices := (Set.Finite.mem_toFinset _).1 hv'.1
      have : ℓ v ≠ ℓ p := fun h => hv'.2 (hinj hvK hp h)
      have := abs_pos.2 (sub_ne_zero.2 this)
      linarith
  refine ⟨min δ₀ η, lt_min hδ₀ hη, fun H a b c d S 𝓔 hI hpet => ?_⟩
  have hδa := hI.le_a
  have hδb := hI.b_le
  have hδη := min_le_right δ₀ η
  have hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ v ∉ Icc a b := by
    intro v hvK hvp hvI
    have h1 := hηle v (Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 hvK, hvp⟩)
    have h2 : 0 < |ℓ v - ℓ p| := abs_pos.2 (sub_ne_zero.2 fun h => hvp (hinj hvK hp h))
    have h3 : |ℓ v - ℓ p| ≤ min δ₀ η := by
      rw [abs_le]
      constructor <;> linarith [hvI.1, hvI.2]
    linarith
  -- a piece missing the level of `p` lies in a vertex-free slab
  by_cases hlev : (S ∩ {x | ℓ x = ℓ p}).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty] at hlev
    have hSp := (Classical.choice hI.sphere).isPreconnected_of_diskBoundary_three
    have hI' : IsPreconnected (ℓ '' S) := hSp.image _ ℓ.continuous.continuousOn
    have hside : S ⊆ {x | a < ℓ x ∧ ℓ x < ℓ p} ∨ S ⊆ {x | ℓ p < ℓ x ∧ ℓ x < b} := by
      by_contra hne
      obtain ⟨h1, h2⟩ := not_or.1 hne
      obtain ⟨y, hyS, hy⟩ := not_subset.1 h1
      obtain ⟨z, hzS, hz⟩ := not_subset.1 h2
      have hy' : ℓ p ≤ ℓ y := by
        by_contra h
        exact hy ⟨(hI.slab hyS).1, lt_of_not_ge h⟩
      have hz' : ℓ z ≤ ℓ p := by
        by_contra h
        exact hz ⟨lt_of_not_ge h, (hI.slab hzS).2⟩
      obtain ⟨w, hwS, hw⟩ := hI'.Icc_subset (mem_image_of_mem ℓ hzS) (mem_image_of_mem ℓ hyS)
        ⟨hz', hy'⟩
      exact (hlev ▸ (⟨hwS, hw⟩ : w ∈ S ∩ {x | ℓ x = ℓ p}) : w ∈ (∅ : Set _))
    rcases hside with hside | hside
    · refine exists_isPLBallFilling_of_vertexFree hK₀f hK₀ hℓ (a := a) (b := ℓ p)
        (fun v hvK hvI => ?_) hI.sphere hside hI.caps hI.cover
      by_cases hvp : v = p
      · exact (hvp ▸ hvI).2.ne rfl
      · exact hv v hvK hvp ⟨hvI.1.le, by linarith [hvI.2, hI.lt_b]⟩
    · refine exists_isPLBallFilling_of_vertexFree hK₀f hK₀ hℓ (a := ℓ p) (b := b)
        (fun v hvK hvI => ?_) hI.sphere hside hI.caps hI.cover
      by_cases hvp : v = p
      · exact (hvp ▸ hvI).1.ne rfl
      · exact hv v hvK hvp ⟨by linarith [hvI.1, hI.a_lt], hvI.2.le⟩
  by_cases hN : S ⊆ vertexComponent K₀ ℓ p a b ∪ ⋃₀ 𝓔
  · exact hc H a b c d S 𝓔 (hI.mono (min_le_left _ _)) hpet hlev hN
  obtain ⟨x, hxS, hx⟩ := not_subset.1 hN
  rw [mem_union, not_or] at hx
  exact exists_isPLBallFilling_of_notMem_vertexComponent hK₀f hK₀ hℓ hp
    ⟨hI.a_lt.le, hI.lt_b.le⟩ hv hI.sphere hI.slab hI.caps hI.cover hxS hx.2 hx.1

/-- **The core reduction at the saddle vertices**: at every vertex with a neighbour below and a
neighbour above, the core of the thin piece holds for some radius, and the level-cap step holds for
some radius. -/
def AlexanderSaddleCoreReduction : Prop :=
  ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
    Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
    ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
    ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
      (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
      (∃ δ > 0, ThinPieceCoreAt K₀ ℓ p δ) ∧ ∃ δ > 0, ThinPieceLevelCapStepAt K₀ ℓ p δ

/-- The core reduction gives the petal reduction at the saddle vertices. -/
theorem alexanderSaddlePetalReduction_of_coreReduction (h : AlexanderSaddleCoreReduction) :
    AlexanderSaddlePetalReduction := by
  intro K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
  obtain ⟨hcore, hstep⟩ := h K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
  exact ⟨exists_thinPiecePetalFreeAt_of_core hKf hK₀ hℓ hinj hp hcore, hstep⟩

/-- **Alexander's theorem from the core reduction at the saddle vertices.** -/
theorem ballFilling_three_of_saddleCoreReduction (h : AlexanderSaddleCoreReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddlePetalReduction (alexanderSaddlePetalReduction_of_coreReduction h)

/-- The core reduction is equivalent to Alexander's theorem. -/
theorem alexanderSaddleCoreReduction_iff : AlexanderSaddleCoreReduction ↔ BallFilling 3 := by
  refine ⟨ballFilling_three_of_saddleCoreReduction, fun hB K₀ hKf hK₀ ℓ hℓ hinj p hp _ _ => ?_⟩
  refine ⟨⟨1, one_pos, fun _ _ _ _ _ S _ hI _ _ _ => hB hI.sphere⟩, ?_⟩
  obtain ⟨δ, hδ, -, hs⟩ := alexanderPetalReduction_iff.2 hB K₀ hKf hK₀ ℓ hℓ hinj p hp
  exact ⟨δ, hδ, hs⟩

end FCT.Geometry
