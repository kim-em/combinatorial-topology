module

public import FCT.Geometry.OrderCells
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.Topology.PL.Map

/-!
# The realisation of a monotone map of order complexes

A monotone map `f : P →o Q` induces Tau Ceti's simplicial map `orderComplexMap f` of order
complexes, and hence a continuous map `OrdReal.map f : |Δ P| → |Δ Q|`, affine on each simplex.
In barycentric coordinates it pushes weights forward along `f`, adding the weights of vertices
with one image.  So the least support vertex of the image of `x` is `f` of the least support
vertex of `x` (`leastVertex_map`): the map sends the dual cell of `p` into the dual cell of
`f p`, and it carries cells along `f`.  On a finite poset its ambient coordinate map is linear,
so it is piecewise linear (`isPLOnCells_map`).

The file also fixes the vocabulary of PL comparisons of order-complex realisations, used by the
invariance of the realisation under coarsening (Wei, Lemma 3.10): `IsPLOnCells` (PL in ambient
barycentric coordinates, following Tau Ceti's `PLHomeomorphic` convention), `IsPLHomeo`,
`CarriesCells` and `RealisedBy`, with their closure under identity, inverse and composition.

## Main declarations

* `coords`, `IsPLOnCells`, `IsPLHomeo`, `CarriesCells`, `RealisedBy`.
* `IsPLOnCells.comp`, `IsPLHomeo.refl`, `IsPLHomeo.symm`, `IsPLHomeo.trans`,
  `CarriesCells.comp`, `RealisedBy.refl`, `RealisedBy.trans`.
* `OrdReal.map f`, `OrdReal.map_val`, `OrdReal.support_map`, `OrdReal.coords_map`,
  `OrdReal.map_id`, `OrdReal.map_comp`, `OrdReal.map_vertex`.
* `OrdReal.leastVertex_map`, `OrdReal.carriesCells_map`, `OrdReal.mapsTo_dualCell_map`,
  `OrdReal.mapsTo_cellsOf_map`.
* `OrdReal.pushCoords f`: the linear ambient coordinate map on a finite poset;
  `OrdReal.isPLOnCells_map`.
* `OrdReal.congr e`: an order isomorphism gives a homeomorphism realising it
  (`OrdReal.realisedBy_congr`).

Only `TauCeti` is imported (with the sibling `FCT.Geometry.OrderCells`): this file is written
to move to Tau Ceti unchanged.
-/

@[expose] public section

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {P Q R : Type*} [PartialOrder P] [PartialOrder Q] [PartialOrder R]

/-! ### PL comparisons of realisations -/

/-- The barycentric coordinates of a point of `|Δ P|`, in the ambient space `P → ℝ`. -/
def coords (x : OrdReal P) : P → ℝ := ⇑x.val

lemma coords_injective : Function.Injective (coords : OrdReal P → P → ℝ) :=
  fun _ _ h => Subtype.ext (DFunLike.coe_injective h)

/-- `H` is **piecewise linear on `S`**: on the coordinate image of `S` it agrees with an ambient
map `P → ℝ` to `Q → ℝ` that is PL there (Tau Ceti `IsPLOn`). -/
def IsPLOnCells (H : OrdReal P → OrdReal Q) (S : Set (OrdReal P)) : Prop :=
  ∃ f : (P → ℝ) → (Q → ℝ), TauCeti.IsPLOn f (coords '' S) ∧ ∀ x ∈ S, f (coords x) = coords (H x)

lemma IsPLOnCells.mono {H : OrdReal P → OrdReal Q} {S S' : Set (OrdReal P)}
    (h : IsPLOnCells H S) (hS : S' ⊆ S) : IsPLOnCells H S' :=
  let ⟨f, hf, hfH⟩ := h
  ⟨f, hf.mono (image_mono hS), fun x hx => hfH x (hS hx)⟩

lemma isPLOnCells_id (S : Set (OrdReal P)) : IsPLOnCells id S :=
  ⟨id, TauCeti.isPLOn_id _, fun _ _ => rfl⟩

/-- PL maps of realisations compose. -/
lemma IsPLOnCells.comp {G : OrdReal Q → OrdReal R} {H : OrdReal P → OrdReal Q}
    {S : Set (OrdReal P)} {T : Set (OrdReal Q)} (hG : IsPLOnCells G T) (hH : IsPLOnCells H S)
    (hST : MapsTo H S T) : IsPLOnCells (G ∘ H) S := by
  obtain ⟨g, hg, hgG⟩ := hG
  obtain ⟨f, hf, hfH⟩ := hH
  refine ⟨g ∘ f, hg.comp hf ?_, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨H x, hST hx, (hfH x hx).symm⟩
  · simp only [Function.comp_apply, hfH x hx, hgG _ (hST hx)]

/-- A **bi-PL homeomorphism** of realisations. -/
def IsPLHomeo (H : OrdReal P ≃ₜ OrdReal Q) : Prop :=
  IsPLOnCells H univ ∧ IsPLOnCells H.symm univ

lemma IsPLHomeo.refl : IsPLHomeo (Homeomorph.refl (OrdReal P)) :=
  ⟨isPLOnCells_id _, isPLOnCells_id _⟩

lemma IsPLHomeo.symm {H : OrdReal P ≃ₜ OrdReal Q} (h : IsPLHomeo H) : IsPLHomeo H.symm :=
  ⟨h.2, h.1⟩

lemma IsPLHomeo.trans {H : OrdReal P ≃ₜ OrdReal Q} {G : OrdReal Q ≃ₜ OrdReal R}
    (hH : IsPLHomeo H) (hG : IsPLHomeo G) : IsPLHomeo (H.trans G) :=
  ⟨hG.1.comp hH.1 (mapsTo_univ _ _), hH.2.comp hG.2 (mapsTo_univ _ _)⟩

/-- `H` **carries cells along** `Fm`: it maps the dual cell of `z` into the dual cell of `Fm z`. -/
def CarriesCells (Fm : P → Q) (H : OrdReal P → OrdReal Q) : Prop :=
  ∀ x, OrdReal.leastVertex (H x) = Fm (OrdReal.leastVertex x)

lemma carriesCells_id : CarriesCells (id : P → P) id := fun _ => rfl

lemma CarriesCells.comp {Gm : Q → R} {Fm : P → Q} {G : OrdReal Q → OrdReal R}
    {H : OrdReal P → OrdReal Q} (hG : CarriesCells Gm G) (hH : CarriesCells Fm H) :
    CarriesCells (Gm ∘ Fm) (G ∘ H) := fun x => by
  simp only [Function.comp_apply, hG (H x), hH x]

lemma CarriesCells.mapsTo {Fm : P → Q} {H : OrdReal P → OrdReal Q} (hH : CarriesCells Fm H)
    (z : P) : MapsTo H (dualCell z) (dualCell (Fm z)) :=
  fun x hx => (hH x).trans (congrArg Fm hx)

lemma CarriesCells.preimage_cellsOf {Fm : P → Q} {H : OrdReal P → OrdReal Q}
    (hH : CarriesCells Fm H) (A : Set Q) : H ⁻¹' cellsOf A = cellsOf (Fm ⁻¹' A) := by
  ext x
  simp [hH x]

/-- A cell-carrying bijection sends the cells of `Fm⁻¹ A` onto the cells of `A`. -/
lemma image_cellsOf_preimage {Fm : P → Q} (H : OrdReal P ≃ₜ OrdReal Q) (hH : CarriesCells Fm H)
    (A : Set Q) : H '' cellsOf (Fm ⁻¹' A) = cellsOf A := by
  rw [← hH.preimage_cellsOf, image_preimage_eq _ H.surjective]

/-- `H` **realises** the cell map `Fm`: a bi-PL homeomorphism carrying cells along `Fm`. -/
def RealisedBy (Fm : P → Q) (H : OrdReal P ≃ₜ OrdReal Q) : Prop :=
  IsPLHomeo H ∧ CarriesCells Fm H

/-- The identity realises the identity cell map. -/
lemma realisedBy_refl : RealisedBy id (Homeomorph.refl (OrdReal P)) :=
  ⟨IsPLHomeo.refl, carriesCells_id⟩

lemma RealisedBy.trans {Fm : P → Q} {Gm : Q → R} {H : OrdReal P ≃ₜ OrdReal Q}
    {G : OrdReal Q ≃ₜ OrdReal R} (hH : RealisedBy Fm H) (hG : RealisedBy Gm G) :
    RealisedBy (Gm ∘ Fm) (H.trans G) :=
  ⟨hH.1.trans hG.1, hG.2.comp hH.2⟩

/-- A realisation of a bijective cell map is inverted by a realisation of the inverse map. -/
lemma RealisedBy.symm {e : P ≃ Q} {H : OrdReal P ≃ₜ OrdReal Q} (hH : RealisedBy e H) :
    RealisedBy e.symm H.symm := by
  refine ⟨hH.1.symm, fun y => ?_⟩
  have := hH.2 (H.symm y)
  rw [H.apply_symm_apply] at this
  rw [this, Equiv.symm_apply_apply]

/-! ### The realisation of a monotone map -/

namespace OrdReal

variable [DecidableEq Q] [DecidableEq R]

/-- The **realisation of a monotone map** `f : P →o Q`: the continuous map `|Δ P| → |Δ Q|`
induced by Tau Ceti's simplicial map `orderComplexMap f`, affine on each simplex. -/
noncomputable def map (f : P →o Q) : C(OrdReal P, OrdReal Q) :=
  (orderComplexMap f).realizationMap

/-- The realisation pushes barycentric weights forward along `f`. -/
lemma map_val (f : P →o Q) (x : OrdReal P) : (map f x).val = Finsupp.mapDomain f x.val := by
  rw [map, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val, coe_orderComplexMap]

lemma support_map (f : P →o Q) (x : OrdReal P) :
    (map f x).val.support = x.val.support.image f := by
  rw [map_val]
  exact Finsupp.support_mapDomain_of_nonneg
    (fun i => AbstractSimplicialComplex.Realization.nonneg _ x i) f

/-- A target coordinate of the realisation is the sum of the source coordinates over its
fibre. -/
lemma coords_map (f : P →o Q) (x : OrdReal P) (q : Q) :
    coords (map f x) q = ∑ p ∈ x.val.support, if f p = q then coords x p else 0 := by
  change (map f x).val q = _
  rw [map_val, Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Finsupp.single_apply, coords, eq_comm (a := q)]

@[simp]
lemma map_vertex [DecidableEq P] (f : P →o Q) (p : P) :
    map f (AbstractSimplicialComplex.vertex (orderComplex P) p) =
      AbstractSimplicialComplex.vertex (orderComplex Q) (f p) := by
  rw [map, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_vertex, orderComplexMap_apply]

@[simp]
lemma map_id [DecidableEq P] : map (OrderHom.id : P →o P) = ContinuousMap.id (OrdReal P) := by
  rw [map, orderComplexMap_id, PreAbstractSimplicialComplex.SimplicialMap.realizationMap_id]

lemma map_comp (g : Q →o R) (f : P →o Q) : map (g.comp f) = (map g).comp (map f) := by
  rw [map, map, map, orderComplexMap_comp,
    PreAbstractSimplicialComplex.SimplicialMap.realizationMap_comp]

/-- The least support vertex of the image of `x` is the image of the least support vertex of
`x`. -/
lemma leastVertex_map (f : P →o Q) (x : OrdReal P) : leastVertex (map f x) = f (leastVertex x) := by
  refine (eq_leastVertex _ ?_ ?_).symm
  · rw [support_map]
    exact Finset.mem_image_of_mem _ (leastVertex_mem x)
  · intro q hq
    rw [support_map, Finset.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact f.monotone (leastVertex_le x hp)

/-- The realisation of `f` carries cells along `f`. -/
lemma carriesCells_map (f : P →o Q) : CarriesCells f (map f) := leastVertex_map f

/-- The realisation of `f` sends the dual cell of `p` into the dual cell of `f p`. -/
lemma mapsTo_dualCell_map (f : P →o Q) (p : P) : MapsTo (map f) (dualCell p) (dualCell (f p)) :=
  (carriesCells_map f).mapsTo p

lemma mapsTo_cellsOf_map (f : P →o Q) (A : Set Q) : MapsTo (map f) (cellsOf (f ⁻¹' A)) (cellsOf A) :=
  fun x hx => by rw [mem_cellsOf, leastVertex_map]; exact hx

lemma preimage_cellsOf_map (f : P →o Q) (A : Set Q) : map f ⁻¹' cellsOf A = cellsOf (f ⁻¹' A) :=
  (carriesCells_map f).preimage_cellsOf A

/-! ### Piecewise linearity on a finite poset -/

variable [Fintype P]

/-- The **ambient coordinate map** of `f` on a finite poset: push a weight function forward
along `f`, adding over fibres.  It is linear. -/
noncomputable def pushCoords (f : P →o Q) : (P → ℝ) →L[ℝ] (Q → ℝ) :=
  ∑ p, (ContinuousLinearMap.single ℝ (fun _ : Q => ℝ) (f p)).comp (ContinuousLinearMap.proj p)

lemma pushCoords_apply (f : P →o Q) (w : P → ℝ) (q : Q) :
    pushCoords f w q = ∑ p, if f p = q then w p else 0 := by
  simp [pushCoords, Pi.single_apply, eq_comm (a := q)]

lemma pushCoords_coords (f : P →o Q) (x : OrdReal P) :
    pushCoords f (coords x) = coords (map f x) := by
  funext q
  rw [pushCoords_apply, coords_map]
  refine (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_).symm
  have : coords x p = 0 := Finsupp.notMem_support_iff.1 hp
  simp [this]

/-- On a finite poset the realisation of a monotone map is piecewise linear: its ambient
coordinate map is linear. -/
lemma isPLOnCells_map (f : P →o Q) (S : Set (OrdReal P)) : IsPLOnCells (map f) S :=
  ⟨pushCoords f, TauCeti.isPLOn_continuousAffineMap (pushCoords f).toContinuousAffineMap _,
    fun x _ => pushCoords_coords f x⟩

/-! ### Order isomorphisms -/

end OrdReal

namespace OrdReal

variable [DecidableEq P] [DecidableEq Q]

/-- An order isomorphism induces a homeomorphism of realisations. -/
noncomputable def congr (e : P ≃o Q) : OrdReal P ≃ₜ OrdReal Q where
  toFun := map e.toOrderEmbedding.toOrderHom
  invFun := map e.symm.toOrderEmbedding.toOrderHom
  left_inv x := by
    have := congrArg (fun m : C(OrdReal P, OrdReal P) => m x)
      (map_comp e.symm.toOrderEmbedding.toOrderHom e.toOrderEmbedding.toOrderHom)
    simp only [ContinuousMap.comp_apply] at this
    rw [← this]
    have he : e.symm.toOrderEmbedding.toOrderHom.comp e.toOrderEmbedding.toOrderHom =
        OrderHom.id := by ext; simp
    rw [he, map_id, ContinuousMap.id_apply]
  right_inv y := by
    have := congrArg (fun m : C(OrdReal Q, OrdReal Q) => m y)
      (map_comp e.toOrderEmbedding.toOrderHom e.symm.toOrderEmbedding.toOrderHom)
    simp only [ContinuousMap.comp_apply] at this
    rw [← this]
    have he : e.toOrderEmbedding.toOrderHom.comp e.symm.toOrderEmbedding.toOrderHom =
        OrderHom.id := by ext; simp
    rw [he, map_id, ContinuousMap.id_apply]
  continuous_toFun := (map _).continuous
  continuous_invFun := (map _).continuous

lemma congr_apply (e : P ≃o Q) (x : OrdReal P) : congr e x = map e.toOrderEmbedding.toOrderHom x :=
  rfl

lemma congr_symm_apply (e : P ≃o Q) (y : OrdReal Q) :
    (congr e).symm y = map e.symm.toOrderEmbedding.toOrderHom y :=
  rfl

/-- On finite posets, an order isomorphism is realised by its realisation. -/
lemma realisedBy_congr [Fintype P] [Fintype Q] (e : P ≃o Q) : RealisedBy e (congr e) :=
  ⟨⟨isPLOnCells_map _ _, isPLOnCells_map _ _⟩, carriesCells_map _⟩

end OrdReal

end FCT.Geometry
