module

public import FCT.Geometry.OrderMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Refinement
public import TauCeti.Topology.PL.Simplicial

/-!
# A common subdivision for a PL comparison of order complexes

Let `H : |Δ B| ≅ |Δ C|` be a homeomorphism of order-complex realisations of finite posets that
realises a cell map `f` (bi-PL in ambient coordinates, carrying dual cells along `f`).  This file
replaces `H` by two maps that are *linear* in barycentric coordinates: a finite poset `R`, a
monotone `r : R → B`, and a homeomorphism `A : |Δ R| ≅ |Δ B|` realising `r` such that both `A`
and `H ∘ A` (which realises `f ∘ r`) have continuous linear ambient coordinate maps
(`RealisedBy.exists_subdivision`).  This is the base comparison consumed by the affine lift
through a closed 1-truss layer (Wei, `CommonSubdivision.factor`, statement only).

The construction uses Tau Ceti throughout.  `IsPLOn.exists_isSubdivision_eqOn` gives a finite
subdivision `J` of the coordinate complex of `Δ B` on whose simplices `H` is affine;
`IsSubdivision.coordinateRealizationHomeomorph` identifies `|J|` with `|Δ B|`;
`barycentricSubdivisionRealizationHomeomorph` identifies the order complex of the face poset of
`J` with `|J|`.  `R` is that face poset ordered by reverse inclusion (the entrance order), so a
face is below its faces and `r` (the least vertex of the carrier of the barycentre) is monotone.
The order complex of `R` is that of the face poset, through `OrdReal.dualHomeomorph`.

## Main declarations

* `OrdReal.coordComplex P`: the coordinate complex in `P → ℝ`; `space_coordComplex`,
  `finite_faces_coordComplex`.
* `isPLHomeo_of_isPLOnCells`: on finite posets a homeomorphism with PL forward map is bi-PL.
* `exists_clm_coords`, `linearMap_eq_sum_support`, `continuousAffineMap_map_sum_smul`.
* `OrdReal.dualHomeomorph P : |Δ Pᵒᵈ| ≃ₜ |Δ P|`.
* **`RealisedBy.exists_subdivision`**.

Only `TauCeti` is imported (with the sibling `FCT.Geometry.OrderMap`): this file is written to
move to Tau Ceti unchanged.
-/

@[expose] public section

universe u

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

namespace OrdReal

lemma leastVertex_le_of_support_subset {x y : OrdReal P} (h : y.val.support ⊆ x.val.support) :
    leastVertex x ≤ leastVertex y :=
  leastVertex_le x (h (leastVertex_mem y))

lemma leastVertex_eq_of_support_eq {x y : OrdReal P} (h : x.val.support = y.val.support) :
    leastVertex x = leastVertex y :=
  le_antisymm (leastVertex_le_of_support_subset h.ge) (leastVertex_le_of_support_subset h.le)

variable (P) [DecidableEq P]

/-- The **coordinate complex** of `|Δ P|`: the geometric simplicial complex in `P → ℝ` whose
polyhedron is the set of barycentric coordinate vectors. -/
noncomputable abbrev coordComplex : Geometry.SimplicialComplex ℝ (P → ℝ) :=
  (orderComplex P).imageComplex _ (AbstractSimplicialComplex.injective_linearExtension_single _)

lemma space_coordComplex : (coordComplex P).space = range (coords : OrdReal P → P → ℝ) := by
  rw [AbstractSimplicialComplex.space_imageComplex]
  exact congrArg range (funext AbstractSimplicialComplex.linearExtension_single_apply)

lemma finite_faces_coordComplex [Finite P] : (coordComplex P).faces.Finite := by
  classical
  refine (Set.finite_range fun σ : Finset P => σ.image fun v : P => (Pi.single v (1 : ℝ))).subset ?_
  intro t ht
  obtain ⟨σ, -, hσ⟩ := AbstractSimplicialComplex.mem_imageComplex_faces.mp ht
  exact ⟨σ, Finset.coe_injective (by rw [Finset.coe_image]; exact hσ)⟩

end OrdReal

open OrdReal

/-- On finite posets, a homeomorphism of realisations whose forward map is PL is bi-PL: the
inverse of an injective PL map of a compact polyhedron is PL (Tau Ceti
`isPiecewiseAffineOn_image_of_leftInvOn`). -/
lemma isPLHomeo_of_isPLOnCells [Finite P] [Finite Q] (H : OrdReal P ≃ₜ OrdReal Q)
    (h : IsPLOnCells H univ) : IsPLHomeo H := by
  classical
  let := Fintype.ofFinite P
  let := Fintype.ofFinite Q
  obtain ⟨f, hf, hfH⟩ := h
  let g : (Q → ℝ) → (P → ℝ) := Function.extend coords (fun y => coords (H.symm y)) 0
  have hg (y : OrdReal Q) : g (coords y) = coords (H.symm y) :=
    coords_injective.extend_apply _ _ y
  have hsp : (coordComplex P).space = coords '' univ := by rw [space_coordComplex, image_univ]
  have hleft : LeftInvOn g f (coordComplex P).space := by
    rw [hsp]
    rintro _ ⟨x, -, rfl⟩
    rw [hfH x (mem_univ _), hg, H.symm_apply_apply]
  have himg : f '' (coordComplex P).space = coords '' univ := by
    rw [hsp]
    ext z
    constructor
    · rintro ⟨_, ⟨x, -, rfl⟩, rfl⟩
      exact ⟨H x, mem_univ _, (hfH x (mem_univ _)).symm⟩
    · rintro ⟨y, -, rfl⟩
      exact ⟨coords (H.symm y), ⟨_, mem_univ _, rfl⟩, by rw [hfH _ (mem_univ _), H.apply_symm_apply]⟩
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn
    (finite_faces_coordComplex P) (hsp ▸ hf) hleft
  rw [himg] at hpa
  exact ⟨⟨f, hf, hfH⟩, ⟨g, hpa.isPLOn, fun y _ => hg y⟩⟩

/-! ### Linear coordinate maps -/

/-- A linear map of finitely supported barycentric coordinates on a finite poset is an ambient
continuous linear map of coordinates. -/
lemma exists_clm_coords [Fintype P] {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    (L : (P →₀ ℝ) →ₗ[ℝ] E) : ∃ a : (P → ℝ) →L[ℝ] E, ∀ x : OrdReal P, a (coords x) = L x.val :=
  ⟨LinearMap.toContinuousLinearMap (L ∘ₗ (Finsupp.linearEquivFunOnFinite ℝ ℝ P).symm.toLinearMap),
    fun x => by
      change L ((Finsupp.linearEquivFunOnFinite ℝ ℝ P).symm (coords x)) = _
      congr 1
      exact Finsupp.ext fun _ => rfl⟩

omit [PartialOrder P] in
lemma linearMap_eq_sum_support {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : (P →₀ ℝ) →ₗ[ℝ] E) (v : P →₀ ℝ) : L v = ∑ a ∈ v.support, v a • L (Finsupp.single a 1) := by
  conv_lhs => rw [← Finsupp.sum_single v]
  rw [map_finsuppSum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul, Finsupp.smul_single_one]

namespace OrdReal

variable (P) [DecidableEq P]

/-- The simplicial map `Pᵒᵈ → P` of order complexes. -/
noncomputable def ofDualMap :
    PreAbstractSimplicialComplex.SimplicialMap (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex
      (orderComplex P).toPreAbstractSimplicialComplex where
  toFun := OrderDual.ofDual
  map_face' := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff] at hσ ⊢
    refine ⟨Finset.image_nonempty.mpr hσ.1, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact (hσ.2 ha hb fun h => hne (congrArg _ h)).symm

/-- The simplicial map `P → Pᵒᵈ` of order complexes. -/
noncomputable def toDualMap :
    PreAbstractSimplicialComplex.SimplicialMap (orderComplex P).toPreAbstractSimplicialComplex
      (orderComplex Pᵒᵈ).toPreAbstractSimplicialComplex where
  toFun := OrderDual.toDual
  map_face' := by
    intro σ hσ
    rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex, mem_orderComplex_iff] at hσ ⊢
    refine ⟨Finset.image_nonempty.mpr hσ.1, ?_⟩
    rw [Finset.coe_image]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact (hσ.2 ha hb fun h => hne (congrArg _ h)).symm

/-- The order complexes of `P` and of its dual have one realisation. -/
noncomputable def dualHomeomorph : OrdReal Pᵒᵈ ≃ₜ OrdReal P :=
  (ofDualMap P).realizationHomeomorph (toDualMap P)
    (by
      apply DFunLike.coe_injective
      funext x
      rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
        PreAbstractSimplicialComplex.SimplicialMap.coe_id]
      rfl)
    (by
      apply DFunLike.coe_injective
      funext x
      rw [PreAbstractSimplicialComplex.SimplicialMap.coe_comp,
        PreAbstractSimplicialComplex.SimplicialMap.coe_id]
      rfl)

variable {P}

lemma support_dualHomeomorph (x : OrdReal Pᵒᵈ) :
    (dualHomeomorph P x).val.support = x.val.support.image OrderDual.ofDual := by
  rw [dualHomeomorph, PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply]
  exact TauCeti.PreAbstractSimplicialComplex.SimplicialMap.support_realizationMap (ofDualMap P) x

lemma dualHomeomorph_val (x : OrdReal Pᵒᵈ) :
    (dualHomeomorph P x).val = Finsupp.mapDomain OrderDual.ofDual x.val := by
  rw [dualHomeomorph, PreAbstractSimplicialComplex.SimplicialMap.realizationHomeomorph_apply]
  exact PreAbstractSimplicialComplex.SimplicialMap.realizationMap_val (ofDualMap P) x

end OrdReal

omit [PartialOrder P] in
/-- A continuous affine map commutes with combinations whose weights sum to one. -/
lemma continuousAffineMap_map_sum_smul {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (g : E →ᴬ[ℝ] F)
    (s : Finset P) (w : P → ℝ) (v : P → E) (hw : ∑ i ∈ s, w i = 1) :
    g (∑ i ∈ s, w i • v i) = ∑ i ∈ s, w i • g (v i) := by
  have hdec (z : E) : g z = g.toAffineMap.linear z + g 0 :=
    congrFun (AffineMap.decomp g.toAffineMap) z
  rw [hdec, map_sum]
  simp only [hdec (v _), smul_add, Finset.sum_add_distrib, map_smul, ← Finset.sum_smul, hw,
    one_smul]

open OrdReal in
/-- **A common subdivision for a PL comparison.**  Let `H : |Δ B| ≅ |Δ C|` realise `f` on finite
posets.  Then there are a finite poset `R`, a monotone `r : R → B` and a homeomorphism
`A : |Δ R| ≅ |Δ B|` realising `r`, such that `A` and `H ∘ A` (which realises `f ∘ r`) are both
linear in ambient barycentric coordinates.  `R` is the face poset, ordered by reverse inclusion,
of a subdivision of `|Δ B|` on whose simplices `H` is affine; `A` sends a face to its barycentre.
-/
theorem RealisedBy.exists_subdivision {B C : Type u} [PartialOrder B] [PartialOrder C] [Finite B]
    [Finite C] {f : B → C} {H : OrdReal B ≃ₜ OrdReal C} (hH : RealisedBy f H) :
    ∃ (R : Type u) (_ : PartialOrder R) (_ : Fintype R) (r : R →o B)
      (A : OrdReal R ≃ₜ OrdReal B) (a : (R → ℝ) →L[ℝ] (B → ℝ)) (d : (R → ℝ) →L[ℝ] (C → ℝ)),
      RealisedBy r A ∧ RealisedBy (f ∘ r) (A.trans H) ∧ (∀ x, coords (A x) = a (coords x)) ∧
        ∀ x, coords (H (A x)) = d (coords x) := by
  classical
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  obtain ⟨⟨h, hh, hhH⟩, -⟩ := hH.1
  have hsp : (coordComplex B).space = coords '' univ := by rw [space_coordComplex, image_univ]
  rw [← hsp] at hh
  obtain ⟨J, hJ, hJfin, haff⟩ := hh.exists_isSubdivision_eqOn (finite_faces_coordComplex B)
  let Φ := hJ.coordinateRealizationHomeomorph hJfin
  let β := AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph J.vertexScheme
  let R := (TauCeti.SetLike.Face J.vertexScheme)ᵒᵈ
  have : Finite J.vertices := by
    rw [Geometry.SimplicialComplex.vertices_eq]
    exact (hJfin.biUnion fun s _ => s.finite_toSet).to_subtype
  let : Fintype R := Fintype.ofFinite _
  let δ : OrdReal R ≃ₜ AbstractSimplicialComplex.Realization
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        J.vertexScheme.toPreAbstractSimplicialComplex) := dualHomeomorph _
  have hδval (x : OrdReal R) : (δ x).val = Finsupp.mapDomain OrderDual.ofDual x.val :=
    dualHomeomorph_val x
  have hδsupp (x : OrdReal R) : (δ x).val.support = x.val.support.image OrderDual.ofDual :=
    support_dualHomeomorph x
  let A : OrdReal R ≃ₜ OrdReal B := δ.trans (β.trans Φ)
  -- `A` is linear in barycentric coordinates.
  let L : (R →₀ ℝ) →ₗ[ℝ] (B → ℝ) :=
    Finsupp.linearCombination ℝ (Subtype.val : J.vertices → B → ℝ) ∘ₗ
      AbstractSimplicialComplex.barycentricSubdivisionLinearMap J.vertexScheme ∘ₗ
        Finsupp.lmapDomain ℝ ℝ OrderDual.ofDual
  have hβval (y : AbstractSimplicialComplex.Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      J.vertexScheme.toPreAbstractSimplicialComplex)) :
      (β y).val = AbstractSimplicialComplex.barycentricSubdivisionLinearMap J.vertexScheme y.val := by
    rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply,
      AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val]
  have hβsupp (y : AbstractSimplicialComplex.Realization (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      J.vertexScheme.toPreAbstractSimplicialComplex)) (v : J.vertices) :
      v ∈ (β y).val.support ↔ ∃ τ ∈ y.val.support, v ∈ τ.val := by
    rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply]
    exact AbstractSimplicialComplex.mem_support_barycentricSubdivisionRealizationMap _ y
  have hAL (x : OrdReal R) : coords (A x) = L x.val := by
    change ⇑(Φ (β (δ x))).val = _
    rw [Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
      Geometry.SimplicialComplex.realizationToAmbient_apply, hβval, hδval]
    rfl
  obtain ⟨a, ha⟩ := exists_clm_coords L
  -- The support of `β (δ x)` is the largest face in the support of `x`.
  have hsupp (x : OrdReal R) :
      (β (δ x)).val.support = (OrderDual.ofDual (leastVertex x)).val := by
    ext v
    rw [hβsupp, hδsupp]
    constructor
    · rintro ⟨τ, hτ, hv⟩
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hτ
      exact (leastVertex_le x hσ : _) hv
    · intro hv
      exact ⟨_, Finset.mem_image_of_mem _ (leastVertex_mem x), hv⟩
  have hlv (σ : R) :
      leastVertex (AbstractSimplicialComplex.vertex (orderComplex R) σ) = σ :=
    vertex_mem_dualCell σ
  have hsub {x y : OrdReal R} (hxy : OrderDual.ofDual (leastVertex y) ≤
      OrderDual.ofDual (leastVertex x)) : (A y).val.support ⊆ (A x).val.support := by
    apply hJ.support_coordinateRealizationHomeomorph_subset hJfin
    change (β (δ y)).val.support ⊆ (β (δ x)).val.support
    rw [hsupp, hsupp]
    exact hxy
  let r : R →o B :=
    ⟨fun σ => leastVertex (A (AbstractSimplicialComplex.vertex (orderComplex R) σ)), fun σ τ hστ =>
      leastVertex_le_of_support_subset (hsub (by rw [hlv, hlv]; exact hστ))⟩
  have hAr : CarriesCells r A := fun x =>
    leastVertex_eq_of_support_eq ((hsub (by rw [hlv])).antisymm (hsub (by rw [hlv])))
  have hA : RealisedBy r A :=
    ⟨isPLHomeo_of_isPLOnCells A ⟨a, TauCeti.isPLOn_continuousAffineMap a.toContinuousAffineMap _,
      fun x _ => by rw [ha, hAL]⟩, hAr⟩
  -- `H ∘ A` is linear in barycentric coordinates: `H` is affine on the closed simplex of `J`
  -- containing the image of each closed simplex of `|Δ R|`.
  let p : R → C → ℝ := fun σ => coords (H (A (AbstractSimplicialComplex.vertex (orderComplex R) σ)))
  let L' : (R →₀ ℝ) →ₗ[ℝ] (C → ℝ) := Finsupp.linearCombination ℝ p
  obtain ⟨d, hd⟩ := exists_clm_coords L'
  have hvert (σ : R) : L (Finsupp.single σ 1) =
      coords (A (AbstractSimplicialComplex.vertex (orderComplex R) σ)) := by
    rw [hAL, AbstractSimplicialComplex.vertex_val]
  have hmem {x y : OrdReal R} (hxy : OrderDual.ofDual (leastVertex y) ≤
      OrderDual.ofDual (leastVertex x)) :
      coords (A y) ∈ convexHull ℝ ((OrderDual.ofDual (leastVertex x)).val.map
        (Function.Embedding.subtype (· ∈ J.vertices)) : Set (B → ℝ)) := by
    obtain ⟨z, hz⟩ := (AbstractSimplicialComplex.mem_range_faceInclusion_iff _
      (OrderDual.ofDual (leastVertex x)) (β (δ y))).2 (by rw [hsupp]; exact hxy)
    change ⇑(Φ (β (δ y))).val ∈ _
    rw [Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply, ← hz]
    exact Geometry.SimplicialComplex.realizationToAmbient_faceInclusion_mem_convexHull _ z
  have hHA (x : OrdReal R) : coords (H (A x)) = L' x.val := by
    obtain ⟨g, hg⟩ := haff _ (Geometry.SimplicialComplex.mem_vertexScheme_iff.1
      (OrderDual.ofDual (leastVertex x)).property)
    have hHg {y : OrdReal R} (hxy : OrderDual.ofDual (leastVertex y) ≤
        OrderDual.ofDual (leastVertex x)) : coords (H (A y)) = g (coords (A y)) := by
      rw [← hhH _ (mem_univ _)]
      exact hg (hmem hxy)
    rw [hHg le_rfl, hAL, linearMap_eq_sum_support,
      continuousAffineMap_map_sum_smul _ _ _ _
        (AbstractSimplicialComplex.Realization.sum_eq_one_of_support_subset _ x subset_rfl),
      Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [hvert, ← hHg (by rw [hlv]; exact leastVertex_le x hσ)]
  have hD : RealisedBy (f ∘ r) (A.trans H) :=
    ⟨isPLHomeo_of_isPLOnCells _ ⟨d, TauCeti.isPLOn_continuousAffineMap d.toContinuousAffineMap _,
      fun x _ => by rw [hd, Homeomorph.trans_apply, hHA]⟩, hH.2.comp hAr⟩
  exact ⟨R, inferInstance, inferInstance, r, A, a, d, hA, hD, fun x => by rw [ha, hAL],
    fun x => by rw [hd, hHA]⟩

end FCT.Geometry
