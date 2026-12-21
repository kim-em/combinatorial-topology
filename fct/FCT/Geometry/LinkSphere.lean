module

public import FCT.Geometry.LinearHomeo
public import FCT.Geometry.MarkedPair
public import TauCeti.Topology.PL.Product
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Links of interior vertices are PL spheres

Let `z` be an element of a finite poset `P` and let `a : (P → ℝ) →L ℝᵈ` be a continuous linear map
of ambient barycentric coordinates that is injective on the closed dual cell `spanned (Ici z)` and
sends the vertex of `z` into the interior of the image of that cell.  Then the link
`spanned (Ioi z)` is a PL sphere of dimension `d - 1`: there is a homeomorphism onto the boundary
of the unit cube of `ℝᵈ`, PL in both directions (`exists_isPLChart_spanned_Ioi`,
`standardSpherePair_spanned_Ioi`).  Such a map is a **cell frame** (`HasCellFrame`).

Both follow from a general chart from cones (`exists_isPLChart_of_cone`,
`standardSpherePair_of_cone`).  Let `S` be a set of vertices and `Λ` a map, PL on the coordinate
image of `spanned S`, such that `(y, t) ↦ t • Λ y` is a bijection of `spanned S × (0, ∞)` onto
`ℝʳ ∖ 0`.  Then `spanned S` is a PL `(r - 1)`-sphere, and a marked set that is the preimage of a
coordinate plane `ℝˢ` under `Λ` makes it a standard `(r, s)` sphere pair.  The proof is a
pseudo-radial projection.

* The span is subdivided so that `Λ`, its norm and its distance from `ℝˢ` are affine on each
  simplex (`exists_subdivision_isPLOn`, the subdivision of `RealisedBy.exists_subdivision` for one
  PL function, here with values in `ℝʳ × ℝ × ℝ`).  Then each simplex lies in the cone over one face
  of the cube: a dual vector norming an interior point norms all its vertices.
* Sending each vertex `u` of the subdivision to `Λ u / ‖Λ u‖` and extending linearly maps each
  simplex into one facet of the cube.  This map is a reparametrisation of the radial projection
  within each simplex, hence a bijection onto the cube boundary, linear in barycentric
  coordinates, with a PL inverse (Tau Ceti `isPiecewiseAffineOn_image_of_leftInvOn`).
* A point lies over `ℝˢ` exactly when the vertices of its support do, because the distance from
  `ℝˢ` is affine and nonnegative on the simplex; reweighting keeps the support.

For the cell frame, `Λ = a · - a (vertex z)` on `spanned (Ioi z)`: every ray from `a (vertex z)`
meets the image of the link exactly once (`eq_of_smul_sub_eq`, `exists_ray`), because the closed
cell is the cone from `vertex z` on the link, `a` is injective on it, and `a (vertex z)` is
interior.

This is the PL core of the sphere clause of Wei's `distinguished` (Wei `sphere_of_projection`,
`interior_link`, statements only), and gives the link charts of the
necessity half of Prop 3.12 (`FCT.Geometry.FlatLink`).
Only `TauCeti` and Mathlib are imported (with the siblings
`FCT.Geometry.LinearHomeo` and `FCT.Geometry.MarkedPair`).
-/

@[expose] public section

universe u

open Set Topology TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P]

namespace OrdReal

/-- The point of `|Δ P|` with prescribed nonnegative weights summing to one on a chain. -/
noncomputable def ofWeights (w : P →₀ ℝ) (h0 : ∀ p, 0 ≤ w p) (h1 : w.sum (fun _ r => r) = 1)
    (hch : IsChain (· ≤ ·) (w.support : Set P)) : OrdReal P :=
  ⟨w, by
    classical
    have hne : w.support.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
      rw [hne] at h1
      simp at h1
    refine AbstractSimplicialComplex.mem_realization_iff.2
      ⟨w.support, mem_orderComplex_iff.2 ⟨hne, hch⟩, ?_⟩
    rw [Finset.coe_image]
    exact AbstractSimplicialComplex.mem_standardSimplex_iff.2 ⟨h0, h1, subset_rfl⟩⟩

@[simp] lemma ofWeights_val (w : P →₀ ℝ) (h0) (h1) (hch) : (ofWeights w h0 h1 hch).val = w := rfl

lemma coords_nonneg (x : OrdReal P) (p : P) : 0 ≤ coords x p :=
  AbstractSimplicialComplex.Realization.nonneg _ x p

lemma coords_le_one (x : OrdReal P) (p : P) : coords x p ≤ 1 :=
  AbstractSimplicialComplex.Realization.le_one _ x p

end OrdReal

open OrdReal in
/-- **Subdividing for one PL function.**  For a function `f` that is PL on the coordinate image of
`|Δ B|`, `B` finite, there are a finite poset `R` and a bi-PL homeomorphism `A : |Δ R| ≅ |Δ B|`,
linear in ambient barycentric coordinates, such that `f ∘ A` is linear in barycentric coordinates:
its value at a point is the weighted sum of its values at the vertices of the support.  `R` is the
face poset of a subdivision on whose simplices `f` is affine, as in
`RealisedBy.exists_subdivision`. -/
theorem exists_subdivision_isPLOn {B : Type u} [PartialOrder B] [Finite B] {F : Type*}
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {f : (B → ℝ) → F}
    (hf : TauCeti.IsPLOn f (range (coords : OrdReal B → B → ℝ))) :
    ∃ (R : Type u) (_ : PartialOrder R) (_ : Fintype R) (A : OrdReal R ≃ₜ OrdReal B)
      (α : (R → ℝ) →L[ℝ] (B → ℝ)), IsPLHomeo A ∧ (∀ x, coords (A x) = α (coords x)) ∧
        ∀ x : OrdReal R, f (coords (A x)) = ∑ σ ∈ x.val.support,
          x.val σ • f (coords (A (AbstractSimplicialComplex.vertex (orderComplex R) σ))) := by
  classical
  let := Fintype.ofFinite B
  rw [← space_coordComplex] at hf
  obtain ⟨J, hJ, hJfin, haff⟩ := hf.exists_isSubdivision_eqOn (finite_faces_coordComplex B)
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
  let L : (R →₀ ℝ) →ₗ[ℝ] (B → ℝ) :=
    Finsupp.linearCombination ℝ (Subtype.val : J.vertices → B → ℝ) ∘ₗ
      AbstractSimplicialComplex.barycentricSubdivisionLinearMap J.vertexScheme ∘ₗ
        Finsupp.lmapDomain ℝ ℝ OrderDual.ofDual
  have hβval (y : AbstractSimplicialComplex.Realization
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        J.vertexScheme.toPreAbstractSimplicialComplex)) :
      (β y).val = AbstractSimplicialComplex.barycentricSubdivisionLinearMap J.vertexScheme y.val := by
    rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply,
      AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_val]
  have hβsupp (y : AbstractSimplicialComplex.Realization
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        J.vertexScheme.toPreAbstractSimplicialComplex)) (v : J.vertices) :
      v ∈ (β y).val.support ↔ ∃ τ ∈ y.val.support, v ∈ τ.val := by
    rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply]
    exact AbstractSimplicialComplex.mem_support_barycentricSubdivisionRealizationMap _ y
  have hAL (x : OrdReal R) : coords (A x) = L x.val := by
    change ⇑(Φ (β (δ x))).val = _
    rw [Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply,
      Geometry.SimplicialComplex.realizationToAmbient_apply, hβval, hδval]
    rfl
  obtain ⟨α, hα⟩ := exists_clm_coords L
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
  have hvert (σ : R) : L (Finsupp.single σ 1) =
      coords (A (AbstractSimplicialComplex.vertex (orderComplex R) σ)) := by
    rw [hAL, AbstractSimplicialComplex.vertex_val]
  have hmem {x y : OrdReal R} (hxy : OrderDual.ofDual (leastVertex y) ≤
      OrderDual.ofDual (leastVertex x)) :
      coords (A y) ∈ convexHull ℝ ((OrderDual.ofDual (leastVertex x)).val.map
        (Function.Embedding.subtype (· ∈ J.vertices)) : Set (B → ℝ)) := by
    obtain ⟨w, hw⟩ := (AbstractSimplicialComplex.mem_range_faceInclusion_iff _
      (OrderDual.ofDual (leastVertex x)) (β (δ y))).2 (by rw [hsupp]; exact hxy)
    change ⇑(Φ (β (δ y))).val ∈ _
    rw [Geometry.SimplicialComplex.IsSubdivision.coe_coordinateRealizationHomeomorph_apply, ← hw]
    exact Geometry.SimplicialComplex.realizationToAmbient_faceInclusion_mem_convexHull _ w
  have hA : IsPLHomeo A := isPLHomeo_of_isPLOnCells A
    ⟨α, TauCeti.isPLOn_continuousAffineMap α.toContinuousAffineMap _, fun x _ => by rw [hα, hAL]⟩
  refine ⟨R, inferInstance, inferInstance, A, α, hA, fun x => by rw [hα, hAL], fun x => ?_⟩
  obtain ⟨g, hg⟩ := haff _ (Geometry.SimplicialComplex.mem_vertexScheme_iff.1
    (OrderDual.ofDual (leastVertex x)).property)
  have hfg {y : OrdReal R} (hxy : OrderDual.ofDual (leastVertex y) ≤
      OrderDual.ofDual (leastVertex x)) : f (coords (A y)) = g (coords (A y)) := hg (hmem hxy)
  rw [hfg le_rfl, hAL, linearMap_eq_sum_support,
    continuousAffineMap_map_sum_smul _ _ _ _
      (AbstractSimplicialComplex.Realization.sum_eq_one_of_support_subset _ x subset_rfl)]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  rw [hvert, ← hfg (by rw [hlv]; exact leastVertex_le x hσ)]

/-! ### The cube norm is PL -/

lemma exists_abs_eq_norm {d : ℕ} (v : Fin d → ℝ) (hv : v ≠ 0) : ∃ i, |v i| = ‖v‖ := by
  have hd : (Finset.univ : Finset (Fin d)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at h
    exact hv (funext fun i => (h.false i).elim)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup _ hd fun b => ‖v b‖₊
  refine ⟨i, ?_⟩
  rw [Pi.norm_def, hi, coe_nnNorm, Real.norm_eq_abs]

/-- The sup norm of `ℝᵈ` is PL: it is `± vᵢ` on the cone where that coordinate dominates. -/
lemma isPLOn_norm {d : ℕ} (s : Set (Fin d → ℝ)) : TauCeti.IsPLOn (fun v : Fin d → ℝ => ‖v‖) s := by
  classical
  let sg : Bool → ℝ := fun b => if b then 1 else -1
  let ℓ : Fin d × Bool → (Fin d → ℝ) →L[ℝ] ℝ := fun k => sg k.2 • ContinuousLinearMap.proj k.1
  let lead : Option (Fin d × Bool) → (Fin d → ℝ) →L[ℝ] ℝ := fun o => o.elim 0 ℓ
  let C : Option (Fin d × Bool) → Set (Fin d → ℝ) := fun o =>
    {v | ∀ k : Fin d × Bool, ((ℓ k - lead o : (Fin d → ℝ) →L[ℝ] ℝ).toContinuousAffineMap) v ≤ 0}
  have eC (o) (k) (v : Fin d → ℝ) :
      ((ℓ k - lead o : (Fin d → ℝ) →L[ℝ] ℝ).toContinuousAffineMap) v = ℓ k v - lead o v := rfl
  have eT (i : Fin d) (v : Fin d → ℝ) : ℓ (i, true) v = v i := by
    change (if true then (1 : ℝ) else -1) * v i = v i
    simp
  have eF (i : Fin d) (v : Fin d → ℝ) : ℓ (i, false) v = - v i := by
    change (if false then (1 : ℝ) else -1) * v i = - v i
    simp
  have e0 (v : Fin d → ℝ) : lead none v = 0 := rfl
  have eS (k) (v : Fin d → ℝ) : lead (some k) v = ℓ k v := rfl
  have hℓ (k) (v : Fin d → ℝ) : ℓ k v ≤ ‖v‖ := by
    have := norm_le_pi_norm v k.1
    rw [Real.norm_eq_abs] at this
    rcases k with ⟨j, _ | _⟩
    · rw [eF]; linarith [neg_abs_le (v j)]
    · rw [eT]; linarith [le_abs_self (v j)]
  have hle (o) (v : Fin d → ℝ) (hv : v ∈ C o) : ‖v‖ ≤ lead o v := by
    have h (k) : ℓ k v ≤ lead o v := by
      have := hv k
      rw [eC, sub_nonpos] at this
      exact this
    have h0 : 0 ≤ lead o v := by
      by_cases hd : IsEmpty (Fin d)
      · rcases o with _ | k
        · rw [e0]
        · exact (hd.false k.1).elim
      · obtain ⟨i⟩ := not_isEmpty_iff.1 hd
        have h1 := h (i, true)
        have h2 := h (i, false)
        rw [eT] at h1
        rw [eF] at h2
        linarith
    refine (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_
    have h1 := h (i, true)
    have h2 := h (i, false)
    rw [eT] at h1
    rw [eF] at h2
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hge (o) (v : Fin d → ℝ) : lead o v ≤ ‖v‖ := by
    rcases o with _ | k
    · rw [e0]; exact norm_nonneg _
    · rw [eS]; exact hℓ k v
  refine (TauCeti.isPiecewiseAffineOn_of_finite (C := C)
    (A := fun o => (lead o).toContinuousAffineMap) (fun o => ?_) (fun v _ => ?_)
    (fun o v hv => ?_)).isPLOn
  · exact TauCeti.isConvexPolyhedron_setOf_forall _
  · by_cases hv : v = 0
    · refine mem_iUnion.2 ⟨none, fun k => ?_⟩
      rw [eC, e0, hv, map_zero, sub_zero]
    · obtain ⟨i, hi⟩ := exists_abs_eq_norm v hv
      have hl : ∃ k, ℓ k v = ‖v‖ := by
        by_cases h0 : 0 ≤ v i
        · exact ⟨(i, true), by rw [eT, ← hi, abs_of_nonneg h0]⟩
        · exact ⟨(i, false), by rw [eF, ← hi, abs_of_neg (not_le.1 h0)]⟩
      obtain ⟨k₀, hk₀⟩ := hl
      refine mem_iUnion.2 ⟨some k₀, fun k => ?_⟩
      rw [eC, eS, hk₀, sub_nonpos]
      exact hℓ k v
  · exact le_antisymm (hle o v hv.2) (hge o v)

/-! ### Reweighting and linear decompositions -/

namespace OrdReal

variable {R : Type*} [PartialOrder R] [Fintype R]

lemma sum_coords (x : OrdReal R) : ∑ σ, coords x σ = 1 :=
  AbstractSimplicialComplex.Realization.sum_eq_one_of_support_subset _ x (Finset.subset_univ _)

/-- A continuous linear map of coordinates is the weighted sum of its values at the vertices. -/
lemma clm_coords_eq_sum [DecidableEq R] {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (L : (R → ℝ) →L[ℝ] V) (x : OrdReal R) :
    L (coords x) = ∑ σ, coords x σ • L (coords (AbstractSimplicialComplex.vertex (orderComplex R) σ)) := by
  have hv (σ : R) : coords (AbstractSimplicialComplex.vertex (orderComplex R) σ) =
      Pi.single σ 1 := by
    funext τ
    unfold coords
    rw [AbstractSimplicialComplex.vertex_val, Finsupp.single_apply, Pi.single_apply, eq_comm]
  simp_rw [hv]
  conv_lhs => rw [pi_eq_sum_univ (coords x)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul]
  congr 2
  funext τ
  rw [Pi.single_apply]
  simp only [eq_comm]

lemma sum_mul_pos (x : OrdReal R) {ρ : R → ℝ} (hρ : ∀ σ, 0 < ρ σ) :
    0 < ∑ τ, coords x τ * ρ τ :=
  lt_of_lt_of_le (mul_pos (lt_of_le_of_ne (coords_nonneg x (leastVertex x))
    (Ne.symm (Finsupp.mem_support_iff.1 (leastVertex_mem x)))) (hρ _))
    (Finset.single_le_sum (fun τ _ => mul_nonneg (coords_nonneg x τ) (hρ τ).le)
      (Finset.mem_univ _))

/-- The point of `|Δ R|` with the weights of `x` multiplied by `ρ > 0` and renormalised. -/
noncomputable def reweight (x : OrdReal R) (ρ : R → ℝ) (hρ : ∀ σ, 0 < ρ σ) : OrdReal R :=
  ofWeights (Finsupp.equivFunOnFinite.symm fun σ => coords x σ * ρ σ / ∑ τ, coords x τ * ρ τ)
    (fun σ => div_nonneg (mul_nonneg (coords_nonneg x σ) (hρ σ).le) (sum_mul_pos x hρ).le)
    (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      simp_rw [div_eq_mul_inv]
      rw [← Finset.sum_mul, mul_inv_cancel₀ (sum_mul_pos x hρ).ne'])
    ((support_isChain x).mono fun σ hσ => by
      have hσ' := Finsupp.mem_support_iff.1 hσ
      simp only [Finsupp.coe_equivFunOnFinite_symm] at hσ'
      exact Finsupp.mem_support_iff.2 fun h0 => hσ' (by
        rw [show coords x σ = 0 from h0, zero_mul, zero_div]))

lemma coords_reweight (x : OrdReal R) (ρ : R → ℝ) (hρ : ∀ σ, 0 < ρ σ) (σ : R) :
    coords (reweight x ρ hρ) σ = coords x σ * ρ σ / ∑ τ, coords x τ * ρ τ := rfl

end OrdReal

/-! ### Rays from the apex of a cell -/

section Rays

open OrdReal

variable [DecidableEq P] {z : P} {d : ℕ} {a : (P → ℝ) →L[ℝ] (Fin d → ℝ)}

local notation "vz" => AbstractSimplicialComplex.vertex (orderComplex P) z

lemma coords_vertex_apply (p : P) : coords vz p = if p = z then 1 else 0 := by
  unfold coords
  rw [AbstractSimplicialComplex.vertex_val, Finsupp.single_apply]

omit [DecidableEq P] in
lemma coords_apply_eq_zero_of_mem_spanned_Ioi {x : OrdReal P} (hx : x ∈ spanned (Ioi z)) :
    coords x z = 0 :=
  Finsupp.notMem_support_iff.1 fun hz => lt_irrefl z (hx hz)

/-- The segment from the apex `vertex z` to a point of the link lies in the closed cell. -/
lemma exists_cone {x : OrdReal P} (hx : x ∈ spanned (Ioi z)) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ w ∈ spanned (Ici z), coords w = (1 - t) • coords vz + t • coords x := by
  have hvz : (vz).val.support ⊆ {z} := by
    rw [AbstractSimplicialComplex.vertex_val]
    exact Finsupp.support_single_subset
  have hface : (vz).val.support ∪ x.val.support ∈ orderComplex P := by
    rw [mem_orderComplex_iff]
    refine ⟨⟨leastVertex x, Finset.mem_union_right _ (leastVertex_mem x)⟩, ?_⟩
    refine IsChain.mono ?_ ((support_isChain x).insert fun q hq _ => Or.inl (hx hq).le)
    rw [Finset.coe_union]
    exact union_subset ((Finset.coe_subset.2 hvz).trans (by simp)) (subset_insert _ _)
  refine ⟨⟨_, AbstractSimplicialComplex.lineMap_mem_realization hface ⟨t, ht0, ht1⟩⟩, ?_, ?_⟩
  · intro p hp
    have hp' : (AffineMap.lineMap (vz).val x.val t) p ≠ 0 := Finsupp.mem_support_iff.1 hp
    rw [AffineMap.lineMap_apply_module] at hp'
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hp'
    by_cases hpz : p = z
    · exact hpz ▸ le_refl z
    · have : x.val p ≠ 0 := by
        intro h0
        apply hp'
        rw [h0, show (vz).val p = 0 by simp [Ne.symm hpz]]
        ring
      exact (hx (Finsupp.mem_support_iff.2 this)).le
  · change ⇑(AffineMap.lineMap (vz).val x.val t) = _
    rw [AffineMap.lineMap_apply_module]
    rfl

variable (ha : InjOn a (coords '' spanned (Ici z)))
include ha

/-- The image of a link point is not the image of the apex. -/
lemma sub_ne_zero_of_mem_spanned_Ioi {x : OrdReal P} (hx : x ∈ spanned (Ioi z)) :
    a (coords x) - a (coords vz) ≠ 0 := by
  intro h
  have hvz : vz ∈ spanned (Ici z) := by
    intro p hp
    rw [AbstractSimplicialComplex.vertex_val] at hp
    have := Finsupp.support_single_subset hp
    rw [Finset.mem_singleton] at this
    exact this ▸ le_refl z
  have := ha ⟨x, spanned_mono (fun _ h => le_of_lt h) hx, rfl⟩ ⟨_, hvz, rfl⟩ (sub_eq_zero.1 h)
  have h1 := congrFun this z
  rw [coords_apply_eq_zero_of_mem_spanned_Ioi hx, coords_vertex_apply] at h1
  simp at h1

/-- **A ray from the apex meets the link at most once.** -/
lemma eq_of_smul_sub_eq {x x' : OrdReal P} (hx : x ∈ spanned (Ioi z)) (hx' : x' ∈ spanned (Ioi z))
    {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h : s • (a (coords x) - a (coords vz)) = s' • (a (coords x') - a (coords vz))) : x = x' := by
  -- reduce to `s ≤ s'`
  suffices key : ∀ {x x' : OrdReal P}, x ∈ spanned (Ioi z) → x' ∈ spanned (Ioi z) →
      ∀ {s s' : ℝ}, 0 < s → s ≤ s' →
        s • (a (coords x) - a (coords vz)) = s' • (a (coords x') - a (coords vz)) → x = x' by
    rcases le_total s s' with hss | hss
    · exact key hx hx' hs hss h
    · exact (key hx' hx hs' hss h.symm).symm
  intro x x' hx hx' s s' hs hss h
  have hs'0 : 0 < s' := hs.trans_le hss
  set t := s / s' with ht
  have ht0 : 0 ≤ t := (div_pos hs hs'0).le
  have ht1 : t ≤ 1 := (div_le_one hs'0).2 hss
  obtain ⟨w, hw, hwc⟩ := exists_cone hx ht0 ht1
  have hIci : spanned (Ioi z) ⊆ spanned (Ici z) := spanned_mono fun _ h => le_of_lt h
  have himg : a (coords x') = a (coords w) := by
    have h2 : a (coords x') - a (coords vz) = t • (a (coords x) - a (coords vz)) := by
      rw [ht, div_eq_inv_mul, mul_smul, h, smul_smul, inv_mul_cancel₀ hs'0.ne', one_smul]
    rw [hwc, map_add, map_smul, map_smul]
    rw [sub_eq_iff_eq_add] at h2
    rw [h2, smul_sub, sub_smul, one_smul]
    abel
  have hcw := ha ⟨x', hIci hx', rfl⟩ ⟨w, hw, rfl⟩ himg
  have hz := congrFun hcw z
  rw [hwc, coords_apply_eq_zero_of_mem_spanned_Ioi hx'] at hz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coords_vertex_apply,
    coords_apply_eq_zero_of_mem_spanned_Ioi hx] at hz
  have ht' : t = 1 := by simp at hz; linarith
  rw [ht', sub_self, zero_smul, one_smul, zero_add] at hwc
  exact coords_injective (hcw.trans hwc).symm

/-- **Every ray from the apex meets the link**, when the apex is interior to the image of the
closed cell. -/
lemma exists_ray (hint : a (coords vz) ∈ interior (a '' (coords '' spanned (Ici z))))
    {q : Fin d → ℝ} (hq : q ≠ 0) :
    ∃ x ∈ spanned (Ioi z), ∃ s : ℝ, 0 < s ∧ a (coords x) - a (coords vz) = s • q := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
  set δ := ε / (2 * ‖q‖) with hδ
  have hδ0 : 0 < δ := div_pos hε (by positivity)
  have hmem : a (coords vz) + δ • q ∈ Metric.ball (a (coords vz)) ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hδ0, hδ, div_mul_eq_mul_div, mul_div_mul_right _ _ hq'.ne']
    linarith
  obtain ⟨_, ⟨w, hw, rfl⟩, hwq⟩ := hball hmem
  set t₀ := coords w z with ht₀
  set m := 1 - t₀ with hm
  have hS : ∀ y : OrdReal P, y.val.support ⊆ insert z w.val.support →
      ∑ p ∈ insert z w.val.support, coords y p = 1 := fun y hy =>
    AbstractSimplicialComplex.Realization.sum_eq_one_of_support_subset _ y hy
  have hvzS : (vz).val.support ⊆ insert z w.val.support := by
    rw [AbstractSimplicialComplex.vertex_val]
    exact Finsupp.support_single_subset.trans (by simp)
  have hm0 : m ≠ 0 := by
    intro h0
    have hwz : coords w = coords vz := by
      funext p
      rw [coords_vertex_apply]
      split_ifs with hp
      · rw [hp]; linarith
      · by_contra hne
        have hpos : 0 < coords w p := lt_of_le_of_ne (coords_nonneg w p) (Ne.symm hne)
        have h1 := hS w (Finset.subset_insert _ _)
        have h2 : coords w z + coords w p ≤ ∑ q ∈ insert z w.val.support, coords w q := by
          rw [← Finset.sum_pair (Ne.symm hp)]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun q _ _ => coords_nonneg w q
          intro q hq
          rcases Finset.mem_insert.1 hq with rfl | hq
          · exact Finset.mem_insert_self _ _
          · rw [Finset.mem_singleton] at hq
            subst hq
            exact Finset.mem_insert_of_mem (Finsupp.mem_support_iff.2 hne)
        linarith
    rw [hwz] at hwq
    have h' : δ • q = 0 := by
      have := congrArg (· - a (coords vz)) hwq
      simpa using this.symm
    rw [smul_eq_zero] at h'
    exact h'.elim hδ0.ne' hq
  let v : P →₀ ℝ := m⁻¹ • w.val.erase z
  have hv (p : P) : v p = if p = z then 0 else m⁻¹ * coords w p := by
    simp only [v, smul_apply, smul_eq_mul, Finsupp.erase_apply, coords]
    split_ifs <;> simp
  have hid (p : P) : coords w p = t₀ * coords vz p + m * v p := by
    rw [hv, coords_vertex_apply]
    split_ifs with hp
    · rw [hp]; ring
    · field_simp; ring
  have hvsupp : v.support ⊆ w.val.support.erase z := by
    intro p hp
    have hp' := Finsupp.mem_support_iff.1 hp
    rw [hv] at hp'
    split_ifs at hp' with hpz
    · exact absurd rfl hp'
    · refine Finset.mem_erase.2 ⟨hpz, Finsupp.mem_support_iff.2 fun h0 => hp' ?_⟩
      change m⁻¹ * w.val p = 0
      rw [h0, mul_zero]
  have hvS : v.support ⊆ insert z w.val.support :=
    hvsupp.trans ((Finset.erase_subset _ _).trans (Finset.subset_insert _ _))
  have h0 (p : P) : 0 ≤ v p := by
    rw [hv]
    split_ifs
    · exact le_refl 0
    · have : 0 < m := by
        have := coords_le_one w z
        exact lt_of_le_of_ne (by linarith) (Ne.symm hm0)
      exact mul_nonneg (inv_nonneg.2 this.le) (coords_nonneg w p)
  have h1 : v.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_of_support_subset v hvS _ fun _ _ => rfl]
    have hw1 := hS w (Finset.subset_insert _ _)
    have hz1 := hS vz hvzS
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum, hz1, mul_one] at hw1
    have : m * ∑ p ∈ insert z w.val.support, v p = m := by linarith
    exact mul_left_cancel₀ hm0 (this.trans (mul_one m).symm)
  have hch : IsChain (· ≤ ·) (v.support : Set P) :=
    (support_isChain w).mono (Finset.coe_subset.2 (hvsupp.trans (Finset.erase_subset _ _)))
  let x := ofWeights v h0 h1 hch
  have hx : x ∈ spanned (Ioi z) := by
    intro p hp
    have hp' := Finset.mem_erase.1 (hvsupp hp)
    exact lt_of_le_of_ne (hw (Finset.mem_coe.2 hp'.2)) (Ne.symm hp'.1)
  refine ⟨x, hx, δ / m, div_pos hδ0 (lt_of_le_of_ne (by linarith [coords_le_one w z])
    (Ne.symm hm0)), ?_⟩
  have hcw : coords w = t₀ • coords vz + m • coords x := funext fun p => hid p
  rw [hcw, map_add, map_smul, map_smul, add_comm] at hwq
  have : m • (a (coords x) - a (coords vz)) = δ • q := by
    rw [smul_sub, hm, sub_smul, one_smul]
    rw [hm] at hwq
    linear_combination (norm := module) hwq
  rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ hm0, one_smul]

end Rays

/-! ### Spanned sets as realisations -/

section LinkEmbedding

open OrdReal

variable [DecidableEq P] (S : Set P)

/-- The inclusion of a set of vertices. -/
def linkIncl : S →o P := ⟨Subtype.val, fun _ _ h => h⟩

variable {S}

lemma coords_map_linkIncl (y : OrdReal S) (q : S) :
    coords (map (linkIncl S) y) q = coords y q := by
  classical
  rw [coords_map]
  change ∑ p ∈ y.val.support, (if p.val = q.val then coords y p else 0) = _
  simp_rw [Subtype.val_inj]
  rw [Finset.sum_ite_eq']
  split_ifs with hq
  · rfl
  · exact (Finsupp.notMem_support_iff.1 hq).symm

lemma coords_map_linkIncl_of_notMem (y : OrdReal S) {p : P} (hp : p ∉ S) :
    coords (map (linkIncl S) y) p = 0 := by
  classical
  rw [coords_map]
  refine Finset.sum_eq_zero fun q _ => ?_
  split_ifs with h
  · exact absurd (h ▸ q.2) hp
  · rfl

lemma map_linkIncl_mem (y : OrdReal S) : map (linkIncl S) y ∈ spanned S := by
  intro p hp
  by_contra h
  exact Finsupp.mem_support_iff.1 hp (coords_map_linkIncl_of_notMem y h)

lemma injective_map_linkIncl : Function.Injective (map (linkIncl S)) := fun y y' h =>
  coords_injective (funext fun q => by
    rw [← coords_map_linkIncl, ← coords_map_linkIncl, h])

lemma exists_map_linkIncl_eq {x : OrdReal P} (hx : x ∈ spanned S) :
    ∃ y, map (linkIncl S) y = x := by
  classical
  let w : S →₀ ℝ := x.val.subtypeDomain (· ∈ S)
  have h1 : w.sum (fun _ r => r) = 1 := by
    exact (Finsupp.sum_subtypeDomain_index (h := fun _ r => r) (fun p hp => hx hp)).trans
      (AbstractSimplicialComplex.Realization.sum_eq_one _ x)
  have hch : IsChain (· ≤ ·) (w.support : Set S) := by
    intro q hq q' hq' hne
    have hq₁ : w q ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hq)
    have hq₂ : w q' ≠ 0 := Finsupp.mem_support_iff.1 (Finset.mem_coe.1 hq')
    have := support_isChain x (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hq₁))
      (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 hq₂))
      (fun h => hne (Subtype.ext h))
    exact this
  refine ⟨ofWeights w (fun q => coords_nonneg x q.val) h1 hch, coords_injective (funext fun p => ?_)⟩
  by_cases hp : p ∈ S
  · exact coords_map_linkIncl _ ⟨p, hp⟩
  · rw [coords_map_linkIncl_of_notMem _ hp]
    exact (Finsupp.notMem_support_iff.1 fun h => hp (hx h)).symm

/-- The restriction of ambient coordinates to a set of vertices. -/
noncomputable def linkRes : (P → ℝ) →L[ℝ] (S → ℝ) :=
  ContinuousLinearMap.pi fun q => ContinuousLinearMap.proj q.val

lemma linkRes_coords (y : OrdReal S) : linkRes (coords (map (linkIncl S) y)) = coords y :=
  funext fun q => coords_map_linkIncl y q

end LinkEmbedding

/-! ### The marked plane as a zero set -/

/-- The coordinates of index at least `s`, the defect from the coordinate plane `ℝˢ`. -/
noncomputable def planeDefect (r s : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin r → ℝ) :=
  ContinuousLinearMap.pi fun i => if s ≤ i.val then ContinuousLinearMap.proj i else 0

lemma planeDefect_apply {r s : ℕ} (v : Fin r → ℝ) (i : Fin r) :
    planeDefect r s v i = if s ≤ i.val then v i else 0 := by
  unfold planeDefect
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

lemma norm_planeDefect_eq_zero_iff {r s : ℕ} {v : Fin r → ℝ} :
    ‖planeDefect r s v‖ = 0 ↔ v ∈ coordinatePlane r s := by
  rw [norm_eq_zero, funext_iff]
  refine forall_congr' fun i => ?_
  rw [planeDefect_apply, Pi.zero_apply]
  split_ifs with h
  · exact ⟨fun h' _ => h', fun h' => h' h⟩
  · exact ⟨fun _ h' => absurd h' h, fun _ => rfl⟩

/-! ### The pseudo-radial projection -/

section Sphere

open OrdReal

variable [Fintype P] [DecidableEq P]

omit [DecidableEq P] in
lemma sum_mul_eq_zero_iff {R : Type*} [PartialOrder R] [Fintype R] (x : OrdReal R) {π : R → ℝ}
    (hπ : ∀ σ, 0 ≤ π σ) : ∑ σ, coords x σ * π σ = 0 ↔ ∀ σ, coords x σ ≠ 0 → π σ = 0 := by
  rw [Finset.sum_eq_zero_iff_of_nonneg fun σ _ => mul_nonneg (coords_nonneg x σ) (hπ σ)]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero]
  exact forall_congr' fun σ => or_iff_not_imp_left

/-- **Link charts from cones.**  Let `Λ` be PL on the coordinate image of `spanned S`, with values
in `ℝʳ ∖ 0`, such that `(y, t) ↦ t • Λ y` is a bijection of `spanned S × (0, ∞)` onto `ℝʳ ∖ 0`.
Then `spanned S` has a PL chart onto the boundary of the unit cube of `ℝʳ`, the pseudo-radial
projection of `Λ`, which sends `y` into the coordinate plane `ℝˢ` exactly when `Λ y` lies there.

After a subdivision on whose simplices `Λ`, `‖Λ‖` and the distance `‖planeDefect r s Λ‖` from
`ℝˢ` are affine, each vertex `u` is sent to `Λ u / ‖Λ u‖` and the map is extended linearly. -/
theorem exists_isPLChart_of_cone {S : Set P} {r : ℕ} {Λ : (P → ℝ) → (Fin r → ℝ)}
    (hΛ : TauCeti.IsPLOn Λ (coords '' spanned S)) (h0 : ∀ y ∈ spanned S, Λ (coords y) ≠ 0)
    (hinj : ∀ y ∈ spanned S, ∀ y' ∈ spanned S, ∀ c : ℝ, 0 < c →
      Λ (coords y) = c • Λ (coords y') → y = y')
    (hsurj : ∀ q : Fin r → ℝ, q ≠ 0 → ∃ y ∈ spanned S, ∃ c : ℝ, 0 < c ∧ Λ (coords y) = c • q)
    (s : ℕ) :
    ∃ φ : spanned S ≃ₜ diskBoundary r, IsPLChart (spanned S) (diskBoundary r) φ ∧
      ∀ y : spanned S, (φ y : Fin r → ℝ) ∈ coordinatePlane r s ↔
        Λ (coords (y : OrdReal P)) ∈ coordinatePlane r s := by
  classical
  let ι := map (linkIncl S)
  let push := pushCoords (linkIncl S)
  have hpush (y : OrdReal S) : push (coords y) = coords (ι y) := pushCoords_coords _ y
  -- the function to subdivide for: `Λ`, its norm and its distance from the plane
  let f₀ : (S → ℝ) → (Fin r → ℝ) × ℝ × ℝ := fun w =>
    (Λ (push w), ‖Λ (push w)‖, ‖planeDefect r s (Λ (push w))‖)
  have hf₀ : TauCeti.IsPLOn f₀ (range coords) := by
    have hL : TauCeti.IsPLOn (fun w => Λ (push w)) (range coords) := by
      refine hΛ.comp (TauCeti.isPLOn_continuousAffineMap push.toContinuousAffineMap _) ?_
      rintro _ ⟨y, rfl⟩
      exact ⟨ι y, map_linkIncl_mem y, (hpush y).symm⟩
    refine hL.prodMk (((isPLOn_norm univ).comp hL fun _ _ => mem_univ _).prodMk
      ((isPLOn_norm univ).comp ((TauCeti.isPLOn_continuousAffineMap
        (planeDefect r s).toContinuousAffineMap univ).comp hL fun _ _ => mem_univ _)
        fun _ _ => mem_univ _))
  obtain ⟨R, _, _, A, α, hA, hAα, hsum⟩ := exists_subdivision_isPLOn hf₀
  let vR : R → OrdReal R := fun σ => AbstractSimplicialComplex.vertex (orderComplex R) σ
  let Y : OrdReal R → (Fin r → ℝ) := fun x => Λ (coords (ι (A x)))
  let u : R → (Fin r → ℝ) := fun σ => Y (vR σ)
  have hlink (x : OrdReal R) : ι (A x) ∈ spanned S := map_linkIncl_mem _
  have hY0 (x : OrdReal R) : Y x ≠ 0 := h0 _ (hlink x)
  let ρ : R → ℝ := fun σ => ‖u σ‖
  let π : R → ℝ := fun σ => ‖planeDefect r s (u σ)‖
  have hρ (σ : R) : 0 < ρ σ := norm_pos_iff.2 (hY0 _)
  have hρ' (σ : R) : 0 < (ρ σ)⁻¹ := inv_pos.2 (hρ σ)
  have hf₀A (x : OrdReal R) : f₀ (coords (A x)) =
      (Y x, ‖Y x‖, ‖planeDefect r s (Y x)‖) := by
    simp only [f₀, Y, hpush]
  -- the three components are affine in barycentric coordinates
  have hsum' (x : OrdReal R) : (Y x, ‖Y x‖, ‖planeDefect r s (Y x)‖) =
      ∑ σ, coords x σ • (u σ, ρ σ, π σ) := by
    rw [← hf₀A, hsum x]
    refine Finset.sum_subset (Finset.subset_univ _) (fun σ _ hσ => ?_) |>.trans ?_
    · rw [show x.val σ = 0 from Finsupp.notMem_support_iff.1 hσ, zero_smul]
    · exact Finset.sum_congr rfl fun σ _ => by rw [hf₀A]; rfl
  have hY (x : OrdReal R) : Y x = ∑ σ, coords x σ • u σ := by
    have h := congrArg Prod.fst (hsum' x)
    simpa [Prod.fst_sum] using h
  have hnorm (x : OrdReal R) : ‖Y x‖ = ∑ σ, coords x σ * ρ σ := by
    have h := congrArg (fun p => p.2.1) (hsum' x)
    simpa [Prod.snd_sum, Prod.fst_sum] using h
  have hdef (x : OrdReal R) : ‖planeDefect r s (Y x)‖ = ∑ σ, coords x σ * π σ := by
    have h := congrArg (fun p => p.2.2) (hsum' x)
    simpa [Prod.snd_sum] using h
  -- the pseudo-radial map: each vertex is pushed radially to the cube boundary
  let β : (R → ℝ) →L[ℝ] (Fin r → ℝ) :=
    ∑ σ, (ContinuousLinearMap.proj σ).smulRight ((ρ σ)⁻¹ • u σ)
  have hβ (w : R → ℝ) : β w = ∑ σ, w σ • ((ρ σ)⁻¹ • u σ) := by
    simp [β]
  -- every point goes to the cube boundary: a dual vector norming `Y x` norms all its vertices
  have hβ1 (x : OrdReal R) : ‖β (coords x)‖ = 1 := by
    obtain ⟨g, hg1, hgY⟩ := exists_dual_vector'' ℝ (Y x)
    have hgle (v : Fin r → ℝ) : g v ≤ ‖v‖ := by
      have h1 := g.le_opNorm v
      have h2 : ‖g‖ * ‖v‖ ≤ ‖v‖ := by
        nlinarith [norm_nonneg v, norm_nonneg g]
      exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (h1.trans h2))
    have hterm : ∀ σ ∈ (Finset.univ : Finset R), 0 ≤ coords x σ * (ρ σ - g (u σ)) :=
      fun σ _ => mul_nonneg (coords_nonneg x σ) (sub_nonneg.2 (hgle _))
    have hgsum : g (Y x) = ∑ σ, coords x σ * g (u σ) := by
      rw [hY, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hzero : ∑ σ, coords x σ * (ρ σ - g (u σ)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← hnorm, ← hgsum, hgY, RCLike.ofReal_real_eq_id,
        id_eq, sub_self]
    have heach (σ : R) : coords x σ * (ρ σ - g (u σ)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hzero σ (Finset.mem_univ _)
    have hg : g (β (coords x)) = 1 := by
      rw [hβ, map_sum, ← sum_coords x]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [map_smul, smul_eq_mul]
      rcases mul_eq_zero.1 (heach σ) with h | h
      · rw [h, zero_mul]
      · rw [sub_eq_zero] at h
        rw [← h, inv_mul_cancel₀ (hρ σ).ne', mul_one]
    have hle : ‖β (coords x)‖ ≤ 1 := by
      rw [hβ]
      refine (norm_sum_le _ _).trans ?_
      rw [← sum_coords x]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (coords_nonneg x σ),
        Real.norm_eq_abs, abs_of_pos (hρ' σ), inv_mul_cancel₀ (hρ σ).ne', mul_one]
    exact le_antisymm hle (by have := hgle (β (coords x)); linarith)
  -- the pseudo-radial image is a positive multiple of the image of a reweighted point
  have hβY (x : OrdReal R) : β (coords x) =
      (∑ τ, coords x τ * (ρ τ)⁻¹) • Y (reweight x (fun σ => (ρ σ)⁻¹) hρ') := by
    rw [hY, hβ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [coords_reweight, smul_smul, smul_smul, mul_div_assoc',
      mul_div_cancel_left₀ _ (sum_mul_pos x hρ').ne']
  have hinj' : Function.Injective (β ∘ coords) := by
    intro x x' h
    simp only [Function.comp_apply] at h
    rw [hβY x, hβY x'] at h
    set μ := ∑ τ, coords x τ * (ρ τ)⁻¹ with hμ
    set μ' := ∑ τ, coords x' τ * (ρ τ)⁻¹ with hμ'
    have hμ0 : 0 < μ := sum_mul_pos x hρ'
    have hμ0' : 0 < μ' := sum_mul_pos x' hρ'
    have h' : Y (reweight x (fun σ => (ρ σ)⁻¹) hρ') =
        (μ⁻¹ * μ') • Y (reweight x' (fun σ => (ρ σ)⁻¹) hρ') := by
      rw [mul_smul, ← h, smul_smul, inv_mul_cancel₀ hμ0.ne', one_smul]
    have hθ := A.injective (injective_map_linkIncl
      (hinj _ (hlink _) _ (hlink _) _ (mul_pos (inv_pos.2 hμ0) hμ0') h'))
    have hx (σ : R) : coords x σ = μ * ρ σ * coords (reweight x (fun σ => (ρ σ)⁻¹) hρ') σ := by
      rw [coords_reweight, ← hμ]
      field_simp [(hρ σ).ne', hμ0.ne']
    have hx' (σ : R) : coords x' σ = μ' * ρ σ * coords (reweight x (fun σ => (ρ σ)⁻¹) hρ') σ := by
      rw [hθ, coords_reweight, ← hμ']
      field_simp [(hρ σ).ne', hμ0'.ne']
    have hμμ : μ = μ' := by
      have h1 := sum_coords x
      have h2 := sum_coords x'
      simp only [hx, mul_assoc, ← Finset.mul_sum] at h1
      simp only [hx', mul_assoc, ← Finset.mul_sum] at h2
      have hS : 0 < ∑ σ, ρ σ * coords (reweight x (fun σ => (ρ σ)⁻¹) hρ') σ := by
        by_contra hS
        rw [not_lt] at hS
        nlinarith
      exact mul_right_cancel₀ hS.ne' (h1.trans h2.symm)
    exact coords_injective (funext fun σ => by rw [hx, hx', hμμ])
  have hsurj' (q : Fin r → ℝ) (hq : ‖q‖ = 1) : ∃ x, β (coords x) = q := by
    have hq0 : q ≠ 0 := fun h => by rw [h, norm_zero] at hq; exact zero_ne_one hq
    obtain ⟨x₀, hx₀, c, hc, hxs⟩ := hsurj q hq0
    obtain ⟨y₀, rfl⟩ := exists_map_linkIncl_eq hx₀
    set y₁ := A.symm y₀
    set ν := ∑ τ, coords y₁ τ * ρ τ with hν
    have hν0 : 0 < ν := sum_mul_pos y₁ hρ
    have hYy : Y y₁ = c • q := by
      simp only [Y, y₁, Homeomorph.apply_symm_apply]
      exact hxs
    have hb : β (coords (reweight y₁ ρ hρ)) = (ν⁻¹ * c) • q := by
      rw [hβ, mul_smul, ← hYy, hY, Finset.smul_sum]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [coords_reweight, ← hν, smul_smul, smul_smul]
      congr 1
      field_simp [(hρ σ).ne', hν0.ne']
    refine ⟨reweight y₁ ρ hρ, ?_⟩
    have h1 := hβ1 (reweight y₁ ρ hρ)
    rw [hb, norm_smul, hq, mul_one, Real.norm_eq_abs,
      abs_of_pos (mul_pos (inv_pos.2 hν0) hc)] at h1
    rw [hb, h1, one_smul]
  -- the marked plane is read off the support
  have hplane (x : OrdReal R) :
      β (coords x) ∈ coordinatePlane r s ↔ Y x ∈ coordinatePlane r s := by
    have hπ (σ : R) : 0 ≤ π σ := norm_nonneg _
    have hw : coords (reweight x (fun σ => (ρ σ)⁻¹) hρ') = fun σ =>
        coords x σ * (ρ σ)⁻¹ / ∑ τ, coords x τ * (ρ τ)⁻¹ := funext (coords_reweight x _ hρ')
    rw [hβY, smul_mem_coordinatePlane_iff (sum_mul_pos x hρ').ne', ← norm_planeDefect_eq_zero_iff,
      ← norm_planeDefect_eq_zero_iff, hdef, hdef, sum_mul_eq_zero_iff _ hπ,
      sum_mul_eq_zero_iff _ hπ, hw]
    refine forall_congr' fun σ => imp_congr ?_ Iff.rfl
    rw [ne_eq, ne_eq, div_eq_zero_iff, mul_eq_zero, not_or, not_or]
    simp only [(hρ' σ).ne', (sum_mul_pos x hρ').ne', not_false_eq_true, and_true]
  -- the homeomorphisms
  let Ψ : OrdReal R → diskBoundary r := fun x =>
    ⟨β (coords x), mem_sphere_zero_iff_norm.2 (hβ1 x)⟩
  have hΨc : Continuous Ψ := ((β.continuous.comp continuous_coords).subtype_mk _)
  let Φ₀ : OrdReal R ≃ₜ diskBoundary r := hΨc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective Ψ ⟨fun x x' h => hinj' (congrArg Subtype.val h), fun q => by
      obtain ⟨x, hx⟩ := hsurj' q (mem_sphere_zero_iff_norm.1 q.2)
      exact ⟨x, Subtype.ext hx⟩⟩)
  let ιs : OrdReal S → spanned S := fun y => ⟨ι y, map_linkIncl_mem y⟩
  have hιc : Continuous ιs := ι.continuous.subtype_mk _
  let ι' : OrdReal S ≃ₜ spanned S := hιc.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective ιs ⟨fun y y' h => injective_map_linkIncl (congrArg Subtype.val h),
      fun x => by
        obtain ⟨y, hy⟩ := exists_map_linkIncl_eq x.2
        exact ⟨y, Subtype.ext hy⟩⟩)
  have hι' (y : OrdReal S) : (ι' y : OrdReal P) = ι y := rfl
  refine ⟨ι'.symm.trans (A.symm.trans Φ₀), ⟨?_, ?_⟩, fun y => ?_⟩
  · -- the forward map: restrict, undo the subdivision, project
    obtain ⟨gA, hgA, hgAeq⟩ := hA.2
    refine ⟨fun w => β (gA (linkRes w)), ?_, fun x => ?_⟩
    · refine (TauCeti.isPLOn_continuousAffineMap β.toContinuousAffineMap univ).comp
        (hgA.comp (TauCeti.isPLOn_continuousAffineMap linkRes.toContinuousAffineMap _) ?_)
        fun _ _ => mem_univ _
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, rfl⟩ := exists_map_linkIncl_eq hx
      exact ⟨y, mem_univ _, (linkRes_coords y).symm⟩
    · obtain ⟨y, rfl⟩ := ι'.surjective x
      simp only [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, hι']
      change β (gA (linkRes (coords (ι y)))) = β (coords (A.symm y))
      rw [linkRes_coords, hgAeq y (mem_univ _)]
  · -- the inverse map: a left inverse of the pseudo-radial map, then the subdivision
    let k : (Fin r → ℝ) → (R → ℝ) := Function.extend (β ∘ coords) coords 0
    have hk (x : OrdReal R) : k (β (coords x)) = coords x := hinj'.extend_apply _ _ x
    have hsp : (coordComplex R).space = range coords := space_coordComplex R
    have hkPA := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn
      (finite_faces_coordComplex R)
      (TauCeti.isPLOn_continuousAffineMap β.toContinuousAffineMap (coordComplex R).space)
      (g := k) (by rw [hsp]; rintro _ ⟨x, rfl⟩; exact hk x)
    have himg : (β : (R → ℝ) → (Fin r → ℝ)) '' (coordComplex R).space = diskBoundary r := by
      rw [hsp, ← range_comp]
      ext q
      constructor
      · rintro ⟨x, rfl⟩
        exact mem_sphere_zero_iff_norm.2 (hβ1 x)
      · intro hq
        exact hsurj' q (mem_sphere_zero_iff_norm.1 hq)
    rw [show ((β.toContinuousAffineMap : (R → ℝ) → (Fin r → ℝ))) = β from rfl, himg] at hkPA
    refine ⟨fun q => push (α (k q)), ?_, fun q => ?_⟩
    · exact (TauCeti.isPLOn_continuousAffineMap (push.comp α).toContinuousAffineMap univ).comp
        hkPA.isPLOn fun _ _ => mem_univ _
    · obtain ⟨x, rfl⟩ := Φ₀.surjective q
      simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.symm_apply_apply,
        hι']
      change push (α (k (β (coords x)))) = coords (ι (A x))
      rw [hk, ← hAα, hpush]
  · -- the marked plane
    obtain ⟨x, rfl⟩ := (ι'.symm.trans A.symm).symm.surjective y
    simp only [Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.trans_apply,
      Homeomorph.symm_apply_apply, hι']
    exact hplane x

/-- **Link charts from cones**, as a standard sphere pair: if moreover the marked set `B` is the
preimage of `ℝˢ` under `Λ`, then `(spanned S, B)` is a standard `(r, s)` sphere pair. -/
theorem standardSpherePair_of_cone {S : Set P} {B : Set (OrdReal P)} {r s : ℕ}
    {Λ : (P → ℝ) → (Fin r → ℝ)} (hΛ : TauCeti.IsPLOn Λ (coords '' spanned S))
    (h0 : ∀ y ∈ spanned S, Λ (coords y) ≠ 0)
    (hinj : ∀ y ∈ spanned S, ∀ y' ∈ spanned S, ∀ c : ℝ, 0 < c →
      Λ (coords y) = c • Λ (coords y') → y = y')
    (hsurj : ∀ q : Fin r → ℝ, q ≠ 0 → ∃ y ∈ spanned S, ∃ c : ℝ, 0 < c ∧ Λ (coords y) = c • q)
    (hB : ∀ y ∈ spanned S, y ∈ B ↔ Λ (coords y) ∈ coordinatePlane r s) :
    StandardSpherePair (spanned S) B r s := by
  obtain ⟨φ, hφ, hm⟩ := exists_isPLChart_of_cone hΛ h0 hinj hsurj s
  exact ⟨φ, hφ, fun y => (hB y y.2).trans (hm y).symm⟩

variable {z : P} {d : ℕ} {a : (P → ℝ) →L[ℝ] (Fin d → ℝ)}

local notation "vz" => AbstractSimplicialComplex.vertex (orderComplex P) z

/-- **The link of an interior vertex is a PL sphere.**  If a continuous linear map `a` of ambient
coordinates is injective on the closed dual cell of `z` and sends `vertex z` into the interior of
the image of that cell in `ℝᵈ`, then the link `spanned (Ioi z)` has a PL chart onto the boundary of
the unit cube of `ℝᵈ` (Wei, `sphere_of_projection`, statement only). -/
theorem exists_isPLChart_spanned_Ioi (ha : InjOn a (coords '' spanned (Ici z)))
    (hint : a (coords vz) ∈ interior (a '' (coords '' spanned (Ici z)))) :
    ∃ φ : spanned (Ioi z) ≃ₜ diskBoundary d, IsPLChart (spanned (Ioi z)) (diskBoundary d) φ := by
  obtain ⟨φ, hφ, -⟩ := exists_isPLChart_of_cone (S := Ioi z) (Λ := fun w => a w - a (coords vz))
    ((TauCeti.isPLOn_continuousAffineMap (a.toContinuousAffineMap -
      ContinuousAffineMap.const ℝ _ (a (coords vz))) _).congr fun w _ => by simp)
    (fun y hy => sub_ne_zero_of_mem_spanned_Ioi ha hy)
    (fun y hy y' hy' c hc h => eq_of_smul_sub_eq ha hy hy' one_pos hc (by rw [one_smul]; exact h))
    (fun q hq => exists_ray ha hint hq) 0
  exact ⟨φ, hφ⟩

/-- The same statement as a standard sphere pair with empty marked set. -/
theorem standardSpherePair_spanned_Ioi (ha : InjOn a (coords '' spanned (Ici z)))
    (hint : a (coords vz) ∈ interior (a '' (coords '' spanned (Ici z)))) :
    StandardSpherePair (spanned (Ioi z)) ∅ d 0 := by
  obtain ⟨φ, hφ⟩ := exists_isPLChart_spanned_Ioi ha hint
  refine ⟨φ, hφ, fun x => ⟨fun h => h.elim, fun h => ?_⟩⟩
  have h0 : (φ x : Fin d → ℝ) = 0 := funext fun i => h i (Nat.zero_le _)
  have h1 := mem_sphere_zero_iff_norm.1 (φ x).2
  rw [h0, norm_zero] at h1
  exact absurd h1 zero_ne_one

end Sphere

/-! ### Cell frames -/

section Frame

variable [DecidableEq P]

/-- A **cell frame** of dimension `d` at `z`: a continuous linear map of ambient coordinates to
`ℝᵈ`, injective on the closed dual cell of `z`, with `vertex z` interior to the image. -/
def HasCellFrame (z : P) (d : ℕ) : Prop :=
  ∃ a : (P → ℝ) →L[ℝ] (Fin d → ℝ), InjOn a (coords '' spanned (Ici z)) ∧
    a (coords (AbstractSimplicialComplex.vertex (orderComplex P) z)) ∈
      interior (a '' (coords '' spanned (Ici z)))

omit [DecidableEq P] in
/-- A frame into any real space of dimension `d` is a cell frame of dimension `d`. -/
lemma hasCellFrame_of_clm {z : P} {d : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = d) (a : (P → ℝ) →L[ℝ] V)
    (ha : InjOn a (coords '' spanned (Ici z)))
    (hint : a (coords (AbstractSimplicialComplex.vertex (orderComplex P) z)) ∈
      interior (a '' (coords '' spanned (Ici z)))) : HasCellFrame z d := by
  let e : V ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [hV])
  refine ⟨(e : V →L[ℝ] (Fin d → ℝ)).comp a, e.injective.comp_injOn ha, ?_⟩
  have himg : ((e : V →L[ℝ] (Fin d → ℝ)).comp a) '' (coords '' spanned (Ici z)) =
      e.toHomeomorph '' (a '' (coords '' spanned (Ici z))) := by
    simp only [image_image]; rfl
  rw [himg, ← e.toHomeomorph.image_interior]
  exact mem_image_of_mem _ hint

/-- On a poset with one element, the vertex has a cell frame of dimension `0`. -/
lemma hasCellFrame_of_subsingleton [Subsingleton P] (z : P) : HasCellFrame z 0 := by
  have hall (x : OrdReal P) : coords x = coords (AbstractSimplicialComplex.vertex (orderComplex P) z) := by
    funext p
    obtain rfl := Subsingleton.elim p z
    rw [coords_vertex_apply, ite_eq_left rfl]
    have h1 := AbstractSimplicialComplex.Realization.sum_eq_one_of_support_subset _ x
      (s := {p}) fun q _ => Finset.mem_singleton.2 (Subsingleton.elim q p)
    rwa [Finset.sum_singleton] at h1
  refine ⟨0, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ -
    rw [hall x, hall y]
  · have : (0 : (P → ℝ) →L[ℝ] (Fin 0 → ℝ)) '' (coords '' spanned (Ici z)) = univ :=
      eq_univ_of_forall fun v => ⟨_, ⟨AbstractSimplicialComplex.vertex (orderComplex P) z,
        fun q _ => (Subsingleton.elim q z).symm ▸ le_refl z, rfl⟩, Subsingleton.elim _ _⟩
    rw [this, interior_univ]
    exact mem_univ _

/-- **A cell frame makes the link a PL sphere.** -/
theorem HasCellFrame.standardSpherePair [Fintype P] {z : P} {d : ℕ} (h : HasCellFrame z d) :
    StandardSpherePair (spanned (Ioi z)) ∅ d 0 := by
  obtain ⟨a, ha, hint⟩ := h
  exact standardSpherePair_spanned_Ioi ha hint

omit [DecidableEq P] in
/-- Continuous functions on a compact set with a coordinate-linear injection factor continuously
through the image. -/
lemma exists_continuousOn_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : (P → ℝ) →L[ℝ] V) {S : Set (OrdReal P)} (hS : IsCompact S) (ha : InjOn a (coords '' S))
    (F : OrdReal P → ℝ) (hF : Continuous F) :
    ∃ G : V → ℝ, ContinuousOn G (a '' (coords '' S)) ∧ ∀ y ∈ S, G (a (coords y)) = F y := by
  classical
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  let g : S → V := fun y => a (coords (y : OrdReal P))
  have hgc : Continuous g := a.continuous.comp (OrdReal.continuous_coords.comp continuous_subtypeVal)
  have hginj : Function.Injective g := fun y y' h =>
    Subtype.ext (coords_injective (ha ⟨_, y.2, rfl⟩ ⟨_, y'.2, rfl⟩ h))
  let H := (hgc.isClosedEmbedding hginj).isEmbedding.toHomeomorph
  have hrange : range g = a '' (coords '' S) := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, y.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  refine ⟨fun v => if h : v ∈ range g then F (H.symm ⟨v, h⟩ : OrdReal P) else 0, ?_, fun y hy => ?_⟩
  · rw [← hrange, continuousOn_iff_continuous_domRestrict]
    refine (hF.comp (continuous_subtypeVal.comp H.symm.continuous)).congr fun v => ?_
    change F (H.symm v : OrdReal P) = if h : (v : V) ∈ range g then F (H.symm ⟨v, h⟩) else 0
    rw [dite_eq_left v.2]
  · have hmem : a (coords y) ∈ range g := ⟨⟨y, hy⟩, rfl⟩
    simp only [dite_eq_left hmem]
    congr 1
    exact congrArg Subtype.val
      ((hgc.isClosedEmbedding hginj).isEmbedding.toHomeomorph_symm_apply ⟨y, hy⟩)

end Frame

end FCT.Geometry
