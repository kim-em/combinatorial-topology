module

public import FCT.Geometry.LinkSphere
public import TauCeti.Data.Finsupp.OrderedCoupling.Uniqueness
public import TauCeti.Data.Finsupp.OrderedCoupling.Existence
public import TauCeti.Topology.PL.Product

/-!
# Realisations of products of posets

For finite posets `A` and `B`, the two marginals `(map fst, map snd)` identify the realisation of
the order complex of `A × B` with the product of the realisations (`OrdReal.prodHomeo`).  A point
of `|Δ (A × B)|` is a weighting of a chain of `A × B`, and two weightings of chains with the same
marginals are equal; conversely any two weightings of chains of `A` and of `B` couple along a chain
(Tau Ceti `Finsupp.eq_of_mapDomain_eq_of_isChain_support` and
`Finsupp.exists_nonneg_isChain_mapDomain`, the staircase triangulation of a product of simplices,
used here through linear extensions of the two orders).

In barycentric coordinates the marginals are linear, and the inverse of an injective PL map of a
compact realisation is PL on its image (`exists_isPLOn_inv`, from Tau Ceti
`isPiecewiseAffineOn_image_of_leftInvOn`).  So PL charts of the factors multiply to PL charts of
the product (`IsPLChart.prod`).  Iterating this over the Boolean lattice `Fin k → Bool` gives a PL
chart of its realisation onto the unit cube `[0, 1]ᵏ`, sending the top vertex to `0`
(`exists_cubeChart`): the weight below each coordinate.

Only `TauCeti` and Mathlib are imported (with the sibling `FCT.Geometry.LinkSphere`).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

open OrdReal

namespace OrdReal

/-! ### PL inverses of injective PL maps -/

section Inverse

variable {P : Type*} [PartialOrder P] [Fintype P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The inverse of an injective PL map of a finite realisation is PL on its image.** -/
theorem exists_isPLOn_inv (F : (P → ℝ) → V) (hF : TauCeti.IsPLOn F (range coords))
    (hinj : Function.Injective (F ∘ coords)) :
    ∃ g : V → (P → ℝ), TauCeti.IsPLOn g (range (F ∘ coords)) ∧
      ∀ x : OrdReal P, g (F (coords x)) = coords x := by
  classical
  let g : V → (P → ℝ) := Function.extend (F ∘ coords) coords 0
  have hg (x : OrdReal P) : g (F (coords x)) = coords x := hinj.extend_apply _ _ x
  have hsp := space_coordComplex P
  have hleft : LeftInvOn g F (coordComplex P).space := by
    rw [hsp]
    rintro _ ⟨x, rfl⟩
    exact hg x
  have himg : F '' (coordComplex P).space = range (F ∘ coords) := by
    rw [hsp, ← range_comp]
  have hpa := Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn
    (finite_faces_coordComplex P) (hsp ▸ hF) hleft
  rw [himg] at hpa
  exact ⟨g, hpa.isPLOn, hg⟩

end Inverse

/-! ### The product homeomorphism -/

section Product

variable {A B : Type*} [PartialOrder A] [PartialOrder B] [DecidableEq A] [DecidableEq B]

/-- The pair of marginals of a point of `|Δ (A × B)|`. -/
noncomputable def prodMarg (x : OrdReal (A × B)) : OrdReal A × OrdReal B :=
  (map OrderHom.fst x, map OrderHom.snd x)

lemma continuous_prodMarg : Continuous (prodMarg : OrdReal (A × B) → OrdReal A × OrdReal B) :=
  (map (OrderHom.fst : A × B →o A)).continuous.prodMk (map (OrderHom.snd : A × B →o B)).continuous

/-- **Points of a product realisation are determined by their marginals.** -/
theorem prodMarg_injective : Function.Injective (prodMarg : OrdReal (A × B) → _) := by
  intro x y h
  apply Subtype.ext
  refine Finsupp.eq_of_mapDomain_eq_of_isChain_support x.val y.val
    (fun p => coords_nonneg x p) (fun p => coords_nonneg y p) (support_isChain x)
    (support_isChain y) ?_ ?_
  · have := congrArg (fun q => q.1.val) h
    simp only [prodMarg, map_val] at this
    exact this
  · have := congrArg (fun q => q.2.val) h
    simp only [prodMarg, map_val] at this
    exact this

omit [PartialOrder B] [DecidableEq A] [DecidableEq B] in
/-- Two comparable elements ordered by a linear extension are ordered. -/
lemma le_of_linearExtension {a a' : A} (hc : a ≤ a' ∨ a' ≤ a)
    (h : (toLinearExtension a : LinearExtension A) ≤ toLinearExtension a') : a ≤ a' := by
  rcases hc with hc | hc
  · exact hc
  · have e : a = a' := @le_antisymm (LinearExtension A) _ a a' h (toLinearExtension.monotone hc)
    exact e ▸ le_rfl

/-- **Every pair of points of the factors has a common lift.** -/
theorem prodMarg_surjective : Function.Surjective (prodMarg : OrdReal (A × B) → _) := by
  classical
  rintro ⟨a, b⟩
  have ha0 : (0 : LinearExtension A →₀ ℝ) ≤ a.val := fun p => coords_nonneg a p
  have hb0 : (0 : LinearExtension B →₀ ℝ) ≤ b.val := fun p => coords_nonneg b p
  have hmass : (a.val : LinearExtension A →₀ ℝ).sum (fun _ r => r) =
      (b.val : LinearExtension B →₀ ℝ).sum (fun _ r => r) :=
    (AbstractSimplicialComplex.Realization.sum_eq_one _ a).trans (AbstractSimplicialComplex.Realization.sum_eq_one _ b).symm
  obtain ⟨w, hw, hch, hwf, hwg⟩ := Finsupp.exists_nonneg_isChain_mapDomain
    (α := LinearExtension A) (β := LinearExtension B) (a.val : LinearExtension A →₀ ℝ) (b.val : LinearExtension B →₀ ℝ) ha0 hb0 hmass
  let w' : (A × B) →₀ ℝ := w
  have hfst : Finsupp.mapDomain Prod.fst w' = a.val := hwf
  have hsnd : Finsupp.mapDomain Prod.snd w' = b.val := hwg
  have hw' : (0 : (A × B) →₀ ℝ) ≤ w' := hw
  have hsuppA {p : A × B} (hp : p ∈ w'.support) : p.1 ∈ a.val.support := by
    rw [← hfst, Finsupp.support_mapDomain_of_nonneg hw']
    exact Finset.mem_image_of_mem _ hp
  have hsuppB {p : A × B} (hp : p ∈ w'.support) : p.2 ∈ b.val.support := by
    rw [← hsnd, Finsupp.support_mapDomain_of_nonneg hw']
    exact Finset.mem_image_of_mem _ hp
  have hchain : IsChain (· ≤ ·) (w'.support : Set (A × B)) := by
    intro p hp q hq hpq
    have hca := (support_isChain a).total (by exact_mod_cast hsuppA hp)
      (by exact_mod_cast hsuppA hq)
    have hcb := (support_isChain b).total (by exact_mod_cast hsuppB hp)
      (by exact_mod_cast hsuppB hq)
    rcases hch.total hp hq with h | h
    · exact Or.inl ⟨le_of_linearExtension hca h.1, le_of_linearExtension hcb h.2⟩
    · exact Or.inr ⟨le_of_linearExtension hca.symm h.1, le_of_linearExtension hcb.symm h.2⟩
  have hsum : w'.sum (fun _ r => r) = 1 := by
    have h := Finsupp.sum_mapDomain_index (s := w') (f := Prod.fst)
      (h := fun _ (r : ℝ) => r) (fun _ => rfl) (fun _ _ _ => rfl)
    rw [hfst, AbstractSimplicialComplex.Realization.sum_eq_one _ a] at h
    exact h.symm
  refine ⟨ofWeights w' (fun p => hw' p) hsum hchain, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    change (map OrderHom.fst (ofWeights w' _ hsum hchain)).val = a.val
    rw [map_val]
    exact hfst
  · apply Subtype.ext
    change (map OrderHom.snd (ofWeights w' _ hsum hchain)).val = b.val
    rw [map_val]
    exact hsnd

variable [Finite A] [Finite B]

/-- **The realisation of a product of finite posets is the product of the realisations**, by the
two marginals. -/
noncomputable def prodHomeo : OrdReal (A × B) ≃ₜ OrdReal A × OrdReal B :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective (prodMarg (A := A) (B := B))
    ⟨prodMarg_injective, prodMarg_surjective⟩) continuous_prodMarg

@[simp] lemma prodHomeo_apply (x : OrdReal (A × B)) :
    prodHomeo x = (map OrderHom.fst x, map OrderHom.snd x) := rfl

variable [Fintype A] [Fintype B]

/-- The marginals in barycentric coordinates. -/
noncomputable def prodLin : ((A × B) → ℝ) →L[ℝ] (A → ℝ) × (B → ℝ) :=
  (pushCoords OrderHom.fst).prod (pushCoords OrderHom.snd)

lemma prodLin_coords (x : OrdReal (A × B)) :
    prodLin (coords x) = (coords (prodHomeo x).1, coords (prodHomeo x).2) := by
  simp only [prodLin, ContinuousLinearMap.prod_apply, pushCoords_coords, prodHomeo_apply]

/-- **The inverse of the product homeomorphism is PL** in barycentric coordinates. -/
theorem exists_isPLOn_prodHomeo_symm :
    ∃ g : (A → ℝ) × (B → ℝ) → ((A × B) → ℝ),
      TauCeti.IsPLOn g (range (coords : OrdReal A → _) ×ˢ range (coords : OrdReal B → _)) ∧
      ∀ a b, g (coords a, coords b) = coords (prodHomeo.symm (a, b)) := by
  obtain ⟨g, hg, hge⟩ := exists_isPLOn_inv (P := A × B) (fun w => prodLin (A := A) (B := B) w)
    (TauCeti.isPLOn_continuousAffineMap (prodLin (A := A) (B := B)).toContinuousAffineMap _) (by
      intro x y h
      apply prodHomeo.injective
      have h' : prodLin (coords x) = prodLin (coords y) := h
      rw [prodLin_coords, prodLin_coords] at h'
      exact Prod.ext (coords_injective (congrArg Prod.fst h'))
        (coords_injective (congrArg Prod.snd h')))
  have hr : range ((fun w => prodLin w) ∘ (coords : OrdReal (A × B) → _)) =
      range (coords : OrdReal A → _) ×ˢ range (coords : OrdReal B → _) := by
    ext ⟨u, v⟩
    constructor
    · rintro ⟨x, hx⟩
      rw [Function.comp_apply, prodLin_coords] at hx
      rw [← hx]
      exact ⟨mem_range_self _, mem_range_self _⟩
    · rintro ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      refine ⟨prodHomeo.symm (a, b), ?_⟩
      rw [Function.comp_apply, prodLin_coords, Homeomorph.apply_symm_apply]
  refine ⟨g, hr ▸ hg, fun a b => ?_⟩
  have := hge (prodHomeo.symm (a, b))
  rwa [prodLin_coords, Homeomorph.apply_symm_apply] at this

end Product

end OrdReal

/-! ### Products of PL charts -/

section ProdChart

variable {A B : Type*} [PartialOrder A] [PartialOrder B] [Fintype A] [Fintype B]
  [DecidableEq A] [DecidableEq B] {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [NormedAddCommGroup V₂]
  [NormedSpace ℝ V₂]

/-- **PL charts of the factors multiply** to a PL chart of the product realisation, on the set
of points whose marginals lie in the two chart domains. -/
theorem IsPLChart.prod {S₁ : Set (OrdReal A)} {S₂ : Set (OrdReal B)} {W₁ : Set V₁}
    {W₂ : Set V₂} {φ₁ : S₁ ≃ₜ W₁} {φ₂ : S₂ ≃ₜ W₂} (h₁ : IsPLChart S₁ W₁ φ₁)
    (h₂ : IsPLChart S₂ W₂ φ₂) :
    ∃ φ : ↥(prodHomeo ⁻¹' (S₁ ×ˢ S₂)) ≃ₜ ↥(W₁ ×ˢ W₂),
      IsPLChart (prodHomeo ⁻¹' (S₁ ×ˢ S₂)) (W₁ ×ˢ W₂) φ ∧
      ∀ x, (φ x : V₁ × V₂) = ((φ₁ ⟨(prodHomeo (x : OrdReal (A × B))).1, x.2.1⟩ : V₁),
        (φ₂ ⟨(prodHomeo (x : OrdReal (A × B))).2, x.2.2⟩ : V₂)) := by
  obtain ⟨⟨f₁, hf₁, hf₁e⟩, ⟨g₁, hg₁, hg₁e⟩⟩ := h₁
  obtain ⟨⟨f₂, hf₂, hf₂e⟩, ⟨g₂, hg₂, hg₂e⟩⟩ := h₂
  obtain ⟨gP, hgP, hgPe⟩ := exists_isPLOn_prodHomeo_symm (A := A) (B := B)
  let e : ↥(prodHomeo ⁻¹' (S₁ ×ˢ S₂)) ≃ₜ ↥(S₁ ×ˢ S₂) :=
    prodHomeo.subtype fun _ => Iff.rfl
  let φ := e.trans ((Homeomorph.Set.prod S₁ S₂).trans
    ((φ₁.prodCongr φ₂).trans (Homeomorph.Set.prod W₁ W₂).symm))
  have hφ (x : ↥(prodHomeo ⁻¹' (S₁ ×ˢ S₂))) : (φ x : V₁ × V₂) =
      ((φ₁ ⟨(prodHomeo (x : OrdReal (A × B))).1, x.2.1⟩ : V₁),
        (φ₂ ⟨(prodHomeo (x : OrdReal (A × B))).2, x.2.2⟩ : V₂)) := rfl
  refine ⟨φ, ⟨⟨fun w => (f₁ (pushCoords OrderHom.fst w), f₂ (pushCoords OrderHom.snd w)),
    ?_, fun x => ?_⟩, ⟨fun v => gP (g₁ v.1, g₂ v.2), ?_, fun v => ?_⟩⟩, hφ⟩
  · refine TauCeti.IsPLOn.prodMk
      (hf₁.comp (TauCeti.isPLOn_continuousAffineMap
        (pushCoords (OrderHom.fst : A × B →o A)).toContinuousAffineMap _) ?_)
      (hf₂.comp (TauCeti.isPLOn_continuousAffineMap
        (pushCoords (OrderHom.snd : A × B →o B)).toContinuousAffineMap _) ?_)
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hx.1, (pushCoords_coords _ x).symm⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨_, hx.2, (pushCoords_coords _ x).symm⟩
  · show _ = (φ x : V₁ × V₂)
    rw [hφ]
    change (f₁ (pushCoords OrderHom.fst (coords (x : OrdReal (A × B)))),
      f₂ (pushCoords OrderHom.snd (coords (x : OrdReal (A × B))))) = _
    rw [pushCoords_coords, pushCoords_coords]
    exact Prod.ext (hf₁e ⟨_, x.2.1⟩) (hf₂e ⟨_, x.2.2⟩)
  · refine hgP.comp (hg₁.prodMap hg₂) ?_
    rintro ⟨v₁, v₂⟩ ⟨hv₁, hv₂⟩
    refine ⟨⟨_, (hg₁e ⟨v₁, hv₁⟩).symm⟩, ⟨_, (hg₂e ⟨v₂, hv₂⟩).symm⟩⟩
  · change gP (g₁ (v : V₁ × V₂).1, g₂ (v : V₁ × V₂).2) = _
    rw [hg₁e ⟨_, v.2.1⟩, hg₂e ⟨_, v.2.2⟩, hgPe]
    rfl

end ProdChart

/-! ### Moving charts along linear equivalences of the model -/

section Linear

variable {P : Type*} [PartialOrder P] {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup V'] [NormedSpace ℝ V']

/-- A PL chart composed with a linear equivalence of model spaces is a PL chart. -/
theorem IsPLChart.trans_linearEquiv {S : Set (OrdReal P)} {W : Set V} {φ : S ≃ₜ W}
    (hφ : IsPLChart S W φ) (L : V ≃L[ℝ] V') {W' : Set V'} (hW : ∀ v, v ∈ W ↔ L v ∈ W') :
    ∃ φ' : S ≃ₜ W', IsPLChart S W' φ' ∧ ∀ x, (φ' x : V') = L (φ x) := by
  obtain ⟨⟨f, hf, hfe⟩, ⟨g, hg, hge⟩⟩ := hφ
  refine ⟨φ.trans (L.toHomeomorph.subtype hW), ⟨⟨⇑L ∘ f, ?_, fun x => ?_⟩,
    ⟨g ∘ ⇑L.symm, ?_, fun y => ?_⟩⟩, fun x => rfl⟩
  · exact (TauCeti.isPLOn_continuousAffineMap
      L.toContinuousLinearMap.toContinuousAffineMap univ).comp hf fun _ _ => mem_univ _
  · change L (f (coords (x : OrdReal P))) = L (φ x)
    rw [hfe x]
  · refine hg.comp (TauCeti.isPLOn_continuousAffineMap
      L.symm.toContinuousLinearMap.toContinuousAffineMap _) fun y hy => ?_
    rw [mem_preimage, hW, ContinuousLinearEquiv.apply_symm_apply]
    exact hy
  · have hy : L.symm (y : V') ∈ W := (hW _).2 (by
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact y.2)
    exact hge ⟨_, hy⟩

end Linear

/-! ### The Boolean cube -/

section Cube

/-- The unit cube `[0, 1]ᵏ`. -/
def unitCube (k : ℕ) : Set (Fin k → ℝ) := {t | ∀ i, 0 ≤ t i ∧ t i ≤ 1}

/-- `ℝ × ℝᵏ ≃ ℝᵏ⁺¹` by `Fin.cons`. -/
noncomputable def consCLE (k : ℕ) : (ℝ × (Fin k → ℝ)) ≃L[ℝ] (Fin (k + 1) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.cons p.1 p.2
      invFun := fun t => (t 0, Fin.tail t)
      map_add' := fun p q => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> simp
      left_inv := fun p => by simp
      right_inv := fun t => by simp }

lemma consCLE_apply (k : ℕ) (p : ℝ × (Fin k → ℝ)) : consCLE k p = Fin.cons p.1 p.2 := rfl

lemma mem_unitCube_succ {k : ℕ} (p : ℝ × (Fin k → ℝ)) :
    p ∈ Icc (0 : ℝ) 1 ×ˢ unitCube k ↔ consCLE k p ∈ unitCube (k + 1) := by
  rw [consCLE_apply]
  constructor
  · rintro ⟨h1, h2⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h1
    · simpa using h2 j
  · intro h
    exact ⟨by simpa using h 0, fun j => by simpa using h j.succ⟩

/-- The realisation of `Bool = {false < true}` is the unit interval, by the weight at `false`. -/
theorem exists_boolChart : ∃ φ : (univ : Set (OrdReal Bool)) ≃ₜ Icc (0 : ℝ) 1,
    IsPLChart univ (Icc (0 : ℝ) 1) φ ∧
    ∀ x, (φ x : ℝ) = coords (x : OrdReal Bool) false := by
  classical
  let w : ℝ → Bool → ℝ := fun t b => if b then 1 - t else t
  have hw0 {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (b : Bool) : 0 ≤ w t b := by
    cases b <;> simp [w, ht.1, ht.2]
  have hw1 (t : ℝ) : (Finsupp.equivFunOnFinite.symm (w t)).sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl]
    simp [w]
  have hch (t : ℝ) : IsChain (· ≤ ·) ((Finsupp.equivFunOnFinite.symm (w t)).support : Set Bool) :=
    fun a _ b _ _ => le_total a b
  let pt : Icc (0 : ℝ) 1 → OrdReal Bool := fun t =>
    ofWeights (Finsupp.equivFunOnFinite.symm (w t)) (fun b => by simpa using hw0 t.2 b)
      (hw1 t) (hch t)
  have hpt (t : Icc (0 : ℝ) 1) : coords (pt t) = w t := by
    funext b
    change (Finsupp.equivFunOnFinite.symm (w t) : Bool →₀ ℝ) b = _
    simp
  have hsum (x : OrdReal Bool) : coords x true = 1 - coords x false := by
    have := sum_coords x
    rw [Fintype.sum_bool] at this
    linarith
  have hle (x : OrdReal Bool) : coords x false ∈ Icc (0 : ℝ) 1 :=
    ⟨coords_nonneg x false, by linarith [coords_nonneg x true, hsum x]⟩
  have hemb := (OrdReal.isClosedEmbedding_comp_coords (ContinuousLinearMap.id ℝ (Bool → ℝ))
    coords_injective).isEmbedding
  let aff : ℝ →ᴬ[ℝ] (Bool → ℝ) := ContinuousAffineMap.const ℝ ℝ (fun b : Bool => if b then (1 : ℝ) else 0) +
    ((1 : ℝ →L[ℝ] ℝ).smulRight (fun b : Bool => if b then (-1 : ℝ) else 1)).toContinuousAffineMap
  have haff (t : ℝ) : aff t = w t := by
    funext b
    cases b <;> simp [aff, w]
    ring
  have hwc : Continuous fun t : ℝ => w t := by
    have : (fun t : ℝ => w t) = ⇑aff := funext fun t => (haff t).symm
    rw [this]
    exact aff.continuous
  let φ : (univ : Set (OrdReal Bool)) ≃ₜ Icc (0 : ℝ) 1 :=
    { toFun := fun x => ⟨coords (x : OrdReal Bool) false, hle x⟩
      invFun := fun t => ⟨pt t, mem_univ _⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply coords_injective
        change coords (pt ⟨coords (x : OrdReal Bool) false, hle x⟩) = _
        rw [hpt]
        funext b
        cases b
        · rfl
        · exact (hsum x).symm
      right_inv := fun t => by
        apply Subtype.ext
        change coords (pt t) false = t
        rw [hpt]
        rfl
      continuous_toFun := (((continuous_apply false).comp continuous_coords).comp
        continuous_subtypeVal).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine hemb.continuous_iff.2 ?_
        refine (hwc.comp continuous_subtypeVal).congr fun t => ?_
        exact (hpt t).symm }
  refine ⟨φ, ⟨⟨fun v => v false, ?_, fun x => rfl⟩, ⟨fun t => w t, ?_, fun t => (hpt t).symm⟩⟩,
    fun x => rfl⟩
  · exact TauCeti.isPLOn_continuousAffineMap
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Bool => ℝ) false).toContinuousAffineMap _
  · exact (TauCeti.isPLOn_continuousAffineMap aff _).congr fun t _ => (haff t).symm

/-- The realisation of a one-point poset is the point `ℝ⁰`. -/
theorem exists_cubeChart_zero :
    ∃ φ : (univ : Set (OrdReal (Fin 0 → Bool))) ≃ₜ unitCube 0,
      IsPLChart univ (unitCube 0) φ := by
  classical
  have hsub : ∀ x y : OrdReal (Fin 0 → Bool), x = y := by
    intro x y
    apply coords_injective
    funext p
    have hp : ∀ q : Fin 0 → Bool, q = p := fun q => Subsingleton.elim _ _
    have hx := sum_coords x
    have hy := sum_coords y
    rw [Fintype.sum_eq_single p (fun q hq => absurd (hp q) hq)] at hx hy
    rw [hx, hy]
  let v := AbstractSimplicialComplex.vertex (orderComplex (Fin 0 → Bool)) default
  have h0 : (0 : Fin 0 → ℝ) ∈ unitCube 0 := fun i => i.elim0
  let φ : (univ : Set (OrdReal (Fin 0 → Bool))) ≃ₜ unitCube 0 :=
    { toFun := fun _ => ⟨0, h0⟩
      invFun := fun _ => ⟨v, mem_univ _⟩
      left_inv := fun x => Subtype.ext (hsub _ _)
      right_inv := fun t => Subtype.ext (funext fun i => i.elim0)
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  refine ⟨φ, ⟨⟨fun _ => 0, ?_, fun x => rfl⟩, ⟨fun _ => coords v, ?_, fun t => rfl⟩⟩⟩
  · exact TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ 0) _
  · exact TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ (coords v)) _

/-- **The realisation of the Boolean lattice is the unit cube**: a PL chart of
`|Δ (Fin k → Bool)|` onto `[0, 1]ᵏ` sending the top vertex to `0`. -/
theorem exists_cubeChart : ∀ k : ℕ,
    ∃ φ : (univ : Set (OrdReal (Fin k → Bool))) ≃ₜ unitCube k,
      IsPLChart univ (unitCube k) φ ∧
      (φ ⟨AbstractSimplicialComplex.vertex (orderComplex (Fin k → Bool)) ⊤, mem_univ _⟩ :
        Fin k → ℝ) = 0
  | 0 => by
    obtain ⟨φ, hφ⟩ := exists_cubeChart_zero
    exact ⟨φ, hφ, funext fun i => i.elim0⟩
  | k + 1 => by
    classical
    obtain ⟨φk, hφk, hφk0⟩ := exists_cubeChart k
    obtain ⟨φB, hφB, hφBe⟩ := exists_boolChart
    obtain ⟨φP, hφP, hφPe⟩ := IsPLChart.prod hφB hφk
    let e : Bool × (Fin k → Bool) ≃o (Fin (k + 1) → Bool) := Fin.consOrderIso fun _ => Bool
    let H := OrdReal.congr e
    have hS : (prodHomeo ⁻¹' ((univ : Set (OrdReal Bool)) ×ˢ (univ : Set (OrdReal (Fin k → Bool))))) =
        H ⁻¹' univ := by simp
    have hP2 := IsPLChart.of_preimage H hS (by
        rw [show ⇑H = ⇑(map e.toOrderEmbedding.toOrderHom) from funext (congr_apply e)]
        exact isPLOnCells_map _ _)
      (by
        rw [show ⇑H.symm = ⇑(map e.symm.toOrderEmbedding.toOrderHom) from
          funext (congr_symm_apply e)]
        exact isPLOnCells_map _ _) hφP
    obtain ⟨φ, hφ, hφe⟩ := hP2.trans_linearEquiv (consCLE k) mem_unitCube_succ
    refine ⟨φ, hφ, ?_⟩
    rw [hφe]
    have htop : e.symm ⊤ = (⊤, ⊤) := by
      rw [OrderIso.symm_apply_eq]
      exact (OrderIso.map_top e).symm.trans rfl
    have hv : H.symm (AbstractSimplicialComplex.vertex (orderComplex (Fin (k + 1) → Bool)) ⊤) =
        AbstractSimplicialComplex.vertex (orderComplex (Bool × (Fin k → Bool))) (⊤, ⊤) := by
      rw [congr_symm_apply, map_vertex]
      exact congrArg _ htop
    have h1 : prodHomeo (AbstractSimplicialComplex.vertex (orderComplex (Bool × (Fin k → Bool)))
        (⊤, ⊤)) = (AbstractSimplicialComplex.vertex (orderComplex Bool) true,
          AbstractSimplicialComplex.vertex (orderComplex (Fin k → Bool)) ⊤) := by
      rw [prodHomeo_apply, map_vertex, map_vertex]
      rfl
    set vt := AbstractSimplicialComplex.vertex (orderComplex (Fin (k + 1) → Bool)) ⊤
    set y := (H.sets hS).symm ⟨vt, mem_univ _⟩ with hydef
    change consCLE k (φP y) = 0
    rw [hφPe]
    have hy : (y : OrdReal (Bool × (Fin k → Bool))) =
        AbstractSimplicialComplex.vertex (orderComplex (Bool × (Fin k → Bool))) (⊤, ⊤) := hv
    have hB : (φB ⟨(prodHomeo (y : OrdReal (Bool × (Fin k → Bool)))).1, y.2.1⟩ : ℝ) = 0 := by
      rw [hφBe]
      change coords (prodHomeo (y : OrdReal (Bool × (Fin k → Bool)))).1 false = 0
      rw [hy, h1, coords_vertex_apply]
      simp
    have hK : (φk ⟨(prodHomeo (y : OrdReal (Bool × (Fin k → Bool)))).2, y.2.2⟩ :
        Fin k → ℝ) = 0 := by
      convert hφk0 using 4
      rw [hy, h1]
    rw [hB, hK]
    exact (consCLE k).map_zero

end Cube

end FCT.Geometry
