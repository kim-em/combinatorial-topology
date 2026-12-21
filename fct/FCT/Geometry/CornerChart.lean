module

public import FCT.Geometry.HalfChart
public import FCT.Geometry.ProductReal
public import FCT.Geometry.ClosedCone
public import TauCeti.Topology.PL.Orthant.HalfSpace

/-!
# Half-cube charts at a corner

The model of a boundary point is the vertex `((⊤, ⊥), ⊤)` of the product poset
`((Fin (j + 1) → Bool) × E) × A`, where `E` has a least element whose upper link is a PL
`(d-1)`-sphere and `A` has a greatest element whose lower link, with the cells of `K_A`, is a
standard `(r, s)` sphere pair.  By the product charts of `FCT.Geometry.ProductReal` its
realisation is, near that vertex, the corner `[0, 1]ʲ⁺¹ × closedDisk d × openDisk r`, with the
marked cells (those whose `A`-coordinate lies in `K_A`) onto `[0, 1]ʲ⁺¹ × closedDisk d × ℝˢ`.
Flattening the orthant `[0, ∞)ʲ⁺¹` onto a half-space (Tau Ceti `orthantFlattening`, through
`cornerChart`) turns this into a half-cube chart in dimensions `(j + 1 + d + r, j + 1 + d + s)`
(`chartAt_cornerModel`).

Transported along the dual cell (`chartAt_dualCell_of_vertex`), this gives half-cube charts at
every point of the dual cell of `z ∈ P` once the closed lower interval of `z` is a product
`Iic z ≃o A × (Fin (j + 1) → Bool)` sending `z` to `(⊤, ⊤)` and the marks factor through `A`
(`chartAt_dualCell_of_corner`): the half-cube form of the sufficiency half of Wei's Prop 3.12, at
the boundary points of Wei's `compact_boundary_point` (statement only).

Only `TauCeti` and Mathlib are imported (with Tau Ceti-ready siblings).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

open OrdReal

/-! ### Small facts -/

section Small

variable {P : Type*} [PartialOrder P]

lemma spanned_empty : spanned (∅ : Set P) = ∅ :=
  eq_empty_of_forall_notMem fun x hx => hx (leastVertex_mem x)

/-- The empty set is the `(-1)`-sphere. -/
lemma standardSpherePair_of_eq_empty {X A : Set (OrdReal P)} (hX : X = ∅) :
    StandardSpherePair X A 0 0 := by
  have h1 : IsEmpty X := by rw [hX]; infer_instance
  have h2 : IsEmpty (diskBoundary 0) := ⟨fun x => by
    have h := mem_sphere_zero_iff_norm.1 x.2
    rw [Subsingleton.elim (x : Fin 0 → ℝ) 0, norm_zero] at h
    exact zero_ne_one h⟩
  let φ : X ≃ₜ diskBoundary 0 :=
    { toEquiv := Equiv.equivOfIsEmpty _ _
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  exact ⟨φ, ⟨⟨fun _ => 0, TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ 0) _,
    fun x => isEmptyElim x⟩, ⟨fun _ => 0,
      TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ _ 0) _,
      fun y => isEmptyElim y⟩⟩, fun x => isEmptyElim x⟩

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A PL chart moved to an equal domain. -/
lemma IsPLChart.setCongr {S S' : Set (OrdReal P)} (h : S = S') {W : Set V} {φ : S ≃ₜ W}
    (hφ : IsPLChart S W φ) : IsPLChart S' W ((Homeomorph.setCongr h).symm.trans φ) := by
  subst h
  obtain ⟨⟨f, hf, hfe⟩, ⟨g, hg, hge⟩⟩ := hφ
  exact ⟨⟨f, hf, fun x => hfe x⟩, ⟨g, hg, fun y => hge y⟩⟩

end Small

/-! ### Flattening a corner -/

section Flat

open TauCeti

/-- Flattening the orthant `[0, ∞)ʲ⁺¹` onto the half-space `0 ≤ x 0` (Tau Ceti
`orthantFlattening`, with the normal coordinate first). -/
noncomputable def cornerFlat (j : ℕ) : (Fin (j + 1) → ℝ) ≃ₜ (Fin (j + 1) → ℝ) :=
  (consCLE j).symm.toHomeomorph.trans ((Homeomorph.prodComm ℝ (Fin j → ℝ)).trans
    (orthantFlattening.trans ((Homeomorph.prodComm (Fin j → ℝ) ℝ).trans
      (consCLE j).toHomeomorph)))

lemma cornerFlat_apply (j : ℕ) (t : Fin (j + 1) → ℝ) :
    cornerFlat j t = consCLE j ((orthantFlattening (Fin.tail t, t 0)).2,
      (orthantFlattening (Fin.tail t, t 0)).1) := rfl

lemma cornerFlat_symm_apply (j : ℕ) (t : Fin (j + 1) → ℝ) :
    (cornerFlat j).symm t = consCLE j ((orthantFlattening.symm (Fin.tail t, t 0)).2,
      (orthantFlattening.symm (Fin.tail t, t 0)).1) := rfl

lemma cornerFlat_zero (j : ℕ) : cornerFlat j 0 = 0 := by
  rw [cornerFlat_apply]
  have h : orthantFlattening ((Fin.tail (0 : Fin (j + 1) → ℝ), (0 : Fin (j + 1) → ℝ) 0) :
      (Fin j → ℝ) × ℝ) = 0 := by
    rw [orthantFlattening_apply]
    have h0 : (Fin.tail (0 : Fin (j + 1) → ℝ), (0 : Fin (j + 1) → ℝ) 0) = (0 : (Fin j → ℝ) × ℝ) :=
      rfl
    rw [h0, map_zero, orthantLift_zero]
    simp
  rw [h]
  exact (consCLE j).map_zero

lemma cornerFlat_apply_zero (j : ℕ) (t : Fin (j + 1) → ℝ) :
    cornerFlat j t 0 = (orthantFlattening (Fin.tail t, t 0)).2 := rfl

lemma mem_halfSpace_iff_zero {r : ℕ} {x : Fin (r + 1) → ℝ} : x ∈ halfSpace (r + 1) ↔ 0 ≤ x 0 :=
  ⟨fun h => h 0 rfl, fun h i hi => (Fin.ext hi : i = 0) ▸ h⟩

lemma cornerFlat_mem_halfSpace_iff (j : ℕ) (t : Fin (j + 1) → ℝ) :
    cornerFlat j t ∈ halfSpace (j + 1) ↔ ∀ i, 0 ≤ t i := by
  rw [mem_halfSpace_iff_zero, cornerFlat_apply_zero,
    ← mem_nonnegOrthant_iff_nonneg_orthantFlattening_snd]
  simp only [mem_Ici, Prod.le_def, Pi.le_def, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    Fin.tail]
  constructor
  · rintro ⟨h1, h2⟩ i
    refine Fin.cases h2 (fun k => h1 k) i
  · intro h
    exact ⟨fun k => h k.succ, h 0⟩

lemma isPLOn_cornerFlat (j : ℕ) : IsPLOn (cornerFlat j) univ := by
  let Lin : (Fin (j + 1) → ℝ) →L[ℝ] (Fin j → ℝ) × ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ (Fin j → ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ (Fin j → ℝ))).comp
      (consCLE j).symm.toContinuousLinearMap
  let Lout : (Fin j → ℝ) × ℝ →L[ℝ] (Fin (j + 1) → ℝ) :=
    (consCLE j).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (Fin j → ℝ) ℝ).prod (ContinuousLinearMap.fst ℝ (Fin j → ℝ) ℝ))
  have he : ⇑(cornerFlat j) = ⇑Lout ∘ ⇑orthantFlattening ∘ ⇑Lin := rfl
  rw [he]
  exact (isPLOn_continuousAffineMap Lout.toContinuousAffineMap univ).comp
    ((isPiecewiseAffineOn_orthantFlattening.isPLOn).comp
      (isPLOn_continuousAffineMap Lin.toContinuousAffineMap univ) fun _ _ => mem_univ _)
    fun _ _ => mem_univ _

lemma isPLOn_cornerFlat_symm (j : ℕ) : IsPLOn (cornerFlat j).symm univ := by
  let Lin : (Fin (j + 1) → ℝ) →L[ℝ] (Fin j → ℝ) × ℝ :=
    ((ContinuousLinearMap.snd ℝ ℝ (Fin j → ℝ)).prod (ContinuousLinearMap.fst ℝ ℝ (Fin j → ℝ))).comp
      (consCLE j).symm.toContinuousLinearMap
  let Lout : (Fin j → ℝ) × ℝ →L[ℝ] (Fin (j + 1) → ℝ) :=
    (consCLE j).toContinuousLinearMap.comp
      ((ContinuousLinearMap.snd ℝ (Fin j → ℝ) ℝ).prod (ContinuousLinearMap.fst ℝ (Fin j → ℝ) ℝ))
  have he : ⇑(cornerFlat j).symm = ⇑Lout ∘ ⇑orthantFlattening.symm ∘ ⇑Lin := rfl
  rw [he]
  exact (isPLOn_continuousAffineMap Lout.toContinuousAffineMap univ).comp
    ((isPiecewiseAffineOn_orthantFlattening_symm.isPLOn).comp
      (isPLOn_continuousAffineMap Lin.toContinuousAffineMap univ) fun _ _ => mem_univ _)
    fun _ _ => mem_univ _

/-- The ambient map of the corner model: flatten the cube coordinates and append the others. -/
noncomputable def cornerChart (j d r : ℕ) :
    (((Fin (j + 1) → ℝ) × (Fin d → ℝ)) × (Fin r → ℝ)) ≃ₜ (Fin (j + 1 + d + r) → ℝ) :=
  ((((cornerFlat j).prodCongr (Homeomorph.refl _)).trans
    (appendCLE (j + 1) d).toHomeomorph).prodCongr (Homeomorph.refl _)).trans
      (appendCLE (j + 1 + d) r).toHomeomorph

variable {j d r : ℕ}

lemma cornerChart_apply (w : ((Fin (j + 1) → ℝ) × (Fin d → ℝ)) × (Fin r → ℝ)) :
    cornerChart j d r w = appendCLE (j + 1 + d) r (appendCLE (j + 1) d (cornerFlat j w.1.1, w.1.2),
      w.2) := rfl

lemma cornerChart_zero : cornerChart j d r 0 = 0 := by
  rw [cornerChart_apply]
  simp only [Prod.fst_zero, Prod.snd_zero, cornerFlat_zero]
  rw [show ((0 : Fin (j + 1) → ℝ), (0 : Fin d → ℝ)) = 0 from rfl, map_zero,
    show ((0 : Fin (j + 1 + d) → ℝ), (0 : Fin r → ℝ)) = 0 from rfl, map_zero]

lemma cornerChart_apply_zero (w : ((Fin (j + 1) → ℝ) × (Fin d → ℝ)) × (Fin r → ℝ)) :
    cornerChart j d r w ⟨0, by omega⟩ = cornerFlat j w.1.1 0 := by
  have h0 : (⟨0, by omega⟩ : Fin (j + 1 + d + r)) = Fin.castAdd r (Fin.castAdd d 0) := rfl
  rw [h0]
  simp only [cornerChart_apply, appendCLE_apply, Fin.append_left]

lemma cornerChart_mem_halfSpace_iff (w : ((Fin (j + 1) → ℝ) × (Fin d → ℝ)) × (Fin r → ℝ)) :
    cornerChart j d r w ∈ halfSpace (j + 1 + d + r) ↔ ∀ i, 0 ≤ w.1.1 i := by
  rw [← cornerFlat_mem_halfSpace_iff, mem_halfSpace_iff_zero, ← cornerChart_apply_zero]
  exact ⟨fun h => h _ rfl, fun h i hi => (Fin.ext hi : i = ⟨0, by omega⟩) ▸ h⟩

lemma cornerChart_mem_coordinatePlane_iff {s : ℕ}
    (w : ((Fin (j + 1) → ℝ) × (Fin d → ℝ)) × (Fin r → ℝ)) :
    cornerChart j d r w ∈ coordinatePlane (j + 1 + d + r) (j + 1 + d + s) ↔
      w.2 ∈ coordinatePlane r s := by
  rw [cornerChart_apply]
  exact appendCLE_mem_coordinatePlane_iff _ _

lemma isPLOn_cornerChart : IsPLOn (cornerChart j d r) univ := by
  have h1 : IsPLOn (Prod.map (cornerFlat j) (ContinuousAffineMap.id ℝ (Fin d → ℝ))) univ := by
    rw [← univ_prod_univ]
    exact (isPLOn_cornerFlat j).prodMap (isPLOn_continuousAffineMap _ univ)
  have h2 := (isPLOn_continuousAffineMap
    (appendCLE (j + 1) d).toContinuousLinearMap.toContinuousAffineMap univ).comp h1
      fun _ _ => mem_univ _
  have h3 : IsPLOn (Prod.map (⇑(appendCLE (j + 1) d).toContinuousLinearMap.toContinuousAffineMap ∘
      Prod.map (cornerFlat j) (ContinuousAffineMap.id ℝ (Fin d → ℝ)))
      (ContinuousAffineMap.id ℝ (Fin r → ℝ))) univ := by
    rw [← univ_prod_univ]
    exact h2.prodMap (isPLOn_continuousAffineMap _ univ)
  exact (isPLOn_continuousAffineMap
    (appendCLE (j + 1 + d) r).toContinuousLinearMap.toContinuousAffineMap univ).comp h3
      fun _ _ => mem_univ _

lemma isPLOn_cornerChart_symm : IsPLOn (cornerChart j d r).symm univ := by
  have h1 : IsPLOn (Prod.map (cornerFlat j).symm (ContinuousAffineMap.id ℝ (Fin d → ℝ))) univ := by
    rw [← univ_prod_univ]
    exact (isPLOn_cornerFlat_symm j).prodMap (isPLOn_continuousAffineMap _ univ)
  have h2 := h1.comp (isPLOn_continuousAffineMap
    (appendCLE (j + 1) d).symm.toContinuousLinearMap.toContinuousAffineMap univ)
      fun _ _ => mem_univ _
  have h3 : IsPLOn (Prod.map (Prod.map (cornerFlat j).symm (ContinuousAffineMap.id ℝ (Fin d → ℝ)) ∘
      ⇑(appendCLE (j + 1) d).symm.toContinuousLinearMap.toContinuousAffineMap)
      (ContinuousAffineMap.id ℝ (Fin r → ℝ))) univ := by
    rw [← univ_prod_univ]
    exact h2.prodMap (isPLOn_continuousAffineMap _ univ)
  exact h3.comp (isPLOn_continuousAffineMap
    (appendCLE (j + 1 + d) r).symm.toContinuousLinearMap.toContinuousAffineMap univ)
      fun _ _ => mem_univ _

end Flat

/-! ### The corner model -/

section Model

variable {A E : Type*} [PartialOrder A] [Fintype A] [DecidableEq A] [OrderTop A]
  [PartialOrder E] [Fintype E] [DecidableEq E] [OrderBot E]

/-- **Half-cube charts at the corner of a product.**  Let `A` have a greatest element whose lower
link, with the cells of `K_A`, is a standard `(r, s)` sphere pair, and let `E` have a least
element whose upper link is a PL `(d-1)`-sphere.  At the vertex `((⊤, ⊥), ⊤)` of
`((Fin (j + 1) → Bool) × E) × A`, the cells whose `A`-coordinate lies in `K_A` have a half-cube
chart in dimensions `(j + 1 + d + r, j + 1 + d + s)`. -/
theorem chartAt_cornerModel (j : ℕ) {KA : Set A} (htK : (⊤ : A) ∈ KA)
    (hK : ∀ a a', a ≤ a' → a' < ⊤ → a ∈ KA → a' ∈ KA) {d r s : ℕ}
    (hlo : StandardSpherePair (spanned (Iio (⊤ : A))) (spanned (KA ∩ Iio ⊤)) r s)
    (hup : StandardSpherePair (spanned (Ioi (⊥ : E))) ∅ d 0) :
    ChartAt univ (cellsOf {m : ((Fin (j + 1) → Bool) × E) × A | m.2 ∈ KA})
      (AbstractSimplicialComplex.vertex (orderComplex (((Fin (j + 1) → Bool) × E) × A))
        ((⊤, ⊥), ⊤)) (halfDisk (j + 1 + d + r)) (j + 1 + d + s) := by
  classical
  -- the three factor charts
  have hA := locallyFlatAt_of_links (X := univ) (A := cellsOf KA) (K := KA) (subset_univ _)
    (fun _ _ => Iff.rfl) htK hK (standardSpherePair_of_eq_empty (A := ∅) (by
      rw [Ioi_top, spanned_empty])) hlo (vertex_mem_dualCell (⊤ : A))
  rw [zero_add, zero_add] at hA
  obtain ⟨UA, hUA, hvA, φA, hφA, hφA0, hφAm⟩ := hA
  obtain ⟨φB, hφB, hφB0⟩ := exists_cubeChart (j + 1)
  obtain ⟨φE, hφE, -, hφE0⟩ := exists_isPLChart_spanned_Ici hup
  obtain ⟨φBE, hφBE, hφBEe⟩ := IsPLChart.prod hφB hφE
  obtain ⟨φM, hφM, hφMe⟩ := IsPLChart.prod hφBE hφA
  -- the chart domain
  let πA : ((Fin (j + 1) → Bool) × E) × A →o A := OrderHom.snd
  set U : Set (OrdReal (((Fin (j + 1) → Bool) × E) × A)) := (map πA) ⁻¹' UA with hUdef
  have hU : IsOpen U := hUA.preimage (map πA).continuous
  have hD : prodHomeo ⁻¹' ((prodHomeo ⁻¹' ((univ : Set (OrdReal (Fin (j + 1) → Bool))) ×ˢ
      spanned (Ici (⊥ : E)))) ×ˢ (univ ∩ UA)) = univ ∩ U := by
    ext x
    simp only [mem_preimage, mem_prod, mem_univ, true_and, univ_inter, prodHomeo_apply, hUdef]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨fun p _ => bot_le (a := p), h⟩
  have hφ := IsPLChart.setCongr hD hφM
  set φ := (Homeomorph.setCongr hD).symm.trans φM with hφdef
  set vM := AbstractSimplicialComplex.vertex (orderComplex (((Fin (j + 1) → Bool) × E) × A))
    ((⊤, ⊥), ⊤) with hvMdef
  have hv1 : prodHomeo vM = (AbstractSimplicialComplex.vertex
      (orderComplex ((Fin (j + 1) → Bool) × E)) (⊤, ⊥),
      AbstractSimplicialComplex.vertex (orderComplex A) ⊤) := by
    rw [prodHomeo_apply, map_vertex, map_vertex]
    rfl
  have hv2 : prodHomeo (AbstractSimplicialComplex.vertex
      (orderComplex ((Fin (j + 1) → Bool) × E)) (⊤, ⊥)) =
      (AbstractSimplicialComplex.vertex (orderComplex (Fin (j + 1) → Bool)) ⊤,
        AbstractSimplicialComplex.vertex (orderComplex E) ⊥) := by
    rw [prodHomeo_apply, map_vertex, map_vertex]
    rfl
  have hvM : vM ∈ univ ∩ U := ⟨mem_univ _, by
    change map πA vM ∈ UA
    rw [hvMdef, map_vertex]
    exact hvA.2⟩
  -- a radius on which the inverse ambient map stays in the unit ball
  obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1
    ((cornerChart j d r).symm.continuous.continuousAt (x := 0)) 1 one_pos
  have hsymm0 : (cornerChart j d r).symm 0 = 0 := by
    rw [Homeomorph.symm_apply_eq, cornerChart_zero]
  have h := ChartAt.of_ambient (X := univ) (s := j + 1 + d + s)
    (A := cellsOf {m : ((Fin (j + 1) → Bool) × E) × A | m.2 ∈ KA}) hU isOpen_univ hvM
    (mem_univ _) φ hφ (cornerChart j d r) isPLOn_cornerChart isPLOn_cornerChart_symm ?_ ?_ hδ
    ?_ ?_
  · rwa [univ_inter] at h
  · -- the vertex goes to `0`
    rw [← cornerChart_zero (j := j) (d := d) (r := r)]
    congr 1
    change ((φM ⟨vM, _⟩ : _) : ((Fin (j + 1) → ℝ) × (Fin d → ℝ)) × (Fin r → ℝ)) = 0
    rw [hφMe]
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · change ((φBE _ : _) : (Fin (j + 1) → ℝ) × (Fin d → ℝ)).1 = 0
      rw [hφBEe]
      convert hφB0 using 3
      apply Subtype.ext
      change (prodHomeo (prodHomeo vM).1).1 = _
      rw [hv1, hv2]
    · change ((φBE _ : _) : (Fin (j + 1) → ℝ) × (Fin d → ℝ)).2 = 0
      rw [hφBEe]
      convert hφE0 (fun p _ => bot_le (a := p)) using 3
      apply Subtype.ext
      change (prodHomeo (prodHomeo vM).1).2 = _
      rw [hv1, hv2]
    · change ((φA _ : _) : Fin r → ℝ) = 0
      convert hφA0 using 3
      apply Subtype.ext
      change (prodHomeo vM).2 = _
      rw [hv1]
  · -- the image lies in the half-space
    rintro w ⟨⟨hw, -⟩, -⟩
    rw [cornerChart_mem_halfSpace_iff]
    exact fun i => (hw i).1
  · -- a half ball around `0` comes from the image
    rintro z ⟨hzH, hzb⟩
    have hb := hδb (mem_ball.1 hzb)
    rw [hsymm0, dist_zero_right] at hb
    set w := (cornerChart j d r).symm z with hw
    have hH : ∀ i, 0 ≤ w.1.1 i := by
      rw [← cornerChart_mem_halfSpace_iff, hw, Homeomorph.apply_symm_apply]
      exact hzH
    have h11 : ‖w.1.1‖ < 1 := (norm_fst_le _).trans_lt ((norm_fst_le w).trans_lt hb)
    have h12 : ‖w.1.2‖ < 1 := (norm_snd_le _).trans_lt ((norm_fst_le w).trans_lt hb)
    have h2 : ‖w.2‖ < 1 := (norm_snd_le w).trans_lt hb
    refine ⟨⟨fun i => ⟨hH i, ?_⟩, mem_closedBall_zero_iff.2 h12.le⟩, mem_ball_zero_iff.2 h2⟩
    exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ norm_le_pi_norm w.1.1 i).trans h11.le)
  · -- the marks
    intro x
    rw [cornerChart_mem_coordinatePlane_iff]
    change leastVertex (x : OrdReal (((Fin (j + 1) → Bool) × E) × A)) ∈ {m : ((Fin (j + 1) → Bool) × E) × A | m.2 ∈ KA} ↔
      (((φM ((Homeomorph.setCongr hD).symm x) : _) :
        ((Fin (j + 1) → ℝ) × (Fin d → ℝ)) × (Fin r → ℝ)).2) ∈ coordinatePlane r s
    rw [hφMe]
    change (leastVertex (x : OrdReal (((Fin (j + 1) → Bool) × E) × A))).2 ∈ KA ↔ (φA ⟨(prodHomeo (x : OrdReal (((Fin (j + 1) → Bool) × E) × A))).2, _⟩ :
      Fin r → ℝ) ∈ coordinatePlane r s
    rw [← hφAm]
    change _ ↔ leastVertex (map πA (x : OrdReal (((Fin (j + 1) → Bool) × E) × A))) ∈ KA
    rw [leastVertex_map]
    rfl

end Model

/-! ### Corners along dual cells -/

section Corner

/-- Upper links in sphere form transport along order embeddings of one poset. -/
lemma StandardSpherePair.of_range {S P P' : Type*} [PartialOrder S] [Fintype S] [PartialOrder P]
    [Fintype P] [DecidableEq P] [PartialOrder P'] [Fintype P'] [DecidableEq P'] (ι : S ↪o P)
    (ι' : S ↪o P') {X : Set P} {X' : Set P'} (h : range ι = X) (h' : range ι' = X') {d : ℕ}
    (hX : StandardSpherePair (spanned X) ∅ d 0) : StandardSpherePair (spanned X') ∅ d 0 := by
  have key := (standardSpherePair_spanned_range_iff ι ι' (K := ∅) (K' := ∅) rfl).1
    (by rw [empty_inter, spanned_empty, h]; exact hX)
  rwa [empty_inter, spanned_empty, h'] at key

variable {P A : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] [PartialOrder A] [Fintype A]
  [DecidableEq A] [OrderTop A]

/-- **Half-cube charts along the dual cell of a corner.**  Let the closed lower interval of
`z ∈ P` be a product `Iic z ≃o A × (Fin (j + 1) → Bool)` sending `z` to `(⊤, ⊤)`, let the
marks `K` below `z` be read off the `A`-coordinate through `K_A ∋ ⊤`, upward closed below `⊤`,
with standard `(r, s)` lower link at `⊤`, and let the upper link of `z` be a PL `(d-1)`-sphere.
Then the cells of `K` have half-cube charts in dimensions `(j + 1 + d + r, j + 1 + d + s)` at
every point of the dual cell of `z`. -/
theorem chartAt_dualCell_of_corner (j : ℕ) {z : P} (e : Iic z ≃o A × (Fin (j + 1) → Bool))
    (he : e ⟨z, le_rfl⟩ = (⊤, ⊤)) {K : Set P} {KA : Set A}
    (hKe : ∀ p (hp : p ≤ z), p ∈ K ↔ (e ⟨p, hp⟩).1 ∈ KA) (htK : (⊤ : A) ∈ KA)
    (hKA : ∀ a a', a ≤ a' → a' < ⊤ → a ∈ KA → a' ∈ KA) {d r s : ℕ}
    (hlo : StandardSpherePair (spanned (Iio (⊤ : A))) (spanned (KA ∩ Iio ⊤)) r s)
    (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0) {p : OrdReal P} (hp : p ∈ dualCell z) :
    ChartAt univ (cellsOf K) p (halfDisk (j + 1 + d + r)) (j + 1 + d + s) := by
  classical
  let E := ↥(Ici z)
  let M := ((Fin (j + 1) → Bool) × E) × A
  let vM : M := ((⊤, ⊥), ⊤)
  have hez : ∀ q : Iic z, e q = (⊤, ⊤) → (q : P) = z := fun q hq =>
    congrArg Subtype.val (e.injective (hq.trans he.symm))
  -- the lower links
  let ιL : Iio z ↪o P := OrderEmbedding.subtype _
  let fL : Iio z → M := fun q => (((e ⟨q, q.2.le⟩).2, ⊥), (e ⟨q, q.2.le⟩).1)
  have hfL : ∀ q q' : Iio z, fL q ≤ fL q' ↔ q ≤ q' := fun q q' => by
    have : q ≤ q' ↔ e ⟨q, q.2.le⟩ ≤ e ⟨q', q'.2.le⟩ := by rw [e.le_iff_le]; exact Iff.rfl
    rw [this, Prod.le_def (x := e _)]
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, le_rfl⟩, h.1⟩⟩
  let ιL' : Iio z ↪o M := OrderEmbedding.ofMapLEIff fL hfL
  have hιL : ∀ q, q ∈ range ιL ↔ q < z := fun q =>
    ⟨fun ⟨q', hq'⟩ => hq' ▸ q'.2, fun hq => ⟨⟨q, hq⟩, rfl⟩⟩
  have hιL' : ∀ m, m ∈ range ιL' ↔ m < vM := by
    intro m
    constructor
    · rintro ⟨q, rfl⟩
      refine lt_of_le_of_ne ⟨⟨le_top, le_rfl⟩, le_top⟩ fun h => q.2.ne (hez ⟨q, q.2.le⟩ ?_)
      have h1 := congrArg (fun m : M => m.1.1) h
      have h2 := congrArg (fun m : M => m.2) h
      exact Prod.ext h2 h1
    · intro hm
      obtain ⟨⟨b, x⟩, a⟩ := m
      have hx : x = ⊥ := le_bot_iff.1 hm.le.1.2
      subst hx
      set q := e.symm (a, b) with hq
      have hqz : (q : P) ≠ z := fun h => hm.ne (by
        have : e q = (⊤, ⊤) := by rw [← he]; congr 1; exact Subtype.ext h
        rw [hq, OrderIso.apply_symm_apply] at this
        rw [Prod.mk.injEq] at this
        rw [this.1, this.2])
      refine ⟨⟨q, lt_of_le_of_ne q.2 hqz⟩, ?_⟩
      change (((e q).2, ⊥), (e q).1) = _
      rw [hq, OrderIso.apply_symm_apply]
  -- the upper links
  let ιU : Ioi z ↪o P := OrderEmbedding.subtype _
  let ιE : Ioi z ↪o E := OrderEmbedding.ofMapLEIff (fun q => ⟨q, q.2.le⟩) fun _ _ => Iff.rfl
  let fU : Ioi z → M := fun q => ((⊤, ιE q), ⊤)
  have hfU : ∀ q q' : Ioi z, fU q ≤ fU q' ↔ q ≤ q' := fun q q' => by
    exact ⟨fun h => ιE.le_iff_le.1 h.1.2, fun h => ⟨⟨le_rfl, ιE.le_iff_le.2 h⟩, le_rfl⟩⟩
  let ιU' : Ioi z ↪o M := OrderEmbedding.ofMapLEIff fU hfU
  have hrU : range ιU = Ioi z := by
    ext q
    exact ⟨fun ⟨q', hq'⟩ => hq' ▸ q'.2, fun hq => ⟨⟨q, hq⟩, rfl⟩⟩
  have hrE : range ιE = Ioi (⊥ : E) := by
    ext x
    constructor
    · rintro ⟨q, rfl⟩
      exact q.2
    · intro hx
      exact ⟨⟨x, lt_of_le_of_ne x.2 fun h => hx.ne h⟩, rfl⟩
  have hrU' : range ιU' = Ioi vM := by
    ext m
    constructor
    · rintro ⟨q, rfl⟩
      refine mem_Ioi.2 (lt_of_le_of_ne (show vM ≤ ιU' q from ⟨⟨le_rfl, bot_le⟩, le_rfl⟩) fun h => ?_)
      have h1 := congrArg (fun m : M => (m.1.2 : P)) h
      exact q.2.ne h1
    · intro hm
      replace hm : vM < m := hm
      obtain ⟨⟨b, x⟩, a⟩ := m
      have hb : b = ⊤ := top_le_iff.1 hm.le.1.1
      have ha : a = ⊤ := top_le_iff.1 hm.le.2
      subst hb ha
      have hx : (⊥ : E) < x := lt_of_le_of_ne bot_le fun h => hm.ne (by rw [← h])
      replace hx : x ∈ range ιE := by rw [hrE]; exact hx
      obtain ⟨q, hq⟩ := hx
      exact ⟨q, by change ((⊤, ιE q), ⊤) = _; rw [hq]⟩
  have hupE := StandardSpherePair.of_range ιU ιE hrU hrE hup
  have hupM := StandardSpherePair.of_range ιU ιU' hrU hrU' hup
  -- the marks
  have hzK : z ∈ K := (hKe z le_rfl).2 (by rw [he]; exact htK)
  have hKA' : ∀ a a', a ≤ a' → a ∈ KA → a' ∈ KA := fun a a' h ha => by
    rcases (le_top : a' ≤ ⊤).lt_or_eq with h' | h'
    · exact hKA a a' h h' ha
    · exact h' ▸ htK
  have hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K := fun y y' h h' hy => by
    rw [hKe y (h.trans h'.le)] at hy
    rw [hKe y' h'.le]
    exact hKA' _ _ (e.monotone (show (⟨y, h.trans h'.le⟩ : Iic z) ≤ ⟨y', h'.le⟩ from h)).1 hy
  have hK' : ∀ m m' : M, m ≤ m' → m' < vM → m ∈ {m : M | m.2 ∈ KA} →
      m' ∈ {m : M | m.2 ∈ KA} := fun m m' h _ hm => hKA' _ _ h.2 hm
  have hKK : ιL ⁻¹' K = ιL' ⁻¹' {m : M | m.2 ∈ KA} := by
    ext q
    exact hKe q q.2.le
  exact chartAt_dualCell_of_vertex (z' := vM) hιL hιL' hzK (show vM.2 ∈ KA from htK) hK hK' hKK
    hup hupM (chartAt_cornerModel j htK hKA hlo hupE) hp

end Corner

end FCT.Geometry
