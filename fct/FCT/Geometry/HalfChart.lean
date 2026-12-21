module

public import FCT.Geometry.DualCellFlat

/-!
# Half-cube charts

Half-cube charts of a marked pair `(X, A)` in a realisation `|Δ P|` (`ChartAt X A p (halfDisk r) s`,
`FCT.Geometry.MarkedPair`) arise from PL charts onto a neighbourhood of `0` in a closed half-space,
possibly after an ambient PL homeomorphism of the model space (`ChartAt.of_ambient`): restrict
the chart to a small ball around the image of `p` and rescale.  With the identity as ambient map
this shrinks half-cube charts into every open neighbourhood of `p`
(`ChartAt.inter_isOpen_half`).

Charts are carried by PL homeomorphisms of open stars (`ChartAt.of_homeomorph`), so half-cube
charts at the vertex `z'` of a model, whose open star has the same lower link as the open star of
`z ∈ P` and an upper link that is a PL sphere of the same dimension, give half-cube charts at every
point of the dual cell of `z` (`chartAt_dualCell_of_vertex`).  This is the half-cube form of
`locallyFlatAt_dualCell_iff` and `locallyFlatAt_iff_vertex_of_mem_dualCell`.

Only `TauCeti` and Mathlib are imported (with the sibling `FCT.Geometry.DualCellFlat`).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

open OrdReal

/-- The closed half-space `{x | 0 ≤ x 0}` of `ℝʳ`. -/
def halfSpace (r : ℕ) : Set (Fin r → ℝ) := {x | ∀ i : Fin r, i.val = 0 → 0 ≤ x i}

lemma halfDisk_eq_inter (r : ℕ) : halfDisk r = openDisk r ∩ halfSpace r := rfl

lemma smul_mem_halfSpace {r : ℕ} {c : ℝ} (hc : 0 ≤ c) {x : Fin r → ℝ} (hx : x ∈ halfSpace r) :
    c • x ∈ halfSpace r := fun i hi => by
  simpa only [Pi.smul_apply, smul_eq_mul] using mul_nonneg hc (hx i hi)

/-! ### Charts onto neighbourhoods in a half-space -/

section Ambient

variable {P : Type*} [PartialOrder P] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Half-cube charts from charts onto half-space neighbourhoods.**  Let `φ : X ∩ U ≃ₜ W` be a PL
chart into `V`, and `Λ : V ≃ₜ ℝʳ` an ambient homeomorphism, PL both ways, sending `φ p` to `0`,
`W` into the half-space and the part of a ball around `0` in the half-space back into `W`.  If `Λ ∘ φ`
carries `A` onto the marked plane, then `(X ∩ O, A)` has a half-cube chart at `p` for every open
`O ∋ p`. -/
theorem ChartAt.of_ambient {X A U O : Set (OrdReal P)} (hU : IsOpen U) (hO : IsOpen O)
    {p : OrdReal P} (hp : p ∈ X ∩ U) (hpO : p ∈ O) {W : Set V} (φ : ↥(X ∩ U) ≃ₜ W)
    (hφ : IsPLChart (X ∩ U) W φ) {r s : ℕ} (Λ : V ≃ₜ (Fin r → ℝ))
    (hΛ : TauCeti.IsPLOn Λ univ) (hΛ' : TauCeti.IsPLOn Λ.symm univ)
    (hp0 : Λ (φ ⟨p, hp⟩) = 0) (hWH : ∀ w ∈ W, Λ w ∈ halfSpace r) {δ : ℝ} (hδ : 0 < δ)
    (hHW : ∀ z ∈ halfSpace r ∩ ball 0 δ, Λ.symm z ∈ W)
    (hm : ∀ x : ↥(X ∩ U), (x : OrdReal P) ∈ A ↔ Λ (φ x) ∈ coordinatePlane r s) :
    ChartAt (X ∩ O) A p (halfDisk r) s := by
  obtain ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩ := hφ
  -- the chart near `p`, read backwards from the half-space
  let k : ↥(halfSpace r ∩ ball 0 δ) → OrdReal P := fun z =>
    (φ.symm ⟨Λ.symm z, hHW z z.2⟩ : OrdReal P)
  have hk : Continuous k := continuous_subtypeVal.comp (φ.symm.continuous.comp
    ((Λ.symm.continuous.comp continuous_subtypeVal).subtype_mk _))
  have h0 : (0 : Fin r → ℝ) ∈ halfSpace r ∩ ball 0 δ :=
    ⟨fun _ _ => le_rfl, mem_ball_self hδ⟩
  have hk0 : k ⟨0, h0⟩ = p := by
    have : (⟨Λ.symm 0, hHW 0 h0⟩ : W) = φ ⟨p, hp⟩ := by
      apply Subtype.ext
      change Λ.symm 0 = (φ ⟨p, hp⟩ : V)
      rw [← hp0, Homeomorph.symm_apply_apply]
    change ((φ.symm ⟨Λ.symm 0, hHW 0 h0⟩ : ↥(X ∩ U)) : OrdReal P) = p
    rw [this, Homeomorph.symm_apply_apply]
  obtain ⟨ε', hε', hball⟩ := Metric.isOpen_iff.1 (hO.preimage hk) ⟨0, h0⟩ (by
    change k ⟨0, h0⟩ ∈ O
    rw [hk0]; exact hpO)
  set ε := min δ ε' with hεdef
  have hε : 0 < ε := lt_min hδ hε'
  have hkO (z : Fin r → ℝ) (hz : z ∈ halfSpace r) (hzε : ‖z‖ < ε) :
      k ⟨z, hz, mem_ball_zero_iff.2 (hzε.trans_le (min_le_left _ _))⟩ ∈ O := by
    refine hball ?_
    rw [mem_ball, Subtype.dist_eq]
    change dist z 0 < ε'
    rw [dist_zero_right]
    exact hzε.trans_le (min_le_right _ _)
  -- the part of the chart domain sent into the `ε`-ball
  obtain ⟨O', hO', hO'e⟩ := isOpen_induced_iff.mp
    (isOpen_ball.preimage (Λ.continuous.comp (continuous_subtypeVal.comp φ.continuous)) :
      IsOpen ((fun x : ↥(X ∩ U) => Λ (φ x)) ⁻¹' ball 0 ε))
  have hO'm (x : ↥(X ∩ U)) : (x : OrdReal P) ∈ O' ↔ Λ (φ x) ∈ ball 0 ε :=
    Set.ext_iff.mp hO'e x
  let D := (X ∩ O) ∩ (U ∩ O')
  let i : D → ↥(X ∩ U) := fun x => ⟨x, x.2.1.1, x.2.2.1⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hiε (x : D) : ‖Λ (φ (i x))‖ < ε := mem_ball_zero_iff.1 ((hO'm (i x)).1 x.2.2.2)
  have hfwd (x : D) : ε⁻¹ • Λ (φ (i x)) ∈ halfDisk r := by
    refine ⟨?_, smul_mem_halfSpace (inv_nonneg.2 hε.le) (hWH _ (φ (i x)).2)⟩
    rw [openDisk, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    exact (inv_mul_lt_one₀ hε).mpr (hiε x)
  have hεz (z : halfDisk r) : ε • (z : Fin r → ℝ) ∈ halfSpace r :=
    smul_mem_halfSpace hε.le z.2.2
  have hεzn (z : halfDisk r) : ‖ε • (z : Fin r → ℝ)‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    have := mem_ball_zero_iff.1 z.2.1
    exact mul_lt_of_lt_one_right hε this
  have hεzδ (z : halfDisk r) : ε • (z : Fin r → ℝ) ∈ halfSpace r ∩ ball 0 δ :=
    ⟨hεz z, mem_ball_zero_iff.2 ((hεzn z).trans_le (min_le_left _ _))⟩
  let j : halfDisk r → D := fun z =>
    let x := φ.symm ⟨Λ.symm (ε • (z : Fin r → ℝ)), hHW _ (hεzδ z)⟩
    ⟨x, ⟨x.2.1, hkO _ (hεz z) (hεzn z)⟩, x.2.2, (hO'm x).2 (by
      rw [mem_ball_zero_iff]
      have : Λ (φ x) = ε • (z : Fin r → ℝ) := by
        simp only [x, Homeomorph.apply_symm_apply]
      rw [this]; exact hεzn z)⟩
  let ψ : D ≃ₜ halfDisk r :=
    { toFun := fun x => ⟨ε⁻¹ • Λ (φ (i x)), hfwd x⟩
      invFun := j
      left_inv := fun x => by
        apply Subtype.ext
        have e : (⟨Λ.symm (ε • ε⁻¹ • Λ (φ (i x))), hHW _ (hεzδ ⟨_, hfwd x⟩)⟩ : W) = φ (i x) := by
          apply Subtype.ext
          change Λ.symm (ε • ε⁻¹ • Λ (φ (i x))) = (φ (i x) : V)
          rw [smul_inv_smul₀ hε.ne', Homeomorph.symm_apply_apply]
        change ((φ.symm ⟨Λ.symm (ε • ε⁻¹ • Λ (φ (i x))), _⟩ : ↥(X ∩ U)) : OrdReal P) = x
        rw [e, Homeomorph.symm_apply_apply]
      right_inv := fun z => by
        apply Subtype.ext
        change ε⁻¹ • Λ (φ (φ.symm _)) = z
        rw [Homeomorph.apply_symm_apply]
        change ε⁻¹ • Λ (Λ.symm (ε • (z : Fin r → ℝ))) = z
        rw [Homeomorph.apply_symm_apply]
        exact inv_smul_smul₀ hε.ne' _
      continuous_toFun := ((Λ.continuous.comp (continuous_subtypeVal.comp
        (φ.continuous.comp hi))).const_smul ε⁻¹).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtypeVal.comp (φ.symm.continuous.comp
          ((Λ.symm.continuous.comp (continuous_subtypeVal.const_smul ε)).subtype_mk _)) }
  have hpD : p ∈ D := ⟨⟨hp.1, hpO⟩, hp.2, (hO'm ⟨p, hp⟩).2 (by rw [hp0]; exact mem_ball_self hε)⟩
  have hD : (X ∩ O) ∩ (U ∩ O') = D := rfl
  let sε : (Fin r → ℝ) →ᴬ[ℝ] (Fin r → ℝ) :=
    (ε⁻¹ • ContinuousLinearMap.id ℝ (Fin r → ℝ)).toContinuousAffineMap
  let tε : (Fin r → ℝ) →ᴬ[ℝ] (Fin r → ℝ) :=
    (ε • ContinuousLinearMap.id ℝ (Fin r → ℝ)).toContinuousAffineMap
  refine ⟨U ∩ O', hU.inter hO', hpD, ψ, ⟨⟨⇑sε ∘ ⇑Λ ∘ f, ?_, fun x => ?_⟩,
    ⟨g ∘ ⇑Λ.symm ∘ ⇑tε, ?_, fun z => ?_⟩⟩, ?_, fun x => ?_⟩
  · refine (TauCeti.isPLOn_continuousAffineMap sε univ).comp
      ((hΛ.comp (hf.mono ?_) fun _ _ => mem_univ _)) fun _ _ => mem_univ _
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1.1, hx.2.1⟩, rfl⟩
  · change ε⁻¹ • Λ (f (coords (i x : OrdReal P))) = ε⁻¹ • Λ (φ (i x))
    rw [hfφ (i x)]
  · refine hg.comp ((hΛ'.comp (TauCeti.isPLOn_continuousAffineMap tε _) fun _ _ => mem_univ _))
      fun z hz => ?_
    exact hHW _ (hεzδ ⟨z, hz⟩)
  · change g (Λ.symm (ε • (z : Fin r → ℝ))) = coords ((φ.symm _ : ↥(X ∩ U)) : OrdReal P)
    exact hgφ ⟨_, _⟩
  · change ε⁻¹ • Λ (φ (i ⟨p, hpD⟩)) = 0
    have : i ⟨p, hpD⟩ = ⟨p, hp⟩ := rfl
    rw [this, hp0, smul_zero]
  · change (x : OrdReal P) ∈ A ↔ ε⁻¹ • Λ (φ (i x)) ∈ coordinatePlane r s
    rw [smul_mem_coordinatePlane_iff (inv_ne_zero hε.ne')]
    exact hm (i x)

/-- **Half-cube charts shrink into open sets.** -/
theorem ChartAt.inter_isOpen_half {X A O : Set (OrdReal P)} (hO : IsOpen O) {p : OrdReal P}
    (hpO : p ∈ O) {r s : ℕ} (h : ChartAt X A p (halfDisk r) s) :
    ChartAt (X ∩ O) A p (halfDisk r) s := by
  obtain ⟨U, hU, hp, φ, hφ, h0, hm⟩ := h
  refine ChartAt.of_ambient hU hO hp hpO φ hφ (Homeomorph.refl _)
    (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) univ)
    (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.id ℝ _) univ) h0
    (fun w hw => hw.2) one_pos (fun z hz => ⟨hz.2, hz.1⟩) hm

end Ambient

/-! ### Half-cube charts along dual cells -/

section Transfer

variable {P P' : Type*} [PartialOrder P] [Fintype P] [PartialOrder P'] [Fintype P']
  {S : Type*} [PartialOrder S] [Fintype S] {z : P} {z' : P'} {ι : S ↪o P} {ι' : S ↪o P'}

/-- **Half-cube charts along a dual cell from a model vertex.**  Let the open stars of `z ∈ P` and
`z' ∈ P'` have the same lower link `S` (order embeddings `ι`, `ι'` onto `Iio z`, `Iio z'`) and PL
`(d-1)`-spheres as upper links, and let `K ∋ z`, `K' ∋ z'` be upward closed below `z`, `z'` and
agree on `S`.  A half-cube chart of the cells of `K'` at the vertex `z'` gives half-cube charts of
the cells of `K` at every point of the dual cell of `z`. -/
theorem chartAt_dualCell_of_vertex {K : Set P} {K' : Set P'} (hι : ∀ p, p ∈ range ι ↔ p < z)
    (hι' : ∀ p, p ∈ range ι' ↔ p < z') (hzK : z ∈ K) (hzK' : z' ∈ K')
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K)
    (hK' : ∀ y y', y ≤ y' → y' < z' → y ∈ K' → y' ∈ K') (hKK : ι ⁻¹' K = ι' ⁻¹' K') {d : ℕ}
    (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0)
    (hup' : StandardSpherePair (spanned (Ioi z')) ∅ d 0) {r s : ℕ}
    (h : ChartAt univ (cellsOf K') (AbstractSimplicialComplex.vertex (orderComplex P') z') (halfDisk r) s)
    {p : OrdReal P} (hp : p ∈ dualCell z) : ChartAt univ (cellsOf K) p (halfDisk r) s := by
  classical
  obtain ⟨ψ, ⟨⟨fψ, hfψ, hfψe⟩, ⟨gψ, hgψ, hgψe⟩⟩, -⟩ := id hup
  obtain ⟨ψ', ⟨⟨fψ', hfψ', hfψe'⟩, ⟨gψ', hgψ', hgψe'⟩⟩, -⟩ := hup'
  let R := relHomeo (ι := ι) hι hfψe hgψe hfψ hgψ
  let R' := relHomeo (ι := ι') hι' hfψe' hgψe' hfψ' hgψ'
  let H : openStar z' ≃ₜ openStar z := R'.trans R.symm
  have hcoordsH (x : openStar z') : coords (H x : OrdReal P) =
      relInv z ι gψ (relFwd z' ι' fψ' (coords (x : OrdReal P'))) :=
    coords_relHomeo_symm hι hfψe hgψe hfψ hgψ (R' x)
  have hlowH (x : openStar z') : lowRead ι (coords (H x : OrdReal P)) =
      lowRead ι' (coords (x : OrdReal P')) := by
    rw [hcoordsH]
    exact congrArg Prod.snd (relFwd_relInv hι hfψe hgψe _)
  have hO := isOpen_openStar z
  have hv' : AbstractSimplicialComplex.vertex (orderComplex P') z' ∈ openStar z' :=
    dualCell_subset_openStar z' (vertex_mem_dualCell z')
  -- the chart at the model vertex, on the open star
  have h1 : ChartAt (openStar z') (cellsOf K') (⟨_, hv'⟩ : openStar z') (halfDisk r) s := by
    have := h.inter_isOpen_half (isOpen_openStar z') hv'
    rwa [univ_inter] at this
  have h2 := ChartAt.of_homeomorph (A' := cellsOf K) hO H ⟨fun w => relInv z ι gψ (relFwd z' ι' fψ' w),
      (isPLOn_relInv hgψ univ).comp ((isPLOn_relFwd hfψ').mono (image_subset_range _ _))
        fun _ _ => mem_univ _, fun x => (hcoordsH x).symm⟩
    ⟨fun w => relInv z' ι' gψ' (relFwd z ι fψ w),
      (isPLOn_relInv hgψ' univ).comp ((isPLOn_relFwd hfψ).mono (image_subset_range _ _))
        fun _ _ => mem_univ _,
      fun y => (coords_relHomeo_symm hι' hfψe' hgψe' hfψ' hgψ' (R y)).symm⟩ (fun x => by
      change leastVertex (x : OrdReal P') ∈ K' ↔ leastVertex (H x : OrdReal P) ∈ K
      rw [leastVertex_mem_iff_lowRead hι' hzK' hK' x.2,
        leastVertex_mem_iff_lowRead hι hzK hK (H x).2, hlowH]
      refine forall_congr' fun t => imp_congr Iff.rfl ?_
      change t ∈ ι' ⁻¹' K' ↔ t ∈ ι ⁻¹' K
      rw [hKK]) h1
  -- push the image of the model vertex to `p` along the dual cell
  set q := H ⟨_, hv'⟩ with hqdef
  have hq : (q : OrdReal P) ∈ dualCell z := by
    rw [mem_dualCell_iff_lowRead hι q.2, hlowH]
    exact (mem_dualCell_iff_lowRead hι' hv').1 (vertex_mem_dualCell z')
  obtain ⟨Hq, ⟨fq, hfq, hfqe⟩, ⟨gq, hgq, hgqe⟩, hlq, hHq⟩ := exists_pushStar hup hq
  obtain ⟨Hp, ⟨fp, hfp, hfpe⟩, ⟨gp, hgp, hgpe⟩, hlp, hHp⟩ := exists_pushStar hup hp
  have hmaps (F : (P → ℝ) → (P → ℝ)) (G : openStar z → openStar z)
      (hF : ∀ x : openStar z, F (coords (x : OrdReal P)) = coords (G x : OrdReal P)) :
      coords '' openStar z ⊆ F ⁻¹' (coords '' openStar z) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨G ⟨x, hx⟩, (G ⟨x, hx⟩).2, (hF ⟨x, hx⟩).symm⟩
  let G : openStar z ≃ₜ openStar z := Hq.trans Hp.symm
  have h3 := ChartAt.of_homeomorph (A' := cellsOf K) hO G
    ⟨gp ∘ fq, hgp.comp hfq (hmaps fq Hq hfqe), fun x => by
      change gp (fq (coords (x : OrdReal P))) = _
      rw [hfqe x, hgpe]; rfl⟩
    ⟨gq ∘ fp, hgq.comp hfp (hmaps fp Hp hfpe), fun y => by
      change gq (fp (coords (y : OrdReal P))) = _
      rw [hfpe y, hgqe]; rfl⟩ (fun x => by
      change leastVertex (x : OrdReal P) ∈ K ↔ leastVertex (Hp.symm (Hq x) : OrdReal P) ∈ K
      refine leastVertex_mem_iff_of_restr_eq hzK hK x.2 (Hp.symm (Hq x)).2 ?_
      rw [← hlq x, ← hlp (Hp.symm (Hq x)), Homeomorph.apply_symm_apply]) h2
  have hGq : G q = ⟨p, dualCell_subset_openStar z hp⟩ := by
    change Hp.symm (Hq q) = _
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext (hHq.trans hHp.symm)
  rw [hGq] at h3
  refine ChartAt.of_inter_isOpen hO ?_
  rw [univ_inter]
  exact h3

end Transfer

end FCT.Geometry
