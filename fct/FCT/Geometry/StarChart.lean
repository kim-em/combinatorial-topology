module

public import FCT.Geometry.LinkSphere
public import TauCeti.Topology.PL.Cone
public import TauCeti.Topology.PL.Product

/-!
# Flat charts on open stars from standard links

Let `z` be an element of a finite poset `P`.  The open star of the vertex `z` in `|Δ P|`
(`openStar z`, the points with positive weight at `z`) is the open cone on the join of the lower
link `spanned (Iio z)` and the upper link `spanned (Ioi z)`: every point of the closed star has
weight `λ` below `z`, `μ` above `z` and `1 - λ - μ` at `z`.

If the upper link is a PL `(d-1)`-sphere and the lower link, with a marked subset, is a standard
`(r, s)` sphere pair, then coning the two charts gives a PL chart of the open star onto the open
"diamond" `{(v, u) | ‖v‖ + ‖u‖ < 1}` of `ℝᵈ × ℝʳ`: a point goes to `(μ ψ(up), λ φ(lo))`, where
`up` and `lo` are its normalised parts above and below `z`.  Its inverse is again a sum of two
cones over the inverse charts, and both directions are PL by Tau Ceti's `IsPLOn.coneMap`.  The
chart carries the cells of an upper-below-`z` set `K ∋ z` onto `ℝᵈ × ℝˢ`, and the dual cell of `z`
into `ℝᵈ × 0`.  So the cells of `K` are locally flat in dimensions `(d + r, d + s)` at every point
of the dual cell of `z` (`locallyFlatAt_of_links`): the sufficiency half of Wei's Prop 3.12
(`chapterTwo_local_flatness_iff`, statement only).

`LocallyFlatAt.of_isOpen` turns a PL chart onto any open set, sending the point into the marked
plane, into a flat chart onto the open cube, by translating and rescaling a small cube.

Only `TauCeti` and Mathlib are imported (with the sibling `FCT.Geometry.LinkSphere`).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

variable {P : Type*} [PartialOrder P]

/-! ### Marked planes and open charts -/

lemma add_mem_coordinatePlane {r s : ℕ} {x y : Fin r → ℝ} (hx : x ∈ coordinatePlane r s)
    (hy : y ∈ coordinatePlane r s) : x + y ∈ coordinatePlane r s := fun i hi => by
  simp [hx i hi, hy i hi]

lemma sub_mem_coordinatePlane_iff {r s : ℕ} {x q : Fin r → ℝ} (hq : q ∈ coordinatePlane r s) :
    x - q ∈ coordinatePlane r s ↔ x ∈ coordinatePlane r s := by
  refine ⟨fun h => ?_, fun h i hi => by simp [h i hi, hq i hi]⟩
  simpa using add_mem_coordinatePlane h hq

/-- **Flat charts from open charts.**  A PL chart of the pair `(X, A)` on `X ∩ U`, `U` open, onto
an open subset of `ℝʳ`, carrying `A` onto the marked plane and sending `p` into it, gives local
flatness at `p`: translate `p` to `0` and rescale a small cube around it. -/
theorem LocallyFlatAt.of_isOpen {X A U : Set (OrdReal P)} (hU : IsOpen U) {p : OrdReal P}
    (hp : p ∈ X ∩ U) {r s : ℕ} {W : Set (Fin r → ℝ)} (hW : IsOpen W) (φ : ↥(X ∩ U) ≃ₜ W)
    (hφ : IsPLChart (X ∩ U) W φ) (hp0 : (φ ⟨p, hp⟩ : Fin r → ℝ) ∈ coordinatePlane r s)
    (hm : ∀ x : ↥(X ∩ U), (x : OrdReal P) ∈ A ↔ (φ x : Fin r → ℝ) ∈ coordinatePlane r s) :
    LocallyFlatAt X A p r s := by
  obtain ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩ := hφ
  set q : Fin r → ℝ := (φ ⟨p, hp⟩ : Fin r → ℝ) with hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW q (φ ⟨p, hp⟩).2
  -- the part of the chart domain sent into the small cube is relatively open
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.mp
    (isOpen_ball.preimage (continuous_subtypeVal.comp φ.continuous) :
      IsOpen ((fun x : ↥(X ∩ U) => (φ x : Fin r → ℝ)) ⁻¹' ball q ε))
  have hOm (x : ↥(X ∩ U)) : (x : OrdReal P) ∈ O ↔ (φ x : Fin r → ℝ) ∈ ball q ε :=
    Set.ext_iff.mp hOe x
  let D := X ∩ (U ∩ O)
  let i : D → ↥(X ∩ U) := fun x => ⟨x, x.2.1, x.2.2.1⟩
  have hi : Continuous i := continuous_subtypeVal.subtype_mk _
  have hiO (x : D) : (φ (i x) : Fin r → ℝ) ∈ ball q ε := (hOm (i x)).mp x.2.2.2
  have hsmul (v : Fin r → ℝ) (hv : v ∈ ball q ε) : ε⁻¹ • (v - q) ∈ openDisk r := by
    rw [openDisk, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    rw [mem_ball_iff_norm] at hv
    exact (inv_mul_lt_one₀ hε).mpr hv
  have hsmul' (y : Fin r → ℝ) (hy : y ∈ openDisk r) : q + ε • y ∈ ball q ε := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    rw [openDisk, mem_ball_zero_iff] at hy
    exact mul_lt_of_lt_one_right hε hy
  let j : openDisk r → D := fun y =>
    let x := φ.symm ⟨q + ε • (y : Fin r → ℝ), hball (hsmul' y y.2)⟩
    ⟨x, x.2.1, x.2.2, (hOm x).mpr (by simpa [x] using hsmul' y y.2)⟩
  let ψ : D ≃ₜ openDisk r :=
    { toFun := fun x => ⟨ε⁻¹ • ((φ (i x) : Fin r → ℝ) - q), hsmul _ (hiO x)⟩
      invFun := j
      left_inv := fun x => by
        apply Subtype.ext
        have e : (⟨q + ε • ε⁻¹ • ((φ (i x) : Fin r → ℝ) - q),
            hball (hsmul' _ (hsmul _ (hiO x)))⟩ : W) = φ (i x) := by
          apply Subtype.ext
          change q + ε • ε⁻¹ • ((φ (i x) : Fin r → ℝ) - q) = φ (i x)
          rw [smul_inv_smul₀ hε.ne', add_sub_cancel]
        change ((φ.symm ⟨q + ε • ε⁻¹ • ((φ (i x) : Fin r → ℝ) - q),
          hball (hsmul' _ (hsmul _ (hiO x)))⟩ : ↥(X ∩ U)) : OrdReal P) = x
        rw [e, Homeomorph.symm_apply_apply]
      right_inv := fun y => by
        apply Subtype.ext
        change ε⁻¹ • ((φ (φ.symm _) : Fin r → ℝ) - q) = y
        rw [Homeomorph.apply_symm_apply]
        change ε⁻¹ • (q + ε • (y : Fin r → ℝ) - q) = y
        rw [add_sub_cancel_left]
        exact inv_smul_smul₀ hε.ne' _
      continuous_toFun := (((continuous_subtypeVal.comp (φ.continuous.comp hi)).sub
        continuous_const).const_smul ε⁻¹).subtype_mk _
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtypeVal.comp (φ.symm.continuous.comp
          ((continuous_const.add (continuous_subtypeVal.const_smul ε)).subtype_mk _)) }
  let Aε : (Fin r → ℝ) →ᴬ[ℝ] (Fin r → ℝ) :=
    (ε⁻¹ • ContinuousLinearMap.id ℝ (Fin r → ℝ)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (Fin r → ℝ) (-(ε⁻¹ • q))
  have hAε (v : Fin r → ℝ) : Aε v = ε⁻¹ • (v - q) := by
    change ε⁻¹ • v + -(ε⁻¹ • q) = ε⁻¹ • (v - q)
    rw [smul_sub, sub_eq_add_neg]
  let Bε : (Fin r → ℝ) →ᴬ[ℝ] (Fin r → ℝ) :=
    (ε • ContinuousLinearMap.id ℝ (Fin r → ℝ)).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (Fin r → ℝ) q
  have hBε (y : Fin r → ℝ) : Bε y = q + ε • y := by
    change ε • y + q = q + ε • y
    rw [add_comm]
  have hpD : p ∈ D := ⟨hp.1, hp.2, (hOm ⟨p, hp⟩).mpr (mem_ball_self hε)⟩
  refine ⟨U ∩ O, hU.inter hO, hpD, ψ, ⟨⟨⇑Aε ∘ f, ?_, fun x => ?_⟩,
    ⟨g ∘ ⇑Bε, ?_, fun y => ?_⟩⟩, ?_, fun x => ?_⟩
  · refine (TauCeti.isPLOn_continuousAffineMap Aε univ).comp (hf.mono ?_) (subset_univ _)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1, hx.2.1⟩, rfl⟩
  · change Aε (f (coords (i x : OrdReal P))) = ε⁻¹ • ((φ (i x) : Fin r → ℝ) - q)
    rw [hfφ (i x), hAε]
  · refine hg.comp (TauCeti.isPLOn_continuousAffineMap Bε _) fun y hy => ?_
    rw [mem_preimage, hBε]
    exact hball (hsmul' y hy)
  · change g (Bε y) = coords ((φ.symm _ : ↥(X ∩ U)) : OrdReal P)
    rw [hBε]
    exact hgφ ⟨_, _⟩
  · change ε⁻¹ • ((φ (i ⟨p, hpD⟩) : Fin r → ℝ) - q) = 0
    have : i ⟨p, hpD⟩ = ⟨p, hp⟩ := rfl
    rw [this, ← hq, sub_self, smul_zero]
  · change (x : OrdReal P) ∈ A ↔ ε⁻¹ • ((φ (i x) : Fin r → ℝ) - q) ∈ coordinatePlane r s
    rw [smul_mem_coordinatePlane_iff (inv_ne_zero hε.ne'), sub_mem_coordinatePlane_iff hp0]
    exact hm (i x)

/-! ### Sums of PL maps -/

section PLSum

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousSMul ℝ F] {s : Set E}

omit [ContinuousSMul ℝ F] in
lemma _root_.TauCeti.IsPLOn.add' {f g : E → F} (hf : TauCeti.IsPLOn f s)
    (hg : TauCeti.IsPLOn g s) : TauCeti.IsPLOn (fun x => f x + g x) s :=
  (TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F).toContinuousAffineMap
      univ).comp (hf.prodMk hg) fun _ _ => mem_univ _

omit [IsTopologicalAddGroup F] in
lemma _root_.TauCeti.IsPLOn.smul_const' {c : E → ℝ} (hc : TauCeti.IsPLOn c s) (v : F) :
    TauCeti.IsPLOn (fun x => c x • v) s :=
  (TauCeti.isPLOn_continuousAffineMap
    ((1 : ℝ →L[ℝ] ℝ).smulRight v).toContinuousAffineMap univ).comp hc fun _ _ => mem_univ _

end PLSum

/-! ### Open stars -/

section Star

variable [Fintype P]

open OrdReal

/-- The **open star** of the vertex `z`: the points with positive weight at `z`. -/
def openStar (z : P) : Set (OrdReal P) := {x | 0 < coords x z}

omit [Fintype P] in
lemma isOpen_openStar (z : P) : IsOpen (openStar z) :=
  isOpen_lt continuous_const ((continuous_apply z).comp continuous_coords)

omit [Fintype P] in
lemma mem_openStar_iff {z : P} {x : OrdReal P} : x ∈ openStar z ↔ z ∈ x.val.support := by
  rw [Finsupp.mem_support_iff]
  exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (coords_nonneg x z) (Ne.symm h)⟩

omit [Fintype P] in
lemma le_total_of_mem_openStar {z : P} {x : OrdReal P} (hx : x ∈ openStar z) {p : P}
    (hp : p ∈ x.val.support) : p ≤ z ∨ z ≤ p :=
  (support_isChain x).total (by exact_mod_cast hp) (by exact_mod_cast mem_openStar_iff.1 hx)

omit [Fintype P] in
lemma dualCell_subset_openStar (z : P) : dualCell z ⊆ openStar z := fun x hx =>
  mem_openStar_iff.2 (hx ▸ leastVertex_mem x)

omit [Fintype P] in
/-- The open star of an element of a lower set lies in the cells of that set. -/
lemma openStar_subset_cellsOf {L : Set P} (hL : IsLowerSet L) {z : P} (hz : z ∈ L) :
    openStar z ⊆ cellsOf L := fun x hx =>
  hL (leastVertex_le x (mem_openStar_iff.1 hx)) hz

/-! ### Restricted weights -/

open Classical in
/-- The restriction of ambient coordinates to a set of vertices. -/
noncomputable def restr (S : Set P) : (P → ℝ) →L[ℝ] (P → ℝ) :=
  ContinuousLinearMap.pi fun p => if p ∈ S then ContinuousLinearMap.proj p else 0

omit [PartialOrder P] [Fintype P] in
open Classical in
lemma restr_apply (S : Set P) (w : P → ℝ) (p : P) :
    restr S w p = if p ∈ S then w p else 0 := by
  unfold restr
  rw [ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

omit [PartialOrder P] [Fintype P] in
lemma restr_apply_of_mem {S : Set P} (w : P → ℝ) {p : P} (hp : p ∈ S) : restr S w p = w p := by
  classical
  simp [restr_apply, hp]

omit [PartialOrder P] [Fintype P] in
lemma restr_apply_of_notMem {S : Set P} (w : P → ℝ) {p : P} (hp : p ∉ S) : restr S w p = 0 := by
  classical
  simp [restr_apply, hp]

/-- The total weight of ambient coordinates. -/
noncomputable def mass : (P → ℝ) →L[ℝ] ℝ := ∑ p, ContinuousLinearMap.proj p

omit [PartialOrder P] in
lemma mass_apply (w : P → ℝ) : mass w = ∑ p, w p := by
  simp [mass]

/-- The restriction to `S` with its total weight, the cone coordinates of the part on `S`. -/
noncomputable def coneIn (S : Set P) : (P → ℝ) →L[ℝ] (P → ℝ) × ℝ :=
  (restr S).prod (mass.comp (restr S))

omit [PartialOrder P] in
lemma coneIn_apply (S : Set P) (w : P → ℝ) : coneIn S w = (restr S w, mass (restr S w)) := rfl

omit [Fintype P] in
lemma restr_coords_nonneg (S : Set P) (x : OrdReal P) (p : P) : 0 ≤ restr S (coords x) p := by
  classical
  rw [restr_apply]
  split_ifs
  · exact coords_nonneg x p
  · exact le_rfl

lemma mass_restr_nonneg (S : Set P) (x : OrdReal P) : 0 ≤ mass (restr S (coords x)) := by
  rw [mass_apply]
  exact Finset.sum_nonneg fun p _ => restr_coords_nonneg S x p

lemma restr_eq_zero_of_mass_eq_zero {S : Set P} {x : OrdReal P}
    (h : mass (restr S (coords x)) = 0) : restr S (coords x) = 0 := by
  rw [mass_apply] at h
  funext p
  exact (Finset.sum_eq_zero_iff_of_nonneg fun q _ => restr_coords_nonneg S x q).1 h p
    (Finset.mem_univ p)

/-- The point of `|Δ P|` given by the normalised restriction of `x` to `S`. -/
noncomputable def normRestr (x : OrdReal P) (S : Set P) (h : 0 < mass (restr S (coords x))) :
    OrdReal P :=
  ofWeights (Finsupp.equivFunOnFinite.symm fun p =>
      (mass (restr S (coords x)))⁻¹ * restr S (coords x) p)
    (fun p => mul_nonneg (inv_nonneg.2 h.le) (restr_coords_nonneg S x p))
    (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [← Finset.mul_sum, ← mass_apply, inv_mul_cancel₀ h.ne'])
    ((support_isChain x).mono fun p hp => by
      have hp' := Finsupp.mem_support_iff.1 hp
      simp only [Finsupp.coe_equivFunOnFinite_symm] at hp'
      refine Finsupp.mem_support_iff.2 fun h0 => hp' ?_
      classical
      rw [restr_apply]
      split_ifs
      · rw [show coords x p = 0 from h0, mul_zero]
      · rw [mul_zero])

lemma coords_normRestr (x : OrdReal P) (S : Set P) (h : 0 < mass (restr S (coords x))) :
    coords (normRestr x S h) = (mass (restr S (coords x)))⁻¹ • restr S (coords x) := by
  funext p
  change (Finsupp.equivFunOnFinite.symm _ : P →₀ ℝ) p = _
  simp

lemma mem_support_normRestr {x : OrdReal P} {S : Set P} {h : 0 < mass (restr S (coords x))}
    {p : P} : p ∈ (normRestr x S h).val.support ↔ p ∈ S ∧ p ∈ x.val.support := by
  classical
  have e : (normRestr x S h).val p = (mass (restr S (coords x)))⁻¹ * restr S (coords x) p := by
    change (Finsupp.equivFunOnFinite.symm _ : P →₀ ℝ) p = _
    simp
  rw [Finsupp.mem_support_iff, e, Finsupp.mem_support_iff, restr_apply]
  split_ifs with hp
  · simp only [mul_ne_zero_iff, ne_eq, inv_eq_zero, h.ne', not_false_eq_true, true_and]
    exact ⟨fun h' => ⟨hp, h'⟩, fun h' => h'.2⟩
  · simp [hp]

lemma normRestr_mem_spanned (x : OrdReal P) (S : Set P) (h : 0 < mass (restr S (coords x))) :
    normRestr x S h ∈ spanned S := fun _ hp => (mem_support_normRestr.1 hp).1

lemma coneIn_eq (x : OrdReal P) (S : Set P) (h : 0 < mass (restr S (coords x))) :
    coneIn S (coords x) = (mass (restr S (coords x)) • coords (normRestr x S h),
      mass (restr S (coords x))) := by
  rw [coneIn_apply, coords_normRestr, smul_inv_smul₀ h.ne']

lemma coneIn_mem_cone (S : Set P) (x : OrdReal P) :
    coneIn S (coords x) ∈ (coords '' spanned S).cone ℝ := by
  refine Set.mem_cone.2 ?_
  rcases (mass_restr_nonneg S x).eq_or_lt with h | h
  · left
    rw [coneIn_apply, restr_eq_zero_of_mass_eq_zero h.symm, map_zero]
    rfl
  · right
    refine ⟨h, normRestr x S h, normRestr_mem_spanned x S h, ?_⟩
    rw [coneIn_apply, coords_normRestr]

/-! ### Coning a chart of a link -/

section ConeSide

variable {k : ℕ} {S : Set P} {χ : spanned S ≃ₜ diskBoundary k}
  {f : (P → ℝ) → (Fin k → ℝ)} {g : (Fin k → ℝ) → (P → ℝ)}

/-- The cone, over the restriction to `S`, of an ambient map of the link `spanned S`. -/
noncomputable def coneFwd (S : Set P) (f : (P → ℝ) → (Fin k → ℝ)) (w : P → ℝ) : Fin k → ℝ :=
  (TauCeti.coneMap ℝ f (coneIn S w)).1

/-- The cone of an ambient map of the cube boundary. -/
noncomputable def coneInv (g : (Fin k → ℝ) → (P → ℝ)) (u : Fin k → ℝ) : P → ℝ :=
  (TauCeti.coneMap ℝ g (u, ‖u‖)).1

lemma isPLOn_coneFwd (hf : TauCeti.IsPLOn f (coords '' spanned S)) :
    TauCeti.IsPLOn (coneFwd S f) (range coords) := by
  have hcone := hf.coneMap ((isCompact_spanned S).image continuous_coords)
  have h := (TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (Fin k → ℝ) ℝ).toContinuousAffineMap univ).comp
      (hcone.comp (TauCeti.isPLOn_continuousAffineMap (coneIn S).toContinuousAffineMap
        (range coords)) ?_) fun _ _ => mem_univ _
  · exact h
  · rintro _ ⟨x, rfl⟩
    exact coneIn_mem_cone S x

lemma mem_cone_diskBoundary (u : Fin k → ℝ) : (u, ‖u‖) ∈ (diskBoundary k).cone ℝ := by
  refine Set.mem_cone.2 ?_
  by_cases hu : u = 0
  · left
    rw [hu, norm_zero]
    rfl
  · right
    exact ⟨norm_pos_iff.2 hu, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu)⟩

omit [PartialOrder P] [Fintype P] in
lemma isPLOn_coneInv (hg : TauCeti.IsPLOn g (diskBoundary k)) (t : Set (Fin k → ℝ)) :
    TauCeti.IsPLOn (coneInv g) t := by
  have hcone := hg.coneMap (isCompact_sphere (0 : Fin k → ℝ) 1)
  have hin : TauCeti.IsPLOn (fun u : Fin k → ℝ => (u, ‖u‖)) t :=
    (TauCeti.isPLOn_id t).prodMk (isPLOn_norm t)
  exact (TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (P → ℝ) ℝ).toContinuousAffineMap univ).comp
      (hcone.comp hin fun u _ => mem_cone_diskBoundary u) fun _ _ => mem_univ _

lemma coneFwd_of_mass_eq_zero {x : OrdReal P} (h : mass (restr S (coords x)) = 0) :
    coneFwd S f (coords x) = 0 := by
  unfold coneFwd
  rw [coneIn_apply, restr_eq_zero_of_mass_eq_zero h, map_zero]
  exact congrArg Prod.fst (TauCeti.coneMap_zero ℝ f)

lemma coneFwd_of_pos (hfe : ∀ y : spanned S, f (coords (y : OrdReal P)) = χ y) {x : OrdReal P}
    (h : 0 < mass (restr S (coords x))) :
    coneFwd S f (coords x) =
      mass (restr S (coords x)) • (χ ⟨_, normRestr_mem_spanned x S h⟩ : Fin k → ℝ) := by
  unfold coneFwd
  rw [coneIn_eq x S h, TauCeti.coneMap_smul]
  change mass (restr S (coords x)) • f (coords (normRestr x S h)) = _
  rw [show f (coords (normRestr x S h)) = _ from hfe ⟨_, normRestr_mem_spanned x S h⟩]

lemma norm_coneFwd (hfe : ∀ y : spanned S, f (coords (y : OrdReal P)) = χ y) (x : OrdReal P) :
    ‖coneFwd S f (coords x)‖ = mass (restr S (coords x)) := by
  rcases (mass_restr_nonneg S x).eq_or_lt with h | h
  · rw [coneFwd_of_mass_eq_zero h.symm, norm_zero, h]
  · rw [coneFwd_of_pos hfe h, norm_smul, Real.norm_eq_abs, abs_of_pos h]
    rw [mem_sphere_zero_iff_norm.1 (χ ⟨_, normRestr_mem_spanned x S h⟩).2, mul_one]

omit [PartialOrder P] [Fintype P] in
lemma coneInv_zero : coneInv g (0 : Fin k → ℝ) = 0 := by
  unfold coneInv
  rw [norm_zero]
  exact congrArg Prod.fst (TauCeti.coneMap_zero ℝ g)

omit [Fintype P] in
lemma coneInv_eq (hge : ∀ y : diskBoundary k, g y = coords (χ.symm y : OrdReal P)) {u : Fin k → ℝ} (hu : u ≠ 0) :
    coneInv g u = ‖u‖ • coords (χ.symm ⟨‖u‖⁻¹ • u, by
      exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu)⟩ : OrdReal P) := by
  unfold coneInv
  rw [TauCeti.coneMap_fst]
  exact congrArg (‖u‖ • ·) (hge ⟨‖u‖⁻¹ • u, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu)⟩)

lemma coneInv_coneFwd (hfe : ∀ y : spanned S, f (coords (y : OrdReal P)) = χ y)
    (hge : ∀ y : diskBoundary k, g y = coords (χ.symm y : OrdReal P)) (x : OrdReal P) :
    coneInv g (coneFwd S f (coords x)) = restr S (coords x) := by
  rcases (mass_restr_nonneg S x).eq_or_lt with h | h
  · rw [coneFwd_of_mass_eq_zero h.symm, coneInv_zero, restr_eq_zero_of_mass_eq_zero h.symm]
  · unfold coneInv
    rw [norm_coneFwd hfe, coneFwd_of_pos hfe h, TauCeti.coneMap_smul, hge,
      Homeomorph.symm_apply_apply, coords_normRestr, smul_inv_smul₀ h.ne']

omit [Fintype P] in
lemma coneInv_nonneg (hge : ∀ y : diskBoundary k, g y = coords (χ.symm y : OrdReal P)) (u : Fin k → ℝ) (p : P) :
    0 ≤ coneInv g u p := by
  by_cases hu : u = 0
  · rw [hu, coneInv_zero]; exact le_rfl
  · rw [coneInv_eq hge hu]
    exact mul_nonneg (norm_nonneg _) (coords_nonneg _ p)

omit [Fintype P] in
lemma mem_support_of_coneInv_ne_zero (hge : ∀ y : diskBoundary k, g y = coords (χ.symm y : OrdReal P))
    {u : Fin k → ℝ} {p : P} (h : coneInv g u p ≠ 0) :
    ∃ hu : u ≠ 0, p ∈ (χ.symm ⟨‖u‖⁻¹ • u, by
      exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hu)⟩ :
        OrdReal P).val.support := by
  have hu : u ≠ 0 := by
    rintro rfl
    rw [coneInv_zero] at h
    exact h rfl
  refine ⟨hu, Finsupp.mem_support_iff.2 fun h0 => h ?_⟩
  rw [coneInv_eq hge hu, Pi.smul_apply]
  change ‖u‖ • (_ : P →₀ ℝ) p = 0
  rw [h0, smul_zero]

omit [Fintype P] in
lemma coneInv_apply_of_notMem (hge : ∀ y : diskBoundary k, g y = coords (χ.symm y : OrdReal P))
    {u : Fin k → ℝ} {p : P} (hp : p ∉ S) : coneInv g u p = 0 := by
  by_contra h
  obtain ⟨hu, hs⟩ := mem_support_of_coneInv_ne_zero hge h
  exact hp ((χ.symm _).2 hs)

lemma mass_coneInv (hge : ∀ y : diskBoundary k, g y = coords (χ.symm y : OrdReal P)) (u : Fin k → ℝ) :
    mass (coneInv g u) = ‖u‖ := by
  by_cases hu : u = 0
  · rw [hu, coneInv_zero, map_zero, norm_zero]
  · rw [coneInv_eq hge hu, map_smul, mass_apply, sum_coords, smul_eq_mul, mul_one]

omit [Fintype P] in
lemma restr_coneInv (hge : ∀ y : diskBoundary k, g y = coords (χ.symm y : OrdReal P)) (u : Fin k → ℝ) :
    restr S (coneInv g u) = coneInv g u := by
  funext p
  by_cases hp : p ∈ S
  · rw [restr_apply_of_mem _ hp]
  · rw [restr_apply_of_notMem _ hp, coneInv_apply_of_notMem hge hp]

lemma coneFwd_coneInv (hfe : ∀ y : spanned S, f (coords (y : OrdReal P)) = χ y)
    (hge : ∀ y : diskBoundary k, g y = coords (χ.symm y : OrdReal P)) {w : P → ℝ} {u : Fin k → ℝ}
    (hw : restr S w = coneInv g u) : coneFwd S f w = u := by
  unfold coneFwd
  rw [coneIn_apply, hw, mass_coneInv hge]
  by_cases hu : u = 0
  · subst hu
    rw [coneInv_zero, norm_zero]
    exact congrArg Prod.fst (TauCeti.coneMap_zero ℝ f)
  · rw [coneInv_eq hge hu, TauCeti.coneMap_smul]
    change ‖u‖ • f (coords (χ.symm _ : OrdReal P)) = u
    rw [hfe, Homeomorph.apply_symm_apply]
    exact smul_inv_smul₀ (norm_ne_zero_iff.2 hu) u

end ConeSide

/-! ### The join chart of an open star -/

section Join

variable [DecidableEq P] {z : P}

omit [Fintype P] in
lemma coords_eq_of_mem_openStar {x : OrdReal P} (hx : x ∈ openStar z) :
    coords x = restr (Ioi z) (coords x) + coords x z • Pi.single z 1 +
      restr (Iio z) (coords x) := by
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hpz : p = z
  · subst hpz
    simp [restr_apply_of_notMem _ (show p ∉ Ioi p from lt_irrefl p),
      restr_apply_of_notMem _ (show p ∉ Iio p from lt_irrefl p)]
  by_cases h1 : z < p
  · simp [restr_apply_of_mem _ (show p ∈ Ioi z from h1),
      restr_apply_of_notMem _ (show p ∉ Iio z from not_lt_of_gt h1), hpz]
  by_cases h2 : p < z
  · simp [restr_apply_of_mem _ (show p ∈ Iio z from h2),
      restr_apply_of_notMem _ (show p ∉ Ioi z from not_lt_of_gt h2), hpz]
  have h0 : coords x p = 0 := by
    by_contra h
    rcases le_total_of_mem_openStar hx (Finsupp.mem_support_iff.2 h) with h' | h'
    · exact h2 (lt_of_le_of_ne h' hpz)
    · exact h1 (lt_of_le_of_ne h' (Ne.symm hpz))
  simp [restr_apply_of_notMem _ (show p ∉ Ioi z from h1),
    restr_apply_of_notMem _ (show p ∉ Iio z from h2), hpz, h0]

omit [PartialOrder P] in
lemma mass_single (z : P) : mass (Pi.single z (1 : ℝ) : P → ℝ) = 1 := by
  rw [mass_apply]
  simp

lemma coords_apex {x : OrdReal P} (hx : x ∈ openStar z) :
    coords x z = 1 - (mass (restr (Ioi z) (coords x)) + mass (restr (Iio z) (coords x))) := by
  have h := congrArg mass (coords_eq_of_mem_openStar hx)
  rw [map_add, map_add, map_smul, mass_single, smul_eq_mul, mul_one, mass_apply (coords x),
    sum_coords] at h
  linarith

omit [DecidableEq P] in
omit [Fintype P] in
lemma restr_Iio_eq_zero_of_mem_dualCell {x : OrdReal P} (hx : x ∈ dualCell z) :
    restr (Iio z) (coords x) = 0 := by
  funext q
  by_cases hq : q < z
  · rw [restr_apply_of_mem _ hq]
    by_contra h
    have := leastVertex_le x (Finsupp.mem_support_iff.2 h)
    rw [show leastVertex x = z from hx] at this
    exact lt_irrefl q (hq.trans_le this)
  · rw [restr_apply_of_notMem _ hq]
    rfl

variable {d r : ℕ} {ψ : spanned (Ioi z) ≃ₜ diskBoundary d} {φ : spanned (Iio z) ≃ₜ diskBoundary r}
  {fψ : (P → ℝ) → (Fin d → ℝ)} {gψ : (Fin d → ℝ) → (P → ℝ)}
  {fφ : (P → ℝ) → (Fin r → ℝ)} {gφ : (Fin r → ℝ) → (P → ℝ)}

variable (z) in
/-- The ambient join chart of the open star: the cones of the two link charts. -/
noncomputable def starFwd (fψ : (P → ℝ) → (Fin d → ℝ)) (fφ : (P → ℝ) → (Fin r → ℝ))
    (w : P → ℝ) : (Fin d → ℝ) × (Fin r → ℝ) :=
  (coneFwd (Ioi z) fψ w, coneFwd (Iio z) fφ w)

variable (z) in
/-- The ambient inverse of the join chart. -/
noncomputable def starInv (gψ : (Fin d → ℝ) → (P → ℝ)) (gφ : (Fin r → ℝ) → (P → ℝ))
    (y : (Fin d → ℝ) × (Fin r → ℝ)) : P → ℝ :=
  coneInv gψ y.1 + (1 - (‖y.1‖ + ‖y.2‖)) • Pi.single z 1 + coneInv gφ y.2

section Charts

variable (hfψe : ∀ y : spanned (Ioi z), fψ (coords (y : OrdReal P)) = ψ y)
  (hgψe : ∀ y : diskBoundary d, gψ y = coords (ψ.symm y : OrdReal P))
  (hfφe : ∀ y : spanned (Iio z), fφ (coords (y : OrdReal P)) = φ y)
  (hgφe : ∀ y : diskBoundary r, gφ y = coords (φ.symm y : OrdReal P))

omit [Fintype P] in
include hgφe in
lemma starInv_apply_of_lt {y : (Fin d → ℝ) × (Fin r → ℝ)} {p : P} (hp : z < p) :
    starInv z gψ gφ y p = coneInv gψ y.1 p := by
  simp [starInv, hp.ne', coneInv_apply_of_notMem hgφe (show p ∉ Iio z from
    not_lt_of_gt hp)]

omit [Fintype P] in
include hgψe in
lemma starInv_apply_of_gt {y : (Fin d → ℝ) × (Fin r → ℝ)} {p : P} (hp : p < z) :
    starInv z gψ gφ y p = coneInv gφ y.2 p := by
  simp [starInv, hp.ne, coneInv_apply_of_notMem hgψe (show p ∉ Ioi z from
    not_lt_of_gt hp)]

omit [Fintype P] in
include hgψe hgφe in
lemma starInv_apply_self (y : (Fin d → ℝ) × (Fin r → ℝ)) :
    starInv z gψ gφ y z = 1 - (‖y.1‖ + ‖y.2‖) := by
  simp [starInv, coneInv_apply_of_notMem hgψe (show z ∉ Ioi z from lt_irrefl z),
    coneInv_apply_of_notMem hgφe (show z ∉ Iio z from lt_irrefl z)]

omit [Fintype P] in
include hgψe hgφe in
lemma starInv_cases {y : (Fin d → ℝ) × (Fin r → ℝ)} {p : P} (h : starInv z gψ gφ y p ≠ 0) :
    p = z ∨ (z < p ∧ coneInv gψ y.1 p ≠ 0) ∨ (p < z ∧ coneInv gφ y.2 p ≠ 0) := by
  by_cases hpz : p = z
  · exact Or.inl hpz
  by_cases h1 : z < p
  · exact Or.inr (Or.inl ⟨h1, by rwa [starInv_apply_of_lt hgφe h1] at h⟩)
  by_cases h2 : p < z
  · exact Or.inr (Or.inr ⟨h2, by rwa [starInv_apply_of_gt hgψe h2] at h⟩)
  refine (h ?_).elim
  simp [starInv, hpz, coneInv_apply_of_notMem hgψe (show p ∉ Ioi z from h1),
    coneInv_apply_of_notMem hgφe (show p ∉ Iio z from h2)]

omit [Fintype P] in
include hgψe hgφe in
lemma isChain_starInv (y : (Fin d → ℝ) × (Fin r → ℝ)) :
    IsChain (· ≤ ·) {p | starInv z gψ gφ y p ≠ 0} := by
  intro p hp q hq hpq
  rcases starInv_cases hgψe hgφe hp with rfl | ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;>
    rcases starInv_cases hgψe hgφe hq with rfl | ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
  · exact Or.inl le_rfl
  · exact Or.inl hq1.le
  · exact Or.inr hq1.le
  · exact Or.inr hp1.le
  · obtain ⟨hu, hps⟩ := mem_support_of_coneInv_ne_zero hgψe hp2
    obtain ⟨hu', hqs⟩ := mem_support_of_coneInv_ne_zero hgψe hq2
    exact (support_isChain _).total (by exact_mod_cast hps) (by exact_mod_cast hqs)
  · exact Or.inr (hq1.trans hp1).le
  · exact Or.inl hp1.le
  · exact Or.inl (hp1.trans hq1).le
  · obtain ⟨hu, hps⟩ := mem_support_of_coneInv_ne_zero hgφe hp2
    obtain ⟨hu', hqs⟩ := mem_support_of_coneInv_ne_zero hgφe hq2
    exact (support_isChain _).total (by exact_mod_cast hps) (by exact_mod_cast hqs)

omit [Fintype P] in
include hgψe hgφe in
lemma starInv_nonneg {y : (Fin d → ℝ) × (Fin r → ℝ)} (hy : ‖y.1‖ + ‖y.2‖ < 1) (p : P) :
    0 ≤ starInv z gψ gφ y p := by
  simp only [starInv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine add_nonneg (add_nonneg (coneInv_nonneg hgψe _ p) (mul_nonneg (by linarith) ?_))
    (coneInv_nonneg hgφe _ p)
  rw [Pi.single_apply]
  split_ifs <;> norm_num

include hgψe hgφe in
lemma mass_starInv (y : (Fin d → ℝ) × (Fin r → ℝ)) : mass (starInv z gψ gφ y) = 1 := by
  simp only [starInv, map_add, map_smul, mass_coneInv hgψe, mass_coneInv hgφe, mass_single,
    smul_eq_mul, mul_one]
  ring

include hgψe hgφe in
/-- The point of the open star with ambient coordinates `starInv z gψ gφ y`. -/
noncomputable def starPt (y : (Fin d → ℝ) × (Fin r → ℝ)) (hy : ‖y.1‖ + ‖y.2‖ < 1) :
    OrdReal P :=
  ofWeights (Finsupp.equivFunOnFinite.symm (starInv z gψ gφ y)) (starInv_nonneg hgψe hgφe hy)
    (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [← mass_apply]
      exact mass_starInv hgψe hgφe y)
    ((isChain_starInv hgψe hgφe y).mono fun p hp => by
      simpa using hp)

lemma coords_starPt (y : (Fin d → ℝ) × (Fin r → ℝ)) (hy : ‖y.1‖ + ‖y.2‖ < 1) :
    coords (starPt hgψe hgφe y hy) = starInv z gψ gφ y := by
  funext p
  change (Finsupp.equivFunOnFinite.symm _ : P →₀ ℝ) p = _
  simp

lemma starPt_mem_openStar (y : (Fin d → ℝ) × (Fin r → ℝ)) (hy : ‖y.1‖ + ‖y.2‖ < 1) :
    starPt hgψe hgφe y hy ∈ openStar z := by
  change 0 < coords _ z
  rw [coords_starPt, starInv_apply_self hgψe hgφe]
  linarith

omit [Fintype P] in
include hgψe hgφe in
lemma restr_Ioi_starInv (y : (Fin d → ℝ) × (Fin r → ℝ)) :
    restr (Ioi z) (starInv z gψ gφ y) = coneInv gψ y.1 := by
  funext p
  by_cases hp : z < p
  · rw [restr_apply_of_mem _ (show p ∈ Ioi z from hp), starInv_apply_of_lt hgφe hp]
  · rw [restr_apply_of_notMem _ (show p ∉ Ioi z from hp),
      coneInv_apply_of_notMem hgψe (show p ∉ Ioi z from hp)]

omit [Fintype P] in
include hgψe hgφe in
lemma restr_Iio_starInv (y : (Fin d → ℝ) × (Fin r → ℝ)) :
    restr (Iio z) (starInv z gψ gφ y) = coneInv gφ y.2 := by
  funext p
  by_cases hp : p < z
  · rw [restr_apply_of_mem _ (show p ∈ Iio z from hp), starInv_apply_of_gt hgψe hp]
  · rw [restr_apply_of_notMem _ (show p ∉ Iio z from hp),
      coneInv_apply_of_notMem hgφe (show p ∉ Iio z from hp)]

include hfψe hgψe hfφe hgφe in
lemma starFwd_starInv (y : (Fin d → ℝ) × (Fin r → ℝ)) :
    starFwd z fψ fφ (starInv z gψ gφ y) = y :=
  Prod.ext (coneFwd_coneInv hfψe hgψe (restr_Ioi_starInv hgψe hgφe y))
    (coneFwd_coneInv hfφe hgφe (restr_Iio_starInv hgψe hgφe y))

omit [DecidableEq P] in
include hfψe hfφe in
lemma norm_starFwd (x : OrdReal P) :
    ‖(starFwd z fψ fφ (coords x)).1‖ + ‖(starFwd z fψ fφ (coords x)).2‖ =
      mass (restr (Ioi z) (coords x)) + mass (restr (Iio z) (coords x)) := by
  simp only [starFwd, norm_coneFwd hfψe, norm_coneFwd hfφe]

include hfψe hgψe hfφe hgφe in
lemma starInv_starFwd {x : OrdReal P} (hx : x ∈ openStar z) :
    starInv z gψ gφ (starFwd z fψ fφ (coords x)) = coords x := by
  rw [starInv, norm_starFwd hfψe hfφe, ← coords_apex hx]
  simp only [starFwd]
  rw [coneInv_coneFwd hfψe hgψe, coneInv_coneFwd hfφe hgφe]
  exact (coords_eq_of_mem_openStar hx).symm

include hfψe hfφe in
lemma norm_starFwd_lt {x : OrdReal P} (hx : x ∈ openStar z) :
    ‖(starFwd z fψ fφ (coords x)).1‖ + ‖(starFwd z fψ fφ (coords x)).2‖ < 1 := by
  rw [norm_starFwd hfψe hfφe]
  have h := coords_apex hx
  have : 0 < coords x z := hx
  linarith

omit [DecidableEq P] in
lemma isPLOn_starFwd (hfψ : TauCeti.IsPLOn fψ (coords '' spanned (Ioi z)))
    (hfφ : TauCeti.IsPLOn fφ (coords '' spanned (Iio z))) :
    TauCeti.IsPLOn (starFwd z fψ fφ) (range coords) :=
  (isPLOn_coneFwd hfψ).prodMk (isPLOn_coneFwd hfφ)

omit [PartialOrder P] [Fintype P] in
lemma isPLOn_starInv (hgψ : TauCeti.IsPLOn gψ (diskBoundary d))
    (hgφ : TauCeti.IsPLOn gφ (diskBoundary r)) (t : Set ((Fin d → ℝ) × (Fin r → ℝ))) :
    TauCeti.IsPLOn (starInv z gψ gφ) t := by
  have hfst := TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin r → ℝ)).toContinuousAffineMap t
  have hsnd := TauCeti.isPLOn_continuousAffineMap
    (ContinuousLinearMap.snd ℝ (Fin d → ℝ) (Fin r → ℝ)).toContinuousAffineMap t
  have h1 : TauCeti.IsPLOn (fun y : (Fin d → ℝ) × (Fin r → ℝ) => coneInv gψ y.1) t :=
    (isPLOn_coneInv hgψ univ).comp hfst fun _ _ => mem_univ _
  have h3 : TauCeti.IsPLOn (fun y : (Fin d → ℝ) × (Fin r → ℝ) => coneInv gφ y.2) t :=
    (isPLOn_coneInv hgφ univ).comp hsnd fun _ _ => mem_univ _
  have hn : TauCeti.IsPLOn (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ‖y.1‖ + ‖y.2‖) t :=
    ((isPLOn_norm univ).comp hfst fun _ _ => mem_univ _).add'
      ((isPLOn_norm univ).comp hsnd fun _ _ => mem_univ _)
  let aff : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1 +
    (-(ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap
  have haff (t : ℝ) : aff t = 1 - t := by
    change 1 + -t = 1 - t
    ring
  have h2 : TauCeti.IsPLOn (fun y : (Fin d → ℝ) × (Fin r → ℝ) => 1 - (‖y.1‖ + ‖y.2‖)) t := by
    refine ((TauCeti.isPLOn_continuousAffineMap aff univ).comp hn fun _ _ => mem_univ _).congr ?_
    intro y _
    exact (haff _).symm
  exact (h1.add' (h2.smul_const' _)).add' h3

end Charts

/-! ### The chart in `ℝᵈ⁺ʳ` -/

/-- `ℝᵈ × ℝʳ ≅ ℝᵈ⁺ʳ` by concatenation. -/
noncomputable def appendCLE (d r : ℕ) : ((Fin d → ℝ) × (Fin r → ℝ)) ≃L[ℝ] (Fin (d + r) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun y => (fun i => y (Fin.castAdd r i), fun j => y (Fin.natAdd d j))
      map_add' := fun p q => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      map_smul' := fun c p => by
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
      left_inv := fun p => by simp
      right_inv := fun y => Fin.append_castAdd_natAdd }

omit [DecidableEq P] in
lemma appendCLE_apply (p : (Fin d → ℝ) × (Fin r → ℝ)) : appendCLE d r p = Fin.append p.1 p.2 :=
  rfl

omit [DecidableEq P] in
lemma appendCLE_mem_coordinatePlane_iff {s : ℕ} (v : Fin d → ℝ) (u : Fin r → ℝ) :
    appendCLE d r (v, u) ∈ coordinatePlane (d + r) (d + s) ↔ u ∈ coordinatePlane r s := by
  rw [appendCLE_apply]
  constructor
  · intro h j hj
    have := h (Fin.natAdd d j) (by simp; omega)
    simpa using this
  · intro h i hi
    refine Fin.addCases (fun j hj => ?_) (fun j hj => ?_) i hi
    · simp at hj; omega
    · simp only [Fin.append_right]
      exact h j (by simp at hj; omega)

end Join

/-! ### Local flatness along the dual cell -/

section Flat

variable {z : P}

/-- In the open star, the least vertex lies in an upper-below-`z` set `K ∋ z` exactly when the
cone coordinate of the lower link lies in the marked plane. -/
lemma leastVertex_mem_iff {r s : ℕ} {K : Set P} (hzK : z ∈ K)
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K) {φ : spanned (Iio z) ≃ₜ diskBoundary r}
    {fφ : (P → ℝ) → (Fin r → ℝ)} (hfφe : ∀ y : spanned (Iio z), fφ (coords (y : OrdReal P)) = φ y)
    (hφm : ∀ y : spanned (Iio z),
      (y : OrdReal P) ∈ spanned (K ∩ Iio z) ↔ (φ y : Fin r → ℝ) ∈ coordinatePlane r s)
    {x : OrdReal P} (hx : x ∈ openStar z) :
    leastVertex x ∈ K ↔ coneFwd (Iio z) fφ (coords x) ∈ coordinatePlane r s := by
  rcases (mass_restr_nonneg (Iio z) x).eq_or_lt with h | h
  · rw [coneFwd_of_mass_eq_zero h.symm]
    have hle := leastVertex_le x (mem_openStar_iff.1 hx)
    have hlv : leastVertex x = z := by
      by_contra hne
      have hlt := lt_of_le_of_ne hle hne
      have h0 := congrFun (restr_eq_zero_of_mass_eq_zero h.symm) (leastVertex x)
      rw [restr_apply_of_mem _ (show leastVertex x ∈ Iio z from hlt)] at h0
      exact Finsupp.mem_support_iff.1 (leastVertex_mem x) h0
    simp only [hlv, hzK, true_iff]
    exact zero_mem_coordinatePlane r s
  · rw [coneFwd_of_pos hfφe h, smul_mem_coordinatePlane_iff h.ne', ← hφm]
    have h' := h
    rw [mass_apply] at h'
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'.ne'
    have hqz : q < z := by
      by_contra hqz
      exact hq (restr_apply_of_notMem _ hqz)
    rw [restr_apply_of_mem _ (show q ∈ Iio z from hqz)] at hq
    have hlz : leastVertex x < z := (leastVertex_le x (Finsupp.mem_support_iff.2 hq)).trans_lt hqz
    constructor
    · intro hl p hp
      obtain ⟨hpz, hpx⟩ := (mem_support_normRestr (h := h)).1 hp
      exact ⟨hK _ _ (leastVertex_le x hpx) hpz hl, hpz⟩
    · intro hsp
      exact (hsp ((mem_support_normRestr (h := h)).2 ⟨hlz, leastVertex_mem x⟩)).1

/-- **Standard links give flat charts along the dual cell** (the sufficiency half of Wei's
Prop 3.12).  Let `X ⊇ openStar z`, and let `A` agree on the open star with the cells of a set
`K ∋ z` that is upward closed below `z`.  If the upper link of `z` is a PL `(d-1)`-sphere and the
lower link with the cells of `K` is a standard `(r, s)` sphere pair, then `A` is locally flat in
`X` in dimensions `(d + r, d + s)` at every point of the dual cell of `z`. -/
theorem locallyFlatAt_of_links {X A : Set (OrdReal P)} {K : Set P} (hX : openStar z ⊆ X)
    (hA : ∀ x ∈ openStar z, x ∈ A ↔ leastVertex x ∈ K) (hzK : z ∈ K)
    (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K) {d r s : ℕ}
    (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0)
    (hlo : StandardSpherePair (spanned (Iio z)) (spanned (K ∩ Iio z)) r s)
    {p : OrdReal P} (hp : p ∈ dualCell z) : LocallyFlatAt X A p (d + r) (d + s) := by
  classical
  obtain ⟨ψ, ⟨⟨fψ, hfψ, hfψe⟩, ⟨gψ, hgψ, hgψe⟩⟩, -⟩ := hup
  obtain ⟨φ, ⟨⟨fφ, hfφ, hfφe⟩, ⟨gφ, hgφ, hgφe⟩⟩, hφm⟩ := hlo
  let e := appendCLE d r
  have hXU : X ∩ openStar z = openStar z := inter_eq_right.2 hX
  have hmem (x : ↥(X ∩ openStar z)) : (x : OrdReal P) ∈ openStar z := x.2.2
  let W : Set (Fin (d + r) → ℝ) := {y | ‖(e.symm y).1‖ + ‖(e.symm y).2‖ < 1}
  have hW : IsOpen W := isOpen_lt
    ((continuous_norm.comp (continuous_fst.comp e.symm.continuous)).add
      (continuous_norm.comp (continuous_snd.comp e.symm.continuous))) continuous_const
  have hemb := (OrdReal.isClosedEmbedding_comp_coords (ContinuousLinearMap.id ℝ (P → ℝ))
    coords_injective).isEmbedding
  have hFc : Continuous fun x : ↥(X ∩ openStar z) =>
      e (starFwd z fψ fφ (coords (x : OrdReal P))) :=
    e.continuous.comp ((isPLOn_starFwd hfψ hfφ).continuousOn.comp_continuous
      (continuous_coords.comp continuous_subtypeVal) fun x => mem_range_self _)
  have hGc : Continuous (starInv z gψ gφ) :=
    continuousOn_univ.1 (isPLOn_starInv hgψ hgφ univ).continuousOn
  have hFW (x : ↥(X ∩ openStar z)) : e (starFwd z fψ fφ (coords (x : OrdReal P))) ∈ W := by
    change ‖(e.symm (e _)).1‖ + ‖(e.symm (e _)).2‖ < 1
    rw [e.symm_apply_apply]
    exact norm_starFwd_lt hfψe hfφe (hmem x)
  let H : ↥(X ∩ openStar z) ≃ₜ W :=
    { toFun := fun x => ⟨e (starFwd z fψ fφ (coords (x : OrdReal P))), hFW x⟩
      invFun := fun y =>
        ⟨starPt hgψe hgφe (e.symm y) y.2, hX (starPt_mem_openStar hgψe hgφe _ _),
          starPt_mem_openStar hgψe hgφe _ _⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply coords_injective
        dsimp only
        rw [coords_starPt, e.symm_apply_apply, starInv_starFwd hfψe hgψe hfφe hgφe (hmem x)]
      right_inv := fun y => by
        apply Subtype.ext
        dsimp only
        rw [coords_starPt, starFwd_starInv hfψe hgψe hfφe hgφe, e.apply_symm_apply]
      continuous_toFun := hFc.subtype_mk hFW
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine hemb.continuous_iff.2 ?_
        refine (hGc.comp (e.symm.continuous.comp continuous_subtypeVal)).congr fun y => ?_
        exact (coords_starPt hgψe hgφe (e.symm y) y.2).symm }
  have hpU : p ∈ X ∩ openStar z := ⟨hX (dualCell_subset_openStar z hp),
    dualCell_subset_openStar z hp⟩
  refine LocallyFlatAt.of_isOpen (isOpen_openStar z) hpU hW H
    ⟨⟨fun w => e (starFwd z fψ fφ w), ?_, fun x => rfl⟩,
      ⟨fun y => starInv z gψ gφ (e.symm y), ?_,
        fun y => (coords_starPt hgψe hgφe (e.symm y) y.2).symm⟩⟩
    ?_ fun x => ?_
  · exact (TauCeti.isPLOn_continuousAffineMap e.toContinuousLinearMap.toContinuousAffineMap univ).comp
      ((isPLOn_starFwd hfψ hfφ).mono (image_subset_range _ _)) fun _ _ => mem_univ _
  · exact (isPLOn_starInv hgψ hgφ univ).comp
      (TauCeti.isPLOn_continuousAffineMap e.symm.toContinuousLinearMap.toContinuousAffineMap W)
      fun _ _ => mem_univ _
  · change e (coneFwd (Ioi z) fψ (coords p), coneFwd (Iio z) fφ (coords p)) ∈ _
    rw [appendCLE_mem_coordinatePlane_iff, coneFwd_of_mass_eq_zero (by
      rw [restr_Iio_eq_zero_of_mem_dualCell hp, map_zero])]
    exact zero_mem_coordinatePlane r s
  · change (x : OrdReal P) ∈ A ↔
      e (coneFwd (Ioi z) fψ (coords (x : OrdReal P)), coneFwd (Iio z) fφ (coords (x : OrdReal P)))
        ∈ _
    rw [appendCLE_mem_coordinatePlane_iff, hA _ (hmem x)]
    exact leastVertex_mem_iff hzK hK hfφe hφm (hmem x)

/-- The same for the cells of a lower set `L ∋ z` and of `K`. -/
theorem locallyFlatAt_cellsOf_of_links {L K : Set P} (hL : IsLowerSet L) (hzL : z ∈ L)
    (hzK : z ∈ K) (hK : ∀ y y', y ≤ y' → y' < z → y ∈ K → y' ∈ K) {d r s : ℕ}
    (hup : StandardSpherePair (spanned (Ioi z)) ∅ d 0)
    (hlo : StandardSpherePair (spanned (Iio z)) (spanned (K ∩ Iio z)) r s)
    {p : OrdReal P} (hp : p ∈ dualCell z) : LocallyFlatAt (cellsOf L) (cellsOf K) p (d + r) (d + s) :=
  locallyFlatAt_of_links (openStar_subset_cellsOf hL hzL) (fun _ _ => Iff.rfl) hzK hK hup hlo hp

end Flat

end Star

end FCT.Geometry
