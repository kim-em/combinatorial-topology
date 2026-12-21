module

public import FCT.Geometry.StarChart

/-!
# Closed cells as closed cubes

Let `z` be an element of a finite poset `P`.  The closed dual cell `spanned (Ici z)` of `z` in
`|Δ P|` is the cone, with apex the vertex of `z`, on the upper link `spanned (Ioi z)`: a point
with weight `μ` above `z` and `1 - μ` at `z`.  If the upper link is a PL `(d-1)`-sphere, coning
its chart onto `∂[−1,1]ᵈ` (`coneFwd`, `coneInv` of `FCT.Geometry.StarChart`) gives a PL chart of
the closed cell onto the closed cube `closedDisk d`, sending the vertex of `z` to `0` and the
points of the open star of `z` (positive weight at `z`) exactly onto the open cube
(`exists_isPLChart_spanned_Ici`).

When `z` is the least element of `P`, the closed cell is all of `|Δ P|` and the open star is the
dual cell of `z`, so `|Δ P|` is a closed PL cube with interior the dual cell of `z`
(`exists_isPLChart_univ_of_isBot`).

Only `TauCeti` and Mathlib are imported (with the sibling `FCT.Geometry.StarChart`).
-/

@[expose] public section

open Set Topology Metric TauCeti.AbstractSimplicialComplex

namespace FCT.Geometry

open OrdReal

variable {P : Type*} [PartialOrder P] [Fintype P] [DecidableEq P] {z : P} {d : ℕ}
  {ψ : spanned (Ioi z) ≃ₜ diskBoundary d} {fψ : (P → ℝ) → (Fin d → ℝ)}
  {gψ : (Fin d → ℝ) → (P → ℝ)}

local notation "vz" => AbstractSimplicialComplex.vertex (orderComplex P) z

omit [Fintype P] in
lemma coords_eq_of_mem_spanned_Ici {x : OrdReal P} (hx : x ∈ spanned (Ici z)) :
    coords x = restr (Ioi z) (coords x) + coords x z • Pi.single z 1 := by
  funext p
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases hpz : p = z
  · subst hpz
    simp [restr_apply_of_notMem _ (show p ∉ Ioi p from lt_irrefl p)]
  by_cases h1 : z < p
  · simp [restr_apply_of_mem _ (show p ∈ Ioi z from h1), hpz]
  have h0 : coords x p = 0 := by
    by_contra h
    exact h1 (lt_of_le_of_ne (hx (Finsupp.mem_support_iff.2 h)) (Ne.symm hpz))
  simp [restr_apply_of_notMem _ (show p ∉ Ioi z from h1), hpz, h0]

lemma coords_apex_of_mem_spanned_Ici {x : OrdReal P} (hx : x ∈ spanned (Ici z)) :
    coords x z = 1 - mass (restr (Ioi z) (coords x)) := by
  have h := congrArg mass (coords_eq_of_mem_spanned_Ici hx)
  rw [map_add, map_smul, mass_single, smul_eq_mul, mul_one, mass_apply (coords x),
    sum_coords] at h
  linarith

variable (z) in
/-- The ambient inverse of the closed cone chart. -/
noncomputable def ccInv (gψ : (Fin d → ℝ) → (P → ℝ)) (u : Fin d → ℝ) : P → ℝ :=
  coneInv gψ u + (1 - ‖u‖) • Pi.single z 1

section Charts

variable (hfψe : ∀ y : spanned (Ioi z), fψ (coords (y : OrdReal P)) = ψ y)
  (hgψe : ∀ y : diskBoundary d, gψ y = coords (ψ.symm y : OrdReal P))

omit [Fintype P] in
include hgψe in
lemma ccInv_apply_self (u : Fin d → ℝ) : ccInv z gψ u z = 1 - ‖u‖ := by
  simp [ccInv, coneInv_apply_of_notMem hgψe (show z ∉ Ioi z from lt_irrefl z)]

omit [Fintype P] in
include hgψe in
lemma ccInv_cases {u : Fin d → ℝ} {p : P} (h : ccInv z gψ u p ≠ 0) :
    p = z ∨ (z < p ∧ coneInv gψ u p ≠ 0) := by
  by_cases hpz : p = z
  · exact Or.inl hpz
  refine Or.inr ⟨?_, fun h0 => h ?_⟩
  · by_contra h1
    refine h ?_
    simp [ccInv, hpz, coneInv_apply_of_notMem hgψe (show p ∉ Ioi z from h1)]
  · simp [ccInv, hpz, h0]

omit [Fintype P] in
include hgψe in
lemma isChain_ccInv (u : Fin d → ℝ) : IsChain (· ≤ ·) {p | ccInv z gψ u p ≠ 0} := by
  intro p hp q hq _
  rcases ccInv_cases hgψe hp with rfl | ⟨hp1, hp2⟩ <;>
    rcases ccInv_cases hgψe hq with rfl | ⟨hq1, hq2⟩
  · exact Or.inl le_rfl
  · exact Or.inl hq1.le
  · exact Or.inr hp1.le
  · obtain ⟨_, hps⟩ := mem_support_of_coneInv_ne_zero hgψe hp2
    obtain ⟨_, hqs⟩ := mem_support_of_coneInv_ne_zero hgψe hq2
    exact (support_isChain _).total (by exact_mod_cast hps) (by exact_mod_cast hqs)

omit [Fintype P] in
include hgψe in
lemma ccInv_nonneg {u : Fin d → ℝ} (hu : ‖u‖ ≤ 1) (p : P) : 0 ≤ ccInv z gψ u p := by
  simp only [ccInv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  refine add_nonneg (coneInv_nonneg hgψe _ p) (mul_nonneg (by linarith) ?_)
  rw [Pi.single_apply]
  split_ifs <;> norm_num

include hgψe in
lemma mass_ccInv (u : Fin d → ℝ) : mass (ccInv z gψ u) = 1 := by
  simp only [ccInv, map_add, map_smul, mass_coneInv hgψe, mass_single, smul_eq_mul, mul_one]
  ring

include hgψe in
/-- The point of the closed cell with ambient coordinates `ccInv z gψ u`. -/
noncomputable def ccPt (u : Fin d → ℝ) (hu : ‖u‖ ≤ 1) : OrdReal P :=
  ofWeights (Finsupp.equivFunOnFinite.symm (ccInv z gψ u)) (ccInv_nonneg hgψe hu)
    (by
      rw [Finsupp.sum_fintype _ _ fun _ => rfl]
      simp only [Finsupp.coe_equivFunOnFinite_symm]
      rw [← mass_apply]
      exact mass_ccInv hgψe u)
    ((isChain_ccInv hgψe u).mono fun p hp => by simpa using hp)

lemma coords_ccPt (u : Fin d → ℝ) (hu : ‖u‖ ≤ 1) : coords (ccPt hgψe u hu) = ccInv z gψ u := by
  funext p
  change (Finsupp.equivFunOnFinite.symm _ : P →₀ ℝ) p = _
  simp

lemma ccPt_mem (u : Fin d → ℝ) (hu : ‖u‖ ≤ 1) : ccPt hgψe u hu ∈ spanned (Ici z) := by
  intro p hp
  have h : ccInv z gψ u p ≠ 0 := by
    rw [← coords_ccPt hgψe u hu]
    exact Finsupp.mem_support_iff.1 hp
  rcases ccInv_cases hgψe h with rfl | ⟨hp1, -⟩
  · exact le_rfl
  · exact hp1.le

omit [Fintype P] in
include hgψe in
lemma restr_Ioi_ccInv (u : Fin d → ℝ) : restr (Ioi z) (ccInv z gψ u) = coneInv gψ u := by
  funext p
  by_cases hp : z < p
  · rw [restr_apply_of_mem _ (show p ∈ Ioi z from hp)]
    simp [ccInv, hp.ne']
  · rw [restr_apply_of_notMem _ (show p ∉ Ioi z from hp),
      coneInv_apply_of_notMem hgψe (show p ∉ Ioi z from hp)]

include hfψe hgψe in
lemma coneFwd_ccInv (u : Fin d → ℝ) : coneFwd (Ioi z) fψ (ccInv z gψ u) = u :=
  coneFwd_coneInv hfψe hgψe (restr_Ioi_ccInv hgψe u)

include hfψe hgψe in
lemma ccInv_coneFwd {x : OrdReal P} (hx : x ∈ spanned (Ici z)) :
    ccInv z gψ (coneFwd (Ioi z) fψ (coords x)) = coords x := by
  rw [ccInv, coneInv_coneFwd hfψe hgψe, norm_coneFwd hfψe, ← coords_apex_of_mem_spanned_Ici hx]
  exact (coords_eq_of_mem_spanned_Ici hx).symm

omit [DecidableEq P] in
include hfψe in
lemma norm_coneFwd_le (x : OrdReal P) : ‖coneFwd (Ioi z) fψ (coords x)‖ ≤ 1 := by
  rw [norm_coneFwd hfψe, mass_apply]
  calc ∑ p, restr (Ioi z) (coords x) p ≤ ∑ p, coords x p :=
        Finset.sum_le_sum fun p _ => by
          by_cases hp : p ∈ Ioi z
          · rw [restr_apply_of_mem _ hp]
          · rw [restr_apply_of_notMem _ hp]; exact coords_nonneg x p
    _ = 1 := sum_coords x

include hfψe in
lemma norm_coneFwd_lt_iff {x : OrdReal P} (hx : x ∈ spanned (Ici z)) :
    ‖coneFwd (Ioi z) fψ (coords x)‖ < 1 ↔ x ∈ openStar z := by
  rw [norm_coneFwd hfψe]
  change _ ↔ 0 < coords x z
  rw [coords_apex_of_mem_spanned_Ici hx]
  constructor <;> intro h <;> linarith

end Charts

/-- **The closed cone chart.**  A PL chart of the upper link `spanned (Ioi z)` onto `∂[−1,1]ᵈ`
cones to a PL chart of the closed dual cell `spanned (Ici z)` onto the closed cube, sending the
vertex of `z` to `0` and exactly the points of the open star of `z` into the open cube. -/
theorem exists_isPLChart_spanned_Ici {A : Set (OrdReal P)}
    (hup : StandardSpherePair (spanned (Ioi z)) A d 0) :
    ∃ φ : spanned (Ici z) ≃ₜ closedDisk d, IsPLChart (spanned (Ici z)) (closedDisk d) φ ∧
      (∀ x : spanned (Ici z), (x : OrdReal P) ∈ openStar z ↔ (φ x : Fin d → ℝ) ∈ openDisk d) ∧
      ∀ hz : vz ∈ spanned (Ici z), (φ ⟨vz, hz⟩ : Fin d → ℝ) = 0 := by
  obtain ⟨ψ, ⟨⟨fψ, hfψ, hfψe⟩, ⟨gψ, hgψ, hgψe⟩⟩, -⟩ := hup
  have hemb := (OrdReal.isClosedEmbedding_comp_coords (ContinuousLinearMap.id ℝ (P → ℝ))
    coords_injective).isEmbedding
  have hFc : Continuous fun x : spanned (Ici z) => coneFwd (Ioi z) fψ (coords (x : OrdReal P)) :=
    (isPLOn_coneFwd hfψ).continuousOn.comp_continuous
      (continuous_coords.comp continuous_subtypeVal) fun x => mem_range_self _
  have hGc : Continuous (ccInv z gψ) := by
    have h := (isPLOn_coneInv hgψ univ).continuousOn
    rw [continuousOn_univ] at h
    exact h.add ((continuous_const.sub continuous_norm).smul continuous_const)
  have hFD (x : spanned (Ici z)) : coneFwd (Ioi z) fψ (coords (x : OrdReal P)) ∈ closedDisk d :=
    mem_closedBall_zero_iff.2 (norm_coneFwd_le hfψe _)
  have hD (u : closedDisk d) : ‖(u : Fin d → ℝ)‖ ≤ 1 := mem_closedBall_zero_iff.1 u.2
  let H : spanned (Ici z) ≃ₜ closedDisk d :=
    { toFun := fun x => ⟨coneFwd (Ioi z) fψ (coords (x : OrdReal P)), hFD x⟩
      invFun := fun u => ⟨ccPt hgψe u (hD u), ccPt_mem hgψe u (hD u)⟩
      left_inv := fun x => by
        apply Subtype.ext
        apply coords_injective
        dsimp only
        rw [coords_ccPt, ccInv_coneFwd hfψe hgψe x.2]
      right_inv := fun u => by
        apply Subtype.ext
        dsimp only
        rw [coords_ccPt, coneFwd_ccInv hfψe hgψe]
      continuous_toFun := hFc.subtype_mk hFD
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine hemb.continuous_iff.2 ?_
        refine (hGc.comp continuous_subtypeVal).congr fun u => ?_
        exact (coords_ccPt hgψe u (hD u)).symm }
  have hgPL : TauCeti.IsPLOn (ccInv z gψ) (closedDisk d) := by
    have hn : TauCeti.IsPLOn (fun u : Fin d → ℝ => 1 - ‖u‖) (closedDisk d) := by
      let aff : ℝ →ᴬ[ℝ] ℝ := ContinuousAffineMap.const ℝ ℝ 1 +
        (-(ContinuousLinearMap.id ℝ ℝ)).toContinuousAffineMap
      refine ((TauCeti.isPLOn_continuousAffineMap aff univ).comp (isPLOn_norm _)
        fun _ _ => mem_univ _).congr fun u _ => ?_
      change 1 - ‖u‖ = 1 + -‖u‖
      ring
    exact (isPLOn_coneInv hgψ _).add' (hn.smul_const' _)
  refine ⟨H, ⟨⟨coneFwd (Ioi z) fψ, (isPLOn_coneFwd hfψ).mono (image_subset_range _ _),
    fun x => rfl⟩, ⟨ccInv z gψ, hgPL, fun u => (coords_ccPt hgψe u (hD u)).symm⟩⟩,
    fun x => ?_, fun hz => ?_⟩
  · change _ ↔ coneFwd (Ioi z) fψ (coords (x : OrdReal P)) ∈ ball 0 1
    rw [mem_ball_zero_iff]
    exact (norm_coneFwd_lt_iff hfψe x.2).symm
  · change coneFwd (Ioi z) fψ (coords vz) = 0
    refine coneFwd_of_mass_eq_zero ?_
    have h := coords_apex_of_mem_spanned_Ici hz
    rw [coords_vertex_apply] at h
    simp only [↓reduceIte] at h
    linarith

/-- **A realisation with a least element is a closed cube.**  If `z` is the least element of `P`
and its upper link is a PL `(d-1)`-sphere, then `|Δ P|` has a PL chart onto the closed cube,
carrying the dual cell of `z` exactly onto the open cube. -/
theorem exists_isPLChart_univ_of_isBot {A : Set (OrdReal P)} (hz : IsBot z)
    (hup : StandardSpherePair (spanned (Ioi z)) A d 0) :
    ∃ φ : (univ : Set (OrdReal P)) ≃ₜ closedDisk d, IsPLChart univ (closedDisk d) φ ∧
      ∀ x : (univ : Set (OrdReal P)), (x : OrdReal P) ∈ dualCell z ↔
        (φ x : Fin d → ℝ) ∈ openDisk d := by
  obtain ⟨φ, ⟨⟨f, hf, hfφ⟩, ⟨g, hg, hgφ⟩⟩, hφ, -⟩ := exists_isPLChart_spanned_Ici hup
  have hu : spanned (Ici z) = univ := eq_univ_of_forall fun x p _ => hz p
  have hstar (x : OrdReal P) : x ∈ openStar z ↔ x ∈ dualCell z := by
    rw [mem_openStar_iff, mem_dualCell_iff]
    refine ⟨fun h => ⟨h, fun q _ => hz q⟩, fun h => h.1⟩
  refine ⟨(Homeomorph.setCongr hu).symm.trans φ, ⟨⟨f, hu ▸ hf, fun x => hfφ ((Homeomorph.setCongr hu).symm x)⟩,
    ⟨g, hg, fun y => hgφ y⟩⟩, fun x => ?_⟩
  rw [← hstar]
  exact hφ ((Homeomorph.setCongr hu).symm x)

end FCT.Geometry
