module

public import TauCeti.Topology.PL.Simplicial
public import FCT.Alexander.PLArith

/-!
# Comparable piecewise linear functions on a compact polyhedron

A building block for the flat framed Hauptvermutung (Dorn–Douglas, *Framed combinatorial
topology*, arXiv:2112.14700, Cor 5.6) in every dimension; `docs/ReferenceResults.md` row DD26.

Two nonnegative functions that are piecewise linear on the polyhedron of a finite geometric
simplicial complex and have the same zeros are comparable: each is bounded by a positive multiple of
the other (**`PLRatio.exists_ratio`**).  Subdivide so that both are affine on every simplex (Tau
Ceti `IsPLOn.exists_isSubdivision_eqOn`); at the finitely many vertices the ratio is positive where
it is defined, and on each simplex the inequality `r δ ≤ δ'` cuts out a convex set containing the
vertices.  On a compact set that is not a polyhedron this fails: on the parabola arc
`{(x, x²) | 0 ≤ x ≤ 1}` the linear functions `y` and `x` have the same zero but no bounded ratio.

This is what makes fibrewise interpolation between cuts piecewise linear: the interpolation of
FCT/Coarsening/PLTower.lean uses two constant slopes in every gap between consecutive cuts.
-/

@[expose] public section

noncomputable section

open Set

namespace FCT.Mesh.PLRatio

open FCT.Geometry

/-- A finite family of conditions, each holding for all small enough positive `r`, holds
simultaneously for some positive `r`. -/
lemma exists_pos_forall {α : Type*} (V : Finset α) (P : ℝ → α → Prop)
    (hP : ∀ r r' v, 0 < r' → r' ≤ r → P r v → P r' v) (h : ∀ v ∈ V, ∃ r > 0, P r v) :
    ∃ r > 0, ∀ v ∈ V, P r v := by
  classical
  induction V using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun v hv ↦ absurd hv (Finset.notMem_empty v)⟩
  | insert a V _ ih =>
    obtain ⟨r₁, hr₁, h₁⟩ := h a (Finset.mem_insert_self a V)
    obtain ⟨r₂, hr₂, h₂⟩ := ih fun v hv ↦ h v (Finset.mem_insert_of_mem hv)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v hv ↦ ?_⟩
    rcases Finset.mem_insert.1 hv with rfl | hv
    · exact hP _ _ _ (lt_min hr₁ hr₂) (min_le_left _ _) h₁
    · exact hP _ _ _ (lt_min hr₁ hr₂) (min_le_right _ _) (h₂ v hv)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A lower ratio bound.**  If `δ` and `δ'` are piecewise linear on the polyhedron of a finite
complex, `δ'` is nonnegative there and `δ` is nonpositive wherever `δ'` vanishes, then
`r δ ≤ δ'` for some `r > 0`. -/
theorem exists_mul_le {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) {δ δ' : E → ℝ}
    (hδ : TauCeti.IsPLOn δ K.space) (hδ' : TauCeti.IsPLOn δ' K.space)
    (h0 : ∀ x ∈ K.space, 0 ≤ δ' x) (hz : ∀ x ∈ K.space, δ' x = 0 → δ x ≤ 0) :
    ∃ r > 0, ∀ x ∈ K.space, r * δ x ≤ δ' x := by
  classical
  obtain ⟨K', hK'K, hK'f, hA⟩ := (hδ.prodMk hδ').exists_isSubdivision_eqOn hK
  have hsp : K'.space = K.space := hK'K.space_eq
  let V : Finset E := hK'f.toFinset.biUnion id
  have hV : ∀ v ∈ V, v ∈ K.space := by
    intro v hv
    obtain ⟨s, hs, hvs⟩ := Finset.mem_biUnion.1 hv
    rw [← hsp]
    exact Geometry.SimplicialComplex.mem_space_iff.2
      ⟨s, hK'f.mem_toFinset.1 hs, subset_convexHull ℝ _ hvs⟩
  obtain ⟨r, hr, hrV⟩ := exists_pos_forall V (fun r v ↦ v ∈ K.space → r * δ v ≤ δ' v)
    (fun r r' v hr' hle h hv ↦ by
      rcases le_total 0 (δ v) with hd | hd
      · exact (mul_le_mul_of_nonneg_right hle hd).trans (h hv)
      · exact (mul_nonpos_of_nonneg_of_nonpos hr'.le hd).trans (h0 v hv))
    (fun v hvV ↦ by
      have hv := hV v hvV
      rcases le_or_gt (δ v) 0 with hd | hd
      · exact ⟨1, one_pos, fun _ ↦ (by linarith : 1 * δ v ≤ 0).trans (h0 v hv)⟩
      · have hd' : 0 < δ' v := lt_of_le_of_ne (h0 v hv) fun h ↦ absurd (hz v hv h.symm) (not_le.2 hd)
        exact ⟨δ' v / δ v, div_pos hd' hd, fun _ ↦ (div_mul_cancel₀ _ hd.ne').le⟩)
  refine ⟨r, hr, fun x hx ↦ ?_⟩
  rw [← hsp] at hx
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  obtain ⟨A, hAs⟩ := hA s hs
  let C : Set E := {y | r * (A y).1 ≤ (A y).2}
  have hC : Convex ℝ C := by
    intro a ha b hb μ ν hμ hν hμν
    simp only [C, mem_ofPred_eq] at ha hb ⊢
    have := Convex.combo_affine_apply (f := A.toAffineMap) (x := a) (y := b) hμν
    simp only [ContinuousAffineMap.coe_toAffineMap] at this
    rw [this, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_fst, Prod.smul_snd,
      Prod.smul_snd, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left ha hμ, mul_le_mul_of_nonneg_left hb hν]
  have hsC : (s : Set E) ⊆ C := by
    intro v hv
    have hvV : v ∈ V := Finset.mem_biUnion.2 ⟨s, hK'f.mem_toFinset.2 hs, hv⟩
    have hAv := hAs (subset_convexHull ℝ _ hv)
    simp only [C, mem_ofPred_eq, ← hAv]
    exact hrV v hvV (hV v hvV)
  have hxC := convexHull_min hsC hC hxs
  simp only [C, mem_ofPred_eq, ← hAs hxs] at hxC
  exact hxC

/-- **Comparable piecewise linear functions** (a building block for DD arXiv:2112.14700,
Cor 5.6): two nonnegative functions, piecewise linear on the polyhedron of a finite geometric
simplicial complex and with the same zeros there, satisfy `ρ δ ≤ δ' ≤ ρ' δ` for some constants
`0 < ρ < ρ'`. -/
theorem exists_ratio {K : Geometry.SimplicialComplex ℝ E} (hK : K.faces.Finite) {δ δ' : E → ℝ}
    (hδ : TauCeti.IsPLOn δ K.space) (hδ' : TauCeti.IsPLOn δ' K.space)
    (h0 : ∀ x ∈ K.space, 0 ≤ δ x) (h0' : ∀ x ∈ K.space, 0 ≤ δ' x)
    (hz : ∀ x ∈ K.space, δ x = 0 ↔ δ' x = 0) :
    ∃ ρ ρ' : ℝ, 0 < ρ ∧ ρ < ρ' ∧ ∀ x ∈ K.space, ρ * δ x ≤ δ' x ∧ δ' x ≤ ρ' * δ x := by
  obtain ⟨r₁, hr₁, h₁⟩ := exists_mul_le hK hδ hδ' h0' fun x hx h ↦ ((hz x hx).2 h).le
  obtain ⟨r₂, hr₂, h₂⟩ := exists_mul_le hK hδ' hδ h0 fun x hx h ↦ ((hz x hx).1 h).le
  refine ⟨r₁, r₁ + 1 / r₂, hr₁, lt_add_of_pos_right _ (one_div_pos.2 hr₂), fun x hx ↦
    ⟨h₁ x hx, ?_⟩⟩
  have h2 := h₂ x hx
  have hδx := h0 x hx
  have : δ' x ≤ 1 / r₂ * δ x := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr₂, mul_comm]; exact h2
  nlinarith [mul_nonneg hr₁.le hδx]

end FCT.Mesh.PLRatio
