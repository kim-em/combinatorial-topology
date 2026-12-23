module

public import FCT.Geometry.LinkSphere

/-!
# Catchment structure of dual cells

The closed dual cell `spanned (Ici z)` of `z` in `|Δ P|` is the cone from the vertex `z` on the
link `spanned (Ioi z)`.  Its cone coordinates give the catchment structure used for the bundle
isomorphisms of essential injectivity (Dorn–Douglas, *Framed combinatorial topology*, §4.2.2,
catchment areas and radial catchment paths, AMS numbering): the collar coordinate is the
`z`-coordinate, and the **radial catchment projection** `catchProj z` sends a point other than the
vertex to the link point on its ray from the vertex.

* `catchProj`, `coords_catchProj`, `catchProj_mem` (it lands in the link),
  `catchProj_of_coords_eq_zero` (the identity on the link).
* `coords_eq_cone`: a point is the combination of the vertex and its radial projection.
* `continuousOn_catchProj'`: the projection is continuous away from the vertex.
-/

@[expose] public section

noncomputable section

open Set Topology TauCeti.AbstractSimplicialComplex FCT.Geometry

namespace FCT.Geometry.OrdReal

variable {P : Type*} [PartialOrder P] [DecidableEq P]

/-- The weights of the radial projection away from the vertex `z`. -/
def catchW (z : P) (x : OrdReal P) : P →₀ ℝ := (1 - coords x z)⁻¹ • x.val.erase z

lemma catchW_apply (z : P) (x : OrdReal P) (p : P) :
    catchW z x p = if p = z then 0 else coords x p / (1 - coords x z) := by
  unfold catchW
  rw [smul_apply, Finsupp.erase_apply]
  split_ifs <;> simp [coords, div_eq_inv_mul]

/-- **The radial catchment projection** away from the vertex `z`: the point of the link of `z`
on the ray from `z` through `x`, defined when `x` is not the vertex. -/
def catchProj (z : P) (x : OrdReal P) (hx : coords x z < 1) : OrdReal P :=
  ofWeights (catchW z x)
    (fun p ↦ by
      rw [catchW_apply]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (coords_nonneg x p) (sub_pos.2 hx).le)
    (by
      have hne : (1 - coords x z) ≠ 0 := (sub_pos.2 hx).ne'
      have hs := AbstractSimplicialComplex.Realization.sum_eq_one _ x
      unfold catchW
      rw [Finsupp.sum_smul_index (fun _ ↦ rfl), ← Finsupp.mul_sum]
      have he : (x.val.erase z).sum (fun _ r ↦ r) = 1 - coords x z := by
        have := Finsupp.add_sum_erase' (f := x.val) z (fun _ r ↦ r) (fun _ ↦ rfl)
        change _ = 1 - x.val z
        linarith
      rw [he, inv_mul_cancel₀ hne])
    ((support_isChain x).mono (by
      intro p hp
      have : catchW z x p ≠ 0 := Finsupp.mem_support_iff.1 hp
      rw [catchW_apply] at this
      split_ifs at this
      · exact absurd rfl this
      · exact Finsupp.mem_support_iff.2 fun h0 ↦ this (by simp [coords, h0])))

lemma coords_catchProj (z : P) (x : OrdReal P) (hx : coords x z < 1) (p : P) :
    coords (catchProj z x hx) p = if p = z then 0 else coords x p / (1 - coords x z) :=
  catchW_apply z x p

/-- The radial projection of a point of the closed dual cell of `z` lies in the link of `z`. -/
lemma catchProj_mem {z : P} {x : OrdReal P} (hx : coords x z < 1) (hz : x ∈ spanned (Ici z)) :
    catchProj z x hx ∈ spanned (Ioi z) := by
  intro p hp
  have : coords (catchProj z x hx) p ≠ 0 := Finsupp.mem_support_iff.1 hp
  rw [coords_catchProj] at this
  split_ifs at this with hpz
  · exact absurd rfl this
  · have hpx : x.val p ≠ 0 := fun h0 ↦ this (by simp [coords, h0])
    exact lt_of_le_of_ne (hz (Finsupp.mem_support_iff.2 hpx)) (Ne.symm hpz)

/-- **Cone coordinates**: a point of the closed dual cell of `z` is the combination of the vertex
`z`, with weight its `z`-coordinate, and of its radial projection to the link. -/
lemma coords_eq_cone {z : P} {x : OrdReal P} (hx : coords x z < 1) (p : P) :
    coords x p = coords x z * coords (AbstractSimplicialComplex.vertex (orderComplex P) z) p +
      (1 - coords x z) * coords (catchProj z x hx) p := by
  have hne : (1 - coords x z) ≠ 0 := (sub_pos.2 hx).ne'
  rw [coords_catchProj, coords_vertex_apply]
  split_ifs with hpz
  · subst hpz; ring
  · field_simp; ring

/-- On the link, the radial projection is the identity. -/
lemma catchProj_of_coords_eq_zero {z : P} {x : OrdReal P} (h0 : coords x z = 0) :
    catchProj z x (h0 ▸ zero_lt_one) = x := by
  refine coords_injective (funext fun p ↦ ?_)
  rw [coords_catchProj]
  split_ifs with hpz
  · rw [hpz, h0]
  · rw [h0, sub_zero, div_one]

/-- The radial projection, extended by the identity at the vertex. -/
def catchProj' (z : P) (x : OrdReal P) : OrdReal P :=
  if hx : coords x z < 1 then catchProj z x hx else x

variable [Fintype P]

/-- **The radial projection is continuous** away from the vertex. -/
theorem continuousOn_catchProj' (z : P) : ContinuousOn (catchProj' z) {x | coords x z < 1} := by
  have hemb := (isClosedEmbedding_comp_coords (ContinuousLinearMap.id ℝ (P → ℝ))
    coords_injective).isEmbedding
  rw [hemb.continuousOn_iff]
  have heq : EqOn ((ContinuousLinearMap.id ℝ (P → ℝ)) ∘ coords ∘ catchProj' z)
      (fun x p ↦ if p = z then 0 else coords x p / (1 - coords x z)) {x | coords x z < 1} := by
    intro x hx
    funext p
    simp only [Function.comp_apply, ContinuousLinearMap.id_apply, catchProj']
    have hx' : coords x z < 1 := hx
    rw [dite_eq_left_of_eq_true (eq_true hx')]
    exact coords_catchProj z x hx' p
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_pi.2 fun p ↦ ?_
  split_ifs
  · exact continuousOn_const
  · refine ContinuousOn.div ((continuous_apply p).comp continuous_coords).continuousOn
      (continuousOn_const.sub ((continuous_apply z).comp continuous_coords).continuousOn)
      fun x hx ↦ (sub_pos.2 hx).ne'

end FCT.Geometry.OrdReal
