module

public import FCT.Alexander.Stack
public import FCT.Alexander.Slice

/-!
# Tests for the stack lemma

An oblique frustum over an arbitrary simple polygon `q₀, …, qₙ₋₁` of `ℝ²`: at height `t ∈ [0, 1]`
the vertices are `qᵢ + t • (qᵢ + v)`, the image of the polygon under the affine map
`x ↦ (1 + t) • x + t • v`, so every level polygon is simple and consecutive vertices span planar
trapezoids. The stack lemma (`exists_stack_filling`) fills the capped frustum.
-/

@[expose] public section

open Set

namespace FCT.Geometry.AlexanderStackTests

open FCT.Geometry

/-- The affine map `x ↦ (1 + t) • x + t • v` of the plane. -/
noncomputable def frustumMap (t : ℝ) (v : Fin 2 → ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] (Fin 2 → ℝ) :=
  (AffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (t • v)).toAffineMap.comp
    (AffineMap.homothety (0 : Fin 2 → ℝ) (1 + t))

theorem frustumMap_apply (t : ℝ) (v x : Fin 2 → ℝ) : frustumMap t v x = (1 + t) • x + t • v := by
  simp only [frustumMap, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap,
    AffineEquiv.constVAdd_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, sub_zero,
    add_zero]
  module

theorem stackPolygon_frustum (n : ℕ) (q : ℕ → Fin 2 → ℝ) (v : Fin 2 → ℝ) (t : ℝ) :
    stackPolygon n q (fun i => q i + v) t = ((List.range n).map q).map (frustumMap t v) := by
  rw [stackPolygon, List.map_map]
  congr 1
  funext i
  simp only [stackVertex, Function.comp_apply, frustumMap_apply]
  module

/-- **A capped oblique frustum over any simple polygon bounds a PL ball.** -/
example {n : ℕ} {q : ℕ → Fin 2 → ℝ} (hq : IsSimplePolygon ((List.range n).map q))
    (v : Fin 2 → ℝ) : ∃ Da Db B, IsPLBallFilling 3 (stackSphere n q (fun i => q i + v) 0 1 Da Db) B := by
  have hsimple : ∀ t ∈ Icc (0 : ℝ) 1, IsSimplePolygon (stackPolygon n q (fun i => q i + v) t) := by
    intro t ht
    rw [stackPolygon_frustum]
    refine hq.map_of_injOn _ fun x _ y _ h => ?_
    rw [frustumMap_apply, frustumMap_apply, add_left_inj] at h
    exact smul_right_injective _ (by linarith [ht.1]) h
  have hplanar : IsStackPlanar n q fun i => q i + v := fun i _ =>
    ⟨q (cycSucc n i) - q i, 1, 1, by rw [one_smul], by rw [one_smul, add_sub_add_right_eq_sub]⟩
  obtain ⟨Da, hDa⟩ := (hsimple 0 ⟨le_rfl, zero_le_one⟩).exists_isPLBallFilling
  obtain ⟨Db, hDb⟩ := (hsimple 1 ⟨zero_le_one, le_rfl⟩).exists_isPLBallFilling
  exact ⟨Da, Db, exists_stack_filling zero_lt_one hsimple hplanar hDa hDb⟩

end FCT.Geometry.AlexanderStackTests
