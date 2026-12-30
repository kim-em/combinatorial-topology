module

public import FCT.Alexander.BoxPinch

/-!
# The walled stacks of the loops of a pinched stack

Part of the box-cut plan for the pinched thin fillings of the saddle case of the native Alexander
theorem (`StackPinchThinFillingNormal`, `FCT.Alexander.BoxPinch`). In the normal form every edge at
the pinch is steep, so each loop of the bottom polygon crosses a small box `[-δ, δ]²` on its top or
bottom side, twice. The walled stack of a loop closes the loop up along the box boundary, on the
arc away from the gap `(δ, 0)`. `FCT.Alexander.BoxWall` treats a loop entering from above and
leaving below (the left arc through the two left corners). This file treats the other cases.

* **A cut polygon** (`IsSimplePolygon.cut_ne`): the two cut points on different edges differ.
* **The top walled stack** (`topWallBase`, `topWallDir`, `stackPolygon_topWall`,
  `IsStackPlanar.topWall`): a loop whose two edges at the pinch both point up is closed up along
  the top side of the box, by one segment and no corners.
* **Its box cut** (`IsLoopTopWallBox`, `exists_loopTopWallBox`) and **its ball**
  (`exists_loopTopWalledStack_filling`).
* **Linear images of stacks** (`stackVertex_map`, `stackPolygon_map`, `IsStackPlanar.map`,
  `stackSphere_map`, `exists_stackSphere_filling_map`).
* **The flip** `y₁ ↦ -y₁` (`flipEquiv`): it keeps the gap and the small velocities and swaps up
  and down. A loop entering from below and leaving above is the flip of the first case
  (`exists_loopFlipWalledStack_filling`), a loop with both edges pointing down the flip of the top
  case (`exists_loopFlipTopWalledStack_filling`).
* **The loops of the normal form** (`loopRotate_facts`): rotating the indices so that a loop starts
  at vertex `0` gives the hypotheses of the walled stacks; each steep edge points up or down
  (`steep_up_or_down`).

Own proofs; the picture is that of Hatcher, *Notes on Basic 3-Manifold Topology*, proof of
Theorem 1.1. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology
namespace FCT.Geometry

section Cut
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The two cut points of a polygon differ.** Let `f₀, …, f₁, C` be a simple polygon, with `C`
running from `c₀` to `c₁`. A point `x` of the edge `[f₁, c₀]` other than its ends and a point `x'`
of the edge `[c₁, f₀]` are different. -/
theorem IsSimplePolygon.cut_ne {f₀ f₁ c₀ c₁ x x' : E} {G C C₀ C₁ : List E}
    (h : IsSimplePolygon (f₀ :: (G ++ f₁ :: C))) (hC₀ : C = c₀ :: C₀) (hC₁ : C = C₁ ++ [c₁])
    (hx : x ∈ segment ℝ f₁ c₀) (hxf : x ≠ f₁) (hxc : x ≠ c₀) (hx' : x' ∈ segment ℝ c₁ f₀) :
    x ≠ x' := by
  rintro rfl
  have hnd := h.nodup
  rw [show f₀ :: (G ++ f₁ :: C) = (f₀ :: (G ++ [f₁])) ++ C by simp] at hnd
  have hFC : ∀ y ∈ f₀ :: (G ++ [f₁]), y ∉ C := fun y hy hyC =>
    (List.nodup_append.1 hnd).2.2 y hy y hyC rfl
  have hcyc : cycleEdges (f₀ :: (G ++ f₁ :: C)) =
      pathEdges (f₀ :: (G ++ [f₁])) ++ pathEdges (f₁ :: (C ++ [f₀])) := by
    rw [cycleEdges_cons, show f₀ :: (G ++ f₁ :: C ++ [f₀]) = (f₀ :: G) ++ f₁ :: (C ++ [f₀]) by
      simp, pathEdges_append_cons]
    simp
  have hA : (f₁, c₀) ∈ cycleEdges (f₀ :: (G ++ f₁ :: C)) := by
    rw [hcyc, hC₀]; simp
  have hB : (c₁, f₀) ∈ cycleEdges (f₀ :: (G ++ f₁ :: C)) := by
    rw [hcyc, hC₁, show f₁ :: (C₁ ++ [c₁] ++ [f₀]) = (f₁ :: C₁) ++ c₁ :: [f₀] by simp,
      pathEdges_append_cons]
    simp
  have hAB : (f₁, c₀) ≠ (c₁, f₀) := fun e =>
    hFC f₁ (by simp) (by rw [(Prod.mk.inj e).1, hC₁]; simp)
  rcases (h.segment_inter_subset _ hA _ hB hAB ⟨hx, hx'⟩).1 with e | e
  · exact hxf e
  · exact hxc e

end Cut

section TopWall

/-- The **base points of the top walled stack** of a loop whose two edges at the origin both
point up (vertex `k` is the first vertex after the loop; the box is `[-δ, δ]²`): the outer
vertices `0, …, k - 1`, then the crossing points of the two edges at the origin with the top side
`y₁ = δ`. -/
noncomputable def topWallBase (P : ℕ → Fin 2 → ℝ) (k : ℕ) (δ : ℝ) (i : ℕ) : Fin 2 → ℝ :=
  if i < k then P i
  else if i = k then (δ / P (k - 1) 1) • P (k - 1)
  else (δ / P 0 1) • P 0

/-- The **velocities of the top walled stack**: the two crossing points slide along the top
side. -/
noncomputable def topWallDir (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (i : ℕ) : Fin 2 → ℝ :=
  if i < k then w i
  else if i = k then w k - (w k 1 / P (k - 1) 1) • P (k - 1)
  else w (n - 1) - (w (n - 1) 1 / P 0 1) • P 0

theorem stackVertex_topWall_of_lt {P w : ℕ → Fin 2 → ℝ} {k n : ℕ} {δ t : ℝ} {i : ℕ}
    (hi : i < k) :
    stackVertex (topWallBase P k δ) (topWallDir P w k n) t i = stackVertex P w t i := by
  simp [stackVertex, topWallBase, topWallDir, hi]

/-- The first crossing point slides along the edge `[v (k - 1), v k]`. -/
theorem stackVertex_topWall_k {P w : ℕ → Fin 2 → ℝ} {k n : ℕ} {δ t : ℝ} (hP : P k = 0) :
    stackVertex (topWallBase P k δ) (topWallDir P w k n) t k = stackVertex P w t k +
      ((δ - stackVertex P w t k 1) / P (k - 1) 1) • P (k - 1) := by
  simp only [stackVertex, topWallBase, topWallDir, lt_irrefl, ↓reduceIte, hP, zero_add,
    Pi.smul_apply, smul_eq_mul]
  rw [sub_div, sub_smul, smul_sub, mul_div_assoc, mul_smul]
  abel

/-- The second crossing point slides along the edge `[v (n - 1), v 0]`. -/
theorem stackVertex_topWall_k1 {P w : ℕ → Fin 2 → ℝ} {k n : ℕ} {δ t : ℝ} (hP : P (n - 1) = 0) :
    stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1) = stackVertex P w t (n - 1) +
      ((δ - stackVertex P w t (n - 1) 1) / P 0 1) • P 0 := by
  simp only [stackVertex, topWallBase, topWallDir, hP, zero_add, Pi.smul_apply, smul_eq_mul,
    show ¬ (k + 1 < k) by omega, show k + 1 ≠ k by omega, ↓reduceIte]
  rw [sub_div, sub_smul, smul_sub, mul_div_assoc, mul_smul]
  abel

/-- The top walled polygon: the outer vertices, then the two crossing points. -/
theorem stackPolygon_topWall (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (δ t : ℝ) :
    stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) t =
      (List.range k).map (stackVertex P w t) ++
        [stackVertex (topWallBase P k δ) (topWallDir P w k n) t k,
          stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1)] := by
  rw [stackPolygon, List.range_add, List.map_append, List.map_map]
  congr 1
  exact List.map_congr_left fun i hi => stackVertex_topWall_of_lt (List.mem_range.1 hi)

/-- **The top walled stack is planar**: the outer trapezoids are those of the stack, cut at the
top side of the box, and the wall trapezoid lies in the plane `y₁ = δ`. -/
theorem IsStackPlanar.topWall {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n P w)
    (hk : 1 ≤ k) (hkn : k < n) (hPk : P k = 0) (hPn : P (n - 1) = 0) (h₁ : P (k - 1) 1 ≠ 0)
    (h₂ : P 0 1 ≠ 0) (δ : ℝ) :
    IsStackPlanar (k + 2) (topWallBase P k δ) (topWallDir P w k n) := by
  intro i hi
  have hcyc : ∀ j, j + 1 < k + 2 → cycSucc (k + 2) j = j + 1 := fun j hj => by
    simp [cycSucc, hj]
  have e₀ : ∀ y : Fin 2 → ℝ, y 1 = 0 → y = y 0 • ![1, 0] := fun y hy => by
    ext j; fin_cases j <;> simp [hy]
  rcases Nat.lt_or_ge i (k - 1) with hik | hik
  · obtain ⟨u, α, β, h1, h2⟩ := hpl i (by omega)
    have hcn : cycSucc n i = i + 1 := by simp [cycSucc, show i + 1 < n by omega]
    rw [hcn] at h1 h2
    refine ⟨u, α, β, ?_, ?_⟩ <;> rw [hcyc i (by omega)] <;>
      simp only [topWallBase, topWallDir, show i + 1 < k by omega, show i < k by omega,
        ↓reduceIte] <;>
      assumption
  rcases (show i = k - 1 ∨ i = k ∨ i = k + 1 by omega) with h | h | h <;> subst i
  · obtain ⟨u, α, β, h1, h2⟩ := hpl (k - 1) (by omega)
    have hcn : cycSucc n (k - 1) = k := by
      simp only [cycSucc, show k - 1 + 1 < n by omega, ↓reduceIte]; omega
    rw [hcn, hPk, zero_sub] at h1
    rw [hcn] at h2
    have hα : α ≠ 0 := by
      rintro rfl
      apply h₁
      have := congrFun h1 1
      simp only [Pi.neg_apply, zero_smul, Pi.zero_apply, neg_eq_zero] at this
      exact this
    have hu : u = (-α⁻¹) • P (k - 1) := by
      rw [neg_smul, ← smul_neg, h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    rw [hcyc (k - 1) (by omega), Nat.sub_add_cancel hk]
    refine ⟨P (k - 1), δ / P (k - 1) 1 - 1, -β / α - w k 1 / P (k - 1) 1, ?_, ?_⟩
    · simp only [topWallBase, lt_irrefl, ↓reduceIte, show k - 1 < k by omega]
      rw [sub_smul, one_smul]
    · simp only [topWallDir, lt_irrefl, ↓reduceIte, show k - 1 < k by omega]
      calc w k - (w k 1 / P (k - 1) 1) • P (k - 1) - w (k - 1)
          = (w k - w (k - 1)) - (w k 1 / P (k - 1) 1) • P (k - 1) := by abel
        _ = β • ((-α⁻¹) • P (k - 1)) - (w k 1 / P (k - 1) 1) • P (k - 1) := by rw [h2, hu]
        _ = _ := by rw [div_eq_mul_inv (-β)]; module
  · rw [hcyc k (by omega)]
    refine ⟨![1, 0], (topWallBase P k δ (k + 1) - topWallBase P k δ k) 0,
      (topWallDir P w k n (k + 1) - topWallDir P w k n k) 0, e₀ _ ?_, e₀ _ ?_⟩
    · simp only [topWallBase, lt_irrefl, ↓reduceIte, show ¬ (k + 1 < k) by omega,
        show k + 1 ≠ k by omega, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · simp only [topWallDir, lt_irrefl, ↓reduceIte, show ¬ (k + 1 < k) by omega,
        show k + 1 ≠ k by omega, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
  · obtain ⟨u, α, β, h1, h2⟩ := hpl (n - 1) (by omega)
    have hcn : cycSucc n (n - 1) = 0 := by simp [cycSucc, show ¬ (n - 1 + 1 < n) by omega]
    rw [hcn, hPn, sub_zero] at h1
    rw [hcn] at h2
    have hα : α ≠ 0 := by
      rintro rfl
      apply h₂
      have := congrFun h1 1
      simp only [zero_smul, Pi.zero_apply] at this
      exact this
    have hu : u = α⁻¹ • P 0 := by
      rw [h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have hc0 : cycSucc (k + 2) (k + 1) = 0 := by simp [cycSucc]
    rw [hc0]
    refine ⟨P 0, 1 - δ / P 0 1, β / α + w (n - 1) 1 / P 0 1, ?_, ?_⟩
    · simp only [topWallBase, show ¬ (k + 1 < k) by omega, show 0 < k by omega,
        show k + 1 ≠ k by omega, ↓reduceIte]
      rw [sub_smul, one_smul]
    · simp only [topWallDir, show ¬ (k + 1 < k) by omega, show 0 < k by omega,
        show k + 1 ≠ k by omega, ↓reduceIte]
      calc w 0 - (w (n - 1) - (w (n - 1) 1 / P 0 1) • P 0)
          = (w 0 - w (n - 1)) + (w (n - 1) 1 / P 0 1) • P 0 := by abel
        _ = β • (α⁻¹ • P 0) + (w (n - 1) 1 / P 0 1) • P 0 := by rw [h2, hu]
        _ = _ := by rw [div_eq_mul_inv β]; module

/-- **The outer path meets the box only in the crossing points**, both on the top side. Let `x`
and `x'` lie on the top side `y₁ = δ` of the box `[-δ, δ]²`, let `v (k - 1)` and `v 0` lie above
the box, and let the edges `[v i, v (i + 1)]`, `i + 1 < k`, miss the box. Then the path
`x', v 0, …, v (k - 1), x` meets the box only in `x` and `x'`. -/
theorem outerPath_inter_box_top {k : ℕ} (hk : 2 ≤ k) {v : ℕ → Fin 2 → ℝ} {x x' : Fin 2 → ℝ}
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hx1 : x 1 = δ) (hx'1 : x' 1 = δ) (hvA : δ < v (k - 1) 1)
    (hvB : δ < v 0 1)
    (hfar : ∀ i, i + 1 < k → ∀ y ∈ segment ℝ (v i) (v (i + 1)), δ < ‖y‖) :
    ∀ y ∈ pathSet (x' :: ((List.range k).map v ++ [x])),
      y ∈ closedBall (0 : Fin 2 → ℝ) δ → y = x ∨ y = x' := by
  classical
  intro y hy hyQ
  have hyQ' := (norm_le_iff_two hδ0).1 (mem_closedBall_zero_iff.1 hyQ)
  let g : ℕ → Fin 2 → ℝ := fun i => if i < k then v i else x
  have hg : (List.range k).map v ++ [x] = (List.range (k + 1)).map g := by
    have h1 : (List.range k).map g = (List.range k).map v :=
      List.map_congr_left fun i hi => by simp [g, List.mem_range.1 hi]
    rw [List.range_succ, List.map_append, h1]
    simp [g]
  have hL0 : (List.range (k + 1)).map g = g 0 :: (List.range k).map (fun i => g (i + 1)) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
  rw [hg, hL0] at hy
  obtain ⟨e, he, hye⟩ := mem_pathSet_iff.1 hy
  rw [pathEdges_cons_cons, ← hL0, pathEdges_map_range] at he
  rcases List.mem_cons.1 he with rfl | he
  · -- the edge `[x', v 0]`
    right
    have hg0 : g 0 = v 0 := by simp [g, show 0 < k by omega]
    rw [hg0] at hye
    obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hye
    have h1 : (s • x' + u • v 0) 1 = s * δ + u * v 0 1 := by simp [hx'1]
    have hu0 : u = 0 := by
      have := (abs_le.1 hyQ'.2).2
      rw [h1] at this
      nlinarith
    rw [hu0, zero_smul, add_zero, show s = 1 by linarith, one_smul]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    have hi := List.mem_range.1 hi
    rcases Nat.lt_or_ge (i + 1) k with hik | hik
    · -- a far edge
      exfalso
      have hgi : g i = v i := by simp [g, show i < k by omega]
      have hgi' : g (i + 1) = v (i + 1) := by simp [g, hik]
      rw [hgi, hgi'] at hye
      exact absurd (mem_closedBall_zero_iff.1 hyQ) (not_le.2 (hfar i hik y hye))
    · -- the edge `[v (k - 1), x]`
      left
      have hik' : i = k - 1 := by omega
      subst hik'
      have hgi : g (k - 1) = v (k - 1) := by simp [g, show k - 1 < k by omega]
      have hgi' : g (k - 1 + 1) = x := by simp [g, show k - 1 + 1 = k by omega]
      rw [hgi, hgi'] at hye
      obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hye
      have h1 : (s • v (k - 1) + u • x) 1 = s * v (k - 1) 1 + u * δ := by simp [hx1]
      have hs0 : s = 0 := by
        have := (abs_le.1 hyQ'.2).2
        rw [h1] at this
        nlinarith
      rw [hs0, zero_smul, zero_add, show u = 1 by linarith, one_smul]

/-- **The top box cut of one loop at one height** (`exists_loopTopWallBox`): the top walled
polygon at height `t` is simple; its crossing points `x` (vertex `k`) and `x'` (vertex `k + 1`) lie
on the open top side of the box `[-δ, δ]²` and on the two cut edges of the level polygon; the
outer path `x', v₀, …, v_{k-1}, x` meets the box only in `x` and `x'`; and `v_{k-1}` and `v₀` lie
above the box. -/
structure IsLoopTopWallBox (n k : ℕ) (P w : ℕ → Fin 2 → ℝ) (δ t : ℝ) : Prop where
  simple : IsSimplePolygon (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) t)
  two_le : 2 ≤ k
  lt : k < n
  x_one : stackVertex (topWallBase P k δ) (topWallDir P w k n) t k 1 = δ
  x_zero : |stackVertex (topWallBase P k δ) (topWallDir P w k n) t k 0| < δ
  x'_one : stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1) 1 = δ
  x'_zero : |stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1) 0| < δ
  mem_seg : stackVertex (topWallBase P k δ) (topWallDir P w k n) t k ∈
    segment ℝ (stackVertex P w t (k - 1)) (stackVertex P w t k)
  mem_seg' : stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1) ∈
    segment ℝ (stackVertex P w t (n - 1)) (stackVertex P w t 0)
  outer : ∀ y ∈ pathSet (stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1) ::
      ((List.range k).map (stackVertex P w t) ++
        [stackVertex (topWallBase P k δ) (topWallDir P w k n) t k])),
    y ∈ closedBall (0 : Fin 2 → ℝ) δ →
      y = stackVertex (topWallBase P k δ) (topWallDir P w k n) t k ∨
        y = stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1)
  above : δ < stackVertex P w t (k - 1) 1
  above' : δ < stackVertex P w t 0 1

/-- **The top box cut of one loop in a thin slab.** Let a planar stack with polygons simple on
`(0, b]` have its bottom vertices `k` and `n - 1` at the origin, the loop polygon `P 0, …, P k`
simple, the two bottom edges at the origin in the closed upper cone (`4 |y₀| ≤ y₁`) and all
velocities small (`4 ‖wᵢ‖ ≤ 1`). Then for all small `δ` the box `[-δ, δ]²` cuts every level
polygon of `[0, δ]` as in `IsLoopTopWallBox`; in particular the top walled polygon
(`stackPolygon_topWall`) is simple at every height in `[0, δ]`, including the bottom. The other
bottom vertices `k + 1, …, n - 2` are arbitrary. -/
theorem exists_loopTopWallBox {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t ∈ Icc 0 δ, IsLoopTopWallBox n k P w δ t := by
  classical
  have hk3 : 3 ≤ k + 1 := by simpa [stackPolygon] using hM.three_le_length
  have hinjM : ∀ i < k + 1, ∀ j < k + 1, P i = P j → i = j := fun i hi j hj h =>
    List.inj_on_of_nodup_map hM.nodup (List.mem_range.2 hi) (List.mem_range.2 hj)
      (by simpa [stackVertex] using h)
  have hd₁0 : P (k - 1) ≠ 0 := fun h =>
    absurd (hinjM (k - 1) (by omega) k (by omega) (h.trans hPk.symm)) (by omega)
  have hd₂0 : P 0 ≠ 0 := fun h =>
    absurd (hinjM 0 (by omega) k (by omega) (h.trans hPk.symm)) (by omega)
  have ha₁ : 0 < P (k - 1) 1 := by
    by_contra hle
    push Not at hle
    apply hd₁0
    have h0 : |P (k - 1) 0| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    ext j; fin_cases j
    · simpa using abs_eq_zero.1 h0
    · simp only [Fin.mk_one, Pi.zero_apply]; linarith [abs_nonneg (P (k - 1) 0)]
  have ha₂ : 0 < P 0 1 := by
    by_contra hle
    push Not at hle
    apply hd₂0
    have h0 : |P 0 0| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    ext j; fin_cases j
    · simpa using abs_eq_zero.1 h0
    · simp only [Fin.mk_one, Pi.zero_apply]; linarith [abs_nonneg (P 0 0)]
  -- the far edges of the merged polygon miss a ball about the origin
  set K := ⋃ i ∈ Finset.range (k - 1), segment ℝ (P i) (P (i + 1)) with hKdef
  have hK : IsCompact K :=
    (Finset.range (k - 1)).isCompact_biUnion fun i _ => isCompact_segment (P i) (P (i + 1))
  have h0K : (0 : Fin 2 → ℝ) ∉ K := by
    simp only [hKdef, mem_iUnion, Finset.mem_range, exists_prop]
    rintro ⟨i, hi, h0⟩
    have hedge : (stackVertex P w 0 i, stackVertex P w 0 (cycSucc (k + 1) i)) ∈
        cycleEdges (stackPolygon (k + 1) P w 0) :=
      (mem_cycleEdges_map_range (by omega)).2 ⟨i, by omega, rfl⟩
    rw [show cycSucc (k + 1) i = i + 1 by simp [cycSucc, show i + 1 < k + 1 by omega]] at hedge
    have h0mem : (0 : Fin 2 → ℝ) ∈ stackPolygon (k + 1) P w 0 :=
      List.mem_map.2 ⟨k, List.mem_range.2 (by omega), by simp [stackVertex, hPk]⟩
    rcases hM.eq_or_eq_of_mem_segment h0mem hedge (by simpa [stackVertex] using h0) with h | h
    · simp only [stackVertex, zero_smul, add_zero] at h
      exact absurd (hinjM k (by omega) i (by omega) (hPk.trans h)) (by omega)
    · simp only [stackVertex, zero_smul, add_zero] at h
      exact absurd (hinjM k (by omega) (i + 1) (by omega) (hPk.trans h)) (by omega)
  obtain ⟨ρ, hρ, hρK⟩ : ∃ ρ > 0, ∀ y ∈ K, ρ ≤ ‖y‖ := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl 0 h0K
    exact ⟨ρ, hρ, fun y hy => not_lt.1 fun h => hball (mem_ball_zero_iff.2 h) hy⟩
  refine ⟨min (b / 2) (min (P (k - 1) 1 / 8) (min (P 0 1 / 8) (ρ / 8))),
    lt_min (by linarith) (lt_min (by linarith) (lt_min (by linarith) (by linarith))),
    (min_le_left _ _).trans_lt (by linarith), fun δ hδ hδ₀ t ht => ?_⟩
  have hδb : δ < b := by
    linarith [min_le_left (b / 2) (min (P (k - 1) 1 / 8) (min (P 0 1 / 8) (ρ / 8)))]
  have hδ₀' := min_le_right (b / 2) (min (P (k - 1) 1 / 8) (min (P 0 1 / 8) (ρ / 8)))
  have hδa₁ : 8 * δ ≤ P (k - 1) 1 := by
    linarith [min_le_left (P (k - 1) 1 / 8) (min (P 0 1 / 8) (ρ / 8))]
  have hδa₂ : 8 * δ ≤ P 0 1 := by
    linarith [min_le_right (P (k - 1) 1 / 8) (min (P 0 1 / 8) (ρ / 8)),
      min_le_left (P 0 1 / 8) (ρ / 8)]
  have hδρ : 8 * δ ≤ ρ := by
    linarith [min_le_right (P (k - 1) 1 / 8) (min (P 0 1 / 8) (ρ / 8)),
      min_le_right (P 0 1 / 8) (ρ / 8)]
  obtain ⟨ht0, htδ⟩ := ht
  set v := stackVertex P w t with hv
  -- small motions
  have htw : ∀ i < n, ‖t • w i‖ ≤ δ / 4 := fun i hi => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    have := hw i hi
    nlinarith [norm_nonneg (w i)]
  have htwj : ∀ i < n, ∀ j, |(t • w i) j| ≤ δ / 4 := fun i hi j =>
    (abs_apply_le_norm_two _ j).trans (htw i hi)
  have hvrun : ∀ i, (i = k ∨ i = n - 1) → v i = t • w i := fun i hi => by
    rcases hi with rfl | rfl
    · simp [hv, stackVertex, hPk]
    · simp [hv, stackVertex, hPn]
  have hvk1 : |v k 1| ≤ δ / 4 := by rw [hvrun k (Or.inl rfl)]; exact htwj k hkn 1
  have hvk0 : |v k 0| ≤ δ / 4 := by rw [hvrun k (Or.inl rfl)]; exact htwj k hkn 0
  have hvn1 : |v (n - 1) 1| ≤ δ / 4 := by
    rw [hvrun (n - 1) (Or.inr rfl)]; exact htwj (n - 1) (by omega) 1
  have hvn0 : |v (n - 1) 0| ≤ δ / 4 := by
    rw [hvrun (n - 1) (Or.inr rfl)]; exact htwj (n - 1) (by omega) 0
  have hvA : δ < v (k - 1) 1 := by
    have : v (k - 1) 1 = P (k - 1) 1 + (t • w (k - 1)) 1 := by simp [hv, stackVertex]
    have := abs_le.1 (htwj (k - 1) (by omega) 1)
    linarith
  have hvB : δ < v 0 1 := by
    have : v 0 1 = P 0 1 + (t • w 0) 1 := by simp [hv, stackVertex]
    have := abs_le.1 (htwj 0 (by omega) 1)
    linarith
  -- the crossing points
  set x := stackVertex (topWallBase P k δ) (topWallDir P w k n) t k with hxdef
  set x' := stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1) with hx'def
  have hx : x = v k + ((δ - v k 1) / P (k - 1) 1) • P (k - 1) := stackVertex_topWall_k hPk
  have hx' : x' = v (n - 1) + ((δ - v (n - 1) 1) / P 0 1) • P 0 :=
    stackVertex_topWall_k1 hPn
  have hx1 : x 1 = δ := by
    rw [hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have hx'1 : x' 1 = δ := by
    rw [hx']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp; ring
  have hx0 : |x 0| < δ := by
    rw [hx]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hl : 0 ≤ (δ - v k 1) / P (k - 1) 1 := div_nonneg (by linarith [abs_le.1 hvk1]) ha₁.le
    have h2 : |(δ - v k 1) / P (k - 1) 1 * P (k - 1) 0| ≤ (δ - v k 1) / 4 := by
      rw [abs_mul, abs_of_nonneg hl]
      calc (δ - v k 1) / P (k - 1) 1 * |P (k - 1) 0|
          ≤ (δ - v k 1) / P (k - 1) 1 * (P (k - 1) 1 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) hl
        _ = (δ - v k 1) / 4 := by field_simp
    calc |v k 0 + (δ - v k 1) / P (k - 1) 1 * P (k - 1) 0|
        ≤ |v k 0| + |(δ - v k 1) / P (k - 1) 1 * P (k - 1) 0| := abs_add_le _ _
      _ < δ := by linarith [abs_le.1 hvk1]
  have hx'0 : |x' 0| < δ := by
    rw [hx']; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hl : 0 ≤ (δ - v (n - 1) 1) / P 0 1 :=
      div_nonneg (by linarith [abs_le.1 hvn1]) ha₂.le
    have h2 : |(δ - v (n - 1) 1) / P 0 1 * P 0 0| ≤ (δ - v (n - 1) 1) / 4 := by
      rw [abs_mul, abs_of_nonneg hl]
      calc (δ - v (n - 1) 1) / P 0 1 * |P 0 0|
          ≤ (δ - v (n - 1) 1) / P 0 1 * (P 0 1 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) hl
        _ = (δ - v (n - 1) 1) / 4 := by field_simp
    calc |v (n - 1) 0 + (δ - v (n - 1) 1) / P 0 1 * P 0 0|
        ≤ |v (n - 1) 0| + |(δ - v (n - 1) 1) / P 0 1 * P 0 0| := abs_add_le _ _
      _ < δ := by linarith [abs_le.1 hvn1]
  -- the crossing points lie on the two cut edges
  have hA : x ∈ segment ℝ (v (k - 1)) (v k) ∧ x ≠ v (k - 1) ∧ x ≠ v k := by
    obtain ⟨u, α, β, h1, h2⟩ := hpl (k - 1) (by omega)
    have hcn : cycSucc n (k - 1) = k := by
      simp only [cycSucc, show k - 1 + 1 < n by omega, ↓reduceIte]; omega
    rw [hcn, hPk, zero_sub] at h1
    rw [hcn] at h2
    have hα : α ≠ 0 := by
      rintro rfl
      apply hd₁0
      simpa using h1
    have hu : u = (-α⁻¹) • P (k - 1) := by
      rw [neg_smul, ← smul_neg, h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have hμ : v (k - 1) - v k = (-(α + t * β) * (-α⁻¹)) • P (k - 1) := by
      have : v k - v (k - 1) = (α + t * β) • u := by
        rw [hv, stackVertex_sub, hPk, zero_sub, h1, h2, add_smul, mul_smul]
      rw [← neg_sub, this, hu, smul_smul, ← neg_smul, neg_mul]
    have hxl : x - v k = ((δ - v k 1) / P (k - 1) 1) • P (k - 1) := by rw [hx]; abel
    have hbtw : (v k 1 - x 1) * (v (k - 1) 1 - x 1) < 0 := by
      rw [hx1]; exact mul_neg_of_neg_of_pos (by linarith [abs_le.1 hvk1]) (by linarith)
    have hmem := mem_openSegment_of_coord hμ hxl hbtw
    refine ⟨segment_symm ℝ (v (k - 1)) (v k) ▸ openSegment_subset_segment ℝ _ _ hmem, ?_, ?_⟩
    · intro h; have := congrFun h 1; rw [hx1] at this; linarith
    · intro h; have := congrFun h 1; rw [hx1] at this; linarith [abs_le.1 hvk1]
  have hB : x' ∈ segment ℝ (v (n - 1)) (v 0) ∧ x' ≠ v (n - 1) ∧ x' ≠ v 0 := by
    obtain ⟨u, α, β, h1, h2⟩ := hpl (n - 1) (by omega)
    have hcn : cycSucc n (n - 1) = 0 := by simp [cycSucc, show ¬ (n - 1 + 1 < n) by omega]
    rw [hcn, hPn, sub_zero] at h1
    rw [hcn] at h2
    have hα : α ≠ 0 := by
      rintro rfl
      apply hd₂0
      simpa using h1
    have hu : u = α⁻¹ • P 0 := by rw [h1, smul_smul, inv_mul_cancel₀ hα, one_smul]
    have hμ : v 0 - v (n - 1) = ((α + t * β) * α⁻¹) • P 0 := by
      rw [hv, stackVertex_sub, hPn, sub_zero, h2, ← smul_smul, ← hu, add_smul, mul_smul, ← h1]
    have hxl : x' - v (n - 1) = ((δ - v (n - 1) 1) / P 0 1) • P 0 := by rw [hx']; abel
    have hbtw : (v (n - 1) 1 - x' 1) * (v 0 1 - x' 1) < 0 := by
      rw [hx'1]; exact mul_neg_of_neg_of_pos (by linarith [abs_le.1 hvn1]) (by linarith)
    have hmem := mem_openSegment_of_coord hμ hxl hbtw
    refine ⟨openSegment_subset_segment ℝ _ _ hmem, ?_, ?_⟩
    · intro h; have := congrFun h 1; rw [hx'1] at this; linarith [abs_le.1 hvn1]
    · intro h; have := congrFun h 1; rw [hx'1] at this; linarith
  have hfar : ∀ i, i + 1 < k → ∀ y ∈ segment ℝ (v i) (v (i + 1)), δ < ‖y‖ := by
    intro i hik y hye
    obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hye
    have hzK : s • P i + u • P (i + 1) ∈ K :=
      mem_iUnion₂.2 ⟨i, Finset.mem_range.2 (by omega), ⟨s, u, hs, hu, hsu, rfl⟩⟩
    have hz := hρK _ hzK
    have hdiff : s • v i + u • v (i + 1) - (s • P i + u • P (i + 1)) =
        s • (t • w i) + u • (t • w (i + 1)) := by
      simp only [hv, stackVertex]; module
    have hdn : ‖s • (t • w i) + u • (t • w (i + 1))‖ ≤ δ / 4 := by
      have h1 := htw i (by omega)
      have h2 := htw (i + 1) (by omega)
      calc ‖s • (t • w i) + u • (t • w (i + 1))‖
          ≤ ‖s • (t • w i)‖ + ‖u • (t • w (i + 1))‖ := norm_add_le _ _
        _ = s * ‖t • w i‖ + u * ‖t • w (i + 1)‖ := by
          rw [norm_smul s, norm_smul u, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
            abs_of_nonneg hu]
        _ ≤ δ / 4 := by nlinarith
    have := norm_sub_norm_le (s • P i + u • P (i + 1)) (s • v i + u • v (i + 1))
    rw [norm_sub_rev, hdiff] at this
    linarith
  have hOut := outerPath_inter_box_top (by omega) hδ.le hx1 hx'1 hvA hvB hfar
  set G := (List.range (k - 2)).map (fun i => v (i + 1)) with hG
  have hF : (List.range k).map v = v 0 :: (G ++ [v (k - 1)]) := by
    have := map_range_eq_cons_append v (k - 2)
    rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at this
    exact this
  -- the wall: the segment `[x, x']` of the top side
  have hδ0 : (0 : ℝ) ≤ δ := hδ.le
  have hball : ∀ y : Fin 2 → ℝ, |y 0| ≤ δ → |y 1| ≤ δ → y ∈ closedBall (0 : Fin 2 → ℝ) δ :=
    fun y h0 h1 => mem_closedBall_zero_iff.2 ((norm_le_iff_two hδ0).2 ⟨h0, h1⟩)
  have hxQ := hball x hx0.le (by rw [hx1, abs_of_nonneg hδ0])
  have hx'Q := hball x' hx'0.le (by rw [hx'1, abs_of_nonneg hδ0])
  have hWQ : pathSet (x :: ([] ++ [x'])) ⊆ closedBall (0 : Fin 2 → ℝ) δ := by
    simp only [List.nil_append, pathSet_cons_cons, pathSet_singleton]
    exact union_subset ((convex_closedBall _ _).segment_subset hxQ hx'Q)
      (singleton_subset_iff.2 hx'Q)
  have hW : ∀ e ∈ pathEdges (x :: ([] ++ [x'])), ∀ f ∈ pathEdges (x :: ([] ++ [x'])), e ≠ f →
      segment ℝ e.1 e.2 ∩ segment ℝ f.1 f.2 ⊆ {e.1, e.2} ∩ {f.1, f.2} := by
    intro e he f hf hef
    simp only [List.nil_append, pathEdges_cons_cons, pathEdges_singleton, List.mem_singleton]
      at he hf
    exact absurd (he.trans hf.symm) hef
  have hmeet : pathSet (x :: ([] ++ [x'])) ∩
      pathSet (x' :: v 0 :: (G ++ [v (k - 1), x])) ⊆ {x, x'} := by
    rintro y ⟨hy1, hy2⟩
    have hy2' : y ∈ pathSet (x' :: ((List.range k).map v ++ [x])) := by
      rw [hF]; simpa using hy2
    rcases hOut y hy2' (hWQ hy1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have key : ∀ (C C₀ C₁ : List (Fin 2 → ℝ)) (c₀ c₁ : Fin 2 → ℝ),
      IsSimplePolygon (v 0 :: (G ++ v (k - 1) :: C)) → C = c₀ :: C₀ → C = C₁ ++ [c₁] →
      x ∈ segment ℝ (v (k - 1)) c₀ → x ≠ c₀ → x' ∈ segment ℝ c₁ (v 0) → x' ≠ c₁ →
      IsSimplePolygon (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) t) := by
    intro C C₀ C₁ c₀ c₁ hPi hC₀ hC₁ hxs hxc hx's hx'c
    have hxx' := hPi.cut_ne hC₀ hC₁ hxs hA.2.1 hxc hx's
    have hWnd : (x :: ([] ++ [x'])).Nodup := by simpa using hxx'
    have := hPi.wallReplace hC₀ hC₁ hxs hA.2.1 hxc hx's hx'c hB.2.2 hWnd hW hmeet
    rw [stackPolygon_topWall, ← hv, hF]
    simpa using this
  refine ⟨?_, by omega, hkn, hx1, hx0, hx'1, hx'0, hA.1, hB.1, hOut, hvA, hvB⟩
  rcases ht0.eq_or_lt with h0 | h0
  · -- the bottom: the merged polygon
    subst h0
    have hvk : v k = 0 := by rw [hvrun k (Or.inl rfl), zero_smul]
    have hvn : v (n - 1) = v k := by rw [hvrun (n - 1) (Or.inr rfl), zero_smul, hvk]
    have hPi : stackPolygon (k + 1) P w 0 = v 0 :: (G ++ v (k - 1) :: [v k]) := by
      rw [stackPolygon, List.range_succ, List.map_append, ← hv, hF]; simp
    rw [hPi] at hM
    exact key [v k] [] [] (v k) (v k) hM rfl rfl hA.1 hA.2.2 (hvn ▸ hB.1) (hvn ▸ hB.2.1)
  · -- positive heights: the stack polygon
    have hPt := hsimple t ⟨h0, htδ.trans hδb.le⟩
    set C := (List.range (n - k)).map (fun i => v (k + i)) with hC
    have hPi : stackPolygon n P w t = v 0 :: (G ++ v (k - 1) :: C) := by
      rw [stackPolygon, show n = k + (n - k) by omega, List.range_add, List.map_append, ← hv,
        hF, List.map_map]
      simp [hC, Function.comp_def]
    rw [hPi] at hPt
    have hC₀ : C = v k :: (List.range (n - k - 1)).map (fun i => v (k + (i + 1))) := by
      rw [hC, show n - k = n - k - 1 + 1 by omega, List.range_succ_eq_map]
      simp [Function.comp_def]
    have hC₁ : C = (List.range (n - k - 1)).map (fun i => v (k + i)) ++ [v (n - 1)] := by
      rw [hC, show n - k = n - k - 1 + 1 by omega, List.range_succ]
      simp [show k + (n - k - 1) = n - 1 by omega]
    exact key C _ _ _ _ hPt hC₀ hC₁ hA.1 hA.2.2 hB.1 hB.2.1

/-- **The top walled stack of one loop bounds a ball.** Under the hypotheses of
`exists_loopTopWallBox`, for all small `δ` the top walled stack of the loop over `[0, δ]` is planar
with simple polygons at every height, so its sphere, with any fillings of the bottom and top
polygons, bounds a PL 3-ball (`exists_stack_filling`). -/
theorem exists_loopTopWalledStack_filling {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) 0)) Da →
      IsPLBallFilling 2
        (polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) δ)) Db →
      ∃ B, IsPLBallFilling 3
        (stackSphere (k + 2) (topWallBase P k δ) (topWallDir P w k n) 0 δ Da Db) B := by
  obtain ⟨δ₀, hδ₀, -, hbox⟩ := exists_loopTopWallBox hb hkn hpl hsimple hPk hPn hM hd₁ hd₂ hw
  refine ⟨δ₀, hδ₀, fun δ hδ hδδ₀ Da Db hDa hDb => ?_⟩
  have hk3 : 3 ≤ k + 1 := by simpa [stackPolygon] using hM.three_le_length
  have hinjM : ∀ i < k + 1, ∀ j < k + 1, P i = P j → i = j := fun i hi j hj h =>
    List.inj_on_of_nodup_map hM.nodup (List.mem_range.2 hi) (List.mem_range.2 hj)
      (by simpa [stackVertex] using h)
  have h₁ : P (k - 1) 1 ≠ 0 := fun h => by
    have : P (k - 1) = 0 := by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, Pi.zero_apply]
        exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      · exact h
    exact absurd (hinjM (k - 1) (by omega) k (by omega) (this.trans hPk.symm)) (by omega)
  have h₂ : P 0 1 ≠ 0 := fun h => by
    have : P 0 = 0 := by
      ext j; fin_cases j
      · simp only [Fin.zero_eta, Pi.zero_apply]
        exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg _))
      · exact h
    exact absurd (hinjM 0 (by omega) k (by omega) (this.trans hPk.symm)) (by omega)
  exact exists_stack_filling hδ (fun t ht => (hbox δ hδ hδδ₀ t ht).simple)
    (hpl.topWall (by omega) hkn hPk hPn h₁ h₂ δ) hDa hDb

end TopWall

/-! ### The box boundary off a segment of the top side -/

section TopArc

/-- **The box boundary minus a segment of the open top side is preconnected** (the case of
ordered ends): it is the chain of the rest of the top side on the left, the left, bottom and right
sides, and the rest of the top side on the right. -/
theorem isPreconnected_sphere_sdiff_segment_of_le {a a' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha1 : a 1 = δ) (ha0 : |a 0| < δ) (ha'1 : a' 1 = δ) (ha'0 : |a' 0| < δ)
    (hle : a 0 ≤ a' 0) :
    IsPreconnected (sphere (0 : Fin 2 → ℝ) δ \ segment ℝ a a') := by
  set cA : Fin 2 → ℝ := ![-δ, δ] with hcA
  set cB : Fin 2 → ℝ := ![-δ, -δ] with hcB
  set cC : Fin 2 → ℝ := ![δ, -δ] with hcC
  set cD : Fin 2 → ℝ := ![δ, δ] with hcD
  have hA0 : cA 0 = -δ := rfl
  have hA1 : cA 1 = δ := rfl
  have hB0 : cB 0 = -δ := rfl
  have hB1 : cB 1 = -δ := rfl
  have hC0 : cC 0 = δ := rfl
  have hC1 : cC 1 = -δ := rfl
  have hD0 : cD 0 = δ := rfl
  have hD1 : cD 1 = δ := rfl
  have ha0' := abs_lt.1 ha0
  have ha'0' := abs_lt.1 ha'0
  have hext : ∀ {y z : Fin 2 → ℝ}, y 0 = z 0 → y 1 = z 1 → y = z := fun h0 h1 => by
    ext j; fin_cases j
    · exact h0
    · exact h1
  have hne : ∀ {y z : Fin 2 → ℝ} (j : Fin 2), y j ≠ z j → y ≠ z := fun j h e => h (e ▸ rfl)
  -- the points of `[a, a']`
  have hseg : ∀ z ∈ segment ℝ a a', z 1 = δ ∧ a 0 ≤ z 0 ∧ z 0 ≤ a' 0 := fun z hz =>
    ⟨segment_apply_eq ha1 ha'1 hz, apply_mem_Icc_of_mem_segment hz 0 hle⟩
  have hsph : ∀ y : Fin 2 → ℝ, |y 0| ≤ δ → |y 1| ≤ δ → (|y 0| = δ ∨ |y 1| = δ) →
      y ∈ sphere (0 : Fin 2 → ℝ) δ := fun y h0 h1 h => (mem_sphere_zero_two hδ).2 ⟨⟨h0, h1⟩, h⟩
  have habs : |δ| = δ := abs_of_pos hδ
  have habs' : |-δ| = δ := by rw [abs_neg, habs]
  have heq : sphere (0 : Fin 2 → ℝ) δ \ segment ℝ a a' =
      (segment ℝ a cA \ {a}) ∪ segment ℝ cA cB ∪ segment ℝ cB cC ∪ segment ℝ cC cD ∪
        (segment ℝ a' cD \ {a'}) := by
    ext y
    simp only [Set.mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hys, hyseg⟩
      obtain ⟨⟨h0, h1⟩, h | h⟩ := (mem_sphere_zero_two hδ).1 hys
      · have h1' := abs_le.1 h1
        rcases abs_eq hδ.le |>.1 h with h | h
        · -- the right side
          refine Or.inl (Or.inr (mem_segment_of_coord (θ := (y 1 + δ) / (2 * δ)) ⟨?_, ?_⟩ ?_ ?_))
          · exact div_nonneg (by linarith) (by linarith)
          · rw [div_le_one (by linarith)]; linarith
          · rw [h, hC0, hD0]; ring
          · rw [hC1, hD1]; field_simp; ring
        · -- the left side
          refine Or.inl (Or.inl (Or.inl (Or.inr
            (mem_segment_of_coord (θ := (δ - y 1) / (2 * δ)) ⟨?_, ?_⟩ ?_ ?_))))
          · exact div_nonneg (by linarith) (by linarith)
          · rw [div_le_one (by linarith)]; linarith
          · rw [h, hA0, hB0]; ring
          · rw [hA1, hB1]; field_simp; ring
      · have h0' := abs_le.1 h0
        rcases abs_eq hδ.le |>.1 h with h | h
        · rcases lt_or_ge (y 0) (a 0) with hya | hya
          · -- the top side, left of `a`
            refine Or.inl (Or.inl (Or.inl (Or.inl ⟨mem_segment_of_coord
              (θ := (a 0 - y 0) / (a 0 + δ)) ⟨?_, ?_⟩ ?_ ?_, hne 0 (by linarith)⟩)))
            · exact div_nonneg (by linarith) (by linarith)
            · rw [div_le_one (by linarith)]; linarith
            · rw [hA0]; field_simp [show a 0 + δ ≠ 0 by linarith]; ring
            · rw [hA1, ha1, h]; ring
          rcases le_or_gt (y 0) (a' 0) with hya' | hya'
          · exfalso
            apply hyseg
            rcases hle.eq_or_lt with heq | hlt
            · rw [hext (show y 0 = a 0 by linarith) (by rw [h, ha1])]
              exact left_mem_segment ℝ _ _
            · refine mem_segment_of_coord (θ := (y 0 - a 0) / (a' 0 - a 0)) ⟨?_, ?_⟩ ?_ ?_
              · exact div_nonneg (by linarith) (by linarith)
              · rw [div_le_one (by linarith)]; linarith
              · field_simp [show a' 0 - a 0 ≠ 0 by linarith]; ring
              · rw [h, ha1, ha'1]; ring
          · -- the top side, right of `a'`
            refine Or.inr ⟨mem_segment_of_coord (θ := (y 0 - a' 0) / (δ - a' 0)) ⟨?_, ?_⟩ ?_ ?_,
              hne 0 (by linarith)⟩
            · exact div_nonneg (by linarith) (by linarith)
            · rw [div_le_one (by linarith)]; linarith
            · rw [hD0]; field_simp [show δ - a' 0 ≠ 0 by linarith]; ring
            · rw [hD1, ha'1, h]; ring
        · -- the bottom side
          refine Or.inl (Or.inl (Or.inr
            (mem_segment_of_coord (θ := (y 0 + δ) / (2 * δ)) ⟨?_, ?_⟩ ?_ ?_)))
          · exact div_nonneg (by linarith) (by linarith)
          · rw [div_le_one (by linarith)]; linarith
          · rw [hB0, hC0]; field_simp; ring
          · rw [h, hB1, hC1]; ring
    · rintro ((((⟨hy, hya⟩ | hy) | hy) | hy) | ⟨hy, hya⟩)
      · have h1 := segment_apply_eq ha1 hA1 hy
        rw [segment_symm] at hy
        have h0 := apply_mem_Icc_of_mem_segment hy 0 (by rw [hA0]; linarith)
        rw [hA0] at h0
        refine ⟨hsph y (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [h1, habs]) (Or.inr
          (by rw [h1, habs])), fun hz => hya ?_⟩
        obtain ⟨-, hz0, -⟩ := hseg y hz
        exact hext (by linarith) (by rw [h1, ha1])
      · have h0 := segment_apply_eq hA0 hB0 hy
        rw [segment_symm] at hy
        have h1 := apply_mem_Icc_of_mem_segment hy 1 (by rw [hA1, hB1]; linarith)
        rw [hA1, hB1] at h1
        refine ⟨hsph y (by rw [h0, habs']) (abs_le.2 ⟨by linarith, by linarith⟩)
          (Or.inl (by rw [h0, habs'])), fun hz => ?_⟩
        obtain ⟨-, hz0, -⟩ := hseg y hz
        linarith
      · have h1 := segment_apply_eq hB1 hC1 hy
        have h0 := apply_mem_Icc_of_mem_segment hy 0 (by rw [hB0, hC0]; linarith)
        rw [hB0, hC0] at h0
        refine ⟨hsph y (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [h1, habs'])
          (Or.inr (by rw [h1, habs'])), fun hz => ?_⟩
        obtain ⟨hz1, -, -⟩ := hseg y hz
        linarith
      · have h0 := segment_apply_eq hC0 hD0 hy
        have h1 := apply_mem_Icc_of_mem_segment hy 1 (by rw [hC1, hD1]; linarith)
        rw [hC1, hD1] at h1
        refine ⟨hsph y (by rw [h0, habs]) (abs_le.2 ⟨by linarith, by linarith⟩)
          (Or.inl (by rw [h0, habs])), fun hz => ?_⟩
        obtain ⟨-, -, hz0⟩ := hseg y hz
        linarith
      · have h1 := segment_apply_eq ha'1 hD1 hy
        have h0 := apply_mem_Icc_of_mem_segment hy 0 (by rw [hD0]; linarith)
        rw [hD0] at h0
        refine ⟨hsph y (abs_le.2 ⟨by linarith, by linarith⟩) (by rw [h1, habs]) (Or.inr
          (by rw [h1, habs])), fun hz => hya ?_⟩
        obtain ⟨-, -, hz0⟩ := hseg y hz
        exact hext (by linarith) (by rw [h1, ha'1])
  have hAa : cA ∈ segment ℝ a cA \ {a} :=
    ⟨right_mem_segment ℝ _ _, hne 0 (by rw [hA0]; linarith)⟩
  have hDa : cD ∈ segment ℝ a' cD \ {a'} :=
    ⟨right_mem_segment ℝ _ _, hne 0 (by rw [hD0]; linarith)⟩
  rw [heq]
  refine IsPreconnected.union cD (Or.inr (right_mem_segment ℝ _ _)) hDa ?_
    (isPreconnected_segment_sdiff_left (hne 0 (by rw [hD0]; linarith))).1
  refine IsPreconnected.union cC (Or.inr (right_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _) ?_
    (convex_segment _ _).isPreconnected
  refine IsPreconnected.union cB (Or.inr (right_mem_segment ℝ _ _)) (left_mem_segment ℝ _ _) ?_
    (convex_segment _ _).isPreconnected
  exact IsPreconnected.union cA hAa (left_mem_segment ℝ _ _)
    (isPreconnected_segment_sdiff_left (hne 0 (by rw [hA0]; linarith))).1
    (convex_segment _ _).isPreconnected

/-- **The box boundary minus a segment of the open top side is preconnected.** -/
theorem isPreconnected_sphere_sdiff_segment {a a' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha1 : a 1 = δ) (ha0 : |a 0| < δ) (ha'1 : a' 1 = δ) (ha'0 : |a' 0| < δ) :
    IsPreconnected (sphere (0 : Fin 2 → ℝ) δ \ segment ℝ a a') := by
  rcases le_total (a 0) (a' 0) with h | h
  · exact isPreconnected_sphere_sdiff_segment_of_le hδ ha1 ha0 ha'1 ha'0 h
  · rw [segment_symm]
    exact isPreconnected_sphere_sdiff_segment_of_le hδ ha'1 ha'0 ha1 ha0 h

end TopArc

/-! ### Linear images of stacks -/

section Map

variable (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ))

theorem stackVertex_map (P w : ℕ → Fin 2 → ℝ) (t : ℝ) (i : ℕ) :
    stackVertex (fun j => A (P j)) (fun j => A (w j)) t i = A (stackVertex P w t i) := by
  simp [stackVertex]

theorem stackPolygon_map (m : ℕ) (P w : ℕ → Fin 2 → ℝ) (t : ℝ) :
    stackPolygon m (fun j => A (P j)) (fun j => A (w j)) t = (stackPolygon m P w t).map A := by
  simp only [stackPolygon, List.map_map]
  exact List.map_congr_left fun i _ => stackVertex_map A P w t i

theorem IsStackPlanar.map {n : ℕ} {P w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n P w) :
    IsStackPlanar n (fun j => A (P j)) (fun j => A (w j)) := by
  intro i hi
  obtain ⟨u, α, β, h1, h2⟩ := hpl i hi
  exact ⟨A u, α, β, by rw [← map_sub, h1, map_smul], by rw [← map_sub, h2, map_smul]⟩

theorem polygonSet_stackPolygon_map (m : ℕ) (P w : ℕ → Fin 2 → ℝ) (t : ℝ) :
    polygonSet (stackPolygon m (fun j => A (P j)) (fun j => A (w j)) t) =
      runChart A 0 '' polygonSet (stackPolygon m P w t) := by
  rw [← polygonSet_map_runChart, stackPolygon_map]
  congr 1
  exact List.map_congr_left fun y _ => by rw [runChart_apply, sub_zero]

theorem IsSimplePolygon.map_stackPolygon {m : ℕ} {P w : ℕ → Fin 2 → ℝ} {t : ℝ}
    (h : IsSimplePolygon (stackPolygon m P w t)) :
    IsSimplePolygon (stackPolygon m (fun j => A (P j)) (fun j => A (w j)) t) := by
  have := h.map_runChart A 0
  rw [stackPolygon_map]
  convert this using 1
  exact List.map_congr_left fun y _ => by rw [runChart_apply, sub_zero]

/-- **The capped stack of a linear image** is the image of the capped stack under
`(t, y) ↦ (t, A y)`. -/
theorem stackSphere_map (m : ℕ) (P w : ℕ → Fin 2 → ℝ) (b : ℝ) (Da Db : Set (Fin 2 → ℝ)) :
    stackSphere m (fun j => A (P j)) (fun j => A (w j)) 0 b (runChart A 0 '' Da)
        (runChart A 0 '' Db) =
      runChart3 1 one_ne_zero A 0 0 '' stackSphere m P w 0 b Da Db := by
  have hB : runBase P w 0 0 A = fun j => A (P j) := by
    funext j; simp [runBase, stackVertex]
  have hD : runDir w 1 A = fun j => A (w j) := by
    funext j; simp [runDir]
  rw [stackSphere_eq_preimage_run one_pos m P w 0 b 0 A Da Db, sub_zero, one_mul, hB, hD,
    ContinuousAffineEquiv.image_preimage]

/-- **A linear image of a stack bounding balls bounds balls.** If the capped stack over `[0, b]`
bounds a ball for all fillings of its end polygons, so does its image under `A`. -/
theorem exists_stackSphere_filling_map {m : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (h : ∀ Da Db : Set (Fin 2 → ℝ), IsPLBallFilling 2 (polygonSet (stackPolygon m P w 0)) Da →
      IsPLBallFilling 2 (polygonSet (stackPolygon m P w b)) Db →
      ∃ B, IsPLBallFilling 3 (stackSphere m P w 0 b Da Db) B)
    (Da Db : Set (Fin 2 → ℝ))
    (hDa : IsPLBallFilling 2
      (polygonSet (stackPolygon m (fun j => A (P j)) (fun j => A (w j)) 0)) Da)
    (hDb : IsPLBallFilling 2
      (polygonSet (stackPolygon m (fun j => A (P j)) (fun j => A (w j)) b)) Db) :
    ∃ B, IsPLBallFilling 3 (stackSphere m (fun j => A (P j)) (fun j => A (w j)) 0 b Da Db) B := by
  set e := runChart A 0
  have hback : ∀ τ (E : Set (Fin 2 → ℝ)),
      IsPLBallFilling 2 (polygonSet (stackPolygon m (fun j => A (P j)) (fun j => A (w j)) τ)) E →
      IsPLBallFilling 2 (polygonSet (stackPolygon m P w τ)) (e.symm '' E) := fun τ E hE => by
    have := hE.image e.symm
    rwa [polygonSet_stackPolygon_map, ContinuousAffineEquiv.symm_image_image] at this
  obtain ⟨B, hB⟩ := h _ _ (hback 0 Da hDa) (hback b Db hDb)
  refine ⟨runChart3 1 one_ne_zero A 0 0 '' B, ?_⟩
  have hS := stackSphere_map A m P w b (e.symm '' Da) (e.symm '' Db)
  rw [ContinuousAffineEquiv.image_symm_image, ContinuousAffineEquiv.image_symm_image] at hS
  rw [hS]
  exact hB.image _

end Map

/-! ### The flip `y₁ ↦ -y₁` -/

section Flip

/-- The flip `(y₀, y₁) ↦ (y₀, -y₁)` of the plane: it swaps the top and bottom sides of the box
and fixes the gap `(δ, 0)`. -/
noncomputable def flipEquiv : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y := ![y 0, -y 1]
  invFun y := ![y 0, -y 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp [add_comm]
  map_smul' c y := by
    ext i; fin_cases i <;> simp
  left_inv y := by
    ext i; fin_cases i <;> simp
  right_inv y := by
    ext i; fin_cases i <;> simp

theorem flipEquiv_apply (y : Fin 2 → ℝ) : flipEquiv y = ![y 0, -y 1] := rfl

@[simp] theorem flipEquiv_apply_zero (y : Fin 2 → ℝ) : flipEquiv y 0 = y 0 := rfl

@[simp] theorem flipEquiv_apply_one (y : Fin 2 → ℝ) : flipEquiv y 1 = -y 1 := rfl

@[simp] theorem flipEquiv_flipEquiv (y : Fin 2 → ℝ) : flipEquiv (flipEquiv y) = y := by
  ext i; fin_cases i <;> simp

theorem norm_flipEquiv (y : Fin 2 → ℝ) : ‖flipEquiv y‖ = ‖y‖ := by
  have key : ∀ z : Fin 2 → ℝ, ‖flipEquiv z‖ ≤ ‖z‖ := fun z => by
    have hz := (norm_le_iff_two (norm_nonneg z)).1 le_rfl
    refine (norm_le_iff_two (norm_nonneg z)).2 ⟨?_, ?_⟩
    · simpa using hz.1
    · simpa [abs_neg] using hz.2
  have := key (flipEquiv y)
  rw [flipEquiv_flipEquiv] at this
  exact le_antisymm (key y) this

/-- The flip fixes the points `(ε, 0)` of the gap. -/
theorem flipEquiv_gap (ε : ℝ) : flipEquiv ![ε, 0] = ![ε, 0] := by
  ext i; fin_cases i <;> simp

/-- The hypotheses of the walled stacks of one loop are preserved by the flip, except for the
directions of the two edges at the origin, which are reversed. -/
theorem flip_loop_facts {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    IsStackPlanar n (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) ∧
    (∀ t ∈ Ioc 0 b, IsSimplePolygon
      (stackPolygon n (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) t)) ∧
    flipEquiv (P k) = 0 ∧ flipEquiv (P (n - 1)) = 0 ∧
    IsSimplePolygon (stackPolygon (k + 1) (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) 0) ∧
    (∀ i < n, 4 * ‖flipEquiv (w i)‖ ≤ 1) :=
  ⟨hpl.map flipEquiv, fun t ht => (hsimple t ht).map_stackPolygon flipEquiv,
    by rw [hPk, map_zero], by rw [hPn, map_zero], hM.map_stackPolygon flipEquiv,
    fun i hi => by rw [norm_flipEquiv]; exact hw i hi⟩

/-- **The walled stack of a loop entering from below and leaving above.** Let the two bottom edges
at the origin lie in the closed lower and upper cones (`4 |y₀| ≤ -y₁` at `P (k - 1)`, `4 |y₀| ≤ y₁`
at `P 0`), the other hypotheses being those of `exists_loopWallBox`. The flip satisfies those
hypotheses, so its box is cut as in `IsLoopWallBox`; and the flip back of its walled stack, which
runs round the two left corners from the bottom side to the top side, bounds a ball for all
small `δ`. -/
theorem exists_loopFlipWalledStack_filling {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ -P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      (∀ t ∈ Icc 0 δ,
        IsLoopWallBox n k (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) δ t) ∧
      ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackPolygon (k + 4)
        (fun j => flipEquiv (wallBase (fun j => flipEquiv (P j)) k δ j))
        (fun j => flipEquiv (wallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n j))
        0)) Da →
      IsPLBallFilling 2 (polygonSet (stackPolygon (k + 4)
        (fun j => flipEquiv (wallBase (fun j => flipEquiv (P j)) k δ j))
        (fun j => flipEquiv (wallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n j))
        δ)) Db →
      ∃ B, IsPLBallFilling 3 (stackSphere (k + 4)
        (fun j => flipEquiv (wallBase (fun j => flipEquiv (P j)) k δ j))
        (fun j => flipEquiv (wallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n j))
        0 δ Da Db) B := by
  obtain ⟨hpl', hsimple', hPk', hPn', hM', hw'⟩ := flip_loop_facts hpl hsimple hPk hPn hM hw
  have hd₁' : 4 * |flipEquiv (P (k - 1)) 0| ≤ flipEquiv (P (k - 1)) 1 := by simpa using hd₁
  have hd₂' : 4 * |flipEquiv (P 0) 0| ≤ -flipEquiv (P 0) 1 := by simpa using hd₂
  obtain ⟨δ₀, hδ₀, hδb, hbox⟩ :=
    exists_loopWallBox hb hkn hpl' hsimple' hPk' hPn' hM' hd₁' hd₂' hw'
  obtain ⟨δ₁, hδ₁, hfill⟩ :=
    exists_loopWalledStack_filling hb hkn hpl' hsimple' hPk' hPn' hM' hd₁' hd₂' hw'
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, (min_le_left _ _).trans_lt hδb, fun δ hδ hδδ₀ => ⟨
    hbox δ hδ (hδδ₀.trans (min_le_left _ _)), fun Da Db hDa hDb => ?_⟩⟩
  exact exists_stackSphere_filling_map flipEquiv
    (hfill δ hδ (hδδ₀.trans (min_le_right _ _))) Da Db hDa hDb

/-- **The walled stack of a loop with both edges at the origin pointing down**: the flip of the
top walled stack (`exists_loopTopWallBox`), closed up along the bottom side of the box. -/
theorem exists_loopFlipTopWalledStack_filling {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ}
    (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ -P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ -P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      (∀ t ∈ Icc 0 δ,
        IsLoopTopWallBox n k (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) δ t) ∧
      ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackPolygon (k + 2)
        (fun j => flipEquiv (topWallBase (fun j => flipEquiv (P j)) k δ j))
        (fun j => flipEquiv
          (topWallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n j))
        0)) Da →
      IsPLBallFilling 2 (polygonSet (stackPolygon (k + 2)
        (fun j => flipEquiv (topWallBase (fun j => flipEquiv (P j)) k δ j))
        (fun j => flipEquiv
          (topWallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n j))
        δ)) Db →
      ∃ B, IsPLBallFilling 3 (stackSphere (k + 2)
        (fun j => flipEquiv (topWallBase (fun j => flipEquiv (P j)) k δ j))
        (fun j => flipEquiv
          (topWallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n j))
        0 δ Da Db) B := by
  obtain ⟨hpl', hsimple', hPk', hPn', hM', hw'⟩ := flip_loop_facts hpl hsimple hPk hPn hM hw
  have hd₁' : 4 * |flipEquiv (P (k - 1)) 0| ≤ flipEquiv (P (k - 1)) 1 := by simpa using hd₁
  have hd₂' : 4 * |flipEquiv (P 0) 0| ≤ flipEquiv (P 0) 1 := by simpa using hd₂
  obtain ⟨δ₀, hδ₀, hδb, hbox⟩ :=
    exists_loopTopWallBox hb hkn hpl' hsimple' hPk' hPn' hM' hd₁' hd₂' hw'
  obtain ⟨δ₁, hδ₁, hfill⟩ :=
    exists_loopTopWalledStack_filling hb hkn hpl' hsimple' hPk' hPn' hM' hd₁' hd₂' hw'
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, (min_le_left _ _).trans_lt hδb, fun δ hδ hδδ₀ => ⟨
    hbox δ hδ (hδδ₀.trans (min_le_left _ _)), fun Da Db hDa hDb => ?_⟩⟩
  exact exists_stackSphere_filling_map flipEquiv
    (hfill δ hδ (hδδ₀.trans (min_le_right _ _))) Da Db hDa hDb

end Flip

/-! ### The bottom sides of the loops -/

section Bottom

variable {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ t : ℝ}

theorem IsLoopWallBox.list_eq (h : IsLoopWallBox n k P w δ t) :
    (List.range k).map (stackVertex P w t) = stackVertex P w t 0 ::
      ((List.range (k - 2)).map (fun i => stackVertex P w t (i + 1)) ++
        [stackVertex P w t (k - 1)]) := by
  have := map_range_eq_cons_append (stackVertex P w t) (k - 2)
  rwa [show k - 2 + 2 = k by have := h.two_le; omega,
    show k - 2 + 1 = k - 1 by have := h.two_le; omega] at this

theorem IsLoopWallBox.outer_eq (h : IsLoopWallBox n k P w δ t) (x x' : Fin 2 → ℝ) :
    x' :: stackVertex P w t 0 :: ((List.range (k - 2)).map (fun i => stackVertex P w t (i + 1)) ++
      [stackVertex P w t (k - 1), x]) = x' :: ((List.range k).map (stackVertex P w t) ++ [x]) := by
  rw [h.list_eq]; simp

theorem IsLoopWallBox.norm_below (h : IsLoopWallBox n k P w δ t) (hδ : 0 < δ) :
    δ < ‖stackVertex P w t 0‖ := by
  have := abs_apply_le_norm_two (stackVertex P w t 0) 1
  rw [abs_of_neg (by linarith [h.below])] at this
  linarith [h.below]

/-- **The walled polygon of a loop** is the outer path closed up by the left arc of the box
boundary. -/
theorem IsLoopWallBox.polygonSet_wall (h : IsLoopWallBox n k P w δ t) :
    polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t) =
      pathSet (stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) ::
        ((List.range k).map (stackVertex P w t) ++
          [stackVertex (wallBase P k δ) (wallDir P w k n) t k])) ∪
      boxArc (stackVertex (wallBase P k δ) (wallDir P w k n) t k)
        (stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)) (-δ) δ := by
  set x := stackVertex (wallBase P k δ) (wallDir P w k n) t k
  set x' := stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)
  set v := stackVertex P w t with hv
  set G := (List.range (k - 2)).map (fun i => v (i + 1))
  have hl : stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t =
      v 0 :: (G ++ v (k - 1) :: [x, ![-δ, δ], ![-δ, -δ], x']) := by
    rw [stackPolygon_wall, ← hv, h.list_eq]; simp; exact ⟨rfl, rfl⟩
  rw [hl, polygonSet_split (c₀ := x) (c₁ := x') (C₀ := [![-δ, δ], ![-δ, -δ], x'])
    (C₁ := [x, ![-δ, δ], ![-δ, -δ]]) rfl rfl (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _),
    h.outer_eq]
  congr 1
  ext y
  simp only [boxArc, List.cons_append, List.nil_append, pathSet_cons_cons, pathSet_singleton,
    segment_same, mem_union, mem_singleton_iff]
  constructor
  · rintro (rfl | hy | hy | hy | rfl | rfl)
    · exact Or.inl (left_mem_segment ℝ _ _)
    · exact Or.inl hy
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (Or.inl hy))
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (hy | hy | hy | rfl)
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (Or.inl hy))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hy)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

/-- **The loop polygon is box cut**: into the outer path and the chain `x, 0, x'`. -/
theorem IsLoopWallBox.isBoxCut_merged (h : IsLoopWallBox n k P w δ 0) (hδ : 0 < δ)
    (hPk : P k = 0) (hPn : P (n - 1) = 0) :
    IsBoxCut (polygonSet (stackPolygon (k + 1) P w 0))
      (pathSet (stackVertex (wallBase P k δ) (wallDir P w k n) 0 (k + 3) ::
        ((List.range k).map (stackVertex P w 0) ++
          [stackVertex (wallBase P k δ) (wallDir P w k n) 0 k])))
      (pathSet [stackVertex (wallBase P k δ) (wallDir P w k n) 0 k, stackVertex P w 0 k,
          stackVertex (wallBase P k δ) (wallDir P w k n) 0 (k + 3)])
      (stackVertex (wallBase P k δ) (wallDir P w k n) 0 k)
      (stackVertex (wallBase P k δ) (wallDir P w k n) 0 (k + 3)) δ := by
  set v := stackVertex P w 0 with hv
  set G := (List.range (k - 2)).map (fun i => v (i + 1))
  have hl : stackPolygon (k + 1) P w 0 = v 0 :: (G ++ v (k - 1) :: [v k]) := by
    rw [stackPolygon, List.range_succ, List.map_append, ← hv, h.list_eq]
    simp; exact ⟨rfl, rfl⟩
  have hvk : v k = 0 := by simp [hv, stackVertex, hPk]
  have hvn : v (n - 1) = v k := by simp [hv, stackVertex, hPn, hPk]
  have hseg' := h.mem_seg'
  rw [← hv, hvn] at hseg'
  rw [hl, ← h.outer_eq]
  exact isBoxCut_of_split (C₀ := []) (C₁ := []) hδ h.x_one h.x_zero h.x'_one h.x'_zero rfl rfl
    h.mem_seg hseg' (fun c hc => by rw [List.mem_singleton.1 hc, hvk, norm_zero]; exact hδ)
    (fun y hy => h.outer y (by rwa [h.outer_eq] at hy)) (h.norm_below hδ)

/-- **The bottom side of a loop entering from above and leaving below.** At the bottom of the
slab, let `D` fill the loop polygon and miss the gap point `(δ, 0)`. Then `D` lies on the left of
the box cut (`IsBoxLeft`), and the filling of the walled polygon is `D` minus the open box. -/
theorem IsLoopWallBox.bottom (h : IsLoopWallBox n k P w δ 0) (hδ : 0 < δ) (hPk : P k = 0)
    (hPn : P (n - 1) = 0) (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    {D F : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D)
    (hgap : ![δ, 0] ∉ D)
    (hF : IsPLBallFilling 2
      (polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) 0)) F) :
    IsBoxLeft D (stackVertex (wallBase P k δ) (wallDir P w k n) 0 k)
        (stackVertex (wallBase P k δ) (wallDir P w k n) 0 (k + 3)) δ ∧
      D \ ball (0 : Fin 2 → ℝ) δ = F := by
  have cut := h.isBoxCut_merged hδ hPk hPn
  obtain ⟨φ⟩ := hM.nonempty_plHomeo
  have hF' := h.polygonSet_wall ▸ hF
  obtain ⟨ψ⟩ := h.polygonSet_wall ▸ h.simple.nonempty_plHomeo
  rcases cut.sides hD φ with ⟨L, R⟩ | ⟨-, R⟩
  · exact ⟨⟨L, R⟩, cut.sdiff_eq hD L R hF' ψ⟩
  · exact absurd (interior_subset (R (mem_boxArc_right_sdiff hδ h.x_one h.x'_one))) hgap

theorem IsLoopTopWallBox.list_eq (h : IsLoopTopWallBox n k P w δ t) :
    (List.range k).map (stackVertex P w t) = stackVertex P w t 0 ::
      ((List.range (k - 2)).map (fun i => stackVertex P w t (i + 1)) ++
        [stackVertex P w t (k - 1)]) := by
  have := map_range_eq_cons_append (stackVertex P w t) (k - 2)
  rwa [show k - 2 + 2 = k by have := h.two_le; omega,
    show k - 2 + 1 = k - 1 by have := h.two_le; omega] at this

theorem IsLoopTopWallBox.outer_eq (h : IsLoopTopWallBox n k P w δ t) (x x' : Fin 2 → ℝ) :
    x' :: stackVertex P w t 0 :: ((List.range (k - 2)).map (fun i => stackVertex P w t (i + 1)) ++
      [stackVertex P w t (k - 1), x]) = x' :: ((List.range k).map (stackVertex P w t) ++ [x]) := by
  rw [h.list_eq]; simp

/-- **The top walled polygon of a loop** is the outer path closed up by the segment of the top
side between the crossing points. -/
theorem IsLoopTopWallBox.polygonSet_topWall (h : IsLoopTopWallBox n k P w δ t) :
    polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) t) =
      pathSet (stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1) ::
        ((List.range k).map (stackVertex P w t) ++
          [stackVertex (topWallBase P k δ) (topWallDir P w k n) t k])) ∪
      segment ℝ (stackVertex (topWallBase P k δ) (topWallDir P w k n) t k)
        (stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1)) := by
  set x := stackVertex (topWallBase P k δ) (topWallDir P w k n) t k
  set x' := stackVertex (topWallBase P k δ) (topWallDir P w k n) t (k + 1)
  set v := stackVertex P w t with hv
  set G := (List.range (k - 2)).map (fun i => v (i + 1))
  have hl : stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) t =
      v 0 :: (G ++ v (k - 1) :: [x, x']) := by
    rw [stackPolygon_topWall, ← hv, h.list_eq]; simp; exact ⟨rfl, rfl⟩
  rw [hl, polygonSet_split (c₀ := x) (c₁ := x') (C₀ := [x']) (C₁ := [x]) rfl rfl
    (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _), h.outer_eq]
  congr 1
  ext y
  simp only [List.cons_append, List.nil_append, pathSet_cons_cons, pathSet_singleton,
    segment_same, mem_union, mem_singleton_iff]
  constructor
  · rintro (rfl | hy | rfl | rfl)
    · exact left_mem_segment ℝ _ _
    · exact hy
    · exact right_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  · exact fun hy => Or.inr (Or.inl hy)

/-- **The bottom side of a loop with both edges pointing up.** At the bottom of the slab, let `D`
fill the loop polygon and miss the gap point `(δ, 0)`. Then the open segment of the top side
between the crossing points lies inside `D`, the rest of the box boundary outside, and the filling
of the top walled polygon is `D` minus the open box. -/
theorem IsLoopTopWallBox.bottom (h : IsLoopTopWallBox n k P w δ 0) (hδ : 0 < δ)
    (hPk : P k = 0) (hPn : P (n - 1) = 0) (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    {D F : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D)
    (hgap : ![δ, 0] ∉ D)
    (hF : IsPLBallFilling 2
      (polygonSet (stackPolygon (k + 2) (topWallBase P k δ) (topWallDir P w k n) 0)) F) :
    openSegment ℝ (stackVertex (topWallBase P k δ) (topWallDir P w k n) 0 k)
        (stackVertex (topWallBase P k δ) (topWallDir P w k n) 0 (k + 1)) ⊆ interior D ∧
      sphere (0 : Fin 2 → ℝ) δ \
          segment ℝ (stackVertex (topWallBase P k δ) (topWallDir P w k n) 0 k)
            (stackVertex (topWallBase P k δ) (topWallDir P w k n) 0 (k + 1)) ⊆ Dᶜ ∧
      D \ ball (0 : Fin 2 → ℝ) δ = F := by
  set x := stackVertex (topWallBase P k δ) (topWallDir P w k n) 0 k with hxdef
  set x' := stackVertex (topWallBase P k δ) (topWallDir P w k n) 0 (k + 1) with hx'def
  set v := stackVertex P w 0 with hv
  set G := (List.range (k - 2)).map (fun i => v (i + 1))
  set C := polygonSet (stackPolygon (k + 1) P w 0) with hCdef
  set O := pathSet (x' :: ((List.range k).map v ++ [x])) with hO
  set K := pathSet [x, v k, x'] with hK
  have habs : |δ| = δ := abs_of_pos hδ
  have hx1 : x 1 = δ := h.x_one
  have hx0 : |x 0| < δ := h.x_zero
  have hx'1 : x' 1 = δ := h.x'_one
  have hx'0 : |x' 0| < δ := h.x'_zero
  -- the loop polygon splits at the crossing points
  have hvk : v k = 0 := by simp [hv, stackVertex, hPk]
  have hvn : v (n - 1) = v k := by simp [hv, stackVertex, hPn, hPk]
  have hl : stackPolygon (k + 1) P w 0 = v 0 :: (G ++ v (k - 1) :: [v k]) := by
    rw [stackPolygon, List.range_succ, List.map_append, ← hv, h.list_eq]
    simp; exact ⟨rfl, rfl⟩
  have hseg' := h.mem_seg'
  rw [← hv, hvn] at hseg'
  have hsplit : C = O ∪ K := by
    rw [hCdef, hl, polygonSet_split (C₀ := []) (C₁ := []) rfl rfl h.mem_seg hseg', h.outer_eq]
    rfl
  -- the crossing points
  have hxn : ‖x‖ = δ := le_antisymm ((norm_le_iff_two hδ.le).2 ⟨hx0.le, by
    rw [hx1, habs]⟩) (by have := abs_apply_le_norm_two x 1; rwa [hx1, habs] at this)
  have hx'n : ‖x'‖ = δ := le_antisymm ((norm_le_iff_two hδ.le).2 ⟨hx'0.le, by
    rw [hx'1, habs]⟩) (by have := abs_apply_le_norm_two x' 1; rwa [hx'1, habs] at this)
  have hxx' : x ≠ x' := by
    have hnd := h.simple.nodup
    rw [stackPolygon_topWall] at hnd
    have := (List.nodup_append.1 hnd).2.1
    simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true] at this
    exact this
  have hxO : x ∈ O := mem_pathSet_of_mem (by simp)
  have hx'O : x' ∈ O := mem_pathSet_of_mem (by simp)
  have hxC : x ∈ C := hsplit ▸ Or.inl hxO
  have hx'C : x' ∈ C := hsplit ▸ Or.inl hx'O
  -- the box meets the loop polygon only in the crossing points
  have hKb : K ⊆ closedBall (0 : Fin 2 → ℝ) δ :=
    pathSet_subset_of_convex (convex_closedBall 0 δ) fun y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact mem_closedBall_zero_iff.2 hxn.le
      · rw [hvk]; exact mem_closedBall_self hδ.le
      · exact mem_closedBall_zero_iff.2 hx'n.le
  have hKs : ∀ y ∈ K, ‖y‖ = δ → y = x ∨ y = x' := by
    intro y hy hyn
    simp only [hK, pathSet_cons_cons, pathSet_singleton, mem_union, mem_singleton_iff] at hy
    have h0 : ‖v k‖ < δ := by rw [hvk, norm_zero]; exact hδ
    rcases hy with hy | hy | rfl
    · exact Or.inl (eq_of_mem_segment_of_norm_eq hy hxn.le h0 hyn)
    · rw [segment_symm] at hy
      exact Or.inr (eq_of_mem_segment_of_norm_eq hy hx'n.le h0 hyn)
    · exact Or.inr rfl
  have hCs : ∀ y ∈ C, y ∈ sphere (0 : Fin 2 → ℝ) δ → y = x ∨ y = x' := by
    intro y hy hys
    rw [mem_sphere_zero_iff_norm] at hys
    rw [hsplit] at hy
    rcases hy with hy | hy
    · exact h.outer y hy (mem_closedBall_zero_iff.2 hys.le)
    · exact hKs y hy hys
  -- the segment of the top side
  have hsegs : segment ℝ x x' ⊆ sphere (0 : Fin 2 → ℝ) δ := fun y hy => by
    have hyQ := (convex_closedBall (0 : Fin 2 → ℝ) δ).segment_subset
      (mem_closedBall_zero_iff.2 hxn.le) (mem_closedBall_zero_iff.2 hx'n.le) hy
    have h1 := segment_apply_eq hx1 hx'1 hy
    exact (mem_sphere_zero_two hδ).2 ⟨(norm_le_iff_two hδ.le).1 (mem_closedBall_zero_iff.1 hyQ),
      Or.inr (by rw [h1, habs])⟩
  have hU₁ : IsPreconnected (openSegment ℝ x x') := (convex_openSegment x x').isPreconnected
  have hU₂ := isPreconnected_sphere_sdiff_segment hδ hx1 hx0 hx'1 hx'0
  have hxU : x ∉ openSegment ℝ x x' := fun hx => hxx' (left_mem_openSegment_iff.1 hx)
  have hx'U : x' ∉ openSegment ℝ x x' := fun hx => hxx' (right_mem_openSegment_iff.1 hx)
  have hC₁ : Disjoint (openSegment ℝ x x') C := Set.disjoint_left.2 fun y hy hyC => by
    rcases hCs y hyC (hsegs (openSegment_subset_segment ℝ _ _ hy)) with rfl | rfl
    · exact hxU hy
    · exact hx'U hy
  have hC₂ : Disjoint (sphere (0 : Fin 2 → ℝ) δ \ segment ℝ x x') C :=
    Set.disjoint_left.2 fun y ⟨hys, hyseg⟩ hyC => by
      rcases hCs y hyC hys with rfl | rfl
      · exact hyseg (left_mem_segment ℝ _ _)
      · exact hyseg (right_mem_segment ℝ _ _)
  have hcover : sphere (0 : Fin 2 → ℝ) δ ⊆
      openSegment ℝ x x' ∪ (sphere (0 : Fin 2 → ℝ) δ \ segment ℝ x x') ∪ C := by
    intro y hys
    by_cases hyseg : y ∈ segment ℝ x x'
    · by_cases hyx : y = x
      · exact Or.inr (hyx ▸ hxC)
      by_cases hyx' : y = x'
      · exact Or.inr (hyx' ▸ hx'C)
      exact Or.inl (Or.inl (mem_openSegment_of_ne_left_right (Ne.symm hyx) (Ne.symm hyx') hyseg))
    · exact Or.inl (Or.inr ⟨hys, hyseg⟩)
  have hc : (C ∩ ball (0 : Fin 2 → ℝ) δ).Nonempty :=
    ⟨v k, hsplit ▸ Or.inr (mem_pathSet_of_mem (by simp)), by rw [hvk]; exact mem_ball_self hδ⟩
  have hv0 : δ < ‖v 0‖ := by
    have := abs_apply_le_norm_two (v 0) 1
    rw [abs_of_pos (by linarith [h.above'])] at this
    linarith [h.above']
  have ho : (C \ closedBall (0 : Fin 2 → ℝ) δ).Nonempty :=
    ⟨v 0, hsplit ▸ Or.inl (mem_pathSet_of_mem (by
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range]
      exact Or.inr (Or.inl ⟨0, by have := h.two_le; omega, rfl⟩))), fun hy =>
      absurd (mem_closedBall_zero_iff.1 hy) (not_le.2 hv0)⟩
  obtain ⟨φ⟩ := hM.nonempty_plHomeo
  -- the gap point is off the segment
  have hgs : (![δ, 0] : Fin 2 → ℝ) ∈ sphere (0 : Fin 2 → ℝ) δ \ segment ℝ x x' := by
    refine ⟨(mem_sphere_zero_two hδ).2 ⟨⟨by simp [habs], by simp [hδ.le]⟩,
      Or.inl (by simp [habs])⟩, fun hy => ?_⟩
    have := segment_apply_eq hx1 hx'1 hy
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  rcases hD.sides_of_sphere φ hδ hU₁ hU₂ hcover hC₁ hC₂ hc ho with ⟨L, R⟩ | ⟨-, R⟩
  swap
  · exact absurd (interior_subset (R hgs)) hgap
  refine ⟨L, R, ?_⟩
  -- the walled filling
  have hW := h.polygonSet_topWall
  rw [← hv] at hW
  obtain ⟨ψ⟩ := hW ▸ h.simple.nonempty_plHomeo
  refine hD.sdiff_ball_eq (hW ▸ hF) ψ hδ ?_ ho
  have hxb : ∀ y, (y = x ∨ y = x') → y ∉ ball (0 : Fin 2 → ℝ) δ := by
    rintro y (rfl | rfl) hy
    · exact absurd (mem_ball_zero_iff.1 hy) (by rw [hxn]; exact lt_irrefl _)
    · exact absurd (mem_ball_zero_iff.1 hy) (by rw [hx'n]; exact lt_irrefl _)
  congr 1
  · ext y
    constructor
    · intro hy
      refine ⟨hsplit ▸ Or.inl hy, fun hyb => hxb y (h.outer y hy (ball_subset_closedBall hyb)) hyb⟩
    · rintro ⟨hy, hyb⟩
      rw [hsplit] at hy
      rcases hy with hy | hy
      · exact hy
      · have hyn : ‖y‖ = δ := le_antisymm (mem_closedBall_zero_iff.1 (hKb hy))
          (not_lt.1 fun hlt => hyb (mem_ball_zero_iff.2 hlt))
        rcases hKs y hy hyn with rfl | rfl
        · exact hxO
        · exact hx'O
  · ext y
    constructor
    · intro hy
      refine ⟨?_, hsegs hy⟩
      by_cases hyx : y = x
      · exact hyx ▸ hD.subset hxC
      by_cases hyx' : y = x'
      · exact hyx' ▸ hD.subset hx'C
      exact interior_subset (L (mem_openSegment_of_ne_left_right (Ne.symm hyx) (Ne.symm hyx') hy))
    · rintro ⟨hyD, hys⟩
      by_contra hyseg
      exact R ⟨hys, hyseg⟩ hyD

end Bottom

/-! ### The bottom sides of the flipped loops -/

section FlipBottom

variable {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ : ℝ}

theorem runChart_flipEquiv_apply (y : Fin 2 → ℝ) : runChart flipEquiv 0 y = flipEquiv y := by
  rw [runChart_apply, sub_zero]

theorem image_runChart_flipEquiv_image (S : Set (Fin 2 → ℝ)) :
    runChart flipEquiv 0 '' (runChart flipEquiv 0 '' S) = S := by
  rw [image_image]
  simp [runChart_flipEquiv_apply]

theorem image_runChart_flipEquiv_ball (δ : ℝ) :
    runChart flipEquiv 0 '' ball (0 : Fin 2 → ℝ) δ = ball 0 δ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff, runChart_flipEquiv_apply, norm_flipEquiv]
    exact mem_ball_zero_iff.1 hz
  · intro hy
    refine ⟨flipEquiv y, ?_, by rw [runChart_flipEquiv_apply, flipEquiv_flipEquiv]⟩
    rw [mem_ball_zero_iff, norm_flipEquiv]
    exact mem_ball_zero_iff.1 hy

/-- Transport of the bottom data of a loop to the flipped stack. -/
theorem flip_bottom_data {m N : ℕ} {Q R : ℕ → Fin 2 → ℝ} {D F : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 (polygonSet (stackPolygon m P w 0)) D) (hgap : ![δ, 0] ∉ D)
    (hF : IsPLBallFilling 2 (polygonSet (stackPolygon N (fun j => flipEquiv (Q j))
      (fun j => flipEquiv (R j)) 0)) F) :
    IsPLBallFilling 2 (polygonSet (stackPolygon m (fun j => flipEquiv (P j))
      (fun j => flipEquiv (w j)) 0)) (runChart flipEquiv 0 '' D) ∧
    ![δ, 0] ∉ runChart flipEquiv 0 '' D ∧
    IsPLBallFilling 2 (polygonSet (stackPolygon N Q R 0)) (runChart flipEquiv 0 '' F) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [polygonSet_stackPolygon_map]; exact hD.image _
  · rintro ⟨y, hy, hye⟩
    rw [runChart_flipEquiv_apply] at hye
    have : y = ![δ, 0] := by rw [← flipEquiv_flipEquiv y, hye, flipEquiv_gap]
    exact hgap (this ▸ hy)
  · have := hF.image (runChart flipEquiv 0)
    rwa [polygonSet_stackPolygon_map, image_runChart_flipEquiv_image] at this

/-- Transport of the walled filling back from the flipped stack. -/
theorem flip_sdiff_ball_eq {D F : Set (Fin 2 → ℝ)}
    (h : runChart flipEquiv 0 '' D \ ball (0 : Fin 2 → ℝ) δ = runChart flipEquiv 0 '' F) :
    D \ ball (0 : Fin 2 → ℝ) δ = F := by
  have := congrArg (runChart flipEquiv 0 '' ·) h
  rwa [image_sdiff (runChart flipEquiv 0).injective, image_runChart_flipEquiv_image,
    image_runChart_flipEquiv_ball, image_runChart_flipEquiv_image] at this

/-- **The bottom side of a loop entering from below and leaving above**
(`exists_loopFlipWalledStack_filling`): the flip of `IsLoopWallBox.bottom`. The filling of the
flipped-back walled polygon is the filling of the loop minus the open box, and the flip of the
filling lies on the left of the flipped box cut. -/
theorem IsLoopWallBox.bottom_flip
    (h : IsLoopWallBox n k (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) δ 0)
    (hδ : 0 < δ) (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    {D F : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D)
    (hgap : ![δ, 0] ∉ D)
    (hF : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 4)
      (fun j => flipEquiv (wallBase (fun j => flipEquiv (P j)) k δ j))
      (fun j => flipEquiv (wallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n j))
      0)) F) :
    IsBoxLeft (runChart flipEquiv 0 '' D)
        (stackVertex (wallBase (fun j => flipEquiv (P j)) k δ)
          (wallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n) 0 k)
        (stackVertex (wallBase (fun j => flipEquiv (P j)) k δ)
          (wallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n) 0 (k + 3)) δ ∧
      D \ ball (0 : Fin 2 → ℝ) δ = F := by
  obtain ⟨hD', hgap', hF'⟩ := flip_bottom_data hD hgap hF
  obtain ⟨hL, he⟩ := h.bottom hδ (by rw [hPk, map_zero]) (by rw [hPn, map_zero])
    (hM.map_stackPolygon flipEquiv) hD' hgap' hF'
  exact ⟨hL, flip_sdiff_ball_eq he⟩

/-- **The bottom side of a loop with both edges pointing down**
(`exists_loopFlipTopWalledStack_filling`): the flip of `IsLoopTopWallBox.bottom`. -/
theorem IsLoopTopWallBox.bottom_flip
    (h : IsLoopTopWallBox n k (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) δ 0)
    (hδ : 0 < δ) (hPk : P k = 0) (hPn : P (n - 1) = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    {D F : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D)
    (hgap : ![δ, 0] ∉ D)
    (hF : IsPLBallFilling 2 (polygonSet (stackPolygon (k + 2)
      (fun j => flipEquiv (topWallBase (fun j => flipEquiv (P j)) k δ j))
      (fun j => flipEquiv
        (topWallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n j)) 0)) F) :
    openSegment ℝ
        (stackVertex (topWallBase (fun j => flipEquiv (P j)) k δ)
          (topWallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n) 0 k)
        (stackVertex (topWallBase (fun j => flipEquiv (P j)) k δ)
          (topWallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n) 0 (k + 1)) ⊆
        interior (runChart flipEquiv 0 '' D) ∧
      sphere (0 : Fin 2 → ℝ) δ \ segment ℝ
        (stackVertex (topWallBase (fun j => flipEquiv (P j)) k δ)
          (topWallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n) 0 k)
        (stackVertex (topWallBase (fun j => flipEquiv (P j)) k δ)
          (topWallDir (fun j => flipEquiv (P j)) (fun j => flipEquiv (w j)) k n) 0 (k + 1)) ⊆
        (runChart flipEquiv 0 '' D)ᶜ ∧
      D \ ball (0 : Fin 2 → ℝ) δ = F := by
  obtain ⟨hD', hgap', hF'⟩ := flip_bottom_data hD hgap hF
  obtain ⟨hL, hR, he⟩ := h.bottom hδ (by rw [hPk, map_zero]) (by rw [hPn, map_zero])
    (hM.map_stackPolygon flipEquiv) hD' hgap' hF'
  exact ⟨hL, hR, flip_sdiff_ball_eq he⟩

end FlipBottom

/-! ### The loops of the normal form -/

section Rotate

/-- A steep vector points up or down. -/
theorem steep_up_or_down {y : Fin 2 → ℝ} (h : 4 * |y 0| ≤ |y 1|) :
    4 * |y 0| ≤ y 1 ∨ 4 * |y 0| ≤ -y 1 := by
  rcases abs_cases (y 1) with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact Or.inl (h1 ▸ h)
  · exact Or.inr (h1 ▸ h)

/-- **One loop of the normal form, rotated to the front.** In the setting of
`StackPinchThinFillingNormal`, rotate the indices by `α m` so that the loop `m` occupies the
vertices `0, …, k - 1`, `k = β m + 1 - α m`. The rotated stack is planar with simple polygons on
`(0, b]`, its vertices `k` and `n - 1` next to the loop sit at the origin, its merged polygon
`0, …, k` at the bottom is the loop polygon `stackLoop P w 0 0 (α m) (β m)`, its two edges at the
origin are those of the loop, and its velocities are those of the stack. These are the hypotheses
of the walled stacks of the loop (`exists_loopWallBox`, `exists_loopTopWallBox` and their flips,
`exists_loopFlipWalledStack_filling`, `exists_loopFlipTopWalledStack_filling`). -/
theorem loopRotate_facts {n : ℕ} {P w : ℕ → Fin 2 → ℝ} {b : ℝ} {r : ℕ} {α β : ℕ → ℕ}
    (hpl : IsStackPlanar n P w) (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hq : P (n - 1) = 0) (hαβ : ∀ m < r, α m ≤ β m ∧ β m + 1 < n)
    (hsep : ∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m')
    (hoff : ∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1)
    {m : ℕ} (hm : m < r) :
    β m + 1 - α m < n ∧
    IsStackPlanar n (fun i => P ((i + α m) % n)) (fun i => w ((i + α m) % n)) ∧
    (∀ t ∈ Ioc 0 b, IsSimplePolygon
      (stackPolygon n (fun i => P ((i + α m) % n)) (fun i => w ((i + α m) % n)) t)) ∧
    P ((β m + 1 - α m + α m) % n) = 0 ∧ P ((n - 1 + α m) % n) = 0 ∧
    stackPolygon (β m + 1 - α m + 1) (fun i => P ((i + α m) % n))
      (fun i => w ((i + α m) % n)) 0 = stackLoop P w 0 0 (α m) (β m) ∧
    P ((β m + 1 - α m - 1 + α m) % n) = P (β m) ∧ P ((0 + α m) % n) = P (α m) ∧
    (∀ i < n, 4 * ‖w ((i + α m) % n)‖ ≤ 1) := by
  obtain ⟨hab, hbn⟩ := hαβ m hm
  have hn : 0 < n := by omega
  have hfree : ∀ i < n, (∀ m' < r, ¬ (α m' ≤ i ∧ i ≤ β m')) → P i = 0 := fun i hi h =>
    not_not.1 fun h' => by
      obtain ⟨m', hm', h1⟩ := (hoff i hi).1 h'
      exact h m' hm' h1
  refine ⟨by omega, hpl.rotate (α m), fun t ht => ?_, ?_, ?_, ?_, ?_, ?_,
    fun i _ => hw _ (Nat.mod_lt _ hn)⟩
  · rw [stackPolygon_rotate]
    exact (hsimple t ht).of_isRotated ⟨α m, rfl⟩
  · rw [show β m + 1 - α m + α m = β m + 1 by omega, Nat.mod_eq_of_lt hbn]
    refine hfree _ hbn fun m' hm' ⟨h1, h2⟩ => ?_
    rcases lt_trichotomy m m' with h | rfl | h
    · have := hsep m hm m' hm' h; omega
    · omega
    · have := hsep m' hm' m hm h; omega
  · rcases Nat.eq_zero_or_pos (α m) with h0 | h0
    · rw [h0, add_zero, Nat.mod_eq_of_lt (by omega)]
      exact hq
    · rw [show n - 1 + α m = (α m - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      refine hfree _ (by omega) fun m' hm' ⟨h1, h2⟩ => ?_
      rcases lt_trichotomy m m' with h | rfl | h
      · have := hsep m hm m' hm' h; omega
      · omega
      · have := hsep m' hm' m hm h; omega
  · have hq' : stackVertex P w 0 (β m + 1) = 0 := by
      have h0 : P (β m + 1) = 0 := by
        refine hfree _ hbn fun m' hm' ⟨h1, h2⟩ => ?_
        rcases lt_trichotomy m m' with h | rfl | h
        · have := hsep m hm m' hm' h; omega
        · omega
        · have := hsep m' hm' m hm h; omega
      simp [stackVertex, h0]
    rw [stackLoop_eq_map_range P w 0 0 hab hq', stackPolygon,
      show β m + 1 - α m + 1 = β m + 2 - α m by omega]
    refine List.map_congr_left fun j hj => ?_
    have hj := List.mem_range.1 hj
    simp only [stackVertex]
    rw [show j + α m = α m + j by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [show β m + 1 - α m - 1 + α m = β m by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [zero_add, Nat.mod_eq_of_lt (by omega)]

end Rotate

end FCT.Geometry
