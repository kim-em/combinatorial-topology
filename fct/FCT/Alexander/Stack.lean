module

public import FCT.Alexander.PolygonExtend
public import FCT.Alexander.StandardDisk
public import FCT.Alexander.PlanarJordan
public import TauCeti.Topology.PL.LocalInverse
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Stacks of polygons are PL balls

The base case of the height induction of the native Alexander theorem (PLAN §5.2 W3, step 10)
follows Hatcher (*Notes on basic 3-manifold topology*, Lemma 1.2): between two levels with no
critical point a sphere bounds a product region. In the PL setting the region between two
levels with no vertex height is a **stack**: at height `t` the slice is a simple polygon whose
vertices `pᵢ + t • wᵢ` move affinely in `t` (the crossing points of the edges of the
triangulation), and consecutive vertices span planar trapezoids (the pieces of the triangles).
This file proves that a stack, capped by the planar disks at its two ends, is a PL 2-sphere
bounding a PL ball (`exists_stack_filling`).

* **Edges of range polygons** (`cycleEdges_map_range`, `polygonSet_map_range`): the polygon through
  `f 0, …, f (n - 1)` has the edges `(f i, f (cycSucc n i))`.
* **Staircase edges** (`image_stairEdge`). The planar trapezoid between the edges
  `[P + a • W, P' + a • W']` and `[P + b • W, P' + b • W']` (with `P' - P`, `W' - W` parallel) is
  swept, level by level, by the map `s ↦ lineMap _ _ s + (t - a) • W + min (t - a) ((b - a) s) •
  (W' - W)`: a staircase, affine on the two triangles of the trapezoid, carries the bottom edge
  onto the level-`t` edge.
* **Contractions** (`bijective_add_of_norm_le`): `y ↦ y + g y` is bijective when `g` is a
  contraction; with invariance of domain (Tau Ceti) and the local inverse theorem for PL maps
  (Tau Ceti `IsPLWithinAt.of_local_left_inverse`) a PL bijection of `ℝⁿ` built this way is an
  ambient bi-PL automorphism (`PLAuto.ofContinuousBijective`).
* **The thin stack** (`exists_stack_filling_thin`). Extend the staircase functions `Sₖ` (vertex
  values `1` on the vertices `≥ k`, `0` below, affine on edges) from the bottom polygon to the
  plane (`IsSimplePolygon.exists_isPLOn_extend`) and put
  `G t y = y + (t - a) • w₀ + ∑ₖ min (t - a) ((b - a) Sₖ y) • (wₖ - wₖ₋₁)`. On each bottom edge this
  is the staircase of the trapezoid above it, so `G t` carries the bottom polygon onto the
  level-`t` polygon. For `b - a` small, `G t - id` is a contraction, so
  `(t, y) ↦ (t, G t y)` is an ambient bi-PL automorphism of `ℝ³`; it carries the prism over the
  bottom disk onto a ball with the stack sphere as its frontier (the end disks by planar Jordan
  uniqueness, `IsPLBallFilling.eq_of_frontier_eq`).
* **The stack lemma** (`exists_stack_filling`): stacks over any interval, by compactness and gluing
  thin stacks along their level disks (`IsPLBallFilling.union`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

/-! ### Edges of a polygon listed along a range -/

section RangeEdges

variable {E : Type*}

/-- The cyclic successor of `i` in `0, …, n - 1`. -/
def cycSucc (n i : ℕ) : ℕ := if i + 1 < n then i + 1 else 0

theorem cycSucc_lt {n i : ℕ} (hn : n ≠ 0) : cycSucc n i < n := by
  unfold cycSucc; split_ifs with h
  · exact h
  · exact Nat.pos_of_ne_zero hn

theorem pathEdges_map_range (g : ℕ → E) : ∀ k : ℕ,
    pathEdges ((List.range (k + 1)).map g) = (List.range k).map fun i => (g i, g (i + 1))
  | 0 => by simp
  | k + 1 => by
    have e1 : (List.range (k + 2)).map g = (List.range k).map g ++ g k :: [g (k + 1)] := by
      simp [List.range_succ]
    have e2 : (List.range (k + 1)).map g = (List.range k).map g ++ [g k] := by
      simp [List.range_succ]
    rw [e1, pathEdges_append_cons, ← e2, pathEdges_map_range g k, List.range_succ (n := k),
      List.map_append]
    simp

theorem cycleEdges_map_range (f : ℕ → E) {n : ℕ} (hn : n ≠ 0) :
    cycleEdges ((List.range n).map f) = (List.range n).map fun i => (f i, f (cycSucc n i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let g : ℕ → E := fun i => if i < m + 1 then f i else f 0
  have hL : (List.range (m + 1)).map f = f 0 :: (List.range m).map (f ∘ Nat.succ) := by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  have hg : (List.range (m + 2)).map g = (List.range (m + 1)).map f ++ [f 0] := by
    rw [List.range_succ (n := m + 1), List.map_append]
    congr 1
    · exact List.map_congr_left fun i hi => by
        have hi' := List.mem_range.1 hi
        simp only [g, hi', ↓reduceIte]
    · simp [g]
  rw [hL, cycleEdges_cons, ← List.cons_append, ← hL, ← hg, pathEdges_map_range g (m + 1)]
  refine List.map_congr_left fun i hi => ?_
  have hi := List.mem_range.1 hi
  simp only [g, cycSucc, hi, ↓reduceIte]
  split_ifs <;> rfl

theorem mem_cycleEdges_map_range {f : ℕ → E} {n : ℕ} (hn : n ≠ 0) {e : E × E} :
    e ∈ cycleEdges ((List.range n).map f) ↔ ∃ i < n, e = (f i, f (cycSucc n i)) := by
  rw [cycleEdges_map_range f hn, List.mem_map]
  simp only [List.mem_range]
  exact ⟨fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩, fun ⟨i, hi, he⟩ => ⟨i, hi, he.symm⟩⟩

theorem polygonSet_map_range [AddCommGroup E] [Module ℝ E] (f : ℕ → E) {n : ℕ} (hn : n ≠ 0) :
    polygonSet ((List.range n).map f) = ⋃ i ∈ Finset.range n, segment ℝ (f i) (f (cycSucc n i)) := by
  have hne : (List.range n).map f ≠ [] := by simpa using hn
  ext x
  rw [mem_polygonSet_iff hne]
  simp only [mem_cycleEdges_map_range hn, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨e, ⟨i, hi, rfl⟩, hx⟩; exact ⟨i, hi, hx⟩
  · rintro ⟨i, hi, hx⟩; exact ⟨_, ⟨i, hi, rfl⟩, hx⟩

end RangeEdges

/-! ### Staircase edges -/

section Staircase

/-- A continuous function `[0, 1] → ℝ` from `0` to `C` with values between `0` and `C` takes all
of them. -/
theorem image_Icc_eq_uIcc {f : ℝ → ℝ} (hf : Continuous f) (h0 : f 0 = 0) {C : ℝ} (h1 : f 1 = C)
    (hmaps : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ uIcc 0 C) : f '' Icc 0 1 = uIcc 0 C := by
  refine Subset.antisymm (fun _ ⟨s, hs, e⟩ => e ▸ hmaps s hs) ?_
  have := intermediate_value_uIcc (a := (0 : ℝ)) (b := 1) hf.continuousOn
  rwa [h0, h1, uIcc_of_le zero_le_one] at this

/-- The one-dimensional staircase: `s ↦ s A + (B - A) min τ s` sweeps `[0, 1]` onto the same
interval as `θ ↦ θ (A + τ (B - A))`, when `A` and `B` have the same sign. -/
theorem stair_image {A B τ : ℝ} (hAB : 0 < A * B) (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (fun s : ℝ => s * A + (B - A) * min τ s) '' Icc 0 1 =
      (fun θ : ℝ => θ * (A + τ * (B - A))) '' Icc 0 1 := by
  have hmin1 : min τ 1 = τ := min_eq_left hτ.2
  rw [image_Icc_eq_uIcc (C := A + τ * (B - A)) (by fun_prop) (by simp [min_eq_right hτ.1])
      (by simp only [one_mul, hmin1]; ring) ?_,
    image_Icc_eq_uIcc (C := A + τ * (B - A)) (by fun_prop) (by simp) (by simp) ?_]
  · intro θ hθ
    rcases le_total 0 (A + τ * (B - A)) with hC | hC
    · rw [uIcc_of_le hC]; exact ⟨mul_nonneg hθ.1 hC, by nlinarith [hθ.1, hθ.2]⟩
    · rw [uIcc_of_ge hC]; exact ⟨by nlinarith [hθ.1, hθ.2], mul_nonpos_of_nonneg_of_nonpos hθ.1 hC⟩
  · intro s hs
    obtain ⟨hs0, hs1⟩ := hs
    obtain ⟨hτ0, hτ1⟩ := hτ
    rcases lt_or_gt_of_ne (show A ≠ 0 by rintro rfl; simp at hAB) with hA | hA
    · have hB : B < 0 := by nlinarith
      have hC : A + τ * (B - A) ≤ 0 := by nlinarith
      rw [uIcc_of_ge hC]
      rcases min_cases τ s with ⟨hm, h⟩ | ⟨hm, h⟩ <;> rw [hm] <;> constructor <;> nlinarith
    · have hB : 0 < B := by nlinarith
      have hC : 0 ≤ A + τ * (B - A) := by nlinarith
      rw [uIcc_of_le hC]
      rcases min_cases τ s with ⟨hm, h⟩ | ⟨hm, h⟩ <;> rw [hm] <;> constructor <;> nlinarith

/-- **A staircase sweeps a planar trapezoid.** Let `P' - P = α • u` and `W' - W = β • u`, so that
the edges `[P + t • W, P' + t • W']` span a planar trapezoid, nondegenerate at `t = a` and `t = b`
with the same orientation. For `t ∈ [a, b]`, the staircase map (affine on the two triangles of the
trapezoid cut by its diagonal from `P + a • W` to `P' + b • W'`) carries the bottom edge onto the
level-`t` edge. -/
theorem image_stairEdge {E : Type*} [AddCommGroup E] [Module ℝ E] {P P' W W' u : E}
    {α β a b t : ℝ} (hP : P' - P = α • u) (hW : W' - W = β • u) (hab : a < b) (ht : t ∈ Icc a b)
    (hsign : 0 < (α + β * a) * (α + β * b)) :
    (fun s : ℝ => AffineMap.lineMap (P + a • W) (P' + a • W') s + (t - a) • W +
      min (t - a) ((b - a) * s) • (W' - W)) '' Icc 0 1 = segment ℝ (P + t • W) (P' + t • W') := by
  obtain ⟨τ, hτdef⟩ : ∃ τ, τ = (t - a) / (b - a) := ⟨_, rfl⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have hτ' : (b - a) * τ = t - a := by rw [hτdef]; exact mul_div_cancel₀ _ hba.ne'
  have hτ : τ ∈ Icc (0 : ℝ) 1 := hτdef ▸
    ⟨div_nonneg (by linarith [ht.1]) hba.le, (div_le_one hba).2 (by linarith [ht.2])⟩
  have key (s : ℝ) : AffineMap.lineMap (P + a • W) (P' + a • W') s + (t - a) • W +
      min (t - a) ((b - a) * s) • (W' - W) =
      (P + t • W) + (s * (α + β * a) + ((α + β * b) - (α + β * a)) * min τ s) • u := by
    have hmin : min (t - a) ((b - a) * s) = (b - a) * min τ s := by
      rw [mul_min_of_nonneg _ _ hba.le, hτ']
    have hd : P' + a • W' - (P + a • W) = (α + β * a) • u := by
      rw [show P' + a • W' - (P + a • W) = (P' - P) + a • (W' - W) by module, hP, hW]
      module
    rw [AffineMap.lineMap_apply_module', hmin, show P' + a • W' = (P' + a • W' - (P + a • W)) +
      (P + a • W) by abel, add_sub_cancel_right, hd, hW]
    module
  have hC : α + β * a + τ * ((α + β * b) - (α + β * a)) = α + β * t := by
    have : τ * ((α + β * b) - (α + β * a)) = β * ((b - a) * τ) := by ring
    rw [this, hτ']; ring
  have hseg : segment ℝ (P + t • W) (P' + t • W') =
      (fun r : ℝ => (P + t • W) + r • u) ''
        ((fun θ : ℝ => θ * (α + β * a + τ * ((α + β * b) - (α + β * a)))) '' Icc 0 1) := by
    rw [segment_eq_image', image_image]
    refine image_congr fun θ _ => ?_
    have : P' + t • W' - (P + t • W) = (α + β * t) • u := by
      rw [show P' + t • W' - (P + t • W) = (P' - P) + t • (W' - W) by module, hP, hW]
      module
    rw [this, hC, smul_smul]
  rw [hseg, ← stair_image hsign hτ, image_image]
  exact image_congr fun s _ => key s

end Staircase

/-! ### Ambient automorphisms from contractions -/

section Contraction

/-- **Perturbations of the identity by a contraction are bijective.** -/
theorem bijective_add_of_norm_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {g : E → E} {c : ℝ} (hc : c < 1) (hg : ∀ y y', ‖g y - g y'‖ ≤ c * ‖y - y'‖) :
    Function.Bijective fun y => y + g y := by
  constructor
  · intro y y' h
    simp only at h
    have h1 : y - y' = g y' - g y := by rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
    have h2 : ‖y - y'‖ ≤ c * ‖y - y'‖ :=
      calc ‖y - y'‖ = ‖g y - g y'‖ := by rw [h1, norm_sub_rev]
        _ ≤ _ := hg y y'
    have h3 : ‖y - y'‖ = 0 := by nlinarith [norm_nonneg (y - y')]
    exact sub_eq_zero.1 (norm_eq_zero.1 h3)
  · intro z
    let K : NNReal := ⟨max c 0, le_max_right _ _⟩
    have hK : K < 1 := by
      change max c 0 < 1
      exact max_lt hc one_pos
    have hT : ContractingWith K fun y => z - g y := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
      rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev (g y')]
      exact (hg y y').trans (mul_le_mul_of_nonneg_right (le_max_left c 0) (norm_nonneg (y - y')))
    refine ⟨ContractingWith.fixedPoint _ hT, ?_⟩
    have := ContractingWith.fixedPoint_isFixedPt (f := fun y => z - g y) hT
    change z - g _ = _ at this
    change _ + _ = z
    calc _ = (z - g (ContractingWith.fixedPoint _ hT)) + g (ContractingWith.fixedPoint _ hT) := by
          rw [this]
      _ = z := sub_add_cancel _ _

variable {n : ℕ}

/-- A continuous bijection of `ℝⁿ` is a homeomorphism (invariance of domain). -/
noncomputable def homeomorphOfContinuousBijective (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : Continuous f) (hb : Function.Bijective f) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
  (Equiv.ofBijective f hb).toHomeomorphOfContinuousOpen hf fun _ hU =>
    hU.image_of_continuousOn_of_injOn (E := Fin n → ℝ) (F := Fin n → ℝ) hf.continuousOn
      hb.1.injOn rfl

@[simp]
theorem coe_homeomorphOfContinuousBijective (f : (Fin n → ℝ) → (Fin n → ℝ)) (hf : Continuous f)
    (hb : Function.Bijective f) : ⇑(homeomorphOfContinuousBijective f hf hb) = f := rfl

/-- **A PL bijection of `ℝⁿ` is an ambient bi-PL automorphism**: invariance of domain makes it a
homeomorphism, and the local inverse theorem for PL maps makes the inverse PL. -/
noncomputable def PLAuto.ofContinuousBijective (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : TauCeti.IsPLOn f univ) (hb : Function.Bijective f) : PLAuto (Fin n → ℝ) :=
  let e := homeomorphOfContinuousBijective f (continuousOn_univ.1 hf.continuousOn) hb
  { toEquiv := e.toEquiv
    isPLOn := hf
    isPLOn_symm := TauCeti.isPLOn_iff_forall_isPLWithinAt.2 fun z _ =>
      TauCeti.IsPLWithinAt.of_local_left_inverse (f := f) (g := e.symm)
        TauCeti.isConvexPolyhedron_univ (hf.isPLWithinAt (mem_univ _))
        e.symm.continuous.continuousWithinAt (mem_univ z)
        (Eventually.of_forall fun y => ⟨mem_univ _, e.apply_symm_apply y⟩)
        (Eventually.of_forall fun x => e.symm_apply_apply x) }

@[simp]
theorem PLAuto.ofContinuousBijective_apply (f : (Fin n → ℝ) → (Fin n → ℝ))
    (hf : TauCeti.IsPLOn f univ) (hb : Function.Bijective f) (x : Fin n → ℝ) :
    PLAuto.ofContinuousBijective f hf hb x = f x := rfl

end Contraction

/-! ### Sums of PL functions and level-preserving maps -/

section Level

theorem isPLOn_finset_sum {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {t : Set E} (h : ∀ i ∈ s, TauCeti.IsPLOn (f i) t) :
    TauCeti.IsPLOn (fun x => ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPLOn_const 0 t
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

variable {k : ℕ}

/-- The image of a prism under a level-preserving map `(t, y) ↦ (t, G t y)`. -/
theorem image_levelwise_prism (G : ℝ → (Fin k → ℝ) → (Fin k → ℝ)) (I : Set ℝ)
    (X : Set (Fin k → ℝ)) :
    (fun x : Fin (k + 1) → ℝ => (Fin.cons (x 0) (G (x 0) (Fin.tail x)) : Fin (k + 1) → ℝ)) ''
        prism I X = {x : Fin (k + 1) → ℝ | x 0 ∈ I ∧ Fin.tail x ∈ G (x 0) '' X} := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy0, hy⟩, rfl⟩
    simp only [mem_ofPred_eq, Fin.cons_zero]
    exact ⟨hy0, _, hy, rfl⟩
  · rintro ⟨hx0, z, hz, hzx⟩
    refine ⟨Fin.cons (x 0) z, ⟨by simpa using hx0, by simpa using hz⟩, ?_⟩
    simp only [Fin.cons_zero, Fin.tail_cons, hzx, Fin.cons_self_tail]

/-- **The prism over a filling is a filling**, with frontier its two ends and its lateral wall. -/
theorem IsPLBallFilling.prism_Icc {C D : Set (Fin k → ℝ)} (hD : IsPLBallFilling k C D) {a b : ℝ}
    (hab : a < b) :
    IsPLBallFilling (k + 1)
      (FCT.Geometry.prism {a} D ∪ FCT.Geometry.prism (Icc a b) C ∪ FCT.Geometry.prism {b} D)
      (FCT.Geometry.prism (Icc a b) D) := by
  obtain ⟨hfr, Φ, -⟩ := hD
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have hc : 0 < 2 / (b - a) := div_pos two_pos (sub_pos.2 hab)
  have h1 : 2 / (b - a) * a + -((a + b) / (b - a)) = -1 := by field_simp; ring
  have h2 : 2 / (b - a) * b + -((a + b) / (b - a)) = 1 := by field_simp; ring
  let χ : PLHomeo (FCT.Geometry.prism (Icc a b) D) (closedDisk (k + 1)) :=
    (Φ.prism (Icc a b)).trans ((PLHomeo.prismIcc hc (-((a + b) / (b - a))) a b (closedDisk k)).trans
      (PLHomeo.ofEq (by rw [h1, h2, closedDisk_succ_eq_prism])))
  have hDc : IsClosed D := (Φ.isCompact (isCompact_closedDisk k)).isClosed
  have hCD : C ⊆ D := hfr ▸ hDc.frontier_subset
  have e : frontier (FCT.Geometry.prism (Icc a b) D) =
      FCT.Geometry.prism {a} D ∪ FCT.Geometry.prism (Icc a b) C ∪ FCT.Geometry.prism {b} D := by
    ext x
    rw [mem_frontier_prism_of_isClosed isClosed_Icc hDc, frontier_Icc hab.le, hfr]
    simp only [mem_union, mem_prism, mem_insert_iff, mem_singleton_iff, mem_Icc]
    constructor
    · rintro ⟨⟨h0, hx⟩, h | h | h⟩
      · exact Or.inl (Or.inr ⟨h0, h⟩)
      · exact Or.inl (Or.inl ⟨h, hx⟩)
      · exact Or.inr ⟨h, hx⟩
    · rintro ((⟨h, hx⟩ | ⟨h0, hx⟩) | ⟨h, hx⟩)
      · exact ⟨⟨⟨h.ge, h ▸ hab.le⟩, hx⟩, Or.inr (Or.inl h)⟩
      · exact ⟨⟨h0, hCD hx⟩, Or.inl hx⟩
      · exact ⟨⟨⟨h ▸ hab.le, h.le⟩, hx⟩, Or.inr (Or.inr h)⟩
  rw [← e]
  exact χ.isPLBallFilling_frontier

end Level

/-! ### Stacks -/

section Stack

/-- Vertex `i` of a stack at height `t`: `pᵢ + t • wᵢ`. -/
def stackVertex (p w : ℕ → Fin 2 → ℝ) (t : ℝ) (i : ℕ) : Fin 2 → ℝ := p i + t • w i

/-- The **polygon of a stack** at height `t`: the vertex cycle `stackVertex p w t 0, …,
stackVertex p w t (n - 1)` in `ℝ²`. -/
def stackPolygon (n : ℕ) (p w : ℕ → Fin 2 → ℝ) (t : ℝ) : List (Fin 2 → ℝ) :=
  (List.range n).map (stackVertex p w t)

/-- The **side of a stack** over `[a, b]`: the union of the level-`t` polygons, placed at height
`t` in `ℝ³`. -/
def stackSide (n : ℕ) (p w : ℕ → Fin 2 → ℝ) (a b : ℝ) : Set (Fin 3 → ℝ) :=
  {x | x 0 ∈ Icc a b ∧ Fin.tail x ∈ polygonSet (stackPolygon n p w (x 0))}

/-- A stack is **planar** when consecutive vertices span planar trapezoids: `pⱼ - pᵢ` and
`wⱼ - wᵢ` are parallel for consecutive `i`, `j`. This holds for the crossing points of two edges
of a triangle with a common vertex. -/
def IsStackPlanar (n : ℕ) (p w : ℕ → Fin 2 → ℝ) : Prop :=
  ∀ i < n, ∃ u : Fin 2 → ℝ, ∃ α β : ℝ,
    p (cycSucc n i) - p i = α • u ∧ w (cycSucc n i) - w i = β • u

/-- The **capped stack**: the side of the stack over `[a, b]` with the planar disks `Da`, `Db`
at its two ends. -/
def stackSphere (n : ℕ) (p w : ℕ → Fin 2 → ℝ) (a b : ℝ) (Da Db : Set (Fin 2 → ℝ)) :
    Set (Fin 3 → ℝ) :=
  FCT.Geometry.prism {a} Da ∪ stackSide n p w a b ∪ FCT.Geometry.prism {b} Db

theorem stackVertex_sub (p w : ℕ → Fin 2 → ℝ) (t : ℝ) (i j : ℕ) :
    stackVertex p w t j - stackVertex p w t i = (p j - p i) + t • (w j - w i) := by
  simp only [stackVertex]; module

/-- The staircase sum along an edge `i → i + 1` of the bottom polygon. -/
theorem sum_stair_forward {E : Type*} [AddCommGroup E] [Module ℝ E] (w : ℕ → E) {n i : ℕ}
    (hi : i + 1 < n) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (s : ℝ) :
    ∑ k ∈ Finset.range (n - 1), min x (y * AffineMap.lineMap (if k + 1 ≤ i then (1 : ℝ) else 0)
      (if k + 1 ≤ i + 1 then (1 : ℝ) else 0) s) • (w (k + 1) - w k) =
      x • (w i - w 0) + min x (y * s) • (w (i + 1) - w i) := by
  have hT : ∀ k, min x (y * AffineMap.lineMap (if k + 1 ≤ i then (1 : ℝ) else 0)
      (if k + 1 ≤ i + 1 then (1 : ℝ) else 0) s) • (w (k + 1) - w k) =
      if k < i then x • (w (k + 1) - w k) else
        if k = i then min x (y * s) • (w (i + 1) - w i) else 0 := by
    intro k
    rcases lt_trichotomy k i with h | rfl | h
    · simp [show k + 1 ≤ i by omega, show k + 1 ≤ i + 1 by omega, h, min_eq_left hxy]
    · simp [AffineMap.lineMap_apply_ring']
    · simp [show ¬k + 1 ≤ i by omega, show ¬k + 1 ≤ i + 1 by omega, show ¬k < i by omega,
        h.ne', min_eq_right hx]
  have hlow : ∀ k ∈ Finset.range i, (if k < i then x • (w (k + 1) - w k) else
      if k = i then min x (y * s) • (w (i + 1) - w i) else 0) = x • (w (k + 1) - w k) :=
    fun k hk => by simp [Finset.mem_range.1 hk]
  rw [Finset.sum_congr rfl fun k _ => hT k,
    ← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ n - 1 by omega), Finset.sum_range_succ,
    Finset.sum_eq_zero (s := Finset.Ico (i + 1) (n - 1)) fun k hk => by
      have := (Finset.mem_Ico.1 hk).1
      simp [show ¬k < i by omega, show k ≠ i by omega],
    Finset.sum_congr rfl hlow, ← Finset.smul_sum, Finset.sum_range_sub]
  simp

/-- **Thin stacks are PL balls.** If the bottom polygon of a planar stack is simple, then for all
`b` slightly above `a` the stack over `[a, b]`, capped by the planar fillings of its end polygons,
bounds a PL ball. The ball is the image of the prism over the bottom disk under the
level-preserving staircase automorphism `(t, y) ↦ (t, G t y)`. -/
theorem exists_stack_filling_thin {n : ℕ} {p w : ℕ → Fin 2 → ℝ} {a : ℝ}
    (hsimple : IsSimplePolygon (stackPolygon n p w a)) (hplanar : IsStackPlanar n p w) :
    ∃ δ > 0, ∀ b, a < b → b ≤ a + δ → ∀ Da Db : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackPolygon n p w a)) Da →
      IsPLBallFilling 2 (polygonSet (stackPolygon n p w b)) Db →
      ∃ B, IsPLBallFilling 3 (stackSphere n p w a b Da Db) B := by
  classical
  have hn3 : 3 ≤ n := by simpa [stackPolygon] using hsimple.three_le_length
  have hn : n ≠ 0 := by omega
  have hinj : ∀ i < n, ∀ j < n, stackVertex p w a i = stackVertex p w a j → i = j :=
    fun i hi j hj h =>
      List.inj_on_of_nodup_map hsimple.nodup (List.mem_range.2 hi) (List.mem_range.2 hj) h
  have hedge : ∀ i < n, (stackVertex p w a i, stackVertex p w a (cycSucc n i)) ∈
      cycleEdges (stackPolygon n p w a) := fun i hi => (mem_cycleEdges_map_range hn).2 ⟨i, hi, rfl⟩
  -- the staircase functions
  let c : ℕ → (Fin 2 → ℝ) → ℝ := fun k y =>
    if ∃ j < n, k ≤ j ∧ y = stackVertex p w a j then 1 else 0
  have hc : ∀ k, ∀ j < n, c k (stackVertex p w a j) = if k ≤ j then 1 else 0 := by
    intro k j hj
    simp only [c]
    split_ifs with h1 h2 h2
    · rfl
    · obtain ⟨j', hj', hkj', he⟩ := h1
      exact absurd (hinj j hj j' hj' he ▸ hkj') h2
    · exact absurd ⟨j, hj, h2, rfl⟩ h1
    · rfl
  choose S hSpl hSlip hSval using fun k => hsimple.exists_isPLOn_extend (c k)
  choose L hL using hSlip
  have hScont : ∀ k, Continuous (S k) := fun k => continuousOn_univ.1 (hSpl k).continuousOn
  set c₀ : ℝ := ∑ k ∈ Finset.range (n - 1), (L (k + 1) : ℝ) * ‖w (k + 1) - w k‖ with hc₀
  have hc₀0 : 0 ≤ c₀ := Finset.sum_nonneg fun k _ => mul_nonneg (L (k + 1)).2 (norm_nonneg _)
  choose! u α β hu using hplanar
  -- the bottom edges are nondegenerate
  have hA : ∀ i < n, α i + β i * a ≠ 0 := by
    intro i hi h0
    apply hsimple.fst_ne_snd (hedge i hi)
    have : stackVertex p w a (cycSucc n i) - stackVertex p w a i = (α i + β i * a) • u i := by
      rw [stackVertex_sub, (hu i hi).1, (hu i hi).2]
      module
    rw [h0, zero_smul, sub_eq_zero] at this
    exact this.symm
  -- the thickness
  obtain ⟨δ, ⟨hδc, hδA⟩, hδ0⟩ : ∃ δ : ℝ, (δ * c₀ < 1 ∧
      ∀ i ∈ Finset.range n, δ * (|β i| + 1) < |α i + β i * a|) ∧ 0 < δ := by
    have ht : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * c₀ < 1 := by
      have := ht.mul_const c₀
      rw [zero_mul] at this
      exact this.eventually (eventually_lt_nhds one_pos)
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range n, δ * (|β i| + 1) < |α i + β i * a| := by
      rw [eventually_all_finset]
      intro i hi
      have := ht.mul_const (|β i| + 1)
      rw [zero_mul] at this
      exact this.eventually (eventually_lt_nhds (abs_pos.2 (hA i (Finset.mem_range.1 hi))))
    exact ((h1.and h2).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ0, fun b hab hbδ Da Db hDa hDb => ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have hsign : ∀ i < n, 0 < (α i + β i * a) * (α i + β i * b) := by
    intro i hi
    have h := hδA i (Finset.mem_range.2 hi)
    have h3 : 0 < |α i + β i * a| := abs_pos.2 (hA i hi)
    have hb' : α i + β i * b = (α i + β i * a) + β i * (b - a) := by ring
    rw [hb']
    have h1 : |β i| * (b - a) < |α i + β i * a| := by nlinarith [abs_nonneg (β i)]
    have h2 : -(|α i + β i * a| * (|β i| * (b - a))) ≤ (α i + β i * a) * (β i * (b - a)) := by
      have := neg_abs_le ((α i + β i * a) * (β i * (b - a)))
      rw [abs_mul, abs_mul, abs_of_pos hba] at this
      linarith
    nlinarith [abs_mul_abs_self (α i + β i * a), mul_pos h3 (sub_pos.2 h1)]
  -- the staircase maps
  let g : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t y => (t - a) • w 0 +
    ∑ k ∈ Finset.range (n - 1), min (t - a) ((b - a) * S (k + 1) y) • (w (k + 1) - w k)
  let G : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun t y => y + g t y
  have hgc : ∀ t y y', ‖g t y - g t y'‖ ≤ ((b - a) * c₀) * ‖y - y'‖ := by
    intro t y y'
    simp only [g, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, ← sub_smul]
    refine (norm_sum_le _ _).trans ?_
    rw [hc₀, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |min (t - a) ((b - a) * S (k + 1) y) - min (t - a) ((b - a) * S (k + 1) y')| ≤
        (b - a) * (L (k + 1) * ‖y - y'‖) := by
      refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), ← mul_sub, abs_mul, abs_of_pos hba]
      gcongr
      have := (hL (k + 1)).dist_le_mul y y'
      rwa [Real.dist_eq, dist_eq_norm] at this
    calc _ ≤ (b - a) * (L (k + 1) * ‖y - y'‖) * ‖w (k + 1) - w k‖ := by gcongr
      _ = _ := by ring
  have hc1 : (b - a) * c₀ < 1 := by nlinarith
  have hGbij : ∀ t, Function.Bijective (G t) := fun t => bijective_add_of_norm_le hc1 (hgc t)
  have hGc : ∀ t, Continuous (G t) := by
    intro t
    simp only [G, g]
    fun_prop
  -- the ambient automorphism
  let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x => Fin.cons (x 0) (G (x 0) (Fin.tail x))
  have hFpl : TauCeti.IsPLOn F univ := by
    have hS3 : ∀ k, TauCeti.IsPLOn (fun x : Fin 3 → ℝ => S k (Fin.tail x)) univ := fun k =>
      (hSpl k).comp (isPLOn_tail univ) fun _ _ => mem_univ _
    have hx0 : TauCeti.IsPLOn (fun x : Fin 3 → ℝ => x 0 - a) univ :=
      (isPLOn_apply 0 univ).sub (isPLOn_const a univ)
    have hcoord : ∀ j : Fin 2, TauCeti.IsPLOn (fun x : Fin 3 → ℝ => G (x 0) (Fin.tail x) j) univ := by
      intro j
      refine (((isPLOn_apply j.succ univ).add (hx0.const_mul (w 0 j))).add
        (isPLOn_finset_sum (Finset.range (n - 1)) fun k _ =>
          (hx0.min ((hS3 (k + 1)).const_mul (b - a))).const_mul (w (k + 1) j - w k j))).congr ?_
      intro x _
      simp only [G, g, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.sub_apply,
        Fin.tail]
      rw [← add_assoc]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    refine isPLOn_pi_fin fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [F] using isPLOn_apply 0 univ
    · simpa [F] using hcoord j
  have hFbij : Function.Bijective F := by
    constructor
    · intro x x' h
      have h0 : x 0 = x' 0 := by simpa [F] using congrFun h 0
      have ht : G (x 0) (Fin.tail x) = G (x' 0) (Fin.tail x') := by
        simpa [F] using congrArg Fin.tail h
      rw [← h0] at ht
      exact eq_of_tail_eq rfl h0.symm ((hGbij (x 0)).1 ht)
    · intro z
      obtain ⟨y, hy⟩ := (hGbij (z 0)).2 (Fin.tail z)
      refine ⟨Fin.cons (z 0) y, ?_⟩
      simp only [F, Fin.cons_zero, Fin.tail_cons, hy, Fin.cons_self_tail]
  let H := PLAuto.ofContinuousBijective F hFpl hFbij
  -- the staircase carries the bottom polygon onto the level polygons
  have hpoly : ∀ t ∈ Icc a b,
      G t '' polygonSet (stackPolygon n p w a) = polygonSet (stackPolygon n p w t) := by
    intro t ht
    rw [stackPolygon, stackPolygon, polygonSet_map_range _ hn, polygonSet_map_range _ hn,
      image_iUnion₂]
    refine iUnion₂_congr fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    obtain ⟨huP, huW⟩ := hu i hi
    have hta : 0 ≤ t - a := by linarith [ht.1]
    have htb : t - a ≤ b - a := by linarith [ht.2]
    by_cases hlast : i + 1 < n
    · have hcs : cycSucc n i = i + 1 := by simp [cycSucc, hlast]
      have he := hedge i hi
      rw [hcs] at huP huW he ⊢
      have hsg := hsign i hi
      rw [segment_eq_image_lineMap, image_image,
        show stackVertex p w t i = p i + t • w i from rfl,
        show stackVertex p w t (i + 1) = p (i + 1) + t • w (i + 1) from rfl,
        ← image_stairEdge huP huW hab ht hsg]
      refine image_congr fun s hs => ?_
      have hS : ∀ k, S (k + 1) (AffineMap.lineMap (stackVertex p w a i)
          (stackVertex p w a (i + 1)) s) = AffineMap.lineMap (if k + 1 ≤ i then (1 : ℝ) else 0)
          (if k + 1 ≤ i + 1 then (1 : ℝ) else 0) s := fun k => by
        rw [hSval (k + 1) _ he s hs, hc (k + 1) i hi, hc (k + 1) (i + 1) hlast]
      simp only [G, g, hS]
      rw [sum_stair_forward w hlast hta htb s]
      simp only [stackVertex]
      module
    · have hcs : cycSucc n i = 0 := by simp [cycSucc, hlast]
      have he := hedge i hi
      rw [hcs] at huP huW he ⊢
      have huP' : p i - p 0 = (-α i) • u i := by rw [neg_smul, ← huP, neg_sub]
      have huW' : w i - w 0 = (-β i) • u i := by rw [neg_smul, ← huW, neg_sub]
      have hsg : 0 < (-α i + -β i * a) * (-α i + -β i * b) := by nlinarith [hsign i hi]
      rw [segment_symm, segment_eq_image_lineMap, image_image, segment_symm,
        show stackVertex p w t i = p i + t • w i from rfl,
        show stackVertex p w t 0 = p 0 + t • w 0 from rfl,
        ← image_stairEdge huP' huW' hab ht hsg]
      refine image_congr fun s hs => ?_
      have hS : ∀ k ∈ Finset.range (n - 1), S (k + 1) (AffineMap.lineMap (stackVertex p w a 0)
          (stackVertex p w a i) s) = s := by
        intro k hk
        have hk := Finset.mem_range.1 hk
        rw [← AffineMap.lineMap_apply_one_sub, hSval (k + 1) _ he (1 - s)
          ⟨by linarith [hs.2], by linarith [hs.1]⟩, hc (k + 1) i hi, hc (k + 1) 0 (by omega)]
        simp [show k + 1 ≤ i by omega, AffineMap.lineMap_apply_ring']
      simp only [G, g]
      rw [Finset.sum_congr rfl fun k hk => by rw [hS k hk], ← Finset.smul_sum,
        Finset.sum_range_sub, show n - 1 = i by omega]
      simp only [stackVertex]
      module
  -- the end disks
  have hend : ∀ t ∈ Icc a b, ∀ Dt, IsPLBallFilling 2 (polygonSet (stackPolygon n p w t)) Dt →
      G t '' Da = Dt := by
    intro t ht Dt hDt
    let e := homeomorphOfContinuousBijective (G t) (hGc t) (hGbij t)
    obtain ⟨φ⟩ := hDt.nonempty_plHomeo_diskBoundary
    refine hDt.eq_of_frontier_eq φ (hDa.isCompact.image (hGc t)) ?_ ?_
    · change (interior (e '' Da)).Nonempty
      rw [← e.image_interior]
      exact hDa.interior_nonempty.image _
    · change frontier (e '' Da) = _
      rw [← e.image_frontier, hDa.frontier_eq]
      exact hpoly t ht
  -- assembly
  refine ⟨H '' FCT.Geometry.prism (Icc a b) Da, ?_⟩
  have hprism := (hDa.prism_Icc hab).image_plAuto H
  have hH : ⇑H = F := rfl
  rw [hH, image_union, image_union, image_levelwise_prism, image_levelwise_prism,
    image_levelwise_prism] at hprism
  rw [hH]
  have hlev : ∀ t ∈ Icc a b, ∀ Dt, IsPLBallFilling 2 (polygonSet (stackPolygon n p w t)) Dt →
      {x : Fin 3 → ℝ | x 0 ∈ ({t} : Set ℝ) ∧ Fin.tail x ∈ G (x 0) '' Da} =
        FCT.Geometry.prism {t} Dt := by
    intro t ht Dt hDt
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff, mem_prism]
    constructor
    · rintro ⟨h0, hx⟩
      rw [h0, hend t ht Dt hDt] at hx
      exact ⟨h0, hx⟩
    · rintro ⟨h0, hx⟩
      refine ⟨h0, ?_⟩
      rw [h0, hend t ht Dt hDt]
      exact hx
  have hside : {x : Fin 3 → ℝ | x 0 ∈ Icc a b ∧
      Fin.tail x ∈ G (x 0) '' polygonSet (stackPolygon n p w a)} = stackSide n p w a b := by
    ext x
    simp only [mem_ofPred_eq, stackSide]
    exact and_congr_right fun h0 => by rw [hpoly (x 0) h0]
  rw [hlev a ⟨le_rfl, hab.le⟩ Da hDa, hlev b ⟨hab.le, le_rfl⟩ Db hDb, hside] at hprism
  exact hprism
end Stack

/-! ### Fillings in half-spaces and gluing stacks -/

section Glue

variable {k : ℕ}

/-- The first coordinate direction. -/
def firstDir (k : ℕ) : Fin (k + 1) → ℝ := Pi.single 0 1

/-- An interior point can be pushed a little up and down in the first coordinate. -/
theorem exists_add_sub_mem_of_mem_interior {B : Set (Fin (k + 1) → ℝ)} {y : Fin (k + 1) → ℝ}
    (hy : y ∈ interior B) :
    ∃ ε : ℝ, 0 < ε ∧ y + ε • firstDir k ∈ B ∧ y - ε • firstDir k ∈ B := by
  have hc : Tendsto (fun ε : ℝ => (y + ε • firstDir k, y - ε • firstDir k)) (𝓝[>] 0) (𝓝 (y, y)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun ε : ℝ => (y + ε • firstDir k, y - ε • firstDir k) := by fun_prop
    simpa using this.tendsto 0
  have hB : interior B ×ˢ interior B ∈ 𝓝 (y, y) := prod_mem_nhds (isOpen_interior.mem_nhds hy)
    (isOpen_interior.mem_nhds hy)
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((hc.eventually_mem hB).and self_mem_nhdsWithin).exists
  exact ⟨ε, hε, interior_subset h1, interior_subset h2⟩

@[simp]
theorem add_smul_firstDir_zero (y : Fin (k + 1) → ℝ) (ε : ℝ) : (y + ε • firstDir k) 0 = y 0 + ε := by
  simp [firstDir]

@[simp]
theorem sub_smul_firstDir_zero (y : Fin (k + 1) → ℝ) (ε : ℝ) : (y - ε • firstDir k) 0 = y 0 - ε := by
  simp [firstDir]

/-- **A filling lies below every level above its frontier.** -/
theorem IsPLBallFilling.le_of_forall_le {S B : Set (Fin (k + 1) → ℝ)}
    (h : IsPLBallFilling (k + 1) S B) {c : ℝ} (hS : ∀ x ∈ S, x 0 ≤ c) : ∀ x ∈ B, x 0 ≤ c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hyB, hy⟩ := hcon
  obtain ⟨z, hzB, hz⟩ := h.isCompact.exists_isMaxOn ⟨y, hyB⟩ (continuous_apply 0).continuousOn
  have hzy : y 0 ≤ z 0 := hz hyB
  by_cases hzi : z ∈ interior B
  · obtain ⟨ε, hε, h1, -⟩ := exists_add_sub_mem_of_mem_interior hzi
    have := hz h1
    simp only [mem_ofPred_eq, add_smul_firstDir_zero] at this
    linarith
  · have hzS : z ∈ S := by
      rw [← h.frontier_eq]
      exact ⟨subset_closure hzB, hzi⟩
    linarith [hS z hzS]

/-- **A filling lies above every level below its frontier.** -/
theorem IsPLBallFilling.ge_of_forall_ge {S B : Set (Fin (k + 1) → ℝ)}
    (h : IsPLBallFilling (k + 1) S B) {c : ℝ} (hS : ∀ x ∈ S, c ≤ x 0) : ∀ x ∈ B, c ≤ x 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hyB, hy⟩ := hcon
  obtain ⟨z, hzB, hz⟩ := h.isCompact.exists_isMinOn ⟨y, hyB⟩ (continuous_apply 0).continuousOn
  have hzy : z 0 ≤ y 0 := hz hyB
  by_cases hzi : z ∈ interior B
  · obtain ⟨ε, hε, -, h2⟩ := exists_add_sub_mem_of_mem_interior hzi
    have := hz h2
    simp only [mem_ofPred_eq, sub_smul_firstDir_zero] at this
    linarith
  · have hzS : z ∈ S := by
      rw [← h.frontier_eq]
      exact ⟨subset_closure hzB, hzi⟩
    linarith [hS z hzS]

/-- A point of a filling on a level bounding it lies in the frontier. -/
theorem IsPLBallFilling.mem_of_le {S B : Set (Fin (k + 1) → ℝ)} (h : IsPLBallFilling (k + 1) S B)
    {c : ℝ} (hB : ∀ x ∈ B, x 0 ≤ c) {x : Fin (k + 1) → ℝ} (hx : x ∈ B) (hxc : x 0 = c) : x ∈ S := by
  rw [← h.frontier_eq]
  refine ⟨subset_closure hx, fun hi => ?_⟩
  obtain ⟨ε, hε, h1, -⟩ := exists_add_sub_mem_of_mem_interior hi
  have := hB _ h1
  rw [add_smul_firstDir_zero] at this
  linarith

theorem IsPLBallFilling.mem_of_ge {S B : Set (Fin (k + 1) → ℝ)} (h : IsPLBallFilling (k + 1) S B)
    {c : ℝ} (hB : ∀ x ∈ B, c ≤ x 0) {x : Fin (k + 1) → ℝ} (hx : x ∈ B) (hxc : x 0 = c) : x ∈ S := by
  rw [← h.frontier_eq]
  refine ⟨subset_closure hx, fun hi => ?_⟩
  obtain ⟨ε, hε, -, h2⟩ := exists_add_sub_mem_of_mem_interior hi
  have := hB _ h2
  rw [sub_smul_firstDir_zero] at this
  linarith

/-- The rim of a level disk `{s} × D` charted through a filling chart of `D`. -/
theorem chartRim_levelPrism {C D : Set (Fin 2 → ℝ)} (s : ℝ) (Φ : PLHomeo D (closedDisk 2))
    (hΦ : ∀ y : D, (Φ.homeo y : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (y : Fin 2 → ℝ) ∈ C)
    (hCD : C ⊆ D) : chartRim ((PLHomeo.levelPrism s D).trans Φ) = FCT.Geometry.prism {s} C := by
  ext x
  constructor
  · rintro ⟨hx, hxr⟩
    exact ⟨hx.1, (hΦ ⟨Fin.tail x, hx.2⟩).1 hxr⟩
  · rintro ⟨hx0, hxC⟩
    have hxD : x ∈ FCT.Geometry.prism {s} D := ⟨hx0, hCD hxC⟩
    exact ⟨hxD, (hΦ ⟨Fin.tail x, hxD.2⟩).2 hxC⟩

/-- **Gluing two stacks along their common level disk.** -/
theorem IsPLBallFilling.stack_union {n : ℕ} {p w : ℕ → Fin 2 → ℝ} {a s b : ℝ} (has : a < s)
    (hsb : s < b) {Da Ds Db : Set (Fin 2 → ℝ)}
    (hDs : IsPLBallFilling 2 (polygonSet (stackPolygon n p w s)) Ds) {B₁ B₂ : Set (Fin 3 → ℝ)}
    (h₁ : IsPLBallFilling 3 (stackSphere n p w a s Da Ds) B₁)
    (h₂ : IsPLBallFilling 3 (stackSphere n p w s b Ds Db) B₂) :
    IsPLBallFilling 3 (stackSphere n p w a b Da Db) (B₁ ∪ B₂) := by
  set C := polygonSet (stackPolygon n p w s)
  have hCs : C ⊆ Ds := hDs.frontier_eq ▸ hDs.isCompact.isClosed.frontier_subset
  have hle : ∀ x ∈ stackSphere n p w a s Da Ds, x 0 ≤ s := by
    rintro x ((⟨h0, -⟩ | ⟨h0, -⟩) | ⟨h0, -⟩)
    · rw [mem_singleton_iff.1 h0]; exact has.le
    · exact h0.2
    · exact (mem_singleton_iff.1 h0).le
  have hge : ∀ x ∈ stackSphere n p w s b Ds Db, s ≤ x 0 := by
    rintro x ((⟨h0, -⟩ | ⟨h0, -⟩) | ⟨h0, -⟩)
    · exact (mem_singleton_iff.1 h0).ge
    · exact h0.1
    · rw [mem_singleton_iff.1 h0]; exact hsb.le
  have hB₁ := h₁.le_of_forall_le hle
  have hB₂ := h₂.ge_of_forall_ge hge
  have hD₁ : FCT.Geometry.prism {s} Ds ⊆ stackSphere n p w a s Da Ds := fun x hx => Or.inr hx
  have hD₂ : FCT.Geometry.prism {s} Ds ⊆ stackSphere n p w s b Ds Db :=
    fun x hx => Or.inl (Or.inl hx)
  -- the level part of the first sphere
  have hlev₁ : ∀ x ∈ stackSphere n p w a s Da Ds, x 0 = s → x ∈ FCT.Geometry.prism {s} Ds := by
    rintro x ((⟨h0, -⟩ | ⟨-, hx⟩) | hx) hxs
    · exact absurd ((mem_singleton_iff.1 h0).symm.trans hxs) has.ne
    · have : Fin.tail x ∈ C := by simpa only [C, hxs] using hx
      exact ⟨mem_singleton_iff.2 hxs, hCs this⟩
    · exact hx
  have hinter : B₁ ∩ B₂ = FCT.Geometry.prism {s} Ds := by
    refine Subset.antisymm (fun x ⟨hx₁, hx₂⟩ => ?_) fun x hx =>
      ⟨h₁.subset (hD₁ hx), h₂.subset (hD₂ hx)⟩
    have hxs : x 0 = s := le_antisymm (hB₁ x hx₁) (hB₂ x hx₂)
    exact hlev₁ x (h₁.mem_of_le hB₁ hx₁ hxs) hxs
  obtain ⟨-, Φ, hΦ⟩ := hDs
  let d := (PLHomeo.levelPrism s Ds).trans Φ
  have hU := h₁.union h₂ d hD₁ hD₂ hinter
  rw [chartRim_levelPrism s Φ hΦ hCs] at hU
  convert hU using 1
  ext x
  simp only [stackSphere, stackSide, mem_union, Set.mem_sdiff, mem_prism, mem_singleton_iff, mem_Icc,
    mem_ofPred_eq]
  constructor
  · rintro ((⟨h0, hx⟩ | ⟨⟨h0a, h0b⟩, hx⟩) | ⟨h0, hx⟩)
    · refine ⟨Or.inl (Or.inl (Or.inl ⟨h0, hx⟩)), fun h => ?_⟩
      exact has.ne (h0.symm.trans h.1.1)
    · rcases le_total (x 0) s with hxs | hxs
      · refine ⟨Or.inl (Or.inl (Or.inr ⟨⟨h0a, hxs⟩, hx⟩)), fun h => h.2 ⟨h.1.1, ?_⟩⟩
        rw [h.1.1] at hx
        exact hx
      · refine ⟨Or.inr (Or.inl (Or.inr ⟨⟨hxs, h0b⟩, hx⟩)), fun h => h.2 ⟨h.1.1, ?_⟩⟩
        rw [h.1.1] at hx
        exact hx
    · refine ⟨Or.inr (Or.inr ⟨h0, hx⟩), fun h => ?_⟩
      exact hsb.ne (h.1.1.symm.trans h0)
  · rintro ⟨(((⟨h0, hx⟩ | ⟨⟨h0a, h0b⟩, hx⟩) | ⟨h0, hx⟩) | ((⟨h0, hx⟩ | ⟨⟨h0a, h0b⟩, hx⟩) | ⟨h0, hx⟩)), hn⟩
    · exact Or.inl (Or.inl ⟨h0, hx⟩)
    · exact Or.inl (Or.inr ⟨⟨h0a, h0b.trans hsb.le⟩, hx⟩)
    · have : Fin.tail x ∈ C := by
        by_contra hc
        exact hn ⟨⟨h0, hx⟩, fun h => hc h.2⟩
      exact Or.inl (Or.inr ⟨⟨h0 ▸ has.le, h0 ▸ hsb.le⟩, h0 ▸ this⟩)
    · have : Fin.tail x ∈ C := by
        by_contra hc
        exact hn ⟨⟨h0, hx⟩, fun h => hc h.2⟩
      exact Or.inl (Or.inr ⟨⟨h0 ▸ has.le, h0 ▸ hsb.le⟩, h0 ▸ this⟩)
    · exact Or.inl (Or.inr ⟨⟨has.le.trans h0a, h0b⟩, hx⟩)
    · exact Or.inr ⟨h0, hx⟩

end Glue

/-! ### Stacks over any interval -/

section Global

/-- The flip `x₀ ↦ -x₀` of `ℝ³` as an ambient automorphism. -/
noncomputable def flipAuto : PLAuto (Fin 3 → ℝ) :=
  PLAuto.ofContinuousBijective flipMap
    (TauCeti.isPLOn_continuousAffineMap flipMap.toContinuousAffineMap univ)
    (Function.Involutive.bijective flipMap_flipMap)

theorem stackPolygon_neg (n : ℕ) (p w : ℕ → Fin 2 → ℝ) (t : ℝ) :
    stackPolygon n p (-w) (-t) = stackPolygon n p w t := by
  unfold stackPolygon
  congr 1
  funext i
  simp only [stackVertex, Pi.neg_apply, neg_smul_neg]

theorem IsStackPlanar.neg {n : ℕ} {p w : ℕ → Fin 2 → ℝ} (h : IsStackPlanar n p w) :
    IsStackPlanar n p (-w) := fun i hi => by
  obtain ⟨u, α, β, hP, hW⟩ := h i hi
  exact ⟨u, α, -β, hP, by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, ← neg_sub, hW, neg_smul]⟩

theorem flipAuto_image_stackSphere (n : ℕ) (p w : ℕ → Fin 2 → ℝ) (s t : ℝ)
    (Ds Dt : Set (Fin 2 → ℝ)) :
    flipAuto '' stackSphere n p (-w) (-t) (-s) Dt Ds = stackSphere n p w s t Ds Dt := by
  have hinv : Function.Involutive (flipAuto : (Fin 3 → ℝ) → (Fin 3 → ℝ)) := flipMap_flipMap
  rw [hinv.image_eq_preimage_symm]
  ext x
  change flipMap x ∈ stackSphere n p (-w) (-t) (-s) Dt Ds ↔ _
  simp only [stackSphere, stackSide, mem_union, mem_prism, mem_singleton_iff, mem_Icc,
    mem_ofPred_eq, flipMap_apply_zero, tail_flipMap, neg_inj, stackPolygon_neg, neg_le_neg_iff]
  constructor
  · rintro ((h | ⟨⟨h1, h2⟩, h⟩) | h)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨⟨h2, h1⟩, h⟩)
    · exact Or.inl (Or.inl h)
  · rintro ((h | ⟨⟨h1, h2⟩, h⟩) | h)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨⟨h2, h1⟩, h⟩)
    · exact Or.inl (Or.inl h)

/-- **Thin stacks below a level.** The mirror image of `exists_stack_filling_thin`. -/
theorem exists_stack_filling_thin_below {n : ℕ} {p w : ℕ → Fin 2 → ℝ} {t : ℝ}
    (hsimple : IsSimplePolygon (stackPolygon n p w t)) (hplanar : IsStackPlanar n p w) :
    ∃ δ > 0, ∀ s, s < t → t - δ ≤ s → ∀ Ds Dt : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackPolygon n p w s)) Ds →
      IsPLBallFilling 2 (polygonSet (stackPolygon n p w t)) Dt →
      ∃ B, IsPLBallFilling 3 (stackSphere n p w s t Ds Dt) B := by
  rw [← stackPolygon_neg] at hsimple
  obtain ⟨δ, hδ, h⟩ := exists_stack_filling_thin hsimple hplanar.neg
  refine ⟨δ, hδ, fun s hst hs Ds Dt hDs hDt => ?_⟩
  rw [← stackPolygon_neg] at hDs hDt
  obtain ⟨B, hB⟩ := h (-s) (by linarith) (by linarith) Dt Ds hDt hDs
  exact ⟨_, flipAuto_image_stackSphere n p w s t Ds Dt ▸ hB.image_plAuto flipAuto⟩

/-- **The stack lemma** (PL form of Hatcher's Lemma 1.2 between two critical levels). Let a planar
stack (`IsStackPlanar`) have a simple polygon at every height `t ∈ [a, b]`. Then its side over
`[a, b]`, capped by the planar fillings of the end polygons, bounds a PL ball. -/
theorem exists_stack_filling {n : ℕ} {p w : ℕ → Fin 2 → ℝ} {a b : ℝ} (hab : a < b)
    (hsimple : ∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n p w t))
    (hplanar : IsStackPlanar n p w) {Da Db : Set (Fin 2 → ℝ)}
    (hDa : IsPLBallFilling 2 (polygonSet (stackPolygon n p w a)) Da)
    (hDb : IsPLBallFilling 2 (polygonSet (stackPolygon n p w b)) Db) :
    ∃ B, IsPLBallFilling 3 (stackSphere n p w a b Da Db) B := by
  let Good : ℝ → ℝ → Prop := fun s t => ∀ Ds Dt : Set (Fin 2 → ℝ),
    IsPLBallFilling 2 (polygonSet (stackPolygon n p w s)) Ds →
    IsPLBallFilling 2 (polygonSet (stackPolygon n p w t)) Dt →
    ∃ B, IsPLBallFilling 3 (stackSphere n p w s t Ds Dt) B
  have hglue : ∀ s t r, a ≤ s → s < t → t < r → r ≤ b → Good s t → Good t r → Good s r := by
    intro s t r has hst htr hrb h₁ h₂ Ds Dr hDs hDr
    obtain ⟨Dt, hDt⟩ := (hsimple t ⟨by linarith, by linarith⟩).exists_isPLBallFilling
    obtain ⟨B₁, hB₁⟩ := h₁ Ds Dt hDs hDt
    obtain ⟨B₂, hB₂⟩ := h₂ Dt Dr hDt hDr
    exact ⟨_, IsPLBallFilling.stack_union hst htr hDt hB₁ hB₂⟩
  have hloc : ∀ t ∈ Icc a b, ∃ δ > 0, (∀ r, t < r → r ≤ t + δ → Good t r) ∧
      (∀ s, s < t → t - δ ≤ s → Good s t) := by
    intro t ht
    obtain ⟨δ₁, hδ₁, h₁⟩ := exists_stack_filling_thin (hsimple t ht) hplanar
    obtain ⟨δ₂, hδ₂, h₂⟩ := exists_stack_filling_thin_below (hsimple t ht) hplanar
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r htr hr => h₁ r htr ?_, fun s hst hs => h₂ s hst ?_⟩
    · linarith [min_le_left δ₁ δ₂]
    · linarith [min_le_right δ₁ δ₂]
  -- the supremum of the good heights
  let T := {r | a < r ∧ r ≤ b ∧ Good a r}
  obtain ⟨δa, hδa, hfa, -⟩ := hloc a ⟨le_rfl, hab.le⟩
  have hTne : T.Nonempty := ⟨min b (a + δa), lt_min hab (by linarith), min_le_left _ _,
    hfa _ (lt_min hab (by linarith)) (min_le_right _ _)⟩
  have hTbdd : BddAbove T := ⟨b, fun r hr => hr.2.1⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = sSup T := ⟨_, rfl⟩
  have hmb : m ≤ b := hmdef ▸ csSup_le hTne fun r hr => hr.2.1
  have ham : a < m := lt_of_lt_of_le hTne.some_mem.1 (hmdef ▸ le_csSup hTbdd hTne.some_mem)
  obtain ⟨δ, hδ, hfwd, hbwd⟩ := hloc m ⟨ham.le, hmb⟩
  obtain ⟨r, hrT, hr⟩ := exists_lt_of_lt_csSup hTne (show m - δ < sSup T by rw [← hmdef]; linarith)
  have hrm : r ≤ m := hmdef ▸ le_csSup hTbdd hrT
  have hGm : Good a m := by
    rcases hrm.lt_or_eq with hrm' | hrm'
    · exact hglue a r m le_rfl hrT.1 hrm' hmb hrT.2.2 (hbwd r hrm' hr.le)
    · exact hrm' ▸ hrT.2.2
  have hm : m = b := by
    by_contra hne
    have hmb' : m < b := lt_of_le_of_ne hmb hne
    have hmr' : m < min b (m + δ) := lt_min hmb' (by linarith)
    have hT : min b (m + δ) ∈ T := ⟨ham.trans hmr', min_le_left _ _,
      hglue a m _ le_rfl ham hmr' (min_le_left _ _) hGm (hfwd _ hmr' (min_le_right _ _))⟩
    have := le_csSup hTbdd hT
    rw [← hmdef] at this
    exact absurd this (not_le.2 hmr')
  exact (hm ▸ hGm) Da Db hDa hDb

end Global

end FCT.Geometry
