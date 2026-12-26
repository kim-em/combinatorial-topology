module

public import FCT.Alexander.MarkedArc
public import FCT.Alexander.Triangulation
public import FCT.Alexander.PLArith
public import TauCeti.Topology.PL.Simplicial

/-!
# Simple polygons are PL circles

A simple polygon in any `ℝᵐ` (`IsSimplePolygon`, a vertex cycle whose distinct edges meet at most
in common endpoints) is bi-PL homeomorphic to the boundary of the square
(`IsSimplePolygon.nonempty_plHomeo`). In the plane this also follows from the planar Schoenflies
theorem (`IsSimplePolygon.isPLStandard`); here no planarity is assumed, which is what the link of
a point of a polyhedral surface in `ℝ³` needs (its link polygon lies in the boundary of a small
cube, not in a plane).

* `exists_plHomeo_of_loop`: a PL loop `τ` on `[0, 8]`, injective on `[0, 8)` with `τ 0 = τ 8`,
  traces a PL circle. The chart is `τ ∘ squareParam`, PL side by side; its inverse is PL by
  Tau Ceti's inverse theorem (`isPiecewiseAffineOn_image_of_leftInvOn`).
* `vertexLoop v N`: the unit-speed PL path through `v 0, …, v N`, a sum of clamped ramps;
  `vertexLoop_eq` (affine on each `[j, j + 1]`).
* **`IsSimplePolygon.nonempty_plHomeo`**: the loop through the vertices of a simple polygon is
  injective on `[0, n)` (distinct edges meet only in common ends, which are reached at integer
  times).

Used for the local flatness of polyhedral surfaces (PLAN §5.2 W3, step 10, collar plan step B).
Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set

namespace FCT.Geometry

variable {m : ℕ}

/-! ### PL loops -/

/-- **A PL loop traces a PL circle.** A map `τ : ℝ → ℝᵐ`, PL, injective on `[0, 8)` and with
`τ 0 = τ 8`, carries `[0, 8]` onto a set bi-PL homeomorphic to the boundary of the square. -/
theorem exists_plHomeo_of_loop {τ : ℝ → Fin m → ℝ} (hτ : TauCeti.IsPLOn τ univ)
    (hinj : InjOn τ (Ico 0 8)) (h08 : τ 0 = τ 8) :
    Nonempty (PLHomeo (τ '' Icc 0 8) (diskBoundary 2)) := by
  classical
  set σ : (Fin 2 → ℝ) → Fin m → ℝ := fun y => τ (squareParam y) with hσdef
  have hσL : ∀ s ∈ Icc (0 : ℝ) 8, σ (squareLoop s) = τ s := by
    intro s hs
    rcases squareParam_squareLoop hs with h | ⟨rfl, h⟩
    · simp only [hσdef, h]
    · simp only [hσdef, h, h08]
  have hσ : TauCeti.IsPLOn σ (diskBoundary 2) := by
    rw [← image_squareLoop, Icc_zero_eight_eq_iUnion, image_iUnion]
    refine IsPLOn.iUnion (fun k => (isConvexPolyhedron_image_squareInterval k).isPolyhedralSet)
      fun k => ?_
    have hk : squareInterval k ⊆ Icc 0 8 := Icc_zero_eight_eq_iUnion ▸ subset_iUnion _ k
    refine (hτ.comp (TauCeti.isPLOn_continuousAffineMap (squareCoord k) _)
      (fun _ _ => mem_univ _)).congr ?_
    rintro _ ⟨s, hs, rfl⟩
    rw [Function.comp_apply, squareCoord_squareLoop k hs, hσL s (hk hs)]
  have hrep : ∀ y ∈ diskBoundary 2, ∃ s ∈ Ico (0 : ℝ) 8, squareLoop s = y := by
    intro y hy
    rw [← image_squareLoop] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    rcases hs.2.lt_or_eq with h | rfl
    · exact ⟨s, ⟨hs.1, h⟩, rfl⟩
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, by rw [squareLoop_zero, squareLoop_eight]⟩
  have hinjσ : InjOn σ (diskBoundary 2) := by
    intro y hy y' hy' h
    obtain ⟨s, hs, rfl⟩ := hrep y hy
    obtain ⟨s', hs', rfl⟩ := hrep y' hy'
    rw [hσL s (Ico_subset_Icc_self hs), hσL s' (Ico_subset_Icc_self hs')] at h
    rw [hinj hs hs' h]
  have himg : σ '' diskBoundary 2 = τ '' Icc 0 8 := by
    rw [← image_squareLoop, image_image]
    exact image_congr fun s hs => hσL s hs
  obtain ⟨K, hKf, hK⟩ :=
    (isPolyhedralSet_diskBoundary 2).exists_simplicialComplex (isCompact_diskBoundary 2)
  set g := Function.invFunOn σ (diskBoundary 2) with hg
  have hgσ : LeftInvOn g σ (diskBoundary 2) := hinjσ.leftInvOn_invFunOn
  have hgPA := _root_.Geometry.SimplicialComplex.isPiecewiseAffineOn_image_of_leftInvOn hKf
    (by rw [hK]; exact hσ) (by rw [hK]; exact hgσ)
  rw [hK, himg] at hgPA
  have hex : ∀ z ∈ τ '' Icc 0 8, ∃ y ∈ diskBoundary 2, σ y = z := fun z hz => by
    rw [← himg] at hz
    exact hz
  refine ⟨PLHomeo.ofIsPLOn g σ hgPA.isPLOn hσ (fun z hz => Function.invFunOn_mem (hex z hz))
    (fun y hy => himg ▸ mem_image_of_mem σ hy) (fun z hz => Function.invFunOn_eq (hex z hz))
    fun y hy => hgσ hy⟩

/-! ### The loop through a list of vertices -/

/-- Clamping to `[0, 1]`. -/
noncomputable def unitClamp (s : ℝ) : ℝ := max 0 (min 1 s)

theorem unitClamp_of_le_zero {s : ℝ} (h : s ≤ 0) : unitClamp s = 0 := by
  rw [unitClamp, min_eq_right (h.trans zero_le_one), max_eq_left h]

theorem unitClamp_of_one_le {s : ℝ} (h : 1 ≤ s) : unitClamp s = 1 := by
  rw [unitClamp, min_eq_left h, max_eq_right zero_le_one]

theorem unitClamp_of_mem_Icc {s : ℝ} (h : s ∈ Icc (0 : ℝ) 1) : unitClamp s = s := by
  rw [unitClamp, min_eq_right h.2, max_eq_right h.1]

section VertexLoop

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The unit-speed PL path through `v 0, v 1, …, v N`: on `[j, j + 1]` it runs along the segment
from `v j` to `v (j + 1)`. -/
noncomputable def vertexLoop (v : ℕ → E) (N : ℕ) (s : ℝ) : E :=
  v 0 + ∑ k ∈ Finset.range N, unitClamp (s - k) • (v (k + 1) - v k)

theorem vertexLoop_succ (v : ℕ → E) (N : ℕ) (s : ℝ) :
    vertexLoop v (N + 1) s = vertexLoop v N s + unitClamp (s - N) • (v (N + 1) - v N) := by
  rw [vertexLoop, vertexLoop, Finset.sum_range_succ, add_assoc]

/-- On `[j, j + 1]` the vertex loop is affine, from `v j` to `v (j + 1)`. -/
theorem vertexLoop_eq {v : ℕ → E} {N j : ℕ} (hj : j < N) {s : ℝ} (hs : s ∈ Icc (j : ℝ) (j + 1)) :
    vertexLoop v N s = v j + (s - j) • (v (j + 1) - v j) := by
  unfold vertexLoop
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj), Finset.sum_range_succ]
  have h1 : ∑ k ∈ Finset.range j, unitClamp (s - k) • (v (k + 1) - v k) = v j - v 0 := by
    rw [← Finset.sum_range_sub]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : (k : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.1 hk
    rw [unitClamp_of_one_le (by linarith [hs.1]), one_smul]
  have h2 : ∑ k ∈ Finset.Ico (j + 1) N, unitClamp (s - k) • (v (k + 1) - v k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.1 hk).1
    push_cast at this
    rw [unitClamp_of_le_zero (by linarith [hs.2]), zero_smul]
  rw [h1, h2, unitClamp_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2]⟩]
  abel

theorem vertexLoop_zero_of_pos {v : ℕ → E} {N : ℕ} (hN : 0 < N) : vertexLoop v N 0 = v 0 := by
  rw [vertexLoop_eq hN ⟨by simp, by simp⟩]
  simp

theorem vertexLoop_self {v : ℕ → E} {N : ℕ} (hN : 0 < N) : vertexLoop v N N = v N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hN
  rw [zero_add, vertexLoop_eq (j := j) (by omega) ⟨by push_cast; linarith, by push_cast; linarith⟩]
  push_cast
  rw [show (j : ℝ) + 1 - j = 1 by ring, one_smul]
  abel

/-- The vertex loop on `[0, N]` runs through the edges `[v j, v (j + 1)]`, `j < N`. -/
theorem image_vertexLoop (v : ℕ → E) {N : ℕ} (hN : 0 < N) :
    vertexLoop v N '' Icc 0 N = ⋃ j ∈ Finset.range N, segment ℝ (v j) (v (j + 1)) := by
  ext y
  simp only [mem_image, mem_iUnion, Finset.mem_range, exists_prop]
  constructor
  · rintro ⟨t, ht, rfl⟩
    -- the integer part of `t`, capped at `N - 1`
    set j := min ⌊t⌋₊ (N - 1) with hjdef
    have hjN : j < N := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have htj : t ∈ Icc (j : ℝ) (j + 1) := by
      rcases le_total ⌊t⌋₊ (N - 1) with h | h
      · rw [hjdef, min_eq_left h]
        exact ⟨Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩
      · rw [hjdef, min_eq_right h]
        have h1 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have h2 : (N - 1 : ℕ) ≤ ⌊t⌋₊ := h
        have h3 : ((N - 1 : ℕ) : ℝ) ≤ t := (Nat.cast_le.2 h2).trans (Nat.floor_le ht.1)
        exact ⟨h3, by rw [h1]; linarith [ht.2]⟩
    refine ⟨j, hjN, ?_⟩
    rw [vertexLoop_eq hjN htj, segment_eq_image_lineMap]
    refine ⟨t - j, ⟨by linarith [htj.1], by linarith [htj.2]⟩, ?_⟩
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]
  · rintro ⟨j, hjN, hy⟩
    rw [segment_eq_image_lineMap] at hy
    obtain ⟨u, hu, rfl⟩ := hy
    have hjN' : (j : ℝ) + 1 ≤ N := by exact_mod_cast hjN
    refine ⟨j + u, ⟨by linarith [hu.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)], by linarith [hu.2]⟩, ?_⟩
    rw [vertexLoop_eq hjN ⟨by linarith [hu.1], by linarith [hu.2]⟩, AffineMap.lineMap_apply,
      vsub_eq_sub, vadd_eq_add, add_comm, add_sub_cancel_left]

theorem isPLOn_vertexLoop (v : ℕ → Fin m → ℝ) (N : ℕ) (t : Set ℝ) :
    TauCeti.IsPLOn (vertexLoop v N) t := by
  induction N with
  | zero =>
    refine (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ ℝ (v 0)) t).congr
      fun s _ => ?_
    simp [vertexLoop]
  | succ N ih =>
    have hc : TauCeti.IsPLOn (fun s : ℝ => unitClamp (s - N)) t :=
      (isPLOn_const 0 t).max ((isPLOn_const 1 t).min
        (TauCeti.isPLOn_continuousAffineMap
          ((ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap -
            ContinuousAffineMap.const ℝ ℝ (N : ℝ)) t))
    have hterm := hc.clm_comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (v (N + 1) - v N))
    refine ((ih.prodMk hterm).clm_comp (ContinuousLinearMap.fst ℝ (Fin m → ℝ) (Fin m → ℝ) +
      ContinuousLinearMap.snd ℝ (Fin m → ℝ) (Fin m → ℝ))).congr fun s _ => ?_
    simp [vertexLoop_succ]

end VertexLoop

/-! ### Simple polygons -/

section Polygon

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

omit [AddCommGroup E] [Module ℝ E] in
/-- The `k`-th ordered edge of a vertex cycle joins the `k`-th vertex to the next one. -/
theorem getElem_cycleEdges {l : List E} {k : ℕ} (hk : k < l.length)
    (hk' : k < (cycleEdges l).length) :
    (cycleEdges l)[k] = (l[k], l[(k + 1) % l.length]'(Nat.mod_lt _ (by omega))) := by
  have h₁ := List.getElem_of_eq (map_fst_cycleEdges l) (by simpa using hk')
  have h₂ := List.getElem_of_eq (map_snd_cycleEdges l) (by simpa using hk')
  rw [List.getElem_map] at h₁ h₂
  rw [List.getElem_rotate] at h₂
  refine Prod.ext h₁ (h₂.trans ?_)
  congr 1

/-- The vertex function of a list, read cyclically. -/
noncomputable def cyclicVertex [Zero E] (l : List E) (k : ℕ) : E := l.getD (k % l.length) 0

end Polygon

section PolygonFin

variable {l : List (Fin m → ℝ)}

theorem getD_zero_of_lt {k : ℕ} (hk : k < l.length) : l.getD k 0 = l[k] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem cyclicVertex_of_lt {k : ℕ} (hk : k < l.length) :
    cyclicVertex l k = l[k] := by
  rw [cyclicVertex, Nat.mod_eq_of_lt hk, getD_zero_of_lt hk]

theorem mem_cycleEdges_iff (hl : l ≠ []) {e : (Fin m → ℝ) × (Fin m → ℝ)} :
    e ∈ cycleEdges l ↔ ∃ k < l.length, e = (cyclicVertex l k, cyclicVertex l (k + 1)) := by
  have hlen : (cycleEdges l).length = l.length := by
    simpa using congrArg List.length (map_fst_cycleEdges l)
  have hpos : 0 < l.length := List.length_pos_iff.2 hl
  have hv : ∀ k (hk : k < (cycleEdges l).length),
      (cycleEdges l)[k] = (cyclicVertex l k, cyclicVertex l (k + 1)) := by
    intro k hk
    have hk' : k < l.length := hlen ▸ hk
    rw [getElem_cycleEdges hk' hk, cyclicVertex_of_lt hk', cyclicVertex,
      getD_zero_of_lt (Nat.mod_lt _ hpos)]
  constructor
  · intro he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    exact ⟨k, hlen ▸ hk, hv k hk⟩
  · rintro ⟨k, hk, rfl⟩
    rw [← hv k (hlen ▸ hk)]
    exact List.getElem_mem _

theorem polygonSet_eq_iUnion (hl : l ≠ []) :
    polygonSet l = ⋃ j ∈ Finset.range l.length,
      segment ℝ (cyclicVertex l j) (cyclicVertex l (j + 1)) := by
  rw [polygonSet_eq_biUnion hl]
  ext x
  simp only [mem_iUnion, exists_prop, Finset.mem_range, mem_cycleEdges_iff hl]
  constructor
  · rintro ⟨e, ⟨k, hk, rfl⟩, hx⟩
    exact ⟨k, hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨_, ⟨k, hk, rfl⟩, hx⟩

/-- A point `a + u • (b - a)` with `u < 1` of an edge `[a, b]` with `a ≠ b` is its end `b` never,
and its end `a` only for `u = 0`. -/
theorem add_smul_sub_eq_iff {a b : Fin m → ℝ} (hab : a ≠ b) {u : ℝ} :
    a + u • (b - a) = a ↔ u = 0 := by
  rw [add_eq_left, smul_eq_zero, sub_eq_zero]
  exact or_iff_left (Ne.symm hab)

theorem add_smul_sub_eq_right_iff {a b : Fin m → ℝ} (hab : a ≠ b) {u : ℝ} :
    a + u • (b - a) = b ↔ u = 1 := by
  constructor
  · intro h
    have h' : u • (b - a) = (1 : ℝ) • (b - a) := by
      calc u • (b - a) = (a + u • (b - a)) - a := by abel
        _ = (1 : ℝ) • (b - a) := by rw [h, one_smul]
    exact smul_left_injective ℝ (sub_ne_zero.2 (Ne.symm hab)) h'
  · rintro rfl
    rw [one_smul]
    abel

theorem IsSimplePolygon.cyclicVertex_injOn (hl : IsSimplePolygon l) {j k : ℕ} (hj : j < l.length)
    (hk : k < l.length) (h : cyclicVertex l j = cyclicVertex l k) : j = k := by
  rw [cyclicVertex_of_lt hj, cyclicVertex_of_lt hk] at h
  exact (hl.nodup.getElem_inj_iff).1 h

theorem IsSimplePolygon.cyclicVertex_ne_succ (hl : IsSimplePolygon l) {j : ℕ} (hj : j < l.length) :
    cyclicVertex l j ≠ cyclicVertex l (j + 1) := by
  have h3 := hl.three_le_length
  intro h
  rw [cyclicVertex_of_lt hj] at h
  rw [cyclicVertex, getD_zero_of_lt (Nat.mod_lt _ (by omega))] at h
  have := (hl.nodup.getElem_inj_iff).1 h
  rcases Nat.lt_or_ge (j + 1) l.length with h' | h'
  · rw [Nat.mod_eq_of_lt h'] at this
    omega
  · have e : j + 1 = l.length := by omega
    have e2 : (j + 1) % l.length = 0 := by rw [e, Nat.mod_self]
    rw [e2] at this
    omega

/-- **The loop through the vertices of a simple polygon is injective on `[0, n)`.** -/
theorem IsSimplePolygon.injOn_vertexLoop (hl : IsSimplePolygon l) :
    InjOn (vertexLoop (cyclicVertex l) l.length) (Ico 0 l.length) := by
  set v := cyclicVertex l
  set n := l.length
  have hne := hl.ne_nil
  -- the integer part
  have hfl : ∀ t ∈ Ico (0 : ℝ) n, ⌊t⌋₊ < n ∧ t ∈ Icc (⌊t⌋₊ : ℝ) (⌊t⌋₊ + 1) ∧ t - ⌊t⌋₊ < 1 :=
    fun t ht => ⟨(Nat.floor_lt ht.1).2 ht.2, ⟨Nat.floor_le ht.1, (Nat.lt_floor_add_one t).le⟩,
      by linarith [Nat.lt_floor_add_one t]⟩
  intro t ht t' ht' h
  obtain ⟨hjn, htj, htj1⟩ := hfl t ht
  obtain ⟨hjn', htj', htj1'⟩ := hfl t' ht'
  set j := ⌊t⌋₊
  set j' := ⌊t'⌋₊
  have hnej := hl.cyclicVertex_ne_succ hjn
  have hnej' := hl.cyclicVertex_ne_succ hjn'
  rw [vertexLoop_eq hjn htj, vertexLoop_eq hjn' htj'] at h
  by_cases hjj : j = j'
  · rw [← hjj] at h
    have := smul_left_injective ℝ (sub_ne_zero.2 hnej.symm) (add_left_cancel h)
    linarith
  · exfalso
    -- the common point lies on two distinct edges
    have he : (v j, v (j + 1)) ∈ cycleEdges l := (mem_cycleEdges_iff hne).2 ⟨j, hjn, rfl⟩
    have he' : (v j', v (j' + 1)) ∈ cycleEdges l := (mem_cycleEdges_iff hne).2 ⟨j', hjn', rfl⟩
    have hee : (v j, v (j + 1)) ≠ (v j', v (j' + 1)) := fun hh =>
      hjj (hl.cyclicVertex_injOn hjn hjn' (congrArg Prod.fst hh))
    have hmem : ∀ {a b : Fin m → ℝ} {u : ℝ}, u ∈ Icc (0 : ℝ) 1 → a + u • (b - a) ∈ segment ℝ a b :=
      fun {a b u} hu => by
        rw [segment_eq_image_lineMap]
        exact ⟨u, hu, by rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_comm]⟩
    have hx₁ := hmem (a := v j) (b := v (j + 1)) (u := t - j) ⟨by linarith [htj.1], by linarith [htj.2]⟩
    have hx₂ := hmem (a := v j') (b := v (j' + 1)) (u := t' - j') ⟨by linarith [htj'.1], by linarith [htj'.2]⟩
    rw [← h] at hx₂
    obtain ⟨h1, h2⟩ := hl.segment_inter_subset _ he _ he' hee ⟨hx₁, hx₂⟩
    have e₁ : v j + (t - j) • (v (j + 1) - v j) = v j := by
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd ((add_smul_sub_eq_right_iff hnej).1 h1) htj1.ne
    have e₂ : v j' + (t' - j') • (v (j' + 1) - v j') = v j' := by
      rcases h2 with h2 | h2
      · rw [← h]; exact h2
      · rw [h] at h2
        exact absurd ((add_smul_sub_eq_right_iff hnej').1 h2) htj1'.ne
    exact hjj (hl.cyclicVertex_injOn hjn hjn' (e₁.symm.trans (h.trans e₂)))

/-- **Simple polygons are PL circles**, in any `ℝᵐ`. -/
theorem IsSimplePolygon.nonempty_plHomeo (hl : IsSimplePolygon l) :
    Nonempty (PLHomeo (polygonSet l) (diskBoundary 2)) := by
  set n := l.length with hn
  have hn3 : 3 ≤ n := hl.three_le_length
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  set τ : ℝ → Fin m → ℝ := fun s => vertexLoop (cyclicVertex l) n (n / 8 * s) with hτ
  have hτPL : TauCeti.IsPLOn τ univ :=
    (isPLOn_vertexLoop (cyclicVertex l) n univ).comp (TauCeti.isPLOn_continuousAffineMap
      ((n / 8 : ℝ) • ContinuousLinearMap.id ℝ ℝ).toContinuousAffineMap univ)
      (fun _ _ => mem_univ _) |>.congr fun s _ => by simp [hτ]
  have hinj : InjOn τ (Ico 0 8) := by
    intro s hs s' hs' h
    have hm : ∀ s ∈ Ico (0 : ℝ) 8, n / 8 * s ∈ Ico (0 : ℝ) n := fun s hs =>
      ⟨by have := hs.1; positivity, by
        have := hs.2
        calc (n : ℝ) / 8 * s < n / 8 * 8 := by gcongr
          _ = n := by ring⟩
    have := hl.injOn_vertexLoop (hm s hs) (hm s' hs') h
    field_simp at this
    linarith
  have h08 : τ 0 = τ 8 := by
    simp only [hτ, mul_zero, show (n : ℝ) / 8 * 8 = n by ring]
    rw [vertexLoop_zero_of_pos (by omega), vertexLoop_self (by omega), cyclicVertex,
      cyclicVertex, Nat.mod_self, Nat.zero_mod]
  have himg : τ '' Icc 0 8 = polygonSet l := by
    rw [polygonSet_eq_iUnion hl.ne_nil, ← image_vertexLoop _ (by omega : 0 < n)]
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨n / 8 * s, ⟨by have := hs.1; positivity, by
        have := hs.2
        calc (n : ℝ) / 8 * s ≤ n / 8 * 8 := by gcongr
          _ = n := by ring⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨8 / n * t, ⟨by have := ht.1; positivity, ?_⟩, ?_⟩
      · rw [div_mul_eq_mul_div, div_le_iff₀ hn0]
        linarith [ht.2]
      · simp only [hτ]
        congr 1
        field_simp
  rw [← himg]
  exact exists_plHomeo_of_loop hτPL hinj h08

end PolygonFin

end FCT.Geometry
