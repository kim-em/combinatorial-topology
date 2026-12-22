module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Ray certificates for linear cones over simplicial complexes

Let `V` be a finite set of vertices with vectors `u : V → E` in a real vector space, and let
`F : ι → Finset V` be a family of facets.  A **weight** `w : V → ℝ` is *in the cone* of the
family if it is nonnegative and supported on one facet (`InCone`).  The linear map
`rayMap u w = ∑ v, w v • u v` realises the cone over the complex spanned by the facets in `E`.

This file gives finite, checkable certificates for the facts that make such a cone a PL picture of
`E` through the origin.

* `IsRayCert u F` (the **pairwise-separation certificate**): each facet is linearly independent,
  and any two facets `F i`, `F j` are separated by a linear form vanishing on `F i ∩ F j`, positive
  on `F i \ F j` and negative on `F j \ F i`.  Then `rayMap u` is injective on the cone
  (`IsRayCert.injOn`).  Hence it never vanishes on weights of total mass one
  (`IsRayCert.rayMap_ne_zero`), and it is injective on rays: `rayMap u w = c • rayMap u w'`
  with `c > 0` and both masses one forces `w = w'` (`IsRayCert.eq_of_rayMap_eq_smul`).
* The **convex-position certificate** (`isRayCert_of_normals`): each facet `F i` has a linear form
  `n i` and a height `c i > 0` with `n i (u v) = c i` on the facet and `n i (u v) < c i` at every
  other vertex of a vertex set containing all facets.  The separating forms are
  `(c i)⁻¹ • n i - (c j)⁻¹ • n j`.
* **Marks** (`rayMap_mem_iff`): for a submodule `W` and a vertex set `M`, if the vectors of the
  vertices of `M` lie in `W`, and each facet has a linear form vanishing on `W` and positive at its
  vertices outside `M`, then a cone weight is sent into `W` exactly when it is supported on `M`.
  The check is made facet by facet.
* **Rays** (`exists_rayMap_eq_smul`): if the image of the cone is a neighbourhood of `0`, every
  nonzero vector is a positive multiple of the image of a cone weight of mass one.  The
  neighbourhood condition comes from invariance of domain in applications.

Only Mathlib is imported.
-/

@[expose] public section

open Set Filter Topology

namespace FCT.Geometry

variable {V ι E : Type*} [Fintype V] [AddCommGroup E] [Module ℝ E]

/-- The linear map from weights on the vertices to `E`, sending a weight `w` to
`∑ v, w v • u v`. -/
noncomputable def rayMap (u : V → E) : (V → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ u

lemma rayMap_apply (u : V → E) (w : V → ℝ) : rayMap u w = ∑ v, w v • u v :=
  Fintype.linearCombination_apply ℝ u w

/-- A weight is **in the cone** of the facets `F`: it is nonnegative and supported on one
facet. -/
def InCone (F : ι → Finset V) (w : V → ℝ) : Prop :=
  (∀ v, 0 ≤ w v) ∧ ∃ i, ∀ v, w v ≠ 0 → v ∈ F i

omit [Fintype V] in
lemma InCone.smul {F : ι → Finset V} {w : V → ℝ} (hw : InCone F w) {c : ℝ} (hc : 0 ≤ c) :
    InCone F (c • w) := by
  obtain ⟨h0, i, hi⟩ := hw
  refine ⟨fun v => mul_nonneg hc (h0 v), i, fun v hv => hi v fun h => hv ?_⟩
  simp [h]

/-- A **ray certificate** (pairwise separation): each facet is linearly independent, and any two
facets are separated by a linear form vanishing on their common vertices, positive on the other
vertices of the first and negative on the other vertices of the second. -/
structure IsRayCert (u : V → E) (F : ι → Finset V) : Prop where
  indep : ∀ i, LinearIndepOn ℝ u (F i : Set V)
  sep : ∀ i j, ∃ h : E →ₗ[ℝ] ℝ, (∀ v ∈ F i, v ∉ F j → 0 < h (u v)) ∧
    (∀ v ∈ F i, v ∈ F j → h (u v) = 0) ∧ (∀ v ∈ F j, v ∉ F i → h (u v) < 0)

/-- Linear independence on a finset, for weights given as functions. -/
lemma eq_zero_of_linearIndepOn {u : V → E} {s : Finset V} (hs : LinearIndepOn ℝ u (s : Set V))
    {g : V → ℝ} (hg : ∀ v, g v ≠ 0 → v ∈ s) (h : ∑ v, g v • u v = 0) : g = 0 := by
  classical
  rw [linearIndepOn_iff] at hs
  have hl := hs (Finsupp.equivFunOnFinite.symm g) (fun v hv => hg v (by simpa using hv)) (by
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simpa using h)
  funext v
  simpa using congrArg (· v) hl

/-- Nonnegative weights supported in `s` on which a linear form is nonnegative at the vertices of
`s` with the vertices where it vanishes in `t`: the form is nonnegative on the image, and vanishes
only for weights supported in `t`. -/
lemma sum_mul_nonneg_and {w : V → ℝ} (hw0 : ∀ v, 0 ≤ w v) {s t : Finset V}
    (hws : ∀ v, w v ≠ 0 → v ∈ s) {π : V → ℝ} (hpos : ∀ v ∈ s, v ∉ t → 0 < π v)
    (hzero : ∀ v ∈ s, v ∈ t → π v = 0) :
    0 ≤ ∑ v, w v * π v ∧ (∑ v, w v * π v = 0 → ∀ v, w v ≠ 0 → v ∈ t) := by
  have hterm (v : V) : 0 ≤ w v * π v := by
    by_cases hv : w v = 0
    · simp [hv]
    · have hvs := hws v hv
      by_cases hvt : v ∈ t
      · simp [hzero v hvs hvt]
      · exact mul_nonneg (hw0 v) (hpos v hvs hvt).le
  refine ⟨Finset.sum_nonneg fun v _ => hterm v, fun h v hv => ?_⟩
  by_contra hvt
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hterm v).1 h v (Finset.mem_univ v)
  have h2 : 0 < w v * π v :=
    mul_pos (lt_of_le_of_ne (hw0 v) (Ne.symm hv)) (hpos v (hws v hv) hvt)
  exact h2.ne' h1

lemma map_rayMap (u : V → E) (h : E →ₗ[ℝ] ℝ) (w : V → ℝ) :
    h (rayMap u w) = ∑ v, w v * h (u v) := by
  simp [rayMap_apply, map_sum, map_smul, smul_eq_mul]

namespace IsRayCert

variable {u : V → E} {F : ι → Finset V}

/-- **A ray certificate makes the cone map injective on the cone.** -/
theorem injOn (hc : IsRayCert u F) : InjOn (rayMap u) {w | InCone F w} := by
  rintro w ⟨hw0, i, hi⟩ w' ⟨hw0', j, hj⟩ heq
  obtain ⟨h, hpos, hzero, hneg⟩ := hc.sep i j
  have e1 := map_rayMap u h w
  have e2 := map_rayMap u h w'
  -- `h` is nonnegative on the image of `w` and nonpositive on the image of `w'`
  obtain ⟨hA, hA'⟩ := sum_mul_nonneg_and hw0 hi hpos hzero
  obtain ⟨hB, hB'⟩ := sum_mul_nonneg_and (π := fun v => -h (u v)) hw0' hj
    (fun v hv hvi => neg_pos.2 (hneg v hv hvi))
    (fun v hv hvi => by rw [hzero v hvi hv, neg_zero])
  simp only [mul_neg, Finset.sum_neg_distrib, neg_nonneg, neg_eq_zero] at hB hB'
  have hsum : ∑ v, w v * h (u v) = 0 := by
    have := congrArg h heq
    rw [e1, e2] at this
    linarith
  have hsum' : ∑ v, w' v * h (u v) = 0 := by
    have := congrArg h heq
    rw [e1, e2] at this
    linarith
  have hwi := hA' hsum
  have hwi' := hB' hsum'
  -- both weights are supported on `F i`, where `u` is independent
  have hd := eq_zero_of_linearIndepOn (hc.indep i) (g := w - w') (fun v hv => by
      by_cases h1 : w v = 0
      · have h2 : w' v ≠ 0 := by simpa [h1] using hv
        exact hwi' v h2
      · exact hi v h1)
    (by
      have := heq
      simp only [rayMap_apply] at this
      simp [sub_smul, Finset.sum_sub_distrib, this])
  exact sub_eq_zero.1 hd

/-- A weight of mass one in the cone is not sent to `0`. -/
theorem rayMap_ne_zero (hc : IsRayCert u F) {w : V → ℝ} (hw : InCone F w)
    (h1 : ∑ v, w v = 1) : rayMap u w ≠ 0 := by
  intro h
  have h0 : InCone F (0 : V → ℝ) := ⟨fun _ => le_rfl, hw.2.choose, fun v hv => (hv rfl).elim⟩
  have := hc.injOn hw h0 (by rw [h, map_zero])
  rw [this] at h1
  simp at h1

/-- **Injectivity on rays**: two weights of mass one in the cone whose images are positive
multiples of each other are equal. -/
theorem eq_of_rayMap_eq_smul (hc : IsRayCert u F) {w w' : V → ℝ} (hw : InCone F w)
    (hw' : InCone F w') (h1 : ∑ v, w v = 1) (h1' : ∑ v, w' v = 1) {c : ℝ} (hc0 : 0 < c)
    (h : rayMap u w = c • rayMap u w') : w = w' := by
  have he := hc.injOn hw (hw'.smul hc0.le) (by rw [h, map_smul])
  have hcc : c = 1 := by
    have := congrArg (fun g : V → ℝ => ∑ v, g v) he
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h1, h1', mul_one] at this
    exact this.symm
  rw [he, hcc, one_smul]

omit [Fintype V] in
/-- Ray certificates can be relabelled along an equivalence of vertex sets. -/
theorem comp_equiv (hc : IsRayCert u F) {V' : Type*} (e : V' ≃ V) :
    IsRayCert (u ∘ e) (fun i => (F i).map e.symm.toEmbedding) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rw [Finset.coe_map, linearIndepOn_equiv]
    convert hc.indep i using 1
    ext v
    simp
  · obtain ⟨h, h1, h2, h3⟩ := hc.sep i j
    refine ⟨h, fun v hv hv' => ?_, fun v hv hv' => ?_, fun v hv hv' => ?_⟩ <;>
      simp only [Finset.mem_map_equiv, Equiv.symm_symm] at hv hv' <;>
      simp only [Function.comp_apply]
    exacts [h1 _ hv hv', h2 _ hv hv', h3 _ hv hv']

end IsRayCert

omit [Fintype V] in
/-- **The convex-position certificate.**  If every facet lies in a vertex set `S` and has a
linear form `n i` with height `c i > 0`, equal to `c i` at the vectors of the facet and smaller
at the vectors of the other vertices of `S`, and each facet is linearly independent, the family is
a ray certificate. -/
theorem isRayCert_of_normals {u : V → E} {F : ι → Finset V} (S : Finset V)
    (hFS : ∀ i, F i ⊆ S) (hind : ∀ i, LinearIndepOn ℝ u (F i : Set V))
    (n : ι → E →ₗ[ℝ] ℝ) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (heq : ∀ i, ∀ v ∈ F i, n i (u v) = c i) (hlt : ∀ i, ∀ v ∈ S, v ∉ F i → n i (u v) < c i) :
    IsRayCert u F := by
  refine ⟨hind, fun i j => ⟨(c i)⁻¹ • n i - (c j)⁻¹ • n j, ?_, ?_, ?_⟩⟩
  · intro v hv hvj
    have h1 := heq i v hv
    have h2 := hlt j v (hFS i hv) hvj
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h1,
      inv_mul_cancel₀ (hc i).ne', sub_pos]
    rw [inv_mul_lt_iff₀ (hc j), mul_one]
    exact h2
  · intro v hv hvj
    simp [heq i v hv, heq j v hvj, (hc i).ne', (hc j).ne']
  · intro v hv hvi
    have h1 := heq j v hv
    have h2 := hlt i v (hFS j hv) hvi
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, h1,
      inv_mul_cancel₀ (hc j).ne', sub_neg]
    rw [inv_mul_lt_iff₀ (hc i), mul_one]
    exact h2

/-- **Marks, checked per facet.**  Let the vectors of the vertices of `M` on the facets lie in a
submodule `W`, and let each facet `F i` carry a linear form vanishing on `W` and positive at the
vectors of its vertices outside `M`.  A weight in the cone is sent into `W` exactly when it is
supported on `M`. -/
theorem rayMap_mem_iff {u : V → E} {F : ι → Finset V} (W : Submodule ℝ E) (M : Set V)
    (hM : ∀ i, ∀ v ∈ F i, v ∈ M → u v ∈ W)
    (hℓ : ∀ i, ∃ ℓ : E →ₗ[ℝ] ℝ, (∀ x ∈ W, ℓ x = 0) ∧ ∀ v ∈ F i, v ∉ M → 0 < ℓ (u v))
    {w : V → ℝ} (hw : InCone F w) : rayMap u w ∈ W ↔ ∀ v, w v ≠ 0 → v ∈ M := by
  classical
  obtain ⟨hw0, i, hi⟩ := hw
  constructor
  · intro hW
    obtain ⟨ℓ, hℓW, hℓpos⟩ := hℓ i
    obtain ⟨-, h⟩ := sum_mul_nonneg_and (t := (F i).filter (· ∈ M)) hw0 hi
      (fun v hv hvt => hℓpos v hv fun hvM => hvt (Finset.mem_filter.2 ⟨hv, hvM⟩))
      (fun v hv hvt => by
        rw [hℓW _ (hM i v hv (Finset.mem_filter.1 hvt).2)])
    intro v hv
    exact (Finset.mem_filter.1 (h (by rw [← map_rayMap]; exact hℓW _ hW) v hv)).2
  · intro hsupp
    rw [rayMap_apply]
    refine W.sum_mem fun v _ => ?_
    by_cases hv : w v = 0
    · simp [hv]
    · exact W.smul_mem _ (hM i v (hi v hv) (hsupp v hv))

/-- **Every ray meets the cone at mass one**, when the image of the cone is a neighbourhood of
the origin. -/
theorem exists_rayMap_eq_smul [TopologicalSpace E] [ContinuousSMul ℝ E] {u : V → E}
    {F : ι → Finset V} (hN : rayMap u '' {w | InCone F w} ∈ 𝓝 (0 : E)) {q : E} (hq : q ≠ 0) :
    ∃ w, InCone F w ∧ ∑ v, w v = 1 ∧ ∃ c : ℝ, 0 < c ∧ rayMap u w = c • q := by
  have ht : Tendsto (fun δ : ℝ => δ • q) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => δ • q) (𝓝 0) (𝓝 ((0 : ℝ) • q)) :=
      (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨δ, hδmem, hδ⟩ := ((ht.eventually hN).and self_mem_nhdsWithin).exists
  obtain ⟨w, hw, hwq⟩ := hδmem
  have hδ0 : (0 : ℝ) < δ := hδ
  set m := ∑ v, w v with hm
  have hm0 : m ≠ 0 := by
    intro h0
    have hw0 : w = 0 := funext fun v =>
      (Finset.sum_eq_zero_iff_of_nonneg fun v _ => hw.1 v).1 h0 v (Finset.mem_univ v)
    rw [hw0, map_zero] at hwq
    apply hq
    have h := congrArg (fun x => δ⁻¹ • x) hwq
    simp only [smul_zero, smul_smul, inv_mul_cancel₀ hδ0.ne', one_smul] at h
    exact h.symm
  have hmpos : 0 < m := lt_of_le_of_ne (Finset.sum_nonneg fun v _ => hw.1 v) (Ne.symm hm0)
  refine ⟨m⁻¹ • w, hw.smul (inv_nonneg.2 hmpos.le), ?_, m⁻¹ * δ, mul_pos (inv_pos.2 hmpos) hδ0, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hm, inv_mul_cancel₀ hm0]
  · rw [map_smul, hwq, smul_smul]

end FCT.Geometry
