module

public import FCT.Alexander.PetalNest
public import FCT.Alexander.CapSide

/-!
# Flat moves of relaxed thin pieces

Part of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10). This file proves
the named Prop `FlatCapMoveAt` of `FCT.Alexander.PetalNest`: a flat cap `E` at the level of the
vertex `p` with `p ∉ E` is moved off the level by a compression at a nearby regular height,
keeping all caps flat.

* **Stacks along the rim** (`exists_rimStack`): on the side where the piece leaves `E`
  (`IsPetalThinInput.exists_side`), the piece contains a vertex-free stack of simple level
  polygons whose bottom polygon lies in `E`. It comes from the cross cycles of the triangulation
  just above a rim point (`IsCrossCycle`), followed down to the level of `p` by the good levels;
  the bottom polygon lies in `E` by a uniform speed bound on the level polygons
  (`exists_mem_stackLevel_norm_sub_le`, `exists_crossStackDir_bound`), so the cycle uses no edge
  at `p`.
* **The flat disk** (`exists_flatCompression_zero`, `exists_flatCompression`): the planar disk of a
  level polygon of the stack at a nearby height meets the piece only in its rim. The capped stack
  is a sphere in the piece (invariance of domain, `IsLocallyPlanar.eq_of_subset`), and the ball it
  bounds contains the level disks (`IsPLBallFilling.prism_subset_of_level`). The piece of the
  compression on the side of `E` bounds a ball, and meets the level of `p` only in `E`.
* **Flat moves** (`flatCapMoveAt`): the other piece, with the new flat cap and the window shrunk
  away from its height, is a relaxed thin piece in the same slab with the same level data and one
  flat level cap fewer; the compression step (`IsCompression.exists_isPLBallFilling`) returns the
  ball.
* **Assembly** (`AlexanderSaddlePetalNestReduction`): the rim-disk case, the touching rim case, and
  the nested petals (`PetalNestedAt`) at the saddle vertices, with
  `alexanderSaddleNestReduction_of_petalNestReduction` and
  `ballFilling_three_of_saddlePetalNestReduction`.

The cone push of `FCT.Alexander.CapCone` is not used. Only Mathlib and `TauCeti` are imported
(with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Level polygons of a stack move at bounded speed -/

section StackNear

variable {n : ℕ} {q w : ℕ → Fin 2 → ℝ}

/-- **Level polygons of a stack move at bounded speed.** If every velocity `w i` has norm at most
`M`, every point of the level polygon at `s` is within `|t - s| * (1 + M)` of a point of the level
polygon at `t`. -/
theorem exists_mem_stackLevel_norm_sub_le (hn : n ≠ 0) {M : ℝ} (hM : ∀ i < n, ‖w i‖ ≤ M)
    {s t : ℝ} {y : Fin 3 → ℝ} (hy : y ∈ stackLevel n q w s) :
    ∃ y' ∈ stackLevel n q w t, ‖y' - y‖ ≤ |t - s| * (1 + M) := by
  obtain ⟨h0, hy⟩ := hy
  have h0' : y 0 = s := h0
  rw [stackPolygon, polygonSet_map_range _ hn] at hy
  obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 hy
  rw [segment_eq_image] at hyi
  obtain ⟨θ, hθI, hθ⟩ := hyi
  have hi' : i < n := Finset.mem_range.1 hi
  have hj : cycSucc n i < n := cycSucc_lt hn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i hi')
  set z : Fin 2 → ℝ := (1 - θ) • stackVertex q w t i + θ • stackVertex q w t (cycSucc n i)
  refine ⟨Fin.cons t z, ⟨by simp, ?_⟩, ?_⟩
  · simp only [Fin.tail_cons]
    rw [stackPolygon, polygonSet_map_range _ hn]
    exact mem_iUnion₂.2 ⟨i, hi, by rw [segment_eq_image]; exact ⟨θ, hθI, rfl⟩⟩
  have htail : z - Fin.tail y = (t - s) • ((1 - θ) • w i + θ • w (cycSucc n i)) := by
    simp only at hθ
    rw [← hθ]
    simp only [z, stackVertex]
    module
  have hnorm : ‖z - Fin.tail y‖ ≤ |t - s| * M := by
    rw [htail, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc ‖(1 - θ) • w i + θ • w (cycSucc n i)‖ ≤ (1 - θ) * M + θ * M := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg (by linarith [hθI.2])]
            exact mul_le_mul_of_nonneg_left (hM i hi') (by linarith [hθI.2])
          · rw [norm_smul, Real.norm_of_nonneg hθI.1]
            exact mul_le_mul_of_nonneg_left (hM _ hj) hθI.1
      _ = M := by ring
  have hC : 0 ≤ |t - s| * (1 + M) := mul_nonneg (abs_nonneg _) (by linarith)
  refine (pi_norm_le_iff_of_nonneg hC).2 fun k => ?_
  refine Fin.cases ?_ (fun j => ?_) k
  · simp only [Pi.sub_apply, Fin.cons_zero, h0', Real.norm_eq_abs]
    nlinarith [abs_nonneg (t - s)]
  · have : (Fin.cons t z - y : Fin 3 → ℝ) j.succ = (z - Fin.tail y) j := by
      simp [Fin.tail]
    rw [this]
    refine (norm_le_pi_norm (z - Fin.tail y) j).trans (hnorm.trans ?_)
    nlinarith [abs_nonneg (t - s)]

end StackNear

/-! ### The stack along the rim of a flat cap -/

section RimStack

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}

/-- A bound for the stack velocities of the edges of a finite complex. -/
theorem exists_crossStackDir_bound (hKf : K.faces.Finite) :
    ∃ M : ℝ, ∀ u ∈ K.vertices, ∀ v ∈ K.vertices, ‖Fin.tail (crossDir heightZero (u, v))‖ ≤ M := by
  classical
  set V := (finite_vertices_of_finite hKf).toFinset
  refine ⟨∑ u ∈ V, ∑ v ∈ V, ‖Fin.tail (crossDir heightZero (u, v))‖, fun u hu v hv => ?_⟩
  have hu' : u ∈ V := (Set.Finite.mem_toFinset _).2 hu
  have hv' : v ∈ V := (Set.Finite.mem_toFinset _).2 hv
  calc ‖Fin.tail (crossDir heightZero (u, v))‖
      ≤ ∑ v' ∈ V, ‖Fin.tail (crossDir heightZero (u, v'))‖ :=
        Finset.single_le_sum (f := fun v' => ‖Fin.tail (crossDir heightZero (u, v'))‖)
          (fun _ _ => norm_nonneg _) hv'
    _ ≤ _ := Finset.single_le_sum (f := fun u' => ∑ v' ∈ V, ‖Fin.tail (crossDir heightZero (u', v'))‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) hu'

/-- **The stack along the rim of a flat cap** (first coordinate as height). Let `p` be the only
vertex of `K` with height in `[a, b]`, and `E ⊆ S` a PL disk in the level of `p` missing `p`,
which `S` leaves upwards. Assume `S ⊆ |K| ∪ C` with `C` closed at the heights `H`, and that the
slice of `S` at the level of `p` lies in `E ∪ R` with `R` closed and disjoint from `E`. Then for
every `ε > 0` there is a planar stack over `[p₀, x₁]`, `x₁ < p₀ + ε`, simple at every level, whose
side lies in `S` and whose bottom polygon lies in `E`.

Proof: a point `x ∈ S \ E` close to a rim point `y` of `E` lies in `|K|` just above the level, and
its component in a vertex-free slab above `p` is swept by a cross cycle, whose levels lie in `S`
down to the level of `p` (no cap height in between). The bottom polygon comes within
`(x₀ - p₀)(1 + M) + |x - y|` of `y` (`exists_mem_stackLevel_norm_sub_le`), so it meets `E` and not
`R`, hence lies in `E`. So it misses `p`: no crossing edge starts at `p`, and the cross cycle is
one of the faces away from `p` over a slab around the level (`IsCrossCycle.awayComplex`). -/
theorem exists_rimStack (hKf : K.faces.Finite) (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ}
    (hp : p ∈ K.vertices) {a b : ℝ} (hpa : a < p 0) (hpb : p 0 < b)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {S C R E : Set (Fin 3 → ℝ)} {H : Finset ℝ}
    (hSl : IsLocallyPlanar S) (hSc : IsClosed S) (hC : IsClosed C) (hCH : ∀ y ∈ C, y 0 ∈ H)
    (hcov : S ⊆ K.space ∪ C) (Ψ : PLHomeo E (closedDisk 2)) (hES : E ⊆ S)
    (hEl : ∀ x ∈ E, x 0 = p 0) (hpE : p ∉ E)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ S → x ∉ E → p 0 < x 0) (hR : IsClosed R)
    (hER : Disjoint E R) (hSR : ∀ x ∈ S, x 0 = p 0 → x ∈ E ∨ x ∈ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (q w : ℕ → Fin 2 → ℝ) (x₁ : ℝ), p 0 < x₁ ∧ x₁ < p 0 + ε ∧ IsStackPlanar m q w ∧
      (∀ t ∈ Icc (p 0) x₁, IsSimplePolygon (stackPolygon m q w t)) ∧
      stackSide m q w (p 0) x₁ ⊆ S ∧ stackLevel m q w (p 0) ⊆ E := by
  classical
  obtain ⟨M, hM⟩ := exists_crossStackDir_bound hKf
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM p hp p hp)
  -- no cap height just above the level
  obtain ⟨g, hg, hgH⟩ : ∃ g > 0, ∀ h ∈ H, h ∉ Ioo (p 0) (p 0 + g) := by
    obtain ⟨δ, hδ, hH⟩ := exists_pos_forall_le (H.filter (p 0 < ·)) (fun h => h - p 0)
      fun h hh => sub_pos.2 (Finset.mem_filter.1 hh).2
    refine ⟨δ, hδ, fun h hh hI => ?_⟩
    have := hH h (Finset.mem_filter.2 ⟨hh, hI.1⟩)
    linarith [hI.2]
  -- a rim point and a nearby point of `S` off `E`
  obtain ⟨y, hyR⟩ := chartRim_nonempty Ψ
  have hyE : y ∈ E := chartRim_subset Ψ hyR
  have hyR' : y ∉ R := Set.disjoint_left.1 hER hyE
  obtain ⟨ρ, hρ, hρR⟩ := Metric.isOpen_iff.1 hR.isOpen_compl y hyR'
  obtain ⟨r₁, hr₁, hside'⟩ := Metric.eventually_nhds_iff.1 (hside y hyE)
  set r := min (min r₁ (ρ / (2 + M))) (min (min ε g) (b - p 0)) / 2 with hrdef
  have h2M : 0 < 2 + M := by linarith
  have hr : 0 < r := by
    rw [hrdef]
    have : 0 < ρ / (2 + M) := div_pos hρ h2M
    have : 0 < b - p 0 := by linarith
    positivity
  have hr₁' : r < r₁ := by
    rw [hrdef]; linarith [min_le_left (min r₁ (ρ / (2 + M))) (min (min ε g) (b - p 0)),
      min_le_left r₁ (ρ / (2 + M)), hr]
  have hrρ : r * (2 + M) < ρ := by
    have h1 : r < ρ / (2 + M) := by
      rw [hrdef]; linarith [min_le_left (min r₁ (ρ / (2 + M))) (min (min ε g) (b - p 0)),
        min_le_right r₁ (ρ / (2 + M)), hr]
    rwa [lt_div_iff₀ h2M] at h1
  have hrε : r < ε := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - p 0)),
      min_le_left (min ε g) (b - p 0), min_le_left ε g, hr]
  have hrg : r < g := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - p 0)),
      min_le_left (min ε g) (b - p 0), min_le_right ε g, hr]
  have hrb : r < b - p 0 := by
    rw [hrdef]; linarith [min_le_right (min r₁ (ρ / (2 + M))) (min (min ε g) (b - p 0)),
      min_le_right (min ε g) (b - p 0), hr]
  have hcl : y ∈ closure (S \ E) :=
    chartRim_subset_closure_sdiff (ℓ := heightZero) heightZero_ne_zero hSl Ψ hEl hES hyR
  obtain ⟨x, ⟨hxS, hxE⟩, hxy⟩ := Metric.mem_closure_iff.1 hcl r hr
  rw [dist_comm] at hxy
  have hx0 : p 0 < x 0 := hside' (hxy.trans hr₁') hxS hxE
  have hx0' : x 0 - p 0 < r := by
    have h1 : dist (x 0) (y 0) ≤ dist x y := dist_le_pi_dist x y 0
    rw [Real.dist_eq, hEl y hyE] at h1
    linarith [le_abs_self (x 0 - p 0)]
  have hxH : x 0 ∉ H := fun h => hgH _ h ⟨hx0, by linarith⟩
  have hxC : x ∉ C := fun h => hxH (hCH x h)
  have hxK : x ∈ K.space := (hcov hxS).resolve_right hxC
  have hxb : x 0 < b := by linarith
  -- no vertex in the slabs above `p`
  have hvs : ∀ s, p 0 < s → ∀ v ∈ K.vertices, heightZero v ∉ Icc s (x 0) := by
    intro s hs v hvK hvI
    rw [heightZero_apply] at hvI
    by_cases hvp : v = p
    · rw [hvp] at hvI; linarith [hvI.1]
    · exact hv v hvK hvp ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
  set s₀ := (p 0 + x 0) / 2 with hs₀def
  have hs₀ : p 0 < s₀ := by rw [hs₀def]; linarith
  have hs₀x : s₀ < x 0 := by rw [hs₀def]; linarith
  obtain ⟨m, Ec, hEc, hcomp⟩ := connectedComponentIn_slab_eq_crossSide_of_edge (ℓ := heightZero)
    hKf (fun t _ => hKS.isSurfaceEdgeAt (by norm_num) hKf) (hvs s₀ hs₀) hs₀x.le hxK
    (show heightZero x ∈ Icc s₀ (x 0) from ⟨hs₀x.le, le_rfl⟩)
  have hxCs : x ∈ crossSide heightZero m Ec s₀ (x 0) := by
    rw [← hcomp]
    exact mem_connectedComponentIn ⟨hxK, ⟨hs₀x.le, le_rfl⟩⟩
  -- every crossing edge starts at `p` or below the slab
  have hvert : ∀ i < m, (Ec i).1 ∈ K.vertices ∧ (Ec i).2 ∈ K.vertices := fun i hi =>
    ⟨K.down_closed (hEc.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (by simp),
     K.down_closed (hEc.isCrossEdge i hi).1
      (Finset.singleton_subset_iff.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (by simp)⟩
  have hlow : ∀ i < m, (Ec i).1 = p ∨ (Ec i).1 0 < a := by
    intro i hi
    by_cases hip : (Ec i).1 = p
    · exact Or.inl hip
    refine Or.inr ?_
    have h1 := (hEc.isCrossEdge i hi).2.1
    by_contra hge
    exact hv _ (hvert i hi).1 hip ⟨le_of_not_gt hge, by rw [heightZero_apply] at h1; linarith⟩
  have hcyc : ∀ s ∈ Ioc (p 0) (x 0), IsCrossCycle K heightZero s (x 0) m Ec := fun s hs =>
    hEc.of_apply_lt (fun i hi => by
      rcases hlow i hi with h | h
      · rw [h]; exact hs.1
      · rw [heightZero_apply]; linarith [hs.1]) fun i hi => (hEc.isCrossEdge i hi).2.2
  set qq := crossStackBase Ec
  set ww := crossStackDir Ec
  have hm : m ≠ 0 := hEc.ne_zero
  have hxP : x ∈ stackLevel m qq ww (x 0) := by
    rw [hEc.crossSide_eq_stackSide (hvs s₀ hs₀)] at hxCs
    exact mem_stackLevel_of_mem_stackSide hxCs
  have hsideK : ∀ s ∈ Ioc (p 0) (x 0), stackSide m qq ww s (x 0) ⊆ K.space := by
    intro s hs
    rw [← (hcyc s hs).crossSide_eq_stackSide (hvs s hs.1)]
    intro z hz
    exact ((hcyc s hs).polygonSet_subset (hvs s hs.1) hz.1 hz.2).1
  -- the levels above `p` lie in `S`: no cap height in between
  have hgood : ∀ s ∈ Ioc (p 0) (x 0), stackLevel m qq ww s ⊆ S := by
    intro s hs
    have hP := (IsLevelFamily.stackLevel (u := s) (t := x 0) (p := qq) (w := ww) hm).mono_set
      (hsideK s hs)
    rcases hP.exists_good_below_of_isClosed hKS hSl hSc hC hCH hcov hxS hxP hxH
        ⟨hs.2, le_rfl⟩ with hall | ⟨α, hα, -, hαC⟩
    · exact hall s ⟨le_rfl, hs.2⟩
    · exfalso
      obtain ⟨z, hz⟩ := stackLevel_nonempty hm (p := qq) (w := ww) α
      have h1 := hCH z (hαC hz)
      rw [apply_zero_of_mem_stackLevel hz] at h1
      exact hgH α h1 ⟨by linarith [hα.1, hs.1], by linarith [hα.2]⟩
  have hbot : stackLevel m qq ww (p 0) ⊆ S :=
    (IsLevelFamily.stackLevel (u := p 0) (t := x 0) (p := qq) (w := ww) hm).subset_of_mem_closure
      hSc ⟨le_rfl, hx0.le⟩ (A := Ioc (p 0) (x 0)) (fun s hs => ⟨hs.1.le, hs.2⟩)
      (by rw [closure_Ioc hx0.ne]; exact left_mem_Icc.2 hx0.le) hgood
  -- the bottom polygon comes close to `y`, so it lies in `E`
  have hww : ∀ i < m, ‖ww i‖ ≤ M := fun i hi => hM _ (hvert i hi).1 _ (hvert i hi).2
  obtain ⟨y', hy'P, hy'⟩ := exists_mem_stackLevel_norm_sub_le hm hww hxP (t := p 0)
  have hy'R : y' ∉ R := by
    refine hρR ?_
    rw [Metric.mem_ball]
    have h1 : dist y' y ≤ dist y' x + dist x y := dist_triangle _ _ _
    rw [dist_eq_norm y' x] at h1
    have h2 : |p 0 - x 0| = x 0 - p 0 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
    rw [h2] at hy'
    have h3 : (x 0 - p 0) * (1 + M) ≤ r * (1 + M) :=
      mul_le_mul_of_nonneg_right hx0'.le (by linarith)
    have h4 : r * (2 + M) = r * (1 + M) + r := by ring
    linarith
  have hy'E : y' ∈ E :=
    (hSR y' (hbot hy'P) (apply_zero_of_mem_stackLevel hy'P)).resolve_right hy'R
  have hEc' : IsClosed E := (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  have hbotE : stackLevel m qq ww (p 0) ⊆ E := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_stackLevel (n := m) (p := qq) (w := ww) (p 0)) E R hEc' hR
        (fun z hz => hSR z (hbot hz) (apply_zero_of_mem_stackLevel hz))
        (by rw [hER.inter_eq, inter_empty]) with h | h
    · exact h
    · exact absurd (h hy'P) hy'R
  -- so no crossing edge starts at `p`
  have hnp : ∀ i < m, (Ec i).1 ≠ p := by
    intro i hi hip
    apply hpE
    apply hbotE
    refine mem_prism.2 ⟨rfl, ?_⟩
    have hvx : stackVertex qq ww (p 0) i = Fin.tail p := by
      rw [stackVertex_crossStack, hip, crossPoint_eq]
      simp
    rw [← hvx]
    exact mem_polygonSet_of_mem (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  -- the cross cycle of the faces away from `p` over a slab around the level
  set a₂ := (a + p 0) / 2 with ha₂
  have ha₂p : a₂ < p 0 := by rw [ha₂]; linarith
  have haa₂ : a < a₂ := by rw [ha₂]; linarith
  have hx1 : IsCrossCycle K heightZero s₀ (x 0) m Ec := hEc
  have hE' : IsCrossCycle (awayComplex K p) heightZero a₂ (x 0) m Ec :=
    (hEc.of_apply_lt (a' := a₂) (b' := x 0) (fun i hi => by
        rcases hlow i hi with h | h
        · exact absurd h (hnp i hi)
        · rw [heightZero_apply]; linarith)
      fun i hi => (hEc.isCrossEdge i hi).2.2).awayComplex (by linarith) fun i hi =>
        ⟨hnp i hi, fun h => by
          have := (hEc.isCrossEdge i hi).2.2
          rw [h, heightZero_apply] at this
          linarith⟩
  have hva : ∀ v ∈ (awayComplex K p).vertices, heightZero v ∉ Icc a₂ (x 0) := fun v hv' hI =>
    hv v (mem_vertices_of_mem_awayComplex hv').1 (mem_vertices_of_mem_awayComplex hv').2
      ⟨by rw [heightZero_apply] at hI; linarith [hI.1], by rw [heightZero_apply] at hI; linarith [hI.2]⟩
  refine ⟨m, qq, ww, x 0, hx0, by linarith, hE'.isStackPlanar (by linarith),
    fun t ht => hE'.isSimplePolygon_stack hva ⟨by linarith [ht.1], ht.2⟩, fun z hz => ?_, hbotE⟩
  have hzP : z ∈ stackLevel m qq ww (z 0) := mem_stackLevel_of_mem_stackSide hz
  rcases eq_or_lt_of_le hz.1.1 with h | h
  · rw [← h] at hzP
    exact hbot hzP
  · exact hgood (z 0) ⟨h, hz.1.2⟩ hzP

end RimStack

/-! ### Level slices of a ball -/

section LevelSlice

/-- The side of a stack over an interval is preconnected. -/
theorem isPreconnected_stackSide {n : ℕ} {q w : ℕ → Fin 2 → ℝ} (hn : n ≠ 0) {a b : ℝ}
    (hab : a ≤ b) : IsPreconnected (stackSide n q w a b) := by
  obtain ⟨x₀, hx₀⟩ := stackLevel_nonempty hn (p := q) (w := w) a
  refine isPreconnected_of_forall x₀ fun y hy => ?_
  obtain ⟨γ, hγ, hγy, hγP⟩ := exists_curve_stackLevel hn (mem_stackLevel_of_mem_stackSide hy)
  refine ⟨stackLevel n q w a ∪ γ '' Icc a (y 0), union_subset
    (stackLevel_subset_stackSide ⟨le_rfl, hab⟩) ?_, Or.inl hx₀,
    Or.inr ⟨y 0, ⟨hy.1.1, le_rfl⟩, hγy⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact stackLevel_subset_stackSide ⟨hs.1, hs.2.trans hy.1.2⟩ (hγP s)
  · exact (isPreconnected_stackLevel a).union (γ a) (hγP a) ⟨a, ⟨le_rfl, hy.1.1⟩, rfl⟩
      (isPreconnected_Icc.image γ hγ.continuousOn)

/-- **A ball contains the planar filling of a level circle of its frontier.** Let `B` fill
`Y ⊆ ℝ³`, and let the level `h` of `Y` be `{h} × C`, with `C` a PL circle of the plane filled by
`D`. If the interior of `B` meets the level `h`, then `{h} × D ⊆ B`. The slice of `B` has its
planar frontier in `C`, so it lies in `D` (`TauCeti.subset_filledHull_of_frontier_subset`); the
slice of the interior is then open and closed in the open disk `D \ C`. -/
theorem IsPLBallFilling.prism_subset_of_level {Y B : Set (Fin 3 → ℝ)} (hB : IsPLBallFilling 3 Y B)
    {h : ℝ} {C D : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 C D) (φ : PLHomeo C (diskBoundary 2))
    (hY : ∀ x ∈ Y, x 0 = h → Fin.tail x ∈ C) (hCY : ∀ y ∈ C, (Fin.cons h y : Fin 3 → ℝ) ∈ Y)
    (hint : ∃ x ∈ interior B, x 0 = h) : FCT.Geometry.prism {h} D ⊆ B := by
  set ι : (Fin 2 → ℝ) → (Fin 3 → ℝ) := fun y => Fin.cons h y with hι
  have hιc : Continuous ι := by rw [hι]; fun_prop
  have hBc : IsClosed B := hB.isCompact.isClosed
  set K' := ι ⁻¹' B
  set U' := ι ⁻¹' interior B
  have hK'c : IsClosed K' := hBc.preimage hιc
  have hU'o : IsOpen U' := isOpen_interior.preimage hιc
  have hU'K' : U' ⊆ K' := fun y (hy : ι y ∈ interior B) => (interior_subset hy : ι y ∈ B)
  have hfrB : frontier B = Y := hB.frontier_eq
  -- the planar frontier of the slice lies in `C`
  have hfr : frontier K' ⊆ C := by
    intro y hy
    have hyK : y ∈ K' := hK'c.frontier_subset hy
    have hyi : ι y ∉ interior B := fun h' =>
      hy.2 (interior_maximal hU'K' hU'o h')
    have hyY : ι y ∈ Y := by
      rw [← hfrB]
      exact ⟨subset_closure hyK, hyi⟩
    have := hY (ι y) hyY (by simp [hι])
    simpa [hι] using this
  -- so the slice lies in `D`
  have hKD : K' ⊆ D := by
    let e := planeEquiv.toHomeomorph
    have hT : IsCompact (Fin.tail '' B) := hB.isCompact.image (by fun_prop)
    have hK'T : K' ⊆ Fin.tail '' B := fun y hy => ⟨ι y, hy, by simp [hι]⟩
    have hbd : Bornology.IsBounded (e '' K') :=
      ((hT.image e.continuous).isBounded).subset (image_mono hK'T)
    have hsub := TauCeti.subset_filledHull_of_frontier_subset (K := e '' C) hbd
      (by rw [← e.image_frontier]; exact image_mono hfr)
    rw [hD.filledHull_eq φ] at hsub
    intro y hy
    obtain ⟨y', hy', hyy'⟩ := hsub ⟨y, hy, rfl⟩
    exact e.injective hyy' ▸ hy'
  -- the slice of the interior is all of the open disk
  have hU'C : ∀ y ∈ U', y ∉ C := fun y hy hyC =>
    hB.notMem_interior (hCY y hyC) hy
  have hintD : interior D = D \ C := hD.interior_eq
  have hsub : interior D ⊆ U' ∪ ι ⁻¹' Bᶜ := by
    intro y hy
    rw [hintD] at hy
    by_cases hyB : ι y ∈ B
    · left
      by_contra hyi
      have hyY : ι y ∈ Y := by
        rw [← hfrB, frontier, hBc.closure_eq]
        exact ⟨hyB, hyi⟩
      exact hy.2 (by simpa [hι] using hY (ι y) hyY (by simp [hι]))
    · exact Or.inr hyB
  obtain ⟨x, hxi, hx0⟩ := hint
  have hxU : Fin.tail x ∈ U' := by
    change ι (Fin.tail x) ∈ interior B
    have : ι (Fin.tail x) = x := by rw [hι, ← hx0]; exact Fin.cons_self_tail x
    rw [this]
    exact hxi
  have hxD : Fin.tail x ∈ interior D := by
    rw [hintD]
    exact ⟨hKD (hU'K' hxU), hU'C _ hxU⟩
  have hDU : interior D ⊆ U' :=
    hD.isPreconnected_interior.subset_left_of_subset_union hU'o (hBc.isOpen_compl.preimage hιc)
      (Set.disjoint_left.2 fun y hy hy' => hy' (interior_subset hy)) hsub ⟨_, hxD, hxU⟩
  have hDK : D ⊆ K' :=
    hD.subset_closure_interior.trans ((closure_mono (hDU.trans hU'K')).trans hK'c.closure_subset)
  intro z hz
  have : ι (Fin.tail z) = z := by
    rw [hι, ← mem_singleton_iff.1 hz.1]; exact Fin.cons_self_tail z
  rw [← this]
  exact hDK hz.2

end LevelSlice

/-! ### The flat compression along a stack -/

section FlatCompression

/-- **The flat compression along the stack at a cap** (first coordinate as height). Let `E ⊆ S` be
a PL disk in the level `c₀` of the PL sphere `S`, and let a planar stack over `[c₀, x₁]`, simple at
every level, have its side in `S` and its bottom polygon in `E`. Then for every `ε > 0` there is a
level `c₀ + τ`, `0 < τ < ε`, whose planar disk `E'` (the filling of the stack polygon) meets `S`
exactly in its rim, and for every splitting `S = D₁ ∪ D₂` along that rim with `E ⊆ D₁` and
`D₁ ∪ E'` a PL sphere, `D₁` meets the level `c₀` only in `E` and `D₁ ∪ E'` bounds a ball.

Proof: the capped stack `Y₀` over `[c₀, x₁]` bounds a ball `B₀` (`exists_stack_filling`). Below
the top, `Y₀` lies in `S`, so near `E` the sphere `S` lies in `Y₀` (invariance of domain); in
particular `E` is the bottom disk of `Y₀`. The ball `B₀` meets the level `c₀` in `E`, so near that
level it lies in a neighbourhood `U` of `E` where `S ⊆ Y₀`; the level disks of the stack lie in
`B₀` (`IsPLBallFilling.prism_subset_of_level`), hence meet `S` only in their rim. Finally the
capped stack over `[c₀, c₀ + τ]` lies in `D₁ ∪ E'` (its side is preconnected below the top level),
so it is that sphere (`IsLocallyPlanar.eq_of_subset`). -/
theorem exists_flatCompression_zero {S E : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3))
    (Ψ : PLHomeo E (closedDisk 2)) (hES : E ⊆ S) {c₀ : ℝ} (hEl : ∀ x ∈ E, x 0 = c₀) {n : ℕ}
    {q w : ℕ → Fin 2 → ℝ} {x₁ : ℝ} (hcx : c₀ < x₁) (hpl : IsStackPlanar n q w)
    (hsimple : ∀ t ∈ Icc c₀ x₁, IsSimplePolygon (stackPolygon n q w t))
    (hside : stackSide n q w c₀ x₁ ⊆ S) (hbot : stackLevel n q w c₀ ⊆ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧ ∃ (E' : Set (Fin 3 → ℝ)) (Ψ' : PLHomeo E' (closedDisk 2)),
      (∀ x ∈ E', x 0 = c₀ + τ) ∧ E' ∩ S = chartRim Ψ' ∧
      ∀ D₁ D₂ : Set (Fin 3 → ℝ), D₁ ∪ D₂ = S → D₁ ∩ D₂ = chartRim Ψ' → IsClosed D₁ →
        IsClosed D₂ → E ⊆ D₁ → Nonempty (PLHomeo (D₁ ∪ E') (diskBoundary 3)) →
        (∀ x ∈ D₁, x 0 = c₀ → x ∈ E) ∧ ∃ B, IsPLBallFilling 3 (D₁ ∪ E') B := by
  classical
  have hn : n ≠ 0 := by
    have := (hsimple c₀ ⟨le_rfl, hcx.le⟩).three_le_length
    simp only [stackPolygon, List.length_map, List.length_range] at this
    omega
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  obtain ⟨Da, hDa⟩ := (hsimple c₀ ⟨le_rfl, hcx.le⟩).exists_isPLBallFilling
  obtain ⟨Dx, hDx⟩ := (hsimple x₁ ⟨hcx.le, le_rfl⟩).exists_isPLBallFilling
  obtain ⟨B₀, hB₀⟩ := exists_stack_filling hcx hsimple hpl hDa hDx
  set Y₀ := stackSphere n q w c₀ x₁ Da Dx with hY₀
  have hPa : polygonSet (stackPolygon n q w c₀) ⊆ Da := hDa.subset
  have hDaE : FCT.Geometry.prism {c₀} Da ⊆ E := prism_subset_of_subset_disk Ψ hEl hDa hbot
  -- the level `c₀` of `Y₀` is the bottom disk
  have hY₀lev : ∀ x ∈ Y₀, x 0 = c₀ → x ∈ FCT.Geometry.prism {c₀} Da := by
    rintro x ((hx | hx) | hx) hx0
    · exact hx
    · exact ⟨mem_singleton_iff.2 hx0, hPa (by rw [← hx0]; exact hx.2)⟩
    · exact absurd ((mem_singleton_iff.1 hx.1).symm.trans hx0) hcx.ne'
  have hY₀S : Y₀ ∩ {x | x 0 < x₁} ⊆ S := by
    rintro x ⟨((hx | hx) | hx), hx1⟩
    · exact hES (hDaE hx)
    · exact hside hx
    · exact absurd (mem_singleton_iff.1 hx.1) (ne_of_lt hx1)
  have hY₀l : IsLocallyPlanar Y₀ := by
    obtain ⟨ψ⟩ := hB₀.nonempty_plHomeo_diskBoundary
    exact isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  have hWo : IsOpen {x : Fin 3 → ℝ | x 0 < x₁} := isOpen_lt (continuous_apply 0) continuous_const
  have hnbhd : ∀ y ∈ FCT.Geometry.prism {c₀} Da,
      ∃ O : Set (Fin 3 → ℝ), IsOpen O ∧ y ∈ O ∧ S ∩ O ⊆ Y₀ := fun y hy =>
    hY₀l.exists_isOpen_inter_subset hSl hWo hY₀S
      ⟨Or.inl (Or.inl hy), show y 0 < x₁ by rw [mem_singleton_iff.1 hy.1]; exact hcx⟩
  choose! O hO hyO hOY using hnbhd
  have hDac : IsClosed (FCT.Geometry.prism {c₀} Da) := by
    show IsClosed {x : Fin 3 → ℝ | x 0 ∈ ({c₀} : Set ℝ) ∧ Fin.tail x ∈ Da}
    exact (isClosed_singleton.preimage (continuous_apply 0)).inter
      (hDa.isCompact.isClosed.preimage (by fun_prop))
  obtain ⟨z₁, hz₁⟩ := stackLevel_nonempty hn (p := q) (w := w) c₀
  have hz₁D : z₁ ∈ FCT.Geometry.prism {c₀} Da := ⟨hz₁.1, hPa hz₁.2⟩
  -- `E` is the bottom disk
  have hEDa : E = FCT.Geometry.prism {c₀} Da := by
    refine Subset.antisymm ?_ hDaE
    set u := ⋃ y ∈ FCT.Geometry.prism {c₀} Da, O y
    have huE : ∀ z ∈ E, z ∈ u → z ∈ FCT.Geometry.prism {c₀} Da := by
      intro z hz hzu
      obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzu
      exact hY₀lev z (hOY y hy ⟨hES hz, hzy⟩) (hEl z hz)
    rcases isPreconnected_iff_subset_of_disjoint.1 Ψ.isPreconnected_of_closedDisk u
        (FCT.Geometry.prism {c₀} Da)ᶜ (isOpen_biUnion fun y hy => hO y hy) hDac.isOpen_compl
        (fun z _ => by
          by_cases h : z ∈ FCT.Geometry.prism {c₀} Da
          · exact Or.inl (mem_biUnion h (hyO z h))
          · exact Or.inr h)
        (eq_empty_of_forall_notMem fun z ⟨hz, hzu, hzc⟩ => hzc (huE z hz hzu)) with h | h
    · exact fun z hz => huE z hz (h hz)
    · exact absurd hz₁D (h (hDaE hz₁D))
  set U := {x : Fin 3 → ℝ | x 0 < x₁} ∩ ⋃ y ∈ E, O y with hUdef
  have hUo : IsOpen U := hWo.inter (isOpen_biUnion fun y hy => hO y (hEDa ▸ hy))
  have hEU : E ⊆ U := fun y hy =>
    ⟨show y 0 < x₁ by rw [hEl y hy]; exact hcx, mem_biUnion hy (hyO y (hEDa ▸ hy))⟩
  have hSU : ∀ x ∈ S, x ∈ U → x ∈ Y₀ := fun x hxS hxU => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxU.2
    exact hOY y (hEDa ▸ hy) ⟨hxS, hxy⟩
  -- the ball lies above the level `c₀` and meets it in `E`
  have hY₀ge : ∀ x ∈ Y₀, c₀ ≤ x 0 := by
    rintro x ((hx | hx) | hx)
    · exact (mem_singleton_iff.1 hx.1).ge
    · exact hx.1.1
    · rw [mem_singleton_iff.1 hx.1]; exact hcx.le
  have hB₀ge := hB₀.ge_of_forall_ge hY₀ge
  have hB₀lev : ∀ x ∈ B₀, x 0 = c₀ → x ∈ E := fun x hx hx0 =>
    hDaE (hY₀lev x (hB₀.mem_of_ge hB₀ge hx hx0) hx0)
  -- near the level `c₀`, the ball lies in `U`
  obtain ⟨m₀, hm₀, hm₀U⟩ : ∃ m₀, c₀ < m₀ ∧ ∀ x ∈ B₀, x 0 < m₀ → x ∈ U := by
    by_cases hne : (B₀ \ U).Nonempty
    · obtain ⟨z, hz, hzmin⟩ := (hB₀.isCompact.diff hUo).exists_isMinOn hne
        (continuous_apply 0).continuousOn
      refine ⟨z 0, lt_of_le_of_ne (hB₀ge z hz.1) fun h => hz.2 (hEU (hB₀lev z hz.1 h.symm)),
        fun x hx hxm => ?_⟩
      by_contra hxU
      have := hzmin ⟨hx, hxU⟩
      simp only [mem_ofPred_eq] at this
      linarith
    · refine ⟨c₀ + 1, by linarith, fun x hx _ => ?_⟩
      by_contra hxU
      exact hne ⟨x, hx, hxU⟩
  -- the compression level
  set τ := min ε (min (x₁ - c₀) (m₀ - c₀)) / 2 with hτ
  have hτ0 : 0 < τ := by
    have : 0 < x₁ - c₀ := by linarith
    have : 0 < m₀ - c₀ := by linarith
    positivity
  have hτε : τ < ε := by
    rw [hτ]; linarith [min_le_left ε (min (x₁ - c₀) (m₀ - c₀))]
  have hτx : c₀ + τ < x₁ := by
    have : τ < x₁ - c₀ := by
      rw [hτ]; linarith [min_le_right ε (min (x₁ - c₀) (m₀ - c₀)),
        min_le_left (x₁ - c₀) (m₀ - c₀)]
    linarith
  have hτm : c₀ + τ < m₀ := by
    have : τ < m₀ - c₀ := by
      rw [hτ]; linarith [min_le_right ε (min (x₁ - c₀) (m₀ - c₀)),
        min_le_right (x₁ - c₀) (m₀ - c₀)]
    linarith
  set h := c₀ + τ with hhdef
  have hch : c₀ < h := by linarith
  have hhI : h ∈ Icc c₀ x₁ := ⟨hch.le, hτx.le⟩
  obtain ⟨Dh, hDh⟩ := (hsimple h hhI).exists_isPLBallFilling
  obtain ⟨φh⟩ := hDh.nonempty_plHomeo_diskBoundary
  have hCh : polygonSet (stackPolygon n q w h) ⊆ Dh := hDh.subset
  obtain ⟨-, Φ, hΦ⟩ := id hDh
  set Ψ' := (PLHomeo.levelPrism h Dh).trans Φ
  have hrim : chartRim Ψ' = stackLevel n q w h := chartRim_levelPrism h Φ hΦ hCh
  -- the level disk lies in the ball
  have hY₀h : ∀ x ∈ Y₀, x 0 = h → Fin.tail x ∈ polygonSet (stackPolygon n q w h) := by
    rintro x ((hx | hx) | hx) hx0
    · exact absurd ((mem_singleton_iff.1 hx.1).symm.trans hx0) hch.ne
    · rw [← hx0]; exact hx.2
    · exact absurd ((mem_singleton_iff.1 hx.1).symm.trans hx0) hτx.ne'
  have hhY : ∀ y ∈ polygonSet (stackPolygon n q w h), (Fin.cons h y : Fin 3 → ℝ) ∈ Y₀ :=
    fun y hy => Or.inl (Or.inr ⟨by simpa using hhI, by simpa using hy⟩)
  have hint : ∃ x ∈ interior B₀, x 0 = h := by
    by_contra hno
    push Not at hno
    have hz₁B : z₁ ∈ B₀ := hB₀.subset (Or.inl (Or.inl hz₁D))
    obtain ⟨z₂, hz₂⟩ := stackLevel_nonempty hn (p := q) (w := w) x₁
    have hz₂B : z₂ ∈ B₀ := hB₀.subset (Or.inr ⟨hz₂.1, hDx.subset hz₂.2⟩)
    obtain ⟨a₁, ha₁, ha₁d⟩ := Metric.mem_closure_iff.1 (hB₀.subset_closure_interior hz₁B) τ hτ0
    obtain ⟨a₂, ha₂, ha₂d⟩ := Metric.mem_closure_iff.1 (hB₀.subset_closure_interior hz₂B)
      (x₁ - h) (by linarith)
    have h1 : a₁ 0 < h := by
      have h3 := dist_le_pi_dist z₁ a₁ 0
      rw [Real.dist_eq, mem_singleton_iff.1 hz₁.1] at h3
      linarith [neg_abs_le (c₀ - a₁ 0)]
    have h2 : h < a₂ 0 := by
      have h3 := dist_le_pi_dist z₂ a₂ 0
      rw [Real.dist_eq, mem_singleton_iff.1 hz₂.1] at h3
      linarith [le_abs_self (x₁ - a₂ 0)]
    have hsub : interior B₀ ⊆ {x | x 0 < h} ∪ {x | h < x 0} := fun x hx =>
      lt_or_gt_of_ne (hno x hx)
    have := hB₀.isPreconnected_interior.subset_left_of_subset_union
      (isOpen_lt (continuous_apply 0) continuous_const)
      (isOpen_lt continuous_const (continuous_apply 0))
      (Set.disjoint_left.2 fun x (h₁ : x 0 < h) (h₂ : h < x 0) => lt_asymm h₁ h₂) hsub
      ⟨a₁, ha₁, h1⟩
    exact absurd (this ha₂) (not_lt.2 h2.le)
  have hE'B : FCT.Geometry.prism {h} Dh ⊆ B₀ := hB₀.prism_subset_of_level hDh φh hY₀h hhY hint
  -- the level disk meets `S` in its rim
  have hE'S : FCT.Geometry.prism {h} Dh ∩ S = chartRim Ψ' := by
    rw [hrim]
    refine Subset.antisymm (fun x ⟨hx, hxS⟩ => ?_) fun x hx =>
      ⟨⟨hx.1, hCh hx.2⟩, hside (stackLevel_subset_stackSide hhI hx)⟩
    have hx0 : x 0 = h := mem_singleton_iff.1 hx.1
    have hxU := hm₀U x (hE'B hx) (by rw [hx0]; exact hτm)
    exact ⟨hx.1, hY₀h x (hSU x hxS hxU) hx0⟩
  refine ⟨τ, hτ0, hτε, FCT.Geometry.prism {h} Dh, Ψ', fun x hx => mem_singleton_iff.1 hx.1,
    hE'S, ?_⟩
  intro D₁ D₂ hU12 hI12 hD₁c hD₂c hED₁ hsph
  rw [hrim] at hI12
  -- the side of the stack up to `h` lies in `D₁`
  have hside₁ : stackSide n q w c₀ h ⊆ D₁ := by
    intro z hz
    rcases eq_or_lt_of_le hz.1.2 with hzh | hzh
    · have hzP : z ∈ stackLevel n q w h := by
        rw [← hzh]; exact mem_stackLevel_of_mem_stackSide hz
      have : z ∈ D₁ ∩ D₂ := by rw [hI12]; exact hzP
      exact this.1
    · have hA : IsPreconnected (stackSide n q w c₀ (z 0)) := isPreconnected_stackSide hn hz.1.1
      have hAS : stackSide n q w c₀ (z 0) ⊆ D₁ ∪ D₂ := by
        rw [hU12]
        exact fun y hy => hside ⟨⟨hy.1.1, hy.1.2.trans (hzh.le.trans hτx.le)⟩, hy.2⟩
      have hAI : stackSide n q w c₀ (z 0) ∩ (D₁ ∩ D₂) = ∅ := by
        rw [hI12]
        refine eq_empty_of_forall_notMem fun y ⟨hy, hy'⟩ => ?_
        have : y 0 = h := hy'.1
        linarith [hy.1.2]
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 hA D₁ D₂ hD₁c hD₂c hAS hAI with
        h₁ | h₂
      · exact h₁ ⟨⟨hz.1.1, le_rfl⟩, hz.2⟩
      · exfalso
        have hyA : z₁ ∈ stackSide n q w c₀ (z 0) := stackLevel_subset_stackSide ⟨le_rfl, hz.1.1⟩ hz₁
        have : z₁ ∈ D₁ ∩ D₂ := ⟨hED₁ (hbot hz₁), h₂ hyA⟩
        rw [hI12] at this
        have e1 : z₁ 0 = h := this.1
        have e2 : z₁ 0 = c₀ := hz₁.1
        linarith
  -- the capped stack up to `h` is the sphere `D₁ ∪ E'`
  obtain ⟨Bh, hBh⟩ := exists_stack_filling hch
    (fun t ht => hsimple t ⟨ht.1, ht.2.trans hτx.le⟩) hpl hDa hDh
  have hYsub : stackSphere n q w c₀ h Da Dh ⊆ D₁ ∪ FCT.Geometry.prism {h} Dh := by
    rintro x ((hx | hx) | hx)
    · exact Or.inl (hED₁ (hDaE hx))
    · exact Or.inl (hside₁ hx)
    · exact Or.inr hx
  obtain ⟨ψ₁⟩ := hsph
  have hYl : IsLocallyPlanar (stackSphere n q w c₀ h Da Dh) := by
    obtain ⟨ψ⟩ := hBh.nonempty_plHomeo_diskBoundary
    exact isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  have hYeq := hYl.eq_of_subset (isLocallyPlanar_of_homeomorph_diskBoundary ψ₁.homeo) hYsub
    (hBh.frontier_eq ▸ isClosed_frontier) ψ₁.isPreconnected_of_diskBoundary_three
    ⟨z₁, Or.inl (Or.inl hz₁D)⟩
  refine ⟨fun x hx hx0 => ?_, ⟨Bh, hYeq ▸ hBh⟩⟩
  have hxY : x ∈ stackSphere n q w c₀ h Da Dh := by rw [hYeq]; exact Or.inl hx
  rcases hxY with (hx' | hx') | hx'
  · exact hDaE hx'
  · exact hDaE ⟨mem_singleton_iff.2 hx0, hPa (by rw [← hx0]; exact hx'.2)⟩
  · exact absurd ((mem_singleton_iff.1 hx'.1).symm.trans hx0) hch.ne'

end FlatCompression

/-! ### The flat compression at a general height -/

section General

/-- **The flat compression at a flat cap** (general height `ℓ'`). Let `K₀` triangulate a PL
2-sphere, `p` the only vertex with `ℓ'`-height in `[a', b']`, `a' < ℓ' p < b'`, and `S` a PL
sphere with `S ⊆ |K₀| ∪ C` (`C` closed, at the heights `H`). Let `E ⊆ S` be a PL disk in the
level of `p` missing `p`, which `S` leaves upwards, and let the slice of `S` at that level lie in
`E ∪ R` with `R` closed and disjoint from `E`. Then for every `ε > 0` there is a level
`ℓ' p + τ`, `0 < τ < ε`, and a planar disk `E'` in it meeting `S` exactly in its rim, such that
for every splitting `S = D₁ ∪ D₂` along that rim with `E ⊆ D₁` and `D₁ ∪ E'` a PL sphere, `D₁`
meets the level of `p` only in `E` and `D₁ ∪ E'` bounds a ball. In coordinates this is
`exists_rimStack` followed by `exists_flatCompression_zero`. -/
theorem exists_flatCompression {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ' : ℓ' ≠ 0) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices)
    {a' b' : ℝ} (hpa : a' < ℓ' p) (hpb : ℓ' p < b')
    (hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ' v ∉ Icc a' b') {S C R E : Set (Fin 3 → ℝ)}
    {H : Finset ℝ} (φ : PLHomeo S (diskBoundary 3)) (hC : IsClosed C)
    (hCH : ∀ y ∈ C, ℓ' y ∈ H) (hcov : S ⊆ K₀.space ∪ C) (Ψ : PLHomeo E (closedDisk 2))
    (hES : E ⊆ S) (hEl : E ⊆ {x | ℓ' x = ℓ' p}) (hpE : p ∉ E)
    (hside : ∀ y ∈ E, ∀ᶠ x in 𝓝 y, x ∈ S → x ∉ E → ℓ' p < ℓ' x) (hR : IsClosed R)
    (hER : Disjoint E R) (hSR : ∀ x ∈ S, ℓ' x = ℓ' p → x ∈ E ∨ x ∈ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ < ε ∧ ∃ (E' : Set (Fin 3 → ℝ)) (Ψ' : PLHomeo E' (closedDisk 2)),
      E' ⊆ {x | ℓ' x = ℓ' p + τ} ∧ E' ∩ S = chartRim Ψ' ∧
      ∀ D₁ D₂ : Set (Fin 3 → ℝ), D₁ ∪ D₂ = S → D₁ ∩ D₂ = chartRim Ψ' → IsClosed D₁ →
        IsClosed D₂ → E ⊆ D₁ → Nonempty (PLHomeo (D₁ ∪ E') (diskBoundary 3)) →
        (∀ x ∈ D₁, ℓ' x = ℓ' p → x ∈ E) ∧ ∃ B, IsPLBallFilling 3 (D₁ ∪ E') B := by
  classical
  obtain ⟨A, hA⟩ := exists_continuousLinearEquiv_apply_zero ℓ' hℓ'
  set e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) := A.toContinuousAffineEquiv
  have he : ∀ x, e x 0 = ℓ' x := fun x => hA x
  have hes : ∀ x, ℓ' (e.symm x) = x 0 := fun x => by rw [← he, e.apply_symm_apply]
  set K := K₀.map e e.injective.injOn fun _ _ => ⟨e.toAffineEquiv.toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hKs : K.space = e '' K₀.space := Geometry.SimplicialComplex.space_map
  have hKv : K.vertices = e '' K₀.vertices := Geometry.SimplicialComplex.vertices_map
  have hKS : IsLocallyPlanar K.space := by
    obtain ⟨ψ⟩ := (nonempty_plHomeo_image_iff e).2 hK₀
    rw [hKs]
    exact isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  obtain ⟨φ₀⟩ := (nonempty_plHomeo_image_iff e (S := S)).2 ⟨φ⟩
  have hSl : IsLocallyPlanar (e '' S) := isLocallyPlanar_of_homeomorph_diskBoundary φ₀.homeo
  have hSc : IsClosed (e '' S) := (φ.isPolyhedralSet_of_diskBoundary.2.image e.continuous).isClosed
  have hp₀ : e p ∈ K.vertices := hKv ▸ mem_image_of_mem e hp
  have hv₀ : ∀ v ∈ K.vertices, v ≠ e p → v 0 ∉ Icc a' b' := by
    rw [hKv]
    rintro _ ⟨v, hv', rfl⟩ hvp
    rw [he]
    exact hv v hv' fun h => hvp (h ▸ rfl)
  have hC₀ : IsClosed (e '' C) := e.toHomeomorph.isClosedMap C hC
  have hCH₀ : ∀ y ∈ e '' C, y 0 ∈ H := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he]
    exact hCH y hy
  have hcov₀ : e '' S ⊆ K.space ∪ e '' C := by
    rintro _ ⟨y, hy, rfl⟩
    rcases hcov hy with h | h
    · exact Or.inl (hKs ▸ mem_image_of_mem e h)
    · exact Or.inr (mem_image_of_mem e h)
  set Ψ₀ := (PLHomeo.ofContinuousAffineEquiv e E).symm.trans Ψ
  have hE₀S : e '' E ⊆ e '' S := image_mono hES
  have hE₀l : ∀ x ∈ e '' E, x 0 = (e p) 0 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he, he]
    exact hEl hy
  have hpE₀ : e p ∉ e '' E := fun h => hpE (e.injective.mem_set_image.1 h)
  have hside₀ : ∀ y ∈ e '' E, ∀ᶠ x in 𝓝 y, x ∈ e '' S → x ∉ e '' E → (e p) 0 < x 0 := by
    rintro _ ⟨y, hy, rfl⟩
    have ht : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
      have := e.symm.continuous.tendsto (e y)
      rwa [e.symm_apply_apply] at this
    filter_upwards [ht.eventually (hside y hy)] with x hx hxS hxE
    have hxS' : e.symm x ∈ S := by
      obtain ⟨z, hz, rfl⟩ := hxS
      rwa [e.symm_apply_apply]
    have hxE' : e.symm x ∉ E := fun h => hxE ⟨e.symm x, h, e.apply_symm_apply x⟩
    have := hx hxS' hxE'
    rwa [hes, ← he] at this
  have hR₀ : IsClosed (e '' R) := e.toHomeomorph.isClosedMap R hR
  have hER₀ : Disjoint (e '' E) (e '' R) := (Set.disjoint_image_iff e.injective).2 hER
  have hSR₀ : ∀ x ∈ e '' S, x 0 = (e p) 0 → x ∈ e '' E ∨ x ∈ e '' R := by
    rintro _ ⟨y, hy, rfl⟩ hy0
    rw [he, he] at hy0
    rcases hSR y hy hy0 with h | h
    · exact Or.inl (mem_image_of_mem e h)
    · exact Or.inr (mem_image_of_mem e h)
  obtain ⟨m, q, w, x₁, hx₁, -, hpl, hsimple, hsideS, hbot⟩ := exists_rimStack hKf hKS hp₀
    (by rw [he]; exact hpa) (by rw [he]; exact hpb) hv₀ hSl hSc hC₀ hCH₀ hcov₀ Ψ₀ hE₀S hE₀l hpE₀
    hside₀ hR₀ hER₀ hSR₀ one_pos
  obtain ⟨τ, hτ, hτε, E₀', Ψ₀', hE₀'l, hE₀'S, hD⟩ :=
    exists_flatCompression_zero φ₀ Ψ₀ hE₀S hE₀l hx₁ hpl hsimple hsideS hbot hε
  -- back to the original coordinates
  set Ψ' := (PLHomeo.ofContinuousAffineEquiv e.symm E₀').symm.trans Ψ₀'
  have hrim : chartRim Ψ' = e.symm '' chartRim Ψ₀' := chartRim_ofContinuousAffineEquiv_trans _ _
  have hsymm : ∀ X : Set (Fin 3 → ℝ), e.symm '' (e '' X) = X := fun X => by
    rw [image_image]
    simp
  have hsymm' : ∀ X : Set (Fin 3 → ℝ), e '' (e.symm '' X) = X := fun X => by
    rw [image_image]
    simp
  refine ⟨τ, hτ, hτε, e.symm '' E₀', Ψ', ?_, ?_, fun D₁ D₂ hU hI hD₁ hD₂ hED₁ hsph => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    show ℓ' (e.symm y) = ℓ' p + τ
    rw [hes, hE₀'l y hy, he]
  · rw [hrim, ← hE₀'S, image_inter e.symm.injective, hsymm]
  · have hU₀ : e '' D₁ ∪ e '' D₂ = e '' S := by rw [← image_union, hU]
    have hI₀ : e '' D₁ ∩ e '' D₂ = chartRim Ψ₀' := by
      rw [← image_inter e.injective, hI, hrim, hsymm']
    have hsph₀ : Nonempty (PLHomeo (e '' D₁ ∪ E₀') (diskBoundary 3)) := by
      have := (nonempty_plHomeo_image_iff e (S := D₁ ∪ e.symm '' E₀')).2 hsph
      rwa [image_union, hsymm'] at this
    obtain ⟨hlev, B₀, hB₀⟩ := hD (e '' D₁) (e '' D₂) hU₀ hI₀ (e.toHomeomorph.isClosedMap _ hD₁)
      (e.toHomeomorph.isClosedMap _ hD₂) (image_mono hED₁) hsph₀
    refine ⟨fun x hx hx0 => ?_, e.symm '' B₀, ?_⟩
    · have := hlev (e x) (mem_image_of_mem e hx) (by rw [he, he]; exact hx0)
      exact e.injective.mem_set_image.1 this
    · have := hB₀.image e.symm
      rwa [image_union, hsymm] at this

end General

/-! ### Flat moves -/

section Move

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **Flat moves** (`FlatCapMoveAt`, proved). Let `E` be a flat cap of a relaxed thin piece `S`
in the level of the vertex `p`, with `p ∉ E`. On the side where `S` leaves `E`
(`IsPetalThinInput.exists_side`), compress `S` at a nearby regular level along the planar disk
`E'` of the stack through the rim of `E` (`exists_flatCompression`). The piece containing `E` is
the capped stack and bounds a ball; the other piece `S' = D' ∪ E'` is a relaxed thin piece in the
same slab with the new flat cap `E'` off the level of `p` (the window shrinks to exclude its
height), the same level data `L`, `P` (the slice loses exactly `E`), and one flat level cap fewer.
The compression step (`IsCompression.exists_isPLBallFilling`) gives the ball of `S` from that of
`S'`. -/
theorem flatCapMoveAt (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hℓ : ℓ ≠ 0) (hp : p ∈ K₀.vertices) : FlatCapMoveAt K₀ ℓ p δ := by
  classical
  intro H a b c d S 𝓔 L P hI hD E hE𝓔 hEl hpE
  obtain ⟨ℓ', hℓ'or, hside⟩ := hI.exists_side hℓ hD hE𝓔 hEl
  have hℓ' : ℓ' ≠ 0 := by
    rcases hℓ'or with h | h <;> rw [h]
    · exact hℓ
    · exact neg_ne_zero.2 hℓ
  have habs : ∀ x, |ℓ' x - ℓ' p| = |ℓ x - ℓ p| := by
    intro x
    rcases hℓ'or with h | h <;> rw [h]
    · rw [neg_apply, neg_apply, ← abs_neg]
      congr 1
      ring
  have hlev : ∀ x, ℓ' x = ℓ' p ↔ ℓ x = ℓ p := fun x => by
    have h := habs x
    constructor <;> intro hx
    · rw [hx, sub_self, abs_zero] at h
      exact sub_eq_zero.1 (abs_eq_zero.1 h.symm)
    · rw [hx, sub_self, abs_zero] at h
      exact sub_eq_zero.1 (abs_eq_zero.1 h)
  obtain ⟨φS⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE𝓔
  have hES : E ⊆ S := hI.caps.subset E hE𝓔
  have hcapc : ∀ E₂ ∈ 𝓔, IsClosed E₂ := fun E₂ h => by
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ h
    exact (Ψ₂.isCompact (isCompact_closedDisk 2)).isClosed
  have hcapne : ∀ E₂ ∈ 𝓔, E₂.Nonempty := fun E₂ h => by
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ h
    obtain ⟨x, hx⟩ := chartRim_nonempty Ψ₂
    exact ⟨x, chartRim_subset Ψ₂ hx⟩
  have hEA : E ⊆ levelCaps 𝓔 ℓ p := fun y hy => ⟨E, ⟨hE𝓔, hEl⟩, hy⟩
  -- the radii: no other vertex, and no other cap height, near the level of `p`
  set η₁ := min (ℓ p - a) (b - ℓ p) / 2 with hη₁
  have hη₁0 : 0 < η₁ := by
    have := hI.a_lt; have := hI.lt_b
    rw [hη₁]; exact half_pos (lt_min (by linarith) (by linarith))
  have hη₁a : η₁ < ℓ p - a := by
    rw [hη₁]; linarith [min_le_left (ℓ p - a) (b - ℓ p), hI.a_lt]
  have hη₁b : η₁ < b - ℓ p := by
    rw [hη₁]; linarith [min_le_right (ℓ p - a) (b - ℓ p), hI.lt_b]
  obtain ⟨εH, hεH, hHgap⟩ := exists_pos_forall_le (H.filter (· ≠ ℓ p)) (fun h => |h - ℓ p|)
    fun h hh => abs_pos.2 (sub_ne_zero.2 (Finset.mem_filter.1 hh).2)
  have hv : ∀ v ∈ K₀.vertices, v ≠ p → ℓ' v ∉ Icc (ℓ' p - η₁) (ℓ' p + η₁) := by
    intro v hvK hvp hvI
    have h1 : |ℓ' v - ℓ' p| ≤ η₁ := abs_le.2 ⟨by linarith [hvI.1], by linarith [hvI.2]⟩
    rw [habs] at h1
    exact hvp (hI.unique v hvK ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩)
  -- the caps and the rest of the slice
  set H' : Finset ℝ := H ∪ H.image Neg.neg
  have hCH : ∀ y ∈ ⋃₀ 𝓔, ℓ' y ∈ H' := by
    intro y hy
    have h := hI.caps.apply_mem hy
    rcases hℓ'or with h' | h' <;> rw [h']
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨ℓ y, h, (neg_apply ℓ y).symm⟩)
  set R : Set (Fin 3 → ℝ) := ({p} ∪ ⋃ E₂ ∈ 𝓔 \ {E}, E₂) ∪ ⋃ l ∈ L ∪ P, polygonSet l with hRdef
  have hRc : IsClosed R :=
    (isClosed_singleton.union ((hI.caps.finite.subset sdiff_subset).isClosed_biUnion
      fun E₂ h => hcapc E₂ h.1)).union
        (isClosed_biUnion_finset fun l _ => (isCompact_polygonSet l).isClosed)
  have hER : Disjoint E R := by
    refine Set.disjoint_left.2 fun x hxE hxR => ?_
    rcases hxR with (h | h) | h
    · exact hpE (mem_singleton_iff.1 h ▸ hxE)
    · obtain ⟨E₂, ⟨hE₂, hne⟩, hx₂⟩ := mem_iUnion₂.1 h
      rcases hI.caps.touch hE₂ hE𝓔 hne with hdis | ⟨_, _, hsub⟩
      · exact Set.disjoint_left.1 hdis hx₂ hxE
      · exact hpE (mem_singleton_iff.1 (hsub ⟨hx₂, hxE⟩) ▸ hxE)
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
      exact hpE (mem_singleton_iff.1 (hD.inter_caps l hl ⟨hxl, hEA hxE⟩) ▸ hxE)
  have hSR : ∀ x ∈ S, ℓ' x = ℓ' p → x ∈ E ∨ x ∈ R := by
    intro x hxS hx
    have hmem : x ∈ insert p (levelCaps 𝓔 ℓ p ∪ ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) := by
      rw [hD.slice]; exact Or.inr ⟨hxS, (hlev x).1 hx⟩
    rcases hmem with h | ⟨E₂, ⟨hE₂, -⟩, hx₂⟩ | h | h
    · exact Or.inr (Or.inl (Or.inl h))
    · by_cases he : E₂ = E
      · exact Or.inl (he ▸ hx₂)
      · exact Or.inr (Or.inl (Or.inr (mem_iUnion₂.2 ⟨E₂, ⟨hE₂, he⟩, hx₂⟩)))
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
      exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨l, Finset.mem_union_left _ hl, hxl⟩))
    · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 h
      exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨l, Finset.mem_union_right _ hl, hxl⟩))
  have hEl' : E ⊆ {x | ℓ' x = ℓ' p} := fun x hx => (hlev x).2 (hEl hx)
  -- the flat compression
  obtain ⟨τ, hτ, hτε, E', Ψ', hE'l, hE'S, hDstmt⟩ := exists_flatCompression hK₀f hK₀ hℓ' hp
    (by linarith : ℓ' p - η₁ < ℓ' p) (by linarith : ℓ' p < ℓ' p + η₁) hv φS
    hI.caps.isClosed_sUnion hCH hI.cover Ψ hES hEl' hpE
    (fun y hy => hside y hy fun h => hpE (h ▸ hy)) hRc hER hSR (lt_min hη₁0 hεH)
  have hτη : τ < η₁ := hτε.trans_le (min_le_left _ _)
  have hτH : τ < εH := hτε.trans_le (min_le_right _ _)
  -- the new level for `ℓ`
  obtain ⟨r, hr, hrτ⟩ : ∃ r, (∀ x, ℓ' x = ℓ' p + τ → ℓ x = r) ∧ |r - ℓ p| = τ := by
    rcases hℓ'or with h | h <;> rw [h]
    · exact ⟨ℓ p + τ, fun x hx => hx, by rw [add_sub_cancel_left, abs_of_pos hτ]⟩
    · refine ⟨ℓ p - τ, fun x hx => ?_, by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hτ]⟩
      rw [neg_apply, neg_apply] at hx
      linarith
  have hE'r : E' ⊆ {x | ℓ x = r} := fun x hx => hr x (hE'l hx)
  have hrp : r ≠ ℓ p := fun h => by rw [h, sub_self, abs_zero] at hrτ; exact hτ.ne' hrτ.symm
  have hrab : r ∈ Ioo a b := by
    have := abs_le.1 hrτ.le
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hrH : r ∉ H := fun h => by
    have := hHgap r (Finset.mem_filter.2 ⟨h, hrp⟩)
    rw [hrτ] at this
    linarith
  have hE'lev : ∀ x ∈ E', ℓ x ≠ ℓ p := fun x hx h => hrp ((hE'r hx).symm.trans h)
  obtain ⟨e', he'⟩ := chartRim_nonempty Ψ'
  have hE'ne : E'.Nonempty := ⟨e', chartRim_subset Ψ' he'⟩
  have hE'notlev : ¬ E' ⊆ {x | ℓ x = ℓ p} := fun h =>
    hE'lev _ hE'ne.choose_spec (h hE'ne.choose_spec)
  have hrimlev : ∀ x ∈ chartRim Ψ', ℓ x ≠ ℓ p := fun x hx => hE'lev x (chartRim_subset Ψ' hx)
  -- the caps of `S` miss the rim
  have hcaprim : ∀ E₂ ∈ 𝓔, Disjoint E₂ (chartRim Ψ') := by
    intro E₂ hE₂
    refine Set.disjoint_left.2 fun x hx₂ hxr => hrH ?_
    have h1 := hI.caps.apply_mem (mem_sUnion.2 ⟨E₂, hE₂, hx₂⟩)
    rwa [hE'r (chartRim_subset Ψ' hxr)] at h1
  obtain ⟨q₀, hq₀⟩ := hcapne E hE𝓔
  have hq₀C : q₀ ∉ chartRim Ψ' := fun h => hrimlev q₀ h (hEl hq₀)
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hII, hs₁, hs₂⟩ := φS.exists_split Ψ' hE'S (hES hq₀) hq₀C
  -- the move, for the piece `D` containing `E`
  suffices key : ∀ (D D' : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2))
      (d' : PLHomeo D' (closedDisk 2)), chartRim d = chartRim Ψ' → chartRim d' = chartRim Ψ' →
      D ∪ D' = S → D ∩ D' = chartRim Ψ' → Nonempty (PLHomeo (D ∪ E') (diskBoundary 3)) →
      Nonempty (PLHomeo (D' ∪ E') (diskBoundary 3)) → E ⊆ D →
      ∃ (H' : Finset ℝ) (c' d' : ℝ) (S' : Set (Fin 3 → ℝ)) (𝓔' : Set (Set (Fin 3 → ℝ))),
        IsPetalThinInput K₀ ℓ p δ H' a b c' d' S' 𝓔' ∧
        IsVertexLevelData S' (levelCaps 𝓔' ℓ p) ℓ p L P ∧
        (flatLevelCaps 𝓔' ℓ p).ncard < (flatLevelCaps 𝓔 ℓ p).ncard ∧
        ((∃ B', IsPLBallFilling 3 S' B') → ∃ B, IsPLBallFilling 3 S B) by
    have hD₁c : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
    have hD₂c : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 Ψ.isPreconnected_of_closedDisk D₁ D₂
        hD₁c hD₂c (hU ▸ hES)
        (eq_empty_of_forall_notMem fun x ⟨hxE, hx⟩ => hrimlev x (hII ▸ hx) (hEl hxE)) with
      h | h
    · exact key D₁ D₂ d₁ d₂ h₁ h₂ hU hII hs₁ hs₂ h
    · exact key D₂ D₁ d₂ d₁ h₂ h₁ (by rw [union_comm]; exact hU) (by rw [inter_comm]; exact hII)
        hs₂ hs₁ h
  intro D D' dd dd' hd hd' hDD' hDI hsph hsph' hED
  have hDc : IsClosed D := (dd.isCompact (isCompact_closedDisk 2)).isClosed
  have hD'c : IsClosed D' := (dd'.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨hlevD, hballD⟩ := hDstmt D D' hDD' hDI hDc hD'c hED hsph
  have hlevD' : ∀ x ∈ D, ℓ x = ℓ p → x ∈ E := fun x hx h => hlevD x hx ((hlev x).2 h)
  have hD'S : D' ⊆ S := hDD' ▸ subset_union_right
  have hrimE' : chartRim Ψ' ⊆ E' := chartRim_subset Ψ'
  -- caps go to one side
  have hcapside : ∀ E₂ ∈ 𝓔, E₂ ⊆ D ∨ E₂ ⊆ D' := by
    intro E₂ hE₂
    obtain ⟨Ψ₂⟩ := hI.caps.disk E₂ hE₂
    exact isPreconnected_iff_subset_of_disjoint_closed.1 Ψ₂.isPreconnected_of_closedDisk D D'
      hDc hD'c (hDD' ▸ hI.caps.subset E₂ hE₂)
      (by rw [hDI]; exact (hcaprim E₂ hE₂).inter_eq)
  have hother : ∀ E₂ ∈ 𝓔, E₂ ⊆ {x | ℓ x = ℓ p} → E₂ ≠ E → E₂ ⊆ D' := by
    intro E₂ hE₂ hE₂l hne
    rcases hcapside E₂ hE₂ with h | h
    · exfalso
      obtain ⟨x, hx⟩ := hcapne E₂ hE₂
      have hxE := hlevD' x (h hx) (hE₂l hx)
      rcases hI.caps.touch hE₂ hE𝓔 hne with hdis | ⟨_, _, hsub⟩
      · exact Set.disjoint_left.1 hdis hx hxE
      · exact hpE (mem_singleton_iff.1 (hsub ⟨hx, hxE⟩) ▸ hxE)
    · exact h
  have hD'E : ∀ x ∈ D', x ∈ E → False := fun x hx hxE =>
    hrimlev x (hDI ▸ ⟨hED hxE, hx⟩) (hEl hxE)
  have hED' : ¬ E ⊆ D' := fun h => hD'E q₀ (h hq₀) hq₀
  have hD'lev : ∀ x ∈ S, ℓ x = ℓ p → x ∉ E → x ∈ D' := by
    intro x hxS hx hxE
    rcases (hDD' ▸ hxS : x ∈ D ∪ D') with h | h
    · exact absurd (hlevD' x h hx) hxE
    · exact h
  have hcircE : ∀ l ∈ L ∪ P, ∀ x ∈ polygonSet l, x ∉ E := fun l hl x hx hxE =>
    hpE (mem_singleton_iff.1 (hD.inter_caps l hl ⟨hx, hEA hxE⟩) ▸ hxE)
  have hcirc : ∀ l ∈ L ∪ P, polygonSet l ⊆ D' := fun l hl x hx =>
    hD'lev x (hD.subset l hl hx) (hD.polygonSet_subset_level hl hx) (hcircE l hl x hx)
  -- the new piece
  set 𝓔' : Set (Set (Fin 3 → ℝ)) := insert E' {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'} with h𝓔'
  have hE'cap : ∀ E₂ ∈ 𝓔, Disjoint E' E₂ := by
    intro E₂ hE₂
    refine Set.disjoint_left.2 fun x hx hx₂ => hrH ?_
    have h1 := hI.caps.apply_mem (mem_sUnion.2 ⟨E₂, hE₂, hx₂⟩)
    rwa [hE'r hx] at h1
  have hcaps' : IsPetalCapFamily ℓ (insert r H) p (D' ∪ E') 𝓔' := by
    refine ⟨(hI.caps.finite.subset fun E₂ (h : E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'}) => h.1).insert E',
      ?_, ?_, ?_, ?_⟩
    · rintro E₂ (rfl | hE₂)
      · exact subset_union_right
      · exact hE₂.2.trans subset_union_left
    · rintro E₂ (rfl | hE₂)
      · exact ⟨r, Finset.mem_insert_self _ _, hE'r⟩
      · obtain ⟨h, hh, hE₂h⟩ := hI.caps.level E₂ hE₂.1
        exact ⟨h, Finset.mem_insert_of_mem hh, hE₂h⟩
    · rintro E₂ (rfl | hE₂)
      · exact ⟨Ψ'⟩
      · exact hI.caps.disk E₂ hE₂.1
    · exact (hI.caps.touch.mono fun E₂ (h : E₂ ∈ {E₂ | E₂ ∈ 𝓔 ∧ E₂ ⊆ D'}) => h.1).insert
        fun E₂ hE₂ _ => ⟨Or.inl (hE'cap E₂ hE₂.1), Or.inl (hE'cap E₂ hE₂.1).symm⟩
  have hlc : ∀ x, x ∈ levelCaps 𝓔' ℓ p ↔ ∃ E₂ ∈ 𝓔, E₂ ⊆ D' ∧ E₂ ⊆ {x | ℓ x = ℓ p} ∧ x ∈ E₂ := by
    intro x
    constructor
    · rintro ⟨E₂, ⟨hE₂, hE₂l⟩, hx⟩
      rcases hE₂ with rfl | hE₂
      · exact absurd (hE₂l hx) (hE'lev x hx)
      · exact ⟨E₂, hE₂.1, hE₂.2, hE₂l, hx⟩
    · rintro ⟨E₂, hE₂, hE₂D, hE₂l, hx⟩
      exact ⟨E₂, ⟨Or.inr ⟨hE₂, hE₂D⟩, hE₂l⟩, hx⟩
  set c' := max c (ℓ p - τ / 2)
  set d'' := min d (ℓ p + τ / 2)
  refine ⟨insert r H, c', d'', D' ∪ E', 𝓔', ⟨fun h hh hhp v hvK hvh => ?_, hI.le_a, hI.b_le,
    hI.a_lt, hI.lt_b, hI.unique, max_lt hI.c_lt (by linarith), lt_min hI.lt_d (by linarith),
    fun h hh hhp hhI => ?_, hsph', ?_, hcaps', ?_⟩, ⟨hD.polygons, hD.petals, hD.pairwiseDisjoint,
    hD.disjoint_petals, hD.petals_inter, fun l hl x ⟨hxl, hxA⟩ => ?_,
    fun l hl => (hcirc l hl).trans subset_union_left, ?_⟩, ?_, fun hB' =>
    (⟨hℓ, hE'r, hE'S, hd, hd', hDD', hDI⟩ : IsCompression ℓ r S E' D D' Ψ' dd dd').exists_isPLBallFilling
      φS hballD hB'⟩
  · -- no vertex at the new height
    rcases Finset.mem_insert.1 hh with rfl | hh
    · exact hrp (by rw [← hvh, hI.unique v hvK (hvh ▸ hrab)])
    · exact hI.heights h hh hhp v hvK hvh
  · -- the new height is off the window
    rcases Finset.mem_insert.1 hh with rfl | hh
    · have h1 : c' ≤ h := hhI.1
      have h2 : h ≤ d'' := hhI.2
      have h3 : ℓ p - τ / 2 ≤ c' := le_max_right _ _
      have h4 : d'' ≤ ℓ p + τ / 2 := min_le_right _ _
      have := abs_le.2 ⟨show -(τ / 2) ≤ h - ℓ p by linarith, show h - ℓ p ≤ τ / 2 by linarith⟩
      rw [hrτ] at this
      linarith
    · exact hI.off h hh hhp ⟨(le_max_left _ _).trans hhI.1, hhI.2.trans (min_le_left _ _)⟩
  · -- the slab
    rintro x (hx | hx)
    · exact hI.slab (hD'S hx)
    · rw [mem_ofPred_eq, hE'r hx]
      exact hrab
  · -- the cover
    rintro x (hx | hx)
    · rcases hI.cover (hD'S hx) with h | h
      · exact Or.inl h
      · obtain ⟨E₂, hE₂, hx₂⟩ := mem_sUnion.1 h
        rcases hcapside E₂ hE₂ with h' | h'
        · exact Or.inr (mem_sUnion.2 ⟨E', Or.inl rfl, hrimE' (hDI ▸ ⟨h' hx₂, hx⟩)⟩)
        · exact Or.inr (mem_sUnion.2 ⟨E₂, Or.inr ⟨hE₂, h'⟩, hx₂⟩)
    · exact Or.inr (mem_sUnion.2 ⟨E', Or.inl rfl, hx⟩)
  · -- the circles meet the new level caps in at most `p`
    obtain ⟨E₂, hE₂, -, hE₂l, hx⟩ := (hlc x).1 hxA
    exact hD.inter_caps l hl ⟨hxl, E₂, ⟨hE₂, hE₂l⟩, hx⟩
  · -- the slice loses exactly `E`
    ext x
    constructor
    · rintro (rfl | hx | hx | hx)
      · exact Or.inl rfl
      · obtain ⟨E₂, -, hE₂D, hE₂l, hx₂⟩ := (hlc x).1 hx
        exact Or.inr ⟨Or.inl (hE₂D hx₂), hE₂l hx₂⟩
      · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
        have hl' := Finset.mem_union_left P hl
        exact Or.inr ⟨Or.inl (hcirc l hl' hxl), hD.polygonSet_subset_level hl' hxl⟩
      · obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
        have hl' := Finset.mem_union_right L hl
        exact Or.inr ⟨Or.inl (hcirc l hl' hxl), hD.polygonSet_subset_level hl' hxl⟩
    · rintro (rfl | ⟨hx | hx, hxl⟩)
      · exact Or.inl rfl
      · have hmem : x ∈ insert p (levelCaps 𝓔 ℓ p ∪
            ((⋃ l ∈ L, polygonSet l) ∪ ⋃ l ∈ P, polygonSet l)) := by
          rw [hD.slice]; exact Or.inr ⟨hD'S hx, hxl⟩
        rcases hmem with h | ⟨E₂, ⟨hE₂, hE₂l⟩, hx₂⟩ | h | h
        · exact Or.inl h
        · by_cases he : E₂ = E
          · exact absurd (he ▸ hx₂) (hD'E x hx)
          · exact Or.inr (Or.inl ((hlc x).2 ⟨E₂, hE₂, hother E₂ hE₂ hE₂l he, hE₂l, hx₂⟩))
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h))
      · exact absurd hxl (hE'lev x hx)
  · -- one flat level cap fewer
    refine Set.ncard_lt_ncard ?_ (hI.caps.finite.subset fun E₂ h => h.1)
    refine ⟨fun E₂ ⟨hE₂, hE₂l⟩ => ?_, fun hsub => ?_⟩
    · rcases hE₂ with rfl | hE₂
      · exact absurd hE₂l hE'notlev
      · exact ⟨hE₂.1, hE₂l⟩
    · obtain ⟨hE, -⟩ := hsub ⟨hE𝓔, hEl⟩
      rcases hE with he | hE
      · exact hE'notlev (he ▸ hEl)
      · exact hED' hE.2

end Move

/-! ### Assembly -/

/-- **The petal-nest reduction**: the rim-disk case (`RimDiskFillingZero`), the touching rim case
(`RimTouchFillingZero`), and at every saddle vertex the nested petals (`PetalNestedAt`), for one
radius. The flat moves are discharged by `flatCapMoveAt`. -/
def AlexanderSaddlePetalNestReduction : Prop :=
  RimDiskFillingZero ∧ RimTouchFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        ∃ δ > 0, PetalNestedAt K₀ ℓ p δ

/-- The petal-nest reduction gives the nested-petal reduction. -/
theorem alexanderSaddleNestReduction_of_petalNestReduction
    (h : AlexanderSaddlePetalNestReduction) : AlexanderSaddleNestReduction :=
  ⟨h.1, h.2.1, fun K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi => by
    obtain ⟨δ, hδ, hn⟩ := h.2.2 K₀ hKf hK₀ ℓ hℓ hinj p hp hlo hhi
    exact ⟨δ, hδ, flatCapMoveAt hKf hK₀ hℓ hp, hn⟩⟩

/-- **Alexander's theorem from the petal-nest reduction.** -/
theorem ballFilling_three_of_saddlePetalNestReduction (h : AlexanderSaddlePetalNestReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleNestReduction (alexanderSaddleNestReduction_of_petalNestReduction h)

end FCT.Geometry
