module

public import FCT.Alexander.RimCap

/-!
# The bottom of a rim stack lies in the level cap

Part of the core of the saddle case of the native Alexander theorem (PLAN §5.2 W3, step 10;
Hatcher, *Notes on Basic 3-Manifold Topology*, proof of Theorem 1.1, the saddle picture). The
rim-stack case was reduced to the rim-cap case (`RimCapFillingZero`, `FCT.Alexander.RimCap`): a
thin piece `S` without petals at the vertex `p`, containing a stack over `[p₀, β]` capped at the
top, whose bottom polygon `R` runs through `p`, with `p` on the rim of a cap `E₀` at its level.
This file shows that `R` lies in `E₀`.

Work with the first coordinate as height, `p` the only vertex of `K` with height in `[a, b]`.

* **Lower pages.** The segment `σᵢ` of `R` between the crossing points of the edges `E i` and
  `E (i + 1)` lies in the triangle `Tᵢ` of the two edges. The part `Lᵢ` of `Tᵢ` in a thin slab
  below the level of `p` is convex and misses the caps, so by invariance of domain `S` contains
  `Lᵢ` or misses it (`subset_or_disjoint_of_isPreconnected`). Consecutive pages meet along the
  common edge, when that edge does not start at `p`.
* **Missed pages.** If `S` misses `Lᵢ`, every point of `σᵢ` other than `p` lies on a cap: off the
  caps `S` agrees with `|K|`, which has points of `Lᵢ` nearby.
* **No full page at `p`.** If `E i` starts at `p` and `E (i + 1)` does not, `S` does not contain
  `Lᵢ`. Otherwise `S` contains an open piece `Q` of the plane of `Tᵢ` around every point `z` of
  the open segment `σᵢ`: below the level from `Lᵢ`, at the level from `R`, above from the stack.
  A cap through `z` would then lie near `z` in the line `Q ∩ {x₀ = p₀}`, which is impossible for
  a planar disk (`false_of_subset_segment`). So the open segment misses the caps, and is a petal.
* **The bottom lies in the cap** (`IsRimStack.stackLevel_subset_levelCap`). Walking along the
  cycle from an edge at `p`, every page is missed, and every segment lies in the cap through its
  end, which is `E₀`: the caps are disjoint. So it lies on the rim of every chart of `E₀`
  (`IsRimStack.stackLevel_subset_chartRim`). A run of edges not at `p` has at least two edges
  (`IsRimStack.fst_ne_of_fst_eq_of_fst_ne`).
* **The reduction** (`RimDiskFillingZero`, `rimCapFillingZero_of_rimDiskFilling`): the rim-cap
  case follows from the rim-disk case, where in addition the bottom polygon lies in `E₀`.

Main results:
* `subset_or_disjoint_of_isPreconnected`, `false_of_subset_segment`,
  `isLocallyPlanar_image_triangle`, `stackLevel_crossStack_eq`;
* **`IsRimStack.stackLevel_subset_levelCap`**, `IsRimStack.stackLevel_subset_chartRim`;
* **`RimDiskFillingZero`**, **`rimCapFillingZero_of_rimDiskFilling`**,
  **`ballFilling_three_of_saddleRimDiskReduction`**, `alexanderSaddleRimDiskReduction_iff`.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Filter Topology Metric

namespace FCT.Geometry

/-! ### Generic local lemmas -/

section Local

/-- **A preconnected piece of a locally planar set lies in `S` or misses it**, when it lies in a
relatively open part `O` of `T` where `S` agrees with `T` (invariance of domain). -/
theorem subset_or_disjoint_of_isPreconnected {E : Type*} [TopologicalSpace E] {S T O L : Set E}
    (hS : IsLocallyPlanar S) (hT : IsLocallyPlanar T) (hSc : IsClosed S) (hO : IsOpen O)
    (hST : S ∩ O ⊆ T) (hL : IsPreconnected L) (hLT : L ⊆ T) (hLO : L ⊆ O) :
    L ⊆ S ∨ Disjoint L S := by
  choose! W hW hxW hWS using fun x (hx : x ∈ S ∩ O) => hS.exists_isOpen_inter_subset hT hO hST hx
  have hmem : ∀ x ∈ L ∩ S, x ∈ S ∩ O := fun x hx => ⟨hx.2, hLO hx.1⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hL (⋃ x ∈ L ∩ S, W x) Sᶜ
      (isOpen_biUnion fun x hx => hW x (hmem x hx)) hSc.isOpen_compl
      (fun z hz => by
        by_cases hzS : z ∈ S
        · exact Or.inl (mem_biUnion ⟨hz, hzS⟩ (hxW z (hmem z ⟨hz, hzS⟩)))
        · exact Or.inr hzS)
      (eq_empty_of_forall_notMem fun z ⟨hz, hzu, hzv⟩ => by
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hzu
        exact hzv (hWS x (hmem x hx) ⟨hLT hz, hzx⟩)) with h | h
  · refine Or.inl fun z hz => ?_
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (h hz)
    exact hWS x (hmem x hx) ⟨hLT hz, hzx⟩
  · exact Or.inr (Set.disjoint_left.2 fun z hz hzS => h hz hzS)

/-- **No disk of a plane lies in a segment.** -/
theorem not_ball_inter_level_subset_segment {z x y : Fin 3 → ℝ} {r ε : ℝ} (hε : 0 < ε)
    (hz : z 0 = r) : ¬ ball z ε ∩ {w | w 0 = r} ⊆ segment ℝ x y := by
  intro h
  set s := ε / 2 with hs
  have hs0 : 0 < s := by positivity
  have hball : ∀ v : Fin 3 → ℝ, v 0 = 0 → (∀ i, |v i| ≤ s) → z + v ∈ ball z ε ∩ {w | w 0 = r} := by
    intro v hv0 hv
    refine ⟨?_, ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      refine (pi_norm_lt_iff hε).2 fun i => ?_
      rw [Real.norm_eq_abs]
      linarith [hv i]
    · simp [hv0, hz]
  have hseg : ∀ w ∈ segment ℝ x y, ∃ t : ℝ, w = x + t • (y - x) := by
    intro w hw
    rw [segment_eq_image'] at hw
    obtain ⟨t, -, rfl⟩ := hw
    exact ⟨t, rfl⟩
  obtain ⟨t₀, h₀⟩ := hseg z (h ⟨mem_ball_self hε, hz⟩)
  obtain ⟨t₁, h₁⟩ := hseg _ (h (hball ![0, s, 0] rfl fun i => by
    fin_cases i <;> simp [abs_of_pos hs0, hs0.le]))
  obtain ⟨t₂, h₂⟩ := hseg _ (h (hball ![0, 0, s] rfl fun i => by
    fin_cases i <;> simp [abs_of_pos hs0, hs0.le]))
  have e01 := congrFun h₀ 1
  have e02 := congrFun h₀ 2
  have e11 := congrFun h₁ 1
  have e12 := congrFun h₁ 2
  have e21 := congrFun h₂ 1
  have e22 := congrFun h₂ 2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e01 e02 e11 e12 e21 e22
  simp at e11 e12 e21 e22
  have h1 : s = (t₁ - t₀) * (y 1 - x 1) := by linarith
  have h2 : 0 = (t₁ - t₀) * (y 2 - x 2) := by linarith
  have h3 : 0 = (t₂ - t₀) * (y 1 - x 1) := by linarith
  have h4 : s = (t₂ - t₀) * (y 2 - x 2) := by linarith
  have : s * s = 0 := by
    linear_combination (t₂ - t₀) * (y 2 - x 2) * h1 + s * h4 -
      (t₂ - t₀) * (y 1 - x 1) * h2
  exact hs0.ne' (mul_self_eq_zero.1 this)

/-- **An open piece of the plane of a triangle is locally planar**: in triangle coordinates it is
an open set of `ℝ²`. -/
theorem isLocallyPlanar_image_triangle {m : ℕ} {a b c : Fin m → ℝ}
    (h : LinearIndependent ℝ ![b - a, c - a]) {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) :
    IsLocallyPlanar ((fun w : Fin 2 → ℝ => a + w 0 • (b - a) + w 1 • (c - a)) '' U) := by
  obtain ⟨L, hLc, hLw, -⟩ := exists_triangleCoord h
  intro x hx
  refine ⟨univ, isOpen_univ, mem_univ x, L, fun w => a + w 0 • (b - a) + w 1 • (c - a),
    hLc.continuousOn, (by fun_prop : Continuous fun w : Fin 2 → ℝ =>
      a + w 0 • (b - a) + w 1 • (c - a)).continuousOn, ?_, ?_⟩
  · convert hU using 1
    ext w
    constructor
    · rintro ⟨y, ⟨⟨w', hw', rfl⟩, -⟩, rfl⟩
      rwa [hLw]
    · intro hw
      exact ⟨_, ⟨⟨w, hw, rfl⟩, mem_univ _⟩, hLw w⟩
  · rintro y ⟨⟨w, -, rfl⟩, -⟩
    rw [hLw]

/-- **A planar disk of a locally planar set `S` does not lie near a point in a segment**: if `S`
contains a locally planar set `Q` through a point `z` of a disk `D ⊆ S` at a level, `Q` cannot
meet that level in a segment only. Near `z` the set `S` is `Q` (invariance of domain), and near
`z` the disk has an open part of the level. -/
theorem false_of_subset_segment {S Q D : Set (Fin 3 → ℝ)} (hS : IsLocallyPlanar S)
    (hQ : IsLocallyPlanar Q) (hQS : Q ⊆ S) (Ψ : PLHomeo D (closedDisk 2)) (hDS : D ⊆ S) {r : ℝ}
    (hDl : D ⊆ {x | x 0 = r}) {z x y : Fin 3 → ℝ} (hzQ : z ∈ Q) (hzD : z ∈ D)
    (hseg : Q ∩ {x | x 0 = r} ⊆ segment ℝ x y) : False := by
  obtain ⟨O, hO, hzO, hSO⟩ :=
    hQ.exists_isOpen_inter_subset hS isOpen_univ (fun w hw => hQS hw.1) ⟨hzQ, mem_univ z⟩
  obtain ⟨z', hz'O, hz'I⟩ := mem_closure_iff.1 (subset_closure_chartInterior Ψ hzD) O hO hzO
  obtain ⟨hz'D, hz'b⟩ := hz'I
  have hz'r : z' ∉ chartRim Ψ := fun ⟨_, h'⟩ => hz'b h'
  obtain ⟨ε, hε, hball⟩ := exists_ball_inter_level_subset (ℓ := heightZero) heightZero_ne_zero Ψ
    (r := r) hDl hz'D hz'r
  obtain ⟨ε', hε', hε'O⟩ := Metric.isOpen_iff.1 hO z' hz'O
  refine not_ball_inter_level_subset_segment (lt_min hε hε') (hDl hz'D) (x := x) (y := y)
    fun w hw => hseg ⟨hSO ⟨hDS (hball ⟨ball_subset_ball (min_le_left _ _) hw.1, hw.2⟩),
      hε'O (ball_subset_ball (min_le_right _ _) hw.1)⟩, hw.2⟩

end Local

/-! ### Crossing points and stack levels -/

section StackLevel

/-- The crossing point of a line does not depend on the order of its two points. -/
theorem crossPoint_comm {m : ℕ} {ℓ : (Fin m → ℝ) →L[ℝ] ℝ} {r : ℝ} {u v : Fin m → ℝ}
    (h : ℓ u ≠ ℓ v) : crossPoint ℓ r u v = crossPoint ℓ r v u := by
  rw [crossPoint_eq, crossPoint_eq]
  have h1 : ℓ v - ℓ u ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : ℓ u - ℓ v ≠ 0 := sub_ne_zero.2 h
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  field_simp
  ring

/-- **The level polygon of the stack of crossing edges**, in `ℝ³`: the union of the segments
between consecutive crossing points. -/
theorem stackLevel_crossStack_eq {n : ℕ} {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} (hn : n ≠ 0)
    (hne : ∀ i < n, (E i).1 0 ≠ (E i).2 0) (t : ℝ) :
    stackLevel n (crossStackBase E) (crossStackDir E) t =
      ⋃ i ∈ Finset.range n, segment ℝ (crossPoint heightZero t (E i).1 (E i).2)
        (crossPoint heightZero t (E (cycSucc n i)).1 (E (cycSucc n i)).2) := by
  set U := ⋃ i ∈ Finset.range n, segment ℝ (crossPoint heightZero t (E i).1 (E i).2)
    (crossPoint heightZero t (E (cycSucc n i)).1 (E (cycSucc n i)).2) with hU
  have hcp : ∀ i < n, crossPoint heightZero t (E i).1 (E i).2 ∈ {x : Fin 3 → ℝ | x 0 = t} :=
    fun i hi => FCT.Geometry.apply_crossPoint (ℓ := heightZero) (hne i hi)
  have hU0 : ∀ y ∈ U, y 0 = t := by
    intro y hy
    obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
    have hi' := Finset.mem_range.1 hi
    exact (convex_hyperplane (heightZero.isLinear) t).segment_subset (hcp i hi')
      (hcp _ (cycSucc_lt hn)) hy
  have hpoly : polygonSet (stackPolygon n (crossStackBase E) (crossStackDir E) t) =
      tailAffine₃ '' U := by
    rw [stackPolygon_crossStack, polygonSet_map, crossPolygon, polygonSet_map_range _ hn]
  ext x
  rw [stackLevel, mem_prism, hpoly, mem_singleton_iff]
  constructor
  · rintro ⟨hx0, y, hyU, hxy⟩
    rwa [eq_of_tail_eq hx0 (hU0 y hyU) hxy.symm]
  · intro hx
    exact ⟨hU0 x hx, x, hx, rfl⟩

end StackLevel

/-! ### The bottom polygon of a rim stack -/

section RimBottom

variable {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {p : Fin 3 → ℝ} {b : ℝ}
  {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {n : ℕ}
  {E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)} {β : ℝ}

/-- Four distinct elements do not fit in a set of three. -/
theorem false_of_four_mem {α : Type*} [DecidableEq α] {T : Finset α} {w x y z : α} (hwx : w ≠ x)
    (hwy : w ≠ y) (hwz : w ≠ z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hw : w ∈ T)
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (hT : T.card = 3) : False := by
  have h4 : ({w, x, y, z} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hwx, hwy, hwz]),
      Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
  have hsub : ({w, x, y, z} : Finset α) ⊆ T := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> assumption
  have := Finset.card_le_card hsub
  omega

theorem IsRimStack.isCrossEdge (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ} (hi : i < n) :
    IsCrossEdge K heightZero β b (E i) :=
  (h.cycle β ⟨h.lt_top, h.top_lt.le⟩).isCrossEdge i hi

/-- The edges of a rim stack start at or below the level of `p`. -/
theorem IsRimStack.fst_le (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ} (hi : i < n) :
    (E i).1 0 ≤ p 0 := by
  by_contra hlt
  push Not at hlt
  have h1 : (E i).1 0 < β := (h.isCrossEdge hi).2.1
  have hs : ((E i).1 0 + p 0) / 2 ∈ Ioc (p 0) b :=
    ⟨by linarith, by linarith [h.top_lt]⟩
  have : (E i).1 0 < ((E i).1 0 + p 0) / 2 := ((h.cycle _ hs).isCrossEdge i hi).2.1
  linarith

theorem IsRimStack.snd_gt (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ} (hi : i < n) :
    b < (E i).2 0 :=
  (h.isCrossEdge hi).2.2

/-- An edge of a rim stack starts at `p` or below the slab. -/
theorem IsRimStack.fst_eq_or_lt (h : IsRimStack K p b S 𝓔 n E β) {a : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {i : ℕ} (hi : i < n) :
    (E i).1 = p ∨ (E i).1 0 < a := by
  by_cases hp : (E i).1 = p
  · exact Or.inl hp
  refine Or.inr ?_
  have hK : (E i).1 ∈ K.vertices := K.down_closed (h.isCrossEdge hi).1
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)) (by simp)
  by_contra hge
  push Not at hge
  exact hv _ hK hp ⟨hge, (h.fst_le hi).trans (h.lt_top.trans h.top_lt).le⟩

theorem IsRimStack.fst_ne_snd_apply (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ} (hi : i < n) :
    (E i).1 0 ≠ (E i).2 0 := fun h' => by
  have := h.fst_le hi; have := h.snd_gt hi; linarith [h.lt_top, h.top_lt]

/-- The bottom crossing point of an edge at `p` is `p`. -/
theorem crossPoint_bottom_of_fst_eq {u v : Fin 3 → ℝ} (hu : u = p) :
    crossPoint heightZero (p 0) u v = p := by
  subst hu
  simp [crossPoint, heightZero_apply]

theorem IsRimStack.crossPoint_mem_segment (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ} (hi : i < n) :
    crossPoint heightZero (p 0) (E i).1 (E i).2 ∈ segment ℝ (E i).1 (E i).2 := by
  have h1 := h.fst_le hi
  have h2 := h.snd_gt hi
  have hlt : (E i).1 0 < (E i).2 0 := by linarith [h.lt_top, h.top_lt]
  rw [segment_eq_image_lineMap]
  refine ⟨_, ⟨div_nonneg ?_ ?_, (div_le_one ?_).2 ?_⟩, rfl⟩ <;>
    simp only [heightZero_apply] <;> linarith [h.lt_top, h.top_lt]

theorem IsRimStack.crossPoint_bottom_apply (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ}
    (hi : i < n) : (crossPoint heightZero (p 0) (E i).1 (E i).2) 0 = p 0 :=
  FCT.Geometry.apply_crossPoint (ℓ := heightZero) (h.fst_ne_snd_apply hi)

/-- The bottom crossing point of an edge not at `p` is not `p`. -/
theorem IsRimStack.crossPoint_bottom_ne (h : IsRimStack K p b S 𝓔 n E β) (hpK : p ∈ K.vertices)
    {i : ℕ} (hi : i < n) (hP : (E i).1 ≠ p) : crossPoint heightZero (p 0) (E i).1 (E i).2 ≠ p := by
  intro he
  have hpe : p ∉ ({(E i).1, (E i).2} : Finset (Fin 3 → ℝ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h' => hP h'.symm, fun h' => ?_⟩
    have := h.snd_gt hi
    rw [← h'] at this
    linarith [h.lt_top, h.top_lt]
  refine notMem_convexHull_of_notMem hpK (h.isCrossEdge hi).1 hpe ?_
  rw [Finset.coe_pair, convexHull_pair, ← he]
  exact h.crossPoint_mem_segment hi

/-- **The bottom polygon of a rim stack** is the union of the segments between consecutive bottom
crossing points. -/
theorem IsRimStack.stackLevel_bottom_eq (h : IsRimStack K p b S 𝓔 n E β) :
    stackLevel n (crossStackBase E) (crossStackDir E) (p 0) =
      ⋃ i ∈ Finset.range n, segment ℝ (crossPoint heightZero (p 0) (E i).1 (E i).2)
        (crossPoint heightZero (p 0) (E (cycSucc n i)).1 (E (cycSucc n i)).2) :=
  stackLevel_crossStack_eq (h.cycle β ⟨h.lt_top, h.top_lt.le⟩).ne_zero
    (fun _ hi => h.fst_ne_snd_apply hi) _

/-- The segments of a level polygon of a rim stack lie in `S`. -/
theorem IsRimStack.segment_subset (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ} (hi : i < n) {t : ℝ}
    (ht : t ∈ Icc (p 0) β) :
    segment ℝ (crossPoint heightZero t (E i).1 (E i).2)
      (crossPoint heightZero t (E (cycSucc n i)).1 (E (cycSucc n i)).2) ⊆ S := by
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  refine Subset.trans ?_ (h.side.trans' (stackLevel_subset_stackSide ht))
  rw [stackLevel_crossStack_eq hE.ne_zero (fun _ hi => h.fst_ne_snd_apply hi)]
  exact subset_biUnion_of_mem (u := fun i => segment ℝ (crossPoint heightZero t (E i).1 (E i).2)
    (crossPoint heightZero t (E (cycSucc n i)).1 (E (cycSucc n i)).2)) (Finset.mem_range.2 hi)

/-- **A full lower page at the first edge after `p` keeps the caps off the open segment.** Let
`E i` start at `p`, `E (i + 1)` not, and `T` the triangle of the two edges. If `S` contains the
part of `T` in the slab `c' < x₀ < p₀`, no planar disk of `S` at the level of `p` meets the open
segment of the bottom polygon in `T`: near such a point `S` is an open piece of the plane of `T`,
whose level is a line. -/
theorem IsRimStack.notMem_of_lowerPage (h : IsRimStack K p b S 𝓔 n E β) {a c' : ℝ}
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0)
    (hc'p : c' < p 0) (hSl : IsLocallyPlanar S) {i : ℕ} (hi : i < n) (hPi : (E i).1 = p)
    (hPi' : (E (cycSucc n i)).1 ≠ p)
    {T : Finset (Fin 3 → ℝ)} (hT : T ∈ K.faces) (hT3 : T.card = 3) (h1 : (E i).1 ∈ T)
    (h3 : (E (cycSucc n i)).1 ∈ T) (h4 : (E (cycSucc n i)).2 ∈ T)
    (hLS : convexHull ℝ (T : Set (Fin 3 → ℝ)) ∩ {x | c' < x 0 ∧ x 0 < p 0} ⊆ S)
    {z : Fin 3 → ℝ}
    (hz : z ∈ openSegment ℝ p (crossPoint heightZero (p 0) (E (cycSucc n i)).1
      (E (cycSucc n i)).2))
    {D : Set (Fin 3 → ℝ)} (Ψ : PLHomeo D (closedDisk 2)) (hDS : D ⊆ S)
    (hDl : D ⊆ {x | x 0 = p 0}) : z ∉ D := by
  classical
  intro hzD
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn := hE.ne_zero
  have hi' : cycSucc n i < n := cycSucc_lt hn
  have hq := h.isCrossEdge hi
  have hq' := h.isCrossEdge hi'
  have hv2 : (E i).2 = (E (cycSucc n i)).2 := by
    rcases (hE.adj i hi).fst_eq_or_snd_eq h.top_lt.le hq hq' with e | e
    · exact absurd (hPi ▸ e).symm hPi'
    · exact e
  have hua : (E (cycSucc n i)).1 0 < a := (h.fst_eq_or_lt hv hi').resolve_left hPi'
  have hu0 := h.fst_le hi'
  have hvb : b < (E (cycSucc n i)).2 0 := h.snd_gt hi'
  have hpb : p 0 < β := h.lt_top
  have hβb : β < b := h.top_lt
  set u := (E (cycSucc n i)).1 with hu
  set v := (E (cycSucc n i)).2 with hvdef
  have hup : u 0 < p 0 := by linarith
  have hpu : p ≠ u := fun e => by rw [← e] at hup; exact lt_irrefl _ hup
  have hpv : p ≠ v := fun e => by rw [← e] at hvb; linarith
  have huv : u ≠ v := fun e => by rw [← e] at hvb; linarith
  have hTe : ({p, u, v} : Finset (Fin 3 → ℝ)) = T := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hPi ▸ h1
      · exact h3
      · exact h4
    · rw [hT3, Finset.card_insert_of_notMem (by simp [hpu, hpv]), Finset.card_pair huv]
  have hTs : (T : Set (Fin 3 → ℝ)) = {p, u, v} := by
    rw [← hTe]; push_cast; rfl
  have hli : LinearIndependent ℝ ![u - p, v - p] :=
    linearIndependent_of_mem_faces (hTe ▸ hT) hpu hpv huv
  set y := crossPoint heightZero (p 0) u v with hy
  have hmix : (heightZero u - p 0) * (heightZero v - p 0) < 0 :=
    mul_neg_of_neg_of_pos (by simp only [heightZero_apply]; linarith)
      (by simp only [heightZero_apply]; linarith)
  -- the slices of the triangle
  have hslice0 : convexHull ℝ ({p, u, v} : Set (Fin 3 → ℝ)) ∩ {x | heightZero x = p 0} =
      segment ℝ p y := slice_triangle_vertex_mixed (ℓ := heightZero) rfl hmix
  have hsliceUp : ∀ t ∈ Ioo (p 0) β, convexHull ℝ ({p, u, v} : Set (Fin 3 → ℝ)) ∩
      {x | heightZero x = t} ⊆ S := by
    intro t ht
    have hset : ({p, u, v} : Set (Fin 3 → ℝ)) = {v, p, u} := by
      ext x; simp only [mem_insert_iff, mem_singleton_iff]; tauto
    rw [hset, slice_triangle_lonely (ℓ := heightZero)
      (mul_neg_of_pos_of_neg (by simp only [heightZero_apply]; linarith [ht.2])
        (by simp only [heightZero_apply]; linarith [ht.1]))
      (mul_neg_of_pos_of_neg (by simp only [heightZero_apply]; linarith [ht.2])
        (by simp only [heightZero_apply]; linarith [ht.1]))]
    rw [crossPoint_comm (ℓ := heightZero) (u := v) (v := p)
        (by simp only [heightZero_apply]; linarith),
      crossPoint_comm (ℓ := heightZero) (u := v) (v := u)
        (by simp only [heightZero_apply]; linarith)]
    have := h.segment_subset hi (t := t) ⟨ht.1.le, ht.2.le⟩
    rw [hPi, hv2] at this
    exact this
  have hsegS : segment ℝ p y ⊆ S := by
    have := h.segment_subset hi (t := p 0) ⟨le_rfl, hpb.le⟩
    rwa [crossPoint_bottom_of_fst_eq hPi] at this
  -- an open piece of the plane of the triangle
  set g : (Fin 2 → ℝ) → Fin 3 → ℝ := fun w => p + w 0 • (u - p) + w 1 • (v - p) with hg
  have hgc : Continuous g := by fun_prop
  have hg0 : Continuous fun w => g w 0 := (continuous_apply 0).comp hgc
  set U : Set (Fin 2 → ℝ) := {w | 0 < w 0} ∩ {w | 0 < w 1} ∩ {w | w 0 + w 1 < 1} ∩
    {w | c' < g w 0} ∩ {w | g w 0 < β} with hU
  have hUo : IsOpen U :=
    ((((isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt continuous_const (continuous_apply 1))).inter
      (isOpen_lt ((continuous_apply 0).add (continuous_apply 1)) continuous_const)).inter
      (isOpen_lt continuous_const hg0)).inter (isOpen_lt hg0 continuous_const)
  have hQ : IsLocallyPlanar (g '' U) := isLocallyPlanar_image_triangle hli hUo
  have hQT : g '' U ⊆ convexHull ℝ ({p, u, v} : Set (Fin 3 → ℝ)) := by
    rintro x ⟨w, ⟨⟨⟨⟨hw0, hw1⟩, hw01⟩, -⟩, -⟩, rfl⟩
    exact mem_convexHull_triangle hw0.le hw1.le hw01.le
  have hQS : g '' U ⊆ S := by
    rintro x ⟨w, hw, rfl⟩
    have hxT := hQT ⟨w, hw, rfl⟩
    obtain ⟨⟨⟨-, -⟩, hlo⟩, hhi⟩ := hw
    rcases lt_trichotomy (g w 0) (p 0) with hlt | heq | hgt
    · exact hLS ⟨hTs ▸ hxT, hlo, hlt⟩
    · exact hsegS (hslice0 ▸ ⟨hxT, heq⟩)
    · exact hsliceUp (g w 0) ⟨hgt, hhi⟩ ⟨hxT, rfl⟩
  -- the point `z` is in the piece
  have hzQ : z ∈ g '' U := by
    obtain ⟨α, γ, hα, hγ, hαγ, rfl⟩ := hz
    set μ := (heightZero p - heightZero u) / (heightZero v - heightZero u) with hμ
    have hvu : heightZero v - heightZero u ≠ 0 := by
      simp only [heightZero_apply]; linarith
    have hμ0 : 0 < μ := div_pos (by simp only [heightZero_apply]; linarith)
      (by simp only [heightZero_apply]; linarith)
    have hμ1 : μ < 1 := (div_lt_one (by simp only [heightZero_apply]; linarith)).2
      (by simp only [heightZero_apply]; linarith)
    have hye : y = u + μ • (v - u) := by
      rw [hy, crossPoint_eq]; rfl
    have hgw : g ![γ * (1 - μ), γ * μ] = α • p + γ • y := by
      rw [hye, hg]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show α = 1 - γ by linarith]
      module
    have hz0 : (α • p + γ • y) 0 = p 0 := by
      have hy0 : y 0 = p 0 := FCT.Geometry.apply_crossPoint (ℓ := heightZero)
        (by simp only [heightZero_apply]; linarith)
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hy0]
      linear_combination (p 0) * hαγ
    refine ⟨![γ * (1 - μ), γ * μ], ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, hgw⟩
    · simp only [mem_ofPred_eq, Matrix.cons_val_zero]; exact mul_pos hγ (by linarith)
    · simp only [mem_ofPred_eq, Matrix.cons_val_one]; exact mul_pos hγ hμ0
    · simp only [mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
      have : γ * (1 - μ) + γ * μ = γ := by ring
      linarith
    · simp only [mem_ofPred_eq]; rw [hgw, hz0]; linarith
    · simp only [mem_ofPred_eq]; rw [hgw, hz0]; linarith
  refine false_of_subset_segment hSl hQ hQS Ψ hDS hDl hzQ hzD (x := p) (y := y) ?_
  rintro x ⟨hxQ, hx0⟩
  exact hslice0 ▸ ⟨hQT hxQ, hx0⟩

/-- **No run of one edge**: an edge of a rim stack between two edges at `p` would share its upper
vertex with both, so the two edges at `p` would coincide. -/
theorem IsRimStack.fst_ne_of_fst_eq_of_fst_ne (h : IsRimStack K p b S 𝓔 n E β) {i : ℕ}
    (hi : i < n) (hP : (E i).1 = p) (hP' : (E (cycSucc n i)).1 ≠ p) :
    (E (cycSucc n (cycSucc n i))).1 ≠ p := by
  intro hP''
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn := hE.ne_zero
  have hi' : cycSucc n i < n := cycSucc_lt hn
  have hi'' : cycSucc n (cycSucc n i) < n := cycSucc_lt hn
  have e1 : (E i).2 = (E (cycSucc n i)).2 :=
    ((hE.adj i hi).fst_eq_or_snd_eq h.top_lt.le (h.isCrossEdge hi) (h.isCrossEdge hi')).resolve_left
      fun e => hP' (e ▸ hP)
  have e2 : (E (cycSucc n i)).2 = (E (cycSucc n (cycSucc n i))).2 :=
    ((hE.adj _ hi').fst_eq_or_snd_eq h.top_lt.le (h.isCrossEdge hi')
      (h.isCrossEdge hi'')).resolve_left fun e => hP' (e ▸ hP'')
  have heq : E (cycSucc n (cycSucc n i)) = E i := Prod.ext (hP''.trans hP.symm) (e1.trans e2).symm
  exact not_cycSucc_cycSucc_eq hE.three_le hi hi' rfl (hE.injOn _ hi'' _ hi heq)

/-- **The bottom polygon of a rim stack lies in the level cap through `p`** (step (b) of the
rim-stack case). Let `p` be the only vertex of `K` with height in `[a, b]`, `S` a locally planar
closed set with a cap family `𝓔`, `S ⊆ |K| ∪ ⋃ 𝓔`, without petals at `p`, and `E₀ ∈ 𝓔` a cap
through `p`; the cap heights other than `p₀` lie off `[c, d] ∋ p₀`. Then the bottom polygon of a
rim stack of `S` lies in `E₀`. The lower page of the triangle of each segment (its part in a thin
slab below the level) lies in `S` or misses it; a full page next to `p` would make the open
segment a petal (`IsRimStack.notMem_of_lowerPage`), a missed page puts the segment on one cap,
and consecutive pages through an edge not at `p` meet. Walking along the cycle from an edge at
`p`, every page is missed and every segment lies in `E₀`. -/
theorem IsRimStack.stackLevel_subset_levelCap (h : IsRimStack K p b S 𝓔 n E β)
    (hKS : IsLocallyPlanar K.space) (hpK : p ∈ K.vertices) {a c d : ℝ}
    {H : Finset ℝ} (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) (hap : a < p 0)
    (hcp : c < p 0) (hpd : p 0 < d) (hoffH : ∀ h ∈ H, h ≠ p 0 → h ∉ Icc c d)
    (hSl : IsLocallyPlanar S) (hSc : IsClosed S) (h𝓔 : IsCapFamily heightZero H S 𝓔)
    (hcov : S ⊆ K.space ∪ ⋃₀ 𝓔)
    (hpet : {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p) |
      p ∈ closure C} = ∅)
    {E₀ : Set (Fin 3 → ℝ)} (hE₀ : E₀ ∈ 𝓔) (hpE₀ : p ∈ E₀) :
    stackLevel n (crossStackBase E) (crossStackDir E) (p 0) ⊆ E₀ := by
  classical
  have hE := h.cycle β ⟨h.lt_top, h.top_lt.le⟩
  have hn := hE.ne_zero
  have hpb : p 0 < β := h.lt_top
  have hβb : β < b := h.top_lt
  set c' := max a c with hc'
  have hc'p : c' < p 0 := max_lt hap hcp
  have hac' : a ≤ c' := le_max_left _ _
  have hcc' : c ≤ c' := le_max_right _ _
  set cp : ℕ → Fin 3 → ℝ := fun i => crossPoint heightZero (p 0) (E i).1 (E i).2 with hcp_def
  set σ : ℕ → Set (Fin 3 → ℝ) := fun i => segment ℝ (cp i) (cp (cycSucc n i)) with hσ
  choose! T hTK hT3 h1 h2 h3 h4 using fun i (hi : i < n) => (hE.adj i hi).2
  set L : ℕ → Set (Fin 3 → ℝ) := fun i =>
    convexHull ℝ (T i : Set (Fin 3 → ℝ)) ∩ {x | c' < x 0 ∧ x 0 < p 0} with hL
  have hsucc : ∀ i < n, cycSucc n i < n := fun i _ => cycSucc_lt hn
  have hσS : ∀ i < n, σ i ⊆ S := fun i hi => h.segment_subset hi ⟨le_rfl, hpb.le⟩
  have hcpT : ∀ i < n, cp i ∈ convexHull ℝ (T i : Set (Fin 3 → ℝ)) := fun i hi =>
    segment_subset_convexHull (h1 i hi) (h2 i hi) (h.crossPoint_mem_segment hi)
  have hcpT' : ∀ i < n, cp (cycSucc n i) ∈ convexHull ℝ (T i : Set (Fin 3 → ℝ)) := fun i hi =>
    segment_subset_convexHull (h3 i hi) (h4 i hi) (h.crossPoint_mem_segment (hsucc i hi))
  have hσT : ∀ i < n, σ i ⊆ convexHull ℝ (T i : Set (Fin 3 → ℝ)) := fun i hi =>
    (convex_convexHull ℝ _).segment_subset (hcpT i hi) (hcpT' i hi)
  have hσl : ∀ i < n, ∀ x ∈ σ i, x 0 = p 0 := fun i hi x hx =>
    (convex_hyperplane heightZero.isLinear (p 0)).segment_subset
      (h.crossPoint_bottom_apply hi) (h.crossPoint_bottom_apply (hsucc i hi)) hx
  -- the dichotomy for the lower pages
  have hO : IsOpen (⋃₀ 𝓔)ᶜ := h𝓔.isClosed_sUnion.isOpen_compl
  have hSO : S ∩ (⋃₀ 𝓔)ᶜ ⊆ K.space := fun x hx => (hcov hx.1).resolve_right hx.2
  have hdich : ∀ i < n, L i ⊆ S ∨ Disjoint (L i) S := by
    intro i hi
    refine subset_or_disjoint_of_isPreconnected hSl hKS hSc hO hSO ?_ ?_ ?_
    · exact ((convex_convexHull ℝ _).inter ((convex_halfSpace_gt heightZero.isLinear c').inter
        (convex_halfSpace_lt heightZero.isLinear (p 0)))).isPreconnected
    · exact fun x hx => Geometry.SimplicialComplex.convexHull_subset_space (hTK i hi) hx.1
    · rintro x ⟨-, hx1, hx2⟩ hxC
      obtain ⟨E', hE', hxE'⟩ := mem_sUnion.1 hxC
      obtain ⟨r, hr, hEr⟩ := h𝓔.level E' hE'
      have hxr : x 0 = r := hEr hxE'
      exact hoffH r hr (by rw [← hxr]; exact hx2.ne)
        ⟨by rw [← hxr]; linarith, by rw [← hxr]; linarith⟩
  -- a missed page puts its segment on the caps
  have hcaps : ∀ i < n, Disjoint (L i) S → ∀ u ∈ T i, u 0 < a → σ i \ {p} ⊆ ⋃₀ 𝓔 := by
    rintro i hi hdis u huT hua y ⟨hyσ, -⟩
    by_contra hyC
    have hyS := hσS i hi hyσ
    obtain ⟨W, hW, hyW, hKW⟩ := hSl.exists_isOpen_inter_subset hKS hO hSO ⟨hyS, hyC⟩
    have hy0 := hσl i hi y hyσ
    have ht : Tendsto (fun t : ℝ => AffineMap.lineMap y u t) (𝓝[>] 0) (𝓝 y) := by
      have := (AffineMap.lineMap_continuous (p := y) (q := u) (R := ℝ)).tendsto 0
      rw [AffineMap.lineMap_apply_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have hpos : 0 < min 1 ((p 0 - c') / (p 0 - u 0)) :=
      lt_min one_pos (div_pos (by linarith) (by linarith))
    obtain ⟨t, htW, ht⟩ :=
      ((ht.eventually (hW.mem_nhds hyW)).and (Ioo_mem_nhdsGT hpos)).exists
    have hlm0 : (AffineMap.lineMap y u t) 0 = p 0 + t * (u 0 - p 0) := by
      simp only [AffineMap.lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy0]
      ring
    have hmemT : AffineMap.lineMap y u t ∈ convexHull ℝ (T i : Set (Fin 3 → ℝ)) :=
      (convex_convexHull ℝ _).lineMap_mem (hσT i hi hyσ)
        (subset_convexHull ℝ _ (Finset.mem_coe.2 huT)) ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
    have htc : t * (p 0 - u 0) < p 0 - c' :=
      (lt_div_iff₀ (by linarith)).1 (ht.2.trans_le (min_le_right _ _))
    have hL' : AffineMap.lineMap y u t ∈ L i :=
      ⟨hmemT, by rw [hlm0]; linarith, by rw [hlm0]; nlinarith [ht.1]⟩
    exact Set.disjoint_left.1 hdis hL'
      (hKW ⟨Geometry.SimplicialComplex.convexHull_subset_space (hTK i hi) hmemT, htW⟩)
  -- the segment without `p` is preconnected
  have hpre : ∀ i < n, IsPreconnected (σ i \ {p}) := by
    intro i hi
    by_cases hpσ : p ∈ σ i
    · have hpT : p ∈ T i := by
        by_contra hpT
        exact notMem_convexHull_of_notMem hpK (hTK i hi) hpT (hσT i hi hpσ)
      have hor : (E i).1 = p ∨ (E (cycSucc n i)).1 = p := by
        by_contra hcon
        push Not at hcon
        obtain ⟨n1, n2⟩ := hcon
        have hq := h.isCrossEdge hi
        have hq' := h.isCrossEdge (hsucc i hi)
        have l1 := h.fst_le hi
        have l2 := h.snd_gt hi
        have l3 := h.fst_le (hsucc i hi)
        have l4 := h.snd_gt (hsucc i hi)
        have hne := (hE.adj i hi).1
        have hd : ∀ x y : Fin 3 → ℝ, x 0 < y 0 → x ≠ y := fun x y hxy e => by
          rw [e] at hxy; exact lt_irrefl _ hxy
        rcases (hE.adj i hi).fst_eq_or_snd_eq hβb.le hq hq' with e | e
        · have e2 : (E i).2 ≠ (E (cycSucc n i)).2 := fun e2 => hne (Prod.ext e e2)
          exact false_of_four_mem n1.symm (hd _ _ (by linarith)) (hd _ _ (by linarith))
            (hd _ _ (by linarith)) (hd _ _ (by linarith)) e2 hpT (h1 i hi) (h2 i hi) (h4 i hi)
            (hT3 i hi)
        · have e1 : (E i).1 ≠ (E (cycSucc n i)).1 := fun e1 => hne (Prod.ext e1 e)
          exact false_of_four_mem n1.symm n2.symm (hd _ _ (by linarith)) e1
            (hd _ _ (by linarith)) (hd _ _ (by linarith)) hpT (h1 i hi) (h3 i hi) (h2 i hi)
            (hT3 i hi)
      rcases hor with hP | hP
      · have : σ i = segment ℝ p (cp (cycSucc n i)) := by
          simp only [hσ, hcp_def, crossPoint_bottom_of_fst_eq hP]
        rw [this]
        exact (convex_segment_sdiff_left _ _).isPreconnected
      · have : σ i = segment ℝ p (cp i) := by
          simp only [hσ]
          rw [segment_symm]
          simp only [hcp_def, crossPoint_bottom_of_fst_eq hP]
        rw [this]
        exact (convex_segment_sdiff_left _ _).isPreconnected
    · rw [Set.sdiff_singleton_eq_self hpσ]
      exact (convex_segment _ _).isPreconnected
  -- a segment off `p` on the caps, meeting `E₀`, lies in `E₀`
  have honecap : ∀ i < n, σ i \ {p} ⊆ ⋃₀ 𝓔 → (σ i \ {p}).Nonempty →
      (∀ E' ∈ 𝓔, σ i \ {p} ⊆ E' → (E' ∩ E₀).Nonempty) → σ i ⊆ E₀ := by
    intro i hi hsub hne hmeet
    obtain ⟨E', hE', hE'σ⟩ := IsPreconnected.exists_subset_of_subset_sUnion (hpre i hi) hne
      h𝓔.finite (fun E hE => h𝓔.isClosed hE) h𝓔.disjoint hsub
    have hE'E₀ : E' = E₀ := by
      by_contra hne'
      obtain ⟨x, hx1, hx2⟩ := hmeet E' hE' hE'σ
      exact Set.disjoint_left.1 (h𝓔.disjoint hE' hE₀ hne') hx1 hx2
    intro x hx
    by_cases hxp : x = p
    · rw [hxp]; exact hpE₀
    · rw [← hE'E₀]; exact hE'σ ⟨hx, hxp⟩
  -- a full page next to `p` gives a petal
  have hB : ∀ i < n, (E i).1 = p → (E (cycSucc n i)).1 ≠ p → ¬ L i ⊆ S := by
    intro i hi hP hP' hLS
    have hi' := hsucc i hi
    have hyp : cp (cycSucc n i) ≠ p := h.crossPoint_bottom_ne hpK hi' hP'
    have hσi : σ i = segment ℝ p (cp (cycSucc n i)) := by
      simp only [hσ, hcp_def, crossPoint_bottom_of_fst_eq hP]
    have hZV : openSegment ℝ p (cp (cycSucc n i)) ⊆
        vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p := by
      intro z hz
      have hzσ : z ∈ σ i := hσi ▸ openSegment_subset_segment ℝ _ _ hz
      refine ⟨⟨hσS i hi hzσ, hσl i hi z hzσ⟩, ?_⟩
      rintro (hzp | hzA)
      · rw [hzp] at hz
        exact hyp (left_mem_openSegment_iff.1 hz).symm
      · obtain ⟨E', ⟨hE', hE'l⟩, hzE'⟩ := mem_sUnion.1 hzA
        obtain ⟨Ψ⟩ := h𝓔.disk E' hE'
        exact h.notMem_of_lowerPage hv hap hc'p hSl hi hP hP' (hTK i hi) (hT3 i hi) (h1 i hi)
          (h3 i hi) (h4 i hi) hLS hz Ψ (h𝓔.subset E' hE') hE'l hzE'
    have hm := midpoint_mem_openSegment (𝕜 := ℝ) p (cp (cycSucc n i))
    have hC : connectedComponentIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p)
        (midpoint ℝ p (cp (cycSucc n i))) ∈
        {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p) |
          p ∈ closure C} := by
      refine ⟨⟨_, hZV hm, rfl⟩, ?_⟩
      have hsub := (convex_openSegment p
        (cp (cycSucc n i))).isPreconnected.subset_connectedComponentIn hm hZV
      exact closure_mono hsub (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))
    rw [hpet] at hC
    exact hC
  -- consecutive pages through an edge not at `p` meet
  have hover : ∀ i < n, (E (cycSucc n i)).1 ≠ p → (L i ∩ L (cycSucc n i)).Nonempty := by
    intro i hi hP'
    have hi' := hsucc i hi
    have hua := (h.fst_eq_or_lt hv hi').resolve_left hP'
    have hvb := h.snd_gt hi'
    have hmix : (heightZero (E (cycSucc n i)).1 - (c' + p 0) / 2) *
        (heightZero (E (cycSucc n i)).2 - (c' + p 0) / 2) < 0 :=
      mul_neg_of_neg_of_pos (by simp only [heightZero_apply]; linarith)
        (by simp only [heightZero_apply]; linarith)
    have hx := FCT.Geometry.crossPoint_mem_segment hmix
    have hx0 : (crossPoint heightZero ((c' + p 0) / 2) (E (cycSucc n i)).1
        (E (cycSucc n i)).2) 0 = (c' + p 0) / 2 :=
      FCT.Geometry.apply_crossPoint (ℓ := heightZero) (by simp only [heightZero_apply]; linarith)
    exact ⟨_, ⟨segment_subset_convexHull (h3 i hi) (h4 i hi) hx, by rw [hx0]; linarith,
      by rw [hx0]; linarith⟩, ⟨segment_subset_convexHull (h1 _ hi') (h2 _ hi') hx,
      by rw [hx0]; linarith, by rw [hx0]; linarith⟩⟩
  -- the invariant along the cycle
  set Q : ℕ → Prop := fun i => σ i ⊆ E₀ ∧ ((E (cycSucc n i)).1 ≠ p → Disjoint (L i) S) with hQ
  have hQP : ∀ i < n, (E i).1 = p → Q i := by
    intro i hi hP
    have hi' := hsucc i hi
    by_cases hP' : (E (cycSucc n i)).1 = p
    · refine ⟨?_, fun h' => absurd hP' h'⟩
      have : σ i = {p} := by
        simp only [hσ, hcp_def, crossPoint_bottom_of_fst_eq hP, crossPoint_bottom_of_fst_eq hP',
          segment_same]
      rw [this]
      exact singleton_subset_iff.2 hpE₀
    · have hdis : Disjoint (L i) S := (hdich i hi).resolve_left (hB i hi hP hP')
      refine ⟨?_, fun _ => hdis⟩
      have hua := (h.fst_eq_or_lt hv hi').resolve_left hP'
      have hsub := hcaps i hi hdis _ (h3 i hi) hua
      have hyp := h.crossPoint_bottom_ne hpK hi' hP'
      have hσi : σ i = segment ℝ p (cp (cycSucc n i)) := by
        simp only [hσ, hcp_def, crossPoint_bottom_of_fst_eq hP]
      have hopen : openSegment ℝ p (cp (cycSucc n i)) ⊆ σ i \ {p} := by
        intro z hz
        refine ⟨hσi ▸ openSegment_subset_segment ℝ _ _ hz, fun hzp => ?_⟩
        rw [mem_singleton_iff] at hzp
        rw [hzp] at hz
        exact hyp (left_mem_openSegment_iff.1 hz).symm
      refine honecap i hi hsub ⟨_, hopen (midpoint_mem_openSegment _ _)⟩
        fun E' hE' hE'σ => ⟨p, ?_, hpE₀⟩
      have hcl : p ∈ closure (σ i \ {p}) :=
        closure_mono hopen (segment_subset_closure_openSegment (left_mem_segment ℝ _ _))
      exact closure_minimal hE'σ (h𝓔.isClosed hE') hcl
  have hQs : ∀ i < n, Q i → Q (cycSucc n i) := by
    intro i hi hQi
    have hi' := hsucc i hi
    by_cases hP' : (E (cycSucc n i)).1 = p
    · exact hQP _ hi' hP'
    have hdis : Disjoint (L (cycSucc n i)) S := by
      refine (hdich _ hi').resolve_left fun hsub => ?_
      obtain ⟨x, hx1, hx2⟩ := hover i hi hP'
      exact Set.disjoint_left.1 (hQi.2 hP') hx1 (hsub hx2)
    refine ⟨?_, fun _ => hdis⟩
    have hua := (h.fst_eq_or_lt hv hi').resolve_left hP'
    have hsub := hcaps _ hi' hdis _ (h1 _ hi') hua
    have hyp := h.crossPoint_bottom_ne hpK hi' hP'
    have hmem : cp (cycSucc n i) ∈ σ (cycSucc n i) \ {p} := ⟨left_mem_segment ℝ _ _, hyp⟩
    exact honecap _ hi' hsub ⟨_, hmem⟩ fun E' hE' hE'σ =>
      ⟨_, hE'σ hmem, hQi.1 (right_mem_segment ℝ _ _)⟩
  have hall : ∀ i < n, Q i := by
    intro i hi
    by_contra hQi
    obtain ⟨i₀, hi₀, hP₀⟩ := h.rim
    obtain ⟨j, hj, hQj, hQj'⟩ :=
      exists_cycSucc_of_exists (P := Q) ⟨i₀, hi₀, hQP i₀ hi₀ hP₀⟩ ⟨i, hi, hQi⟩
    exact hQj' (hQs j hj hQj)
  rw [h.stackLevel_bottom_eq]
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
  exact (hall i (Finset.mem_range.1 hi)).1 hxi

/-- The bottom polygon of a rim stack lies on the rim of every chart of the cap `E₀` through `p`
(`IsRimStack.stackLevel_subset_levelCap` and `IsRimStack.mem_chartRim`). -/
theorem IsRimStack.stackLevel_subset_chartRim (h : IsRimStack K p b S 𝓔 n E β)
    (hSl : IsLocallyPlanar S) {E₀ : Set (Fin 3 → ℝ)} (hE₀S : E₀ ⊆ S)
    (hE₀l : E₀ ⊆ {x | x 0 = p 0})
    (hsub : stackLevel n (crossStackBase E) (crossStackDir E) (p 0) ⊆ E₀)
    (Ψ : PLHomeo E₀ (closedDisk 2)) :
    stackLevel n (crossStackBase E) (crossStackDir E) (p 0) ⊆ chartRim Ψ := fun _ hx =>
  h.mem_chartRim hSl Ψ hE₀S hE₀l hx (hsub hx)

end RimBottom

/-! ### The reduction -/

section Reduction

/-- **The rim-disk case**: `RimCapFillingZero` with, in addition, the bottom polygon of the rim
stack inside the cap `E₀`. This is what remains of the rim-stack case: the edges at `p` form one
run, so that the bottom polygon (with the run merged into `p`) is a simple polygon bounding `E₀`,
and the thin stack between `E₀` and a level above `p` bounds a ball. -/
def RimDiskFillingZero : Prop :=
  ∀ (K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (p : Fin 3 → ℝ) (a b c d : ℝ) (H : Finset ℝ)
    (S : Set (Fin 3 → ℝ)) (𝓔 : Set (Set (Fin 3 → ℝ))) (n : ℕ)
    (E : ℕ → (Fin 3 → ℝ) × (Fin 3 → ℝ)) (β : ℝ) (E₀ : Set (Fin 3 → ℝ)),
    K.faces.Finite → Nonempty (PLHomeo K.space (diskBoundary 3)) → p ∈ K.vertices →
    (∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) → a < p 0 → p 0 < b →
    (∀ h ∈ H, h ≠ p 0 → ∀ v ∈ K.vertices, v 0 ≠ h) →
    c < p 0 → p 0 < d → (∀ h ∈ H, h ≠ p 0 → h ∉ Icc c d) →
    Nonempty (PLHomeo S (diskBoundary 3)) → (∀ x ∈ S, a < x 0 ∧ x 0 < b) →
    IsCapFamily heightZero H S 𝓔 → S ⊆ K.space ∪ ⋃₀ 𝓔 →
    {C ∈ componentsIn (vertexLevelRest S (levelCaps 𝓔 heightZero p) heightZero p) |
      p ∈ closure C} = ∅ →
    S ⊆ vertexComponent K heightZero p a b ∪ ⋃₀ 𝓔 →
    IsRimStack K p b S 𝓔 n E β → (∃ j < n, (E j).1 ≠ p) →
    E₀ ∈ 𝓔 → E₀ ⊆ {x | x 0 = p 0} → p ∈ E₀ → (∀ Ψ : PLHomeo E₀ (closedDisk 2), p ∈ chartRim Ψ) →
    stackLevel n (crossStackBase E) (crossStackDir E) (p 0) ⊆ E₀ →
    ∃ B, IsPLBallFilling 3 S B

theorem rimDiskFillingZero_of_ballFilling (hB : BallFilling 3) : RimDiskFillingZero :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS _ _ _ _ _ _ _ _ _ _ _ _ => hB hS

/-- **The rim-cap case from the rim-disk case**: the bottom polygon of the rim stack lies in the
cap through `p` (`IsRimStack.stackLevel_subset_levelCap`). -/
theorem rimCapFillingZero_of_rimDiskFilling (h : RimDiskFillingZero) : RimCapFillingZero := by
  intro K p a b c d H S 𝓔 n E β E₀ hKf hK hpK hv hap hpb hheights hcp hpd hoffH hS hSab h𝓔 hcov
    hpet hN hR hII hE₀ hE₀l hpE₀ hrim
  obtain ⟨φ⟩ := id hS
  obtain ⟨ψ⟩ := id hK
  have hKS : IsLocallyPlanar K.space := isLocallyPlanar_of_homeomorph_diskBoundary ψ.homeo
  have hSl : IsLocallyPlanar S := isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo
  have hSc : IsClosed S := φ.isPolyhedralSet_of_diskBoundary.2.isClosed
  exact h K p a b c d H S 𝓔 n E β E₀ hKf hK hpK hv hap hpb hheights hcp hpd hoffH hS hSab h𝓔
    hcov hpet hN hR hII hE₀ hE₀l hpE₀ hrim
    (hR.stackLevel_subset_levelCap hKS hpK hv hap hcp hpd hoffH hSl hSc h𝓔 hcov hpet hE₀ hpE₀)

/-- **The rim-stack case from the rim-disk case.** -/
theorem rimStackFillingZero_of_rimDiskFilling (h : RimDiskFillingZero) : RimStackFillingZero :=
  rimStackFillingZero_of_rimCapFilling (rimCapFillingZero_of_rimDiskFilling h)

/-- **The rim-disk reduction at the saddle vertices** (the line of the relaxed caps): the rim-disk
case, and at every saddle vertex the relaxed petal-free pieces with touching caps and the blocked
pieces, each for some radius. -/
def AlexanderSaddleRimDiskReduction : Prop :=
  RimDiskFillingZero ∧
    ∀ (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)), K₀.faces.Finite →
      Nonempty (PLHomeo K₀.space (diskBoundary 3)) →
      ∀ (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ), ℓ ≠ 0 → InjOn ℓ K₀.vertices →
      ∀ p ∈ K₀.vertices, (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ v < ℓ p) →
        (∃ σ ∈ K₀.faces, p ∈ σ ∧ ∃ v ∈ σ, ℓ p < ℓ v) →
        (∃ δ > 0, PetalThinTouchFreeAt K₀ ℓ p δ) ∧ ∃ δ > 0, PetalThinBlockedAt K₀ ℓ p δ

theorem alexanderSaddleRimCapReduction_of_rimDiskReduction
    (h : AlexanderSaddleRimDiskReduction) : AlexanderSaddleRimCapReduction :=
  ⟨rimCapFillingZero_of_rimDiskFilling h.1, h.2⟩

/-- **Alexander's theorem from the rim-disk reduction.** -/
theorem ballFilling_three_of_saddleRimDiskReduction (h : AlexanderSaddleRimDiskReduction) :
    BallFilling 3 :=
  ballFilling_three_of_saddleRimCapReduction (alexanderSaddleRimCapReduction_of_rimDiskReduction h)

/-- The rim-disk reduction is equivalent to Alexander's theorem. -/
theorem alexanderSaddleRimDiskReduction_iff : AlexanderSaddleRimDiskReduction ↔ BallFilling 3 :=
  ⟨ballFilling_three_of_saddleRimDiskReduction, fun hB =>
    ⟨rimDiskFillingZero_of_ballFilling hB, (alexanderSaddleRimCapReduction_iff.2 hB).2⟩⟩

end Reduction

end FCT.Geometry
