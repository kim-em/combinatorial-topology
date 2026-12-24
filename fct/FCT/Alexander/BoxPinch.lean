module

public import FCT.Alexander.RimPinch

/-!
# The several-run box cut: gluing and the normal form

Part of the box-cut plan for the pinched thin fillings of the saddle case of the native Alexander
theorem (`StackPinchThinFilling`, `FCT.Alexander.BoxCut`). For a stack pinched at one point in
several runs, the box cut produces one walled stack per merged loop below a level, and one stack
above it. This file provides the general tools for gluing these pieces, and the normal form of the
statement.

* **Frontiers of fillings are connected** (`IsPLBallFilling.isPreconnected_frontier`), in every
  dimension at least two.
* **Balls with disjoint frontiers** (`IsPLBallFilling.disjoint_of_disjoint_frontier`): if the
  frontiers of two fillings are disjoint and each has a point outside the other ball, the balls
  are disjoint.
* **Gluing several balls below a level onto one ball above it**
  (`IsPLBallFilling.biUnion_level`): the `r`-piece form of `IsPLBallFilling.union_level`, by
  induction with `IsPLBallFilling.union`.
* **A gap at the pinch** (`exists_gap_of_fillings`): for planar fillings of several polygons
  through a point `q` that meet pairwise only in `q`, there are points arbitrarily close to `q`
  outside all the fillings (the punctured disk is connected); moving such a point off finitely
  many lines (`exists_det_ne_zero_near`) and towards `q` gives a short segment from `q` outside
  all the fillings.
* **Rotating a stack** (`IsStackPlanar.rotate`, `stackSphere_rotate`): a rotation of the indices
  puts any loop at the indices `0, …, k - 1`, where `exists_loopWallBox` and
  `exists_loopWalledStack_filling` (`FCT.Alexander.BoxWall`) apply.
* **The normal form** (`StackPinchThinFillingNormal`, `stackPinchThinFilling_of_normal`): the pinch
  at the origin and the bottom at height `0`, every edge at the origin steep (`4 |y₀| ≤ |y₁|`),
  small velocities, and a gap along the positive `y₀`-axis: the segment `(0, g] × {0}` misses the
  filling of every merged loop. Then every box arc of a loop between its two crossings, chosen
  away from the gap, has zero or two corners.

Own proofs. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Disjoint balls -/

section Disjoint

variable {n : ℕ}

/-- **The frontier of a filling is preconnected**, in dimension at least two: it is the image of
the cube boundary under the chart. -/
theorem IsPLBallFilling.isPreconnected_frontier {S B : Set (Fin n → ℝ)}
    (h : IsPLBallFilling n S B) (hn : 2 ≤ n) : IsPreconnected S := by
  obtain ⟨-, f, hf⟩ := id h
  have hrank : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]; exact_mod_cast hn
  have h1 : IsPreconnected (diskBoundary n) :=
    (isConnected_sphere hrank 0 zero_le_one).isPreconnected
  set T : Set (closedDisk n) := Subtype.val ⁻¹' diskBoundary n with hTdef
  have hT : IsPreconnected T := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hy
      exact ⟨⟨y, sphere_subset_closedBall hy⟩, hy, rfl⟩
  have h2 : IsPreconnected (Subtype.val '' (f.homeo.symm '' T)) :=
    (hT.image _ f.homeo.symm.continuous.continuousOn).image _ continuous_subtypeVal.continuousOn
  convert h2 using 1
  ext x
  constructor
  · intro hx
    refine ⟨⟨x, h.subset hx⟩, ⟨f.homeo ⟨x, h.subset hx⟩, (hf _).2 hx, ?_⟩, rfl⟩
    exact f.homeo.symm_apply_apply _
  · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    have := (hf (f.homeo.symm u)).1
    rw [Homeomorph.apply_symm_apply] at this
    exact this hu

/-- **Two balls with disjoint frontiers are disjoint** when each frontier has a point outside the
other ball. The frontier of the second lies outside the first ball (it is connected), so the
interior of the first ball misses the second frontier and lies outside the second ball. -/
theorem IsPLBallFilling.disjoint_of_disjoint_frontier {S₁ S₂ B₁ B₂ : Set (Fin n → ℝ)}
    (h₁ : IsPLBallFilling n S₁ B₁) (h₂ : IsPLBallFilling n S₂ B₂) (hn : 2 ≤ n)
    (hS : Disjoint S₁ S₂) {x₁ x₂ : Fin n → ℝ} (hx₁ : x₁ ∈ S₁) (hx₁' : x₁ ∉ B₂) (hx₂ : x₂ ∈ S₂)
    (hx₂' : x₂ ∉ B₁) : Disjoint B₁ B₂ := by
  have hS₂ : S₂ ⊆ B₁ᶜ := by
    rcases h₁.subset_or_subset (h₂.isPreconnected_frontier hn)
        (fun x hx hx' => hS.ne_of_mem hx' hx rfl) with h | h
    · exact absurd (interior_subset (h hx₂)) hx₂'
    · exact h
  have hI : interior B₁ ⊆ B₂ᶜ := by
    rcases h₂.subset_or_subset h₁.isPreconnected_interior
        (fun x hx hx' => hS₂ hx' (interior_subset hx)) with h | h
    · exfalso
      have hsub : B₁ ⊆ B₂ := h₁.subset_closure_interior.trans
        ((closure_mono (h.trans interior_subset)).trans h₂.isClosed.closure_subset)
      exact hx₁' (hsub (h₁.subset hx₁))
    · exact h
  rw [Set.disjoint_iff]
  rintro y ⟨hy₁, hy₂⟩
  by_cases hyi : y ∈ interior B₂
  · obtain ⟨z, hz₂, hz₁⟩ := h₁.exists_mem_interior isOpen_interior hyi hy₁
    exact hI hz₁ (interior_subset hz₂)
  · have hyS : y ∈ S₂ := by
      rw [← h₂.frontier_eq]
      exact ⟨subset_closure hy₂, hyi⟩
    exact hS₂ hyS hy₁

end Disjoint

/-! ### Gluing several balls along a level -/

section Level

/-- **Gluing several balls below a level onto one ball above it.** Let `B₀` fill `S₀` above the
level `c`, and let the pairwise disjoint balls `B m` (`m < r`) fill `S m` below it, each meeting
the level only in a planar disk `{c} × E m` (filling the polygon `C m`) contained in `S₀`. Then
`B₀ ∪ ⋃ B m` fills the union of the spheres with the open disks `{c} × (E m \ C m)` removed. This
is the `r`-piece form of `IsPLBallFilling.union_level`. -/
theorem IsPLBallFilling.biUnion_level {S₀ B₀ : Set (Fin 3 → ℝ)} {S B : ℕ → Set (Fin 3 → ℝ)}
    {C E : ℕ → Set (Fin 2 → ℝ)} {c : ℝ} (r : ℕ) (h₀ : IsPLBallFilling 3 S₀ B₀)
    (h : ∀ m < r, IsPLBallFilling 3 (S m) (B m)) (hE : ∀ m < r, IsPLBallFilling 2 (C m) (E m))
    (hS₀ : ∀ x ∈ S₀, c ≤ x 0) (hS : ∀ m < r, ∀ x ∈ S m, x 0 ≤ c)
    (hlev : ∀ m < r, ∀ x ∈ S m, x 0 = c → x ∈ FCT.Geometry.prism {c} (E m))
    (hE₀ : ∀ m < r, FCT.Geometry.prism {c} (E m) ⊆ S₀)
    (hEm : ∀ m < r, FCT.Geometry.prism {c} (E m) ⊆ S m)
    (hdisj : ∀ m < r, ∀ m' < r, m ≠ m' → Disjoint (B m) (B m')) :
    IsPLBallFilling 3 ((S₀ ∪ ⋃ m < r, S m) \ ⋃ m < r, FCT.Geometry.prism {c} (E m \ C m))
      (B₀ ∪ ⋃ m < r, B m) := by
  induction r with
  | zero => simpa using h₀
  | succ r ih =>
    have ih' := ih (fun m hm => h m (by omega)) (fun m hm => hE m (by omega))
      (fun m hm => hS m (by omega)) (fun m hm => hlev m (by omega)) (fun m hm => hE₀ m (by omega))
      (fun m hm => hEm m (by omega)) (fun m hm m' hm' => hdisj m (by omega) m' (by omega))
    have hr := h r (by omega)
    have hCE : C r ⊆ E r := (hE r (by omega)).frontier_eq ▸
      (hE r (by omega)).isCompact.isClosed.frontier_subset
    obtain ⟨-, Φ, hΦ⟩ := hE r (by omega)
    have hB₀ := h₀.ge_of_forall_ge hS₀
    have hBr := hr.le_of_forall_le (hS r (by omega))
    -- points of the new piece are not in the earlier pieces
    have hnot : ∀ m < r, ∀ x ∈ B r, x ∉ B m := fun m hm x hx hx' =>
      (hdisj m (by omega) r (by omega) (by omega)).ne_of_mem hx' hx rfl
    have hEB : ∀ m < r + 1, FCT.Geometry.prism {c} (E m) ⊆ B m := fun m hm =>
      (hEm m hm).trans (h m hm).subset
    have hD : FCT.Geometry.prism {c} (E r) ⊆
        (S₀ ∪ ⋃ m < r, S m) \ ⋃ m < r, FCT.Geometry.prism {c} (E m \ C m) := by
      intro x hx
      refine ⟨Or.inl (hE₀ r (by omega) hx), ?_⟩
      simp only [mem_iUnion]
      rintro ⟨m, hm, hxm⟩
      exact hnot m hm x (hEB r (by omega) hx)
        (hEB m (by omega) ⟨hxm.1, hxm.2.1⟩)
    have hinter : (B₀ ∪ ⋃ m < r, B m) ∩ B r = FCT.Geometry.prism {c} (E r) := by
      refine Subset.antisymm ?_ fun x hx =>
        ⟨Or.inl (h₀.subset (hE₀ r (by omega) hx)), hEB r (by omega) hx⟩
      rintro x ⟨hx | hx, hxr⟩
      · have hxc : x 0 = c := le_antisymm (hBr x hxr) (hB₀ x hx)
        exact hlev r (by omega) x (hr.mem_of_le hBr hxr hxc) hxc
      · simp only [mem_iUnion] at hx
        obtain ⟨m, hm, hxm⟩ := hx
        exact absurd hxm (hnot m hm x hxr)
    have hU := ih'.union hr ((PLHomeo.levelPrism c (E r)).trans Φ) hD (hEm r (by omega)) hinter
    rw [chartRim_levelPrism c Φ hΦ hCE] at hU
    have hBU : (B₀ ∪ ⋃ m < r, B m) ∪ B r = B₀ ∪ ⋃ m < r + 1, B m := by
      ext x
      simp only [mem_union, mem_iUnion]
      constructor
      · rintro ((hx | ⟨m, hm, hx⟩) | hx)
        · exact Or.inl hx
        · exact Or.inr ⟨m, by omega, hx⟩
        · exact Or.inr ⟨r, by omega, hx⟩
      · rintro (hx | ⟨m, hm, hx⟩)
        · exact Or.inl (Or.inl hx)
        · rcases (show m < r ∨ m = r by omega) with hm' | rfl
          · exact Or.inl (Or.inr ⟨m, hm', hx⟩)
          · exact Or.inr hx
    have hP : FCT.Geometry.prism {c} (E r) \ FCT.Geometry.prism {c} (C r) =
        FCT.Geometry.prism {c} (E r \ C r) := by
      ext x
      simp only [Set.mem_sdiff, mem_prism, mem_singleton_iff]
      tauto
    rw [hBU, hP] at hU
    convert hU using 1
    ext x
    simp only [mem_union, Set.mem_sdiff, mem_iUnion, mem_prism, mem_singleton_iff]
    constructor
    · rintro ⟨hx | ⟨m, hm, hx⟩, hn⟩
      · refine ⟨Or.inl ⟨Or.inl hx, fun ⟨m, hm, hxm⟩ => hn ⟨m, by omega, hxm⟩⟩, ?_⟩
        exact fun ⟨hxc, hxE, hxC⟩ => hn ⟨r, by omega, hxc, hxE, hxC⟩
      · refine ⟨?_, fun ⟨hxc, hxE, hxC⟩ => hn ⟨r, by omega, hxc, hxE, hxC⟩⟩
        rcases (show m < r ∨ m = r by omega) with hm' | rfl
        · exact Or.inl ⟨Or.inr ⟨m, hm', hx⟩, fun ⟨m', hm', hxm⟩ => hn ⟨m', by omega, hxm⟩⟩
        · exact Or.inr hx
    · rintro ⟨hx | hx, hn⟩
      · obtain ⟨hx | ⟨m, hm, hx⟩, hn'⟩ := hx
        · refine ⟨Or.inl hx, ?_⟩
          rintro ⟨m, hm, hxm⟩
          rcases (show m < r ∨ m = r by omega) with hm' | rfl
          · exact hn' ⟨m, hm', hxm⟩
          · exact hn hxm
        · refine ⟨Or.inr ⟨m, by omega, hx⟩, ?_⟩
          rintro ⟨m', hm', hxm⟩
          rcases (show m' < r ∨ m' = r by omega) with hm'' | rfl
          · exact hn' ⟨m', hm'', hxm⟩
          · exact hn hxm
      · refine ⟨Or.inr ⟨r, by omega, hx⟩, ?_⟩
        rintro ⟨m, hm, hxm⟩
        rcases (show m < r ∨ m = r by omega) with hm' | rfl
        · exact hnot m hm' x (hr.subset hx) (hEB m (by omega) ⟨hxm.1, hxm.2.1⟩)
        · exact hn hxm

end Level

/-! ### A gap at the pinch -/

section Gap

/-- **A preconnected set covered by finitely many closed sets, pairwise disjoint on it, lies in
one of them.** -/
theorem exists_subset_of_isPreconnected {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsPreconnected U) {F : ℕ → Set X} {r : ℕ} (hF : ∀ m < r, IsClosed (F m))
    (hcov : U ⊆ ⋃ m < r, F m)
    (hdisj : ∀ m < r, ∀ m' < r, m ≠ m' → ∀ x ∈ U, x ∈ F m → x ∉ F m') {u : X} (hu : u ∈ U) :
    ∃ m < r, U ⊆ F m := by
  obtain ⟨m, hm, hum⟩ : ∃ m < r, u ∈ F m := by simpa using hcov hu
  set G := ⋃ m' ∈ (Finset.range r).filter (· ≠ m), F m' with hG
  have hGc : IsClosed G := isClosed_biUnion_finset fun m' hm' =>
    hF m' (Finset.mem_range.1 (Finset.mem_filter.1 hm').1)
  have hcov' : U ⊆ F m ∪ G := fun x hx => by
    obtain ⟨m', hm', hxm'⟩ : ∃ m' < r, x ∈ F m' := by simpa using hcov hx
    by_cases hmm : m' = m
    · exact Or.inl (hmm ▸ hxm')
    · exact Or.inr (mem_iUnion₂.2 ⟨m', Finset.mem_filter.2 ⟨Finset.mem_range.2 hm', hmm⟩, hxm'⟩)
  have hemp : U ∩ (F m ∩ G) = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx hxm hxG
    obtain ⟨m', hm', hxm'⟩ := mem_iUnion₂.1 hxG
    obtain ⟨hm'r, hmm⟩ := Finset.mem_filter.1 hm'
    exact hdisj m hm m' (Finset.mem_range.1 hm'r) (Ne.symm hmm) x hx hxm hxm'
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hU (F m) G (hF m hm) hGc hcov' hemp with
    h | h
  · exact ⟨m, hm, h⟩
  · have : u ∈ U ∩ (F m ∩ G) := ⟨hu, hum, h hu⟩
    rw [hemp] at this
    exact this.elim

/-- **Points near the pinch outside all fillings.** Let `F m` (`m < r`) fill planar sets through
`q`, pairwise meeting only in `q`. Then every ball about `q` has a point other than `q` outside all
the `F m`: otherwise the punctured ball, which is connected, would lie in one `F m`, and `q` would
be an interior point of `F m` on its frontier. -/
theorem exists_gap_of_fillings {L F : ℕ → Set (Fin 2 → ℝ)} {r : ℕ} {q : Fin 2 → ℝ}
    (hF : ∀ m < r, IsPLBallFilling 2 (L m) (F m)) (hq : ∀ m < r, q ∈ L m)
    (hdisj : ∀ m < r, ∀ m' < r, m ≠ m' → F m ∩ F m' ⊆ {q}) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z ∈ ball q ρ, z ≠ q ∧ ∀ m < r, z ∉ F m := by
  by_contra hcon
  push Not at hcon
  obtain ⟨v, hv⟩ := exists_norm_eq (Fin 2 → ℝ) (c := ρ / 2) (by positivity)
  have hv0 : v ≠ 0 := fun h => by rw [h, norm_zero] at hv; linarith
  have hu : q + v ∈ ball q ρ \ {q} := by
    refine ⟨?_, fun h => hv0 (by simpa using h)⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hv]
    linarith
  obtain ⟨m, hm, hsub⟩ := exists_subset_of_isPreconnected
    (isPreconnected_ball_sdiff_singleton q ρ) (fun m hm => (hF m hm).isClosed)
    (fun z ⟨hz, hzq⟩ => by simpa using hcon z hz hzq)
    (fun m hm m' hm' hmm z ⟨_, hzq⟩ hz hz' => hzq (hdisj m hm m' hm' hmm ⟨hz, hz'⟩)) hu
  have hball : ball q ρ ⊆ F m := fun z hz => by
    by_cases hzq : z = q
    · rw [hzq]
      exact (hF m hm).subset (hq m hm)
    · exact hsub ⟨hz, hzq⟩
  exact (hF m hm).notMem_interior (hq m hm)
    (mem_interior.2 ⟨ball q ρ, hball, isOpen_ball, mem_ball_self hρ⟩)

/-- **Moving a plane vector off finitely many lines.** Every nonzero `u₀` has arbitrarily close
vectors that are parallel to no nonzero vector of a given list. -/
theorem exists_det_ne_zero_near {u₀ : Fin 2 → ℝ} (hu₀ : u₀ ≠ 0) (V : List (Fin 2 → ℝ)) {η : ℝ}
    (hη : 0 < η) :
    ∃ u : Fin 2 → ℝ, ‖u - u₀‖ < η ∧ ∀ d ∈ V, d ≠ 0 → u 0 * d 1 - u 1 * d 0 ≠ 0 := by
  classical
  set e : Fin 2 → ℝ := ![-u₀ 1, u₀ 0] with he_def
  have hpos : 0 < u₀ 0 * u₀ 0 + u₀ 1 * u₀ 1 := by
    by_contra hle
    apply hu₀
    have h0 : u₀ 0 = 0 := by nlinarith [mul_self_nonneg (u₀ 0), mul_self_nonneg (u₀ 1)]
    have h1 : u₀ 1 = 0 := by nlinarith [mul_self_nonneg (u₀ 0), mul_self_nonneg (u₀ 1)]
    ext j; fin_cases j <;> simp [h0, h1]
  have he : u₀ 0 * e 1 - u₀ 1 * e 0 ≠ 0 := by
    simp only [he_def, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have he0 : e ≠ 0 := fun h => he (by simp [h])
  have hen : 0 < ‖e‖ := norm_pos_iff.2 he0
  set bad : Finset ℝ :=
    (V.map fun d => -(u₀ 0 * d 1 - u₀ 1 * d 0) / (e 0 * d 1 - e 1 * d 0)).toFinset
  obtain ⟨s, hs, hsbad⟩ :=
    ((Set.Ioo_infinite (show (0 : ℝ) < η / ‖e‖ by positivity)).sdiff bad.finite_toSet).nonempty
  refine ⟨u₀ + s • e, ?_, fun d hd hd0 hdet => ?_⟩
  · rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1.le]
    exact (lt_div_iff₀ hen).1 hs.2
  have hdet' : (u₀ 0 * d 1 - u₀ 1 * d 0) + s * (e 0 * d 1 - e 1 * d 0) = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdet
    linear_combination hdet
  by_cases hed : e 0 * d 1 - e 1 * d 0 = 0
  · obtain ⟨c, rfl⟩ := exists_eq_smul_of_det_eq_zero he0 hed
    have hc : c ≠ 0 := fun h => hd0 (by rw [h, zero_smul])
    rw [hed, mul_zero, add_zero] at hdet'
    simp only [Pi.smul_apply, smul_eq_mul] at hdet'
    apply he
    have : c * (u₀ 0 * e 1 - u₀ 1 * e 0) = 0 := by linear_combination hdet'
    exact (mul_eq_zero.1 this).resolve_left hc
  · apply hsbad
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_map]
    refine ⟨d, hd, ?_⟩
    rw [div_eq_iff hed]
    linear_combination -hdet'

/-- Two points of a segment `[a, b]` differ by a multiple of `b - a`. -/
theorem det_sub_eq_zero_of_mem_segment {a b q y : Fin 2 → ℝ} (hq : q ∈ segment ℝ a b)
    (hy : y ∈ segment ℝ a b) : (y - q) 0 * (b - a) 1 - (y - q) 1 * (b - a) 0 = 0 := by
  rw [segment_eq_image'] at hq hy
  obtain ⟨θ, -, rfl⟩ := hq
  obtain ⟨θ', -, rfl⟩ := hy
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Near a point, a family of polygons consists of the edges through it.** -/
theorem exists_ball_inter_polygonSet (l : ℕ → List (Fin 2 → ℝ)) (r : ℕ) (q : Fin 2 → ℝ) :
    ∃ ρ > 0, ∀ m < r, ∀ y ∈ ball q ρ, y ∈ polygonSet (l m) →
      ∃ e ∈ cycleEdges (l m), q ∈ segment ℝ e.1 e.2 ∧ y ∈ segment ℝ e.1 e.2 := by
  classical
  set K := ⋃ m ∈ Finset.range r, ⋃ e ∈ {e | e ∈ cycleEdges (l m) ∧ q ∉ segment ℝ e.1 e.2},
    segment ℝ e.1 e.2 with hKdef
  have hK : IsCompact K := (Finset.range r).isCompact_biUnion fun m _ =>
    ((cycleEdges (l m)).finite_toSet.subset (show {e | e ∈ cycleEdges (l m) ∧
      q ∉ segment ℝ e.1 e.2} ⊆ {x | x ∈ cycleEdges (l m)} from fun e he => he.1)).isCompact_biUnion
      fun e _ =>
      isCompact_segment _ _
  have hqK : q ∉ K := by
    simp only [hKdef, mem_iUnion, mem_ofPred_eq, exists_prop]
    rintro ⟨m, -, e, ⟨-, he⟩, hqe⟩
    exact he hqe
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isClosed.isOpen_compl q hqK
  refine ⟨ρ, hρ, fun m hm y hy hyl => ?_⟩
  have hl : l m ≠ [] := by
    rintro h
    rw [h] at hyl
    exact hyl
  obtain ⟨e, he, hye⟩ := (mem_polygonSet_iff hl).1 hyl
  by_cases hqe : q ∈ segment ℝ e.1 e.2
  · exact ⟨e, he, hqe, hye⟩
  · exact absurd (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hm, mem_iUnion₂.2 ⟨e, ⟨he, hqe⟩, hye⟩⟩)
      (hball hy)

/-- **A short gap segment at the pinch.** Let `F m` (`m < r`) fill polygons `l m` through `q`,
pairwise meeting only in `q`, and let `V` be a finite list of vectors. Then there is a vector `u`,
parallel to no nonzero vector of `V`, such that the half-open segment `(q, q + u]` misses every
`F m`. -/
theorem exists_gap_segment {l : ℕ → List (Fin 2 → ℝ)} {F : ℕ → Set (Fin 2 → ℝ)} {r : ℕ}
    {q : Fin 2 → ℝ} (hF : ∀ m < r, IsPLBallFilling 2 (polygonSet (l m)) (F m))
    (hq : ∀ m < r, q ∈ polygonSet (l m))
    (hdisj : ∀ m < r, ∀ m' < r, m ≠ m' → F m ∩ F m' ⊆ {q}) (V : List (Fin 2 → ℝ)) :
    ∃ u : Fin 2 → ℝ, u ≠ 0 ∧ (∀ d ∈ V, d ≠ 0 → u 0 * d 1 - u 1 * d 0 ≠ 0) ∧
      ∀ m < r, ∀ θ ∈ Ioc (0 : ℝ) 1, q + θ • u ∉ F m := by
  classical
  obtain ⟨ρ, hρ, hnear⟩ := exists_ball_inter_polygonSet l r q
  obtain ⟨z₀, hz₀, hz₀q, hz₀F⟩ := exists_gap_of_fillings hF hq hdisj (half_pos hρ)
  have hU : IsOpen (⋃ m ∈ Finset.range r, F m)ᶜ :=
    (isClosed_biUnion_finset fun m hm => (hF m (Finset.mem_range.1 hm)).isClosed).isOpen_compl
  obtain ⟨η₁, hη₁, hball⟩ := Metric.isOpen_iff.1 hU z₀ (by
    simp only [mem_compl_iff, mem_iUnion, Finset.mem_range, exists_prop, not_exists, not_and]
    exact fun m hm => hz₀F m hm)
  set u₀ := z₀ - q with hu₀
  have hu₀0 : u₀ ≠ 0 := sub_ne_zero.2 hz₀q
  have hu₀n : 0 < ‖u₀‖ := norm_pos_iff.2 hu₀0
  set V' := V ++ (List.range r).flatMap (fun m => (cycleEdges (l m)).map fun e => e.2 - e.1)
  obtain ⟨u, hu, huV⟩ := exists_det_ne_zero_near hu₀0 V'
    (lt_min hη₁ (lt_min (half_pos hρ) hu₀n))
  have hu₁ : ‖u - u₀‖ < η₁ := hu.trans_le (min_le_left _ _)
  have hu₂ : ‖u - u₀‖ < ρ / 2 := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₃ : ‖u - u₀‖ < ‖u₀‖ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hu0 : u ≠ 0 := fun h => by rw [h, zero_sub, norm_neg] at hu₃; exact lt_irrefl _ hu₃
  have hz₀' : ‖u₀‖ < ρ / 2 := by rw [hu₀, ← dist_eq_norm]; exact hz₀
  have hun : ‖u‖ < ρ := by
    have := norm_le_insert' u u₀
    calc ‖u‖ = ‖u - u₀ + u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
      _ < ρ := by linarith
  refine ⟨u, hu0, fun d hd => huV d (List.mem_append_left _ hd), fun m hm θ hθ => ?_⟩
  -- the half-open segment misses the polygon
  have hmiss : ∀ θ ∈ Ioc (0 : ℝ) 1, q + θ • u ∉ polygonSet (l m) := by
    intro θ hθ hy
    have hyb : q + θ • u ∈ ball q ρ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1.le]
      nlinarith [norm_nonneg u, hθ.2]
    obtain ⟨e, he, hqe, hye⟩ := hnear m hm _ hyb hy
    have hdet := det_sub_eq_zero_of_mem_segment hqe hye
    rw [add_sub_cancel_left] at hdet
    simp only [Pi.smul_apply, smul_eq_mul] at hdet
    by_cases he0 : e.2 - e.1 = 0
    · have h12 : e.1 = e.2 := (sub_eq_zero.1 he0).symm
      rw [← h12, segment_same] at hqe hye
      have : θ • u = 0 := by
        have := (mem_singleton_iff.1 hye).trans (mem_singleton_iff.1 hqe).symm
        simpa using this
      rcases smul_eq_zero.1 this with h | h
      · exact hθ.1.ne' h
      · exact hu0 h
    · apply huV (e.2 - e.1) (List.mem_append_right _ (List.mem_flatMap.2
        ⟨m, List.mem_range.2 hm, List.mem_map.2 ⟨e, he, rfl⟩⟩)) he0
      have : θ * (u 0 * (e.2 - e.1) 1 - u 1 * (e.2 - e.1) 0) = 0 := by linear_combination hdet
      exact (mul_eq_zero.1 this).resolve_left hθ.1.ne'
  have hpre : IsPreconnected ((fun θ : ℝ => q + θ • u) '' Ioc 0 1) :=
    isPreconnected_Ioc.image _ (by fun_prop)
  rcases (hF m hm).subset_or_subset hpre (fun y ⟨θ, hθ, hy⟩ => hy ▸ hmiss θ hθ) with h | h
  · exfalso
    have h1 : q + (1 : ℝ) • u ∈ F m := interior_subset (h ⟨1, ⟨one_pos, le_rfl⟩, rfl⟩)
    rw [one_smul] at h1
    have h2 : q + u ∈ ball z₀ η₁ := by
      rw [mem_ball, dist_eq_norm, show q + u - z₀ = u - u₀ by rw [hu₀]; abel]
      exact hu₁
    have := hball h2
    simp only [mem_compl_iff, mem_iUnion, Finset.mem_range, exists_prop, not_exists,
      not_and] at this
    exact this m hm h1
  · exact h ⟨θ, hθ, rfl⟩

end Gap

/-! ### The normal form -/

section Normal

/-- The squash `(y₀, y₁) ↦ (ε y₀, y₁)` of the plane. -/
noncomputable def squashEquiv (ε : ℝ) (hε : ε ≠ 0) : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun y := ![ε * y 0, y 1]
  invFun y := ![ε⁻¹ * y 0, y 1]
  map_add' x y := by
    ext i; fin_cases i <;> simp [mul_add]
  map_smul' c y := by
    ext i; fin_cases i <;> simp [mul_left_comm]
  left_inv y := by
    ext i; fin_cases i <;> simp [hε]
  right_inv y := by
    ext i; fin_cases i <;> simp [hε]

theorem squashEquiv_apply (ε : ℝ) (hε : ε ≠ 0) (y : Fin 2 → ℝ) :
    squashEquiv ε hε y = ![ε * y 0, y 1] := rfl

/-- The merged loops of a stack in the normal-form coordinates. -/
theorem stackLoop_run (P w : ℕ → Fin 2 → ℝ) (a : ℝ) (q : Fin 2 → ℝ)
    (A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) (c : ℝ) (i₀ j₀ : ℕ) :
    stackLoop (runBase P w a q A) (runDir w c A) 0 0 i₀ j₀ =
      (stackLoop P w a q i₀ j₀).map (runChart A q) := by
  simp only [stackLoop, List.map_append, List.map_map, List.map_singleton, runChart_apply,
    sub_self, map_zero]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Function.comp_apply, stackVertex_run, zero_div, add_zero, runChart_apply]

/-- **The thin filling of a pinched stack, in the normal form** (named Prop): `StackPinchThinFilling`
with the bottom at height `0` and the pinch at the origin, the two edges at the origin of every
merged loop steep (`4 |y₀| ≤ |y₁|`), all velocities small (`4 ‖wᵢ‖ ≤ 1`), and a **gap** along the
positive `y₀`-axis: the segment `(0, g] × {0}` misses the filling of every merged loop. With the
steep edges every crossing of a loop with a small box `[-δ, δ]²` lies on the top or the bottom
side, and with the gap the box arc of each loop inside its filling avoids the right side; so it
is the top segment, the bottom segment, or the left arc through `(-δ, ±δ)`. It implies
`StackPinchThinFilling` (`stackPinchThinFilling_of_normal`); it is a statement about planar stacks
only. -/
def StackPinchThinFillingNormal : Prop :=
  ∀ (n : ℕ) (P w : ℕ → Fin 2 → ℝ) (b : ℝ) (r : ℕ) (α β : ℕ → ℕ),
    0 < n → 0 < b → IsStackPlanar n P w →
    (∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t)) →
    P (n - 1) = 0 →
    (∀ m < r, α m ≤ β m ∧ β m + 1 < n) →
    (∀ m < r, ∀ m' < r, m < m' → β m + 1 < α m') →
    (∀ i < n, (P i ≠ 0 ↔ ∃ m < r, α m ≤ i ∧ i ≤ β m)) →
    (∀ m < r, IsSimplePolygon (stackLoop P w 0 0 (α m) (β m))) →
    (∀ m < r, 4 * |P (α m) 0| ≤ |P (α m) 1| ∧ 4 * |P (β m) 0| ≤ |P (β m) 1|) →
    (∀ i < n, 4 * ‖w i‖ ≤ 1) →
    (∃ g > 0, ∀ m < r, ∀ D : Set (Fin 2 → ℝ),
      IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) D →
      ∀ ε ∈ Ioc 0 g, ![ε, 0] ∉ D) →
    ∃ s ∈ Ioc 0 b, ∀ (D : ℕ → Set (Fin 2 → ℝ)) (Ds : Set (Fin 2 → ℝ)),
      (∀ m < r, IsPLBallFilling 2 (polygonSet (stackLoop P w 0 0 (α m) (β m))) (D m)) →
      (∀ m < r, ∀ m' < r, m ≠ m' → D m ∩ D m' ⊆ {0}) →
      IsPLBallFilling 2 (polygonSet (stackPolygon n P w s)) Ds →
      ∃ B, IsPLBallFilling 3 (stackSphere n P w 0 s (⋃ m < r, D m) Ds) B

/-- A linear automorphism sending `u` to `(1, 0)` sends every vector not parallel to `u` off the
`y₀`-axis. -/
theorem apply_one_ne_zero_of_det {A : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)} {u d : Fin 2 → ℝ}
    (hA : A u = ![1, 0]) (hd : u 0 * d 1 - u 1 * d 0 ≠ 0) : A d 1 ≠ 0 := by
  intro h1
  have : A d = A (A d 0 • u) := by
    rw [map_smul, hA]
    ext j; fin_cases j <;> simp [h1]
  rw [A.injective this] at hd
  apply hd
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Reduction to the normal form.** The fillings of the merged loops are unique, so they may be
chosen first; if two of them meet outside the pinch the statement is vacuous. Otherwise a short gap
segment `(q, q + u]` outside all of them (`exists_gap_segment`), with `u` parallel to none of the
edges at the pinch, is sent to the positive `y₀`-axis by a linear automorphism `B`; squashing `y₀`
makes the edges at the pinch steep; a translation puts the pinch at the origin and the bottom at
height `0`, and a rescaling of time makes the velocities small. -/
theorem stackPinchThinFilling_of_normal (h : StackPinchThinFillingNormal) :
    StackPinchThinFilling := by
  classical
  intro n P w a b q r α β hn hab hpl hsimple hq hαβ hsep hoff hloop
  set l : ℕ → List (Fin 2 → ℝ) := fun m => stackLoop P w a q (α m) (β m) with hl
  have hex : ∀ m < r, ∃ F, IsPLBallFilling 2 (polygonSet (l m)) F := fun m hm =>
    (hloop m hm).exists_isPLBallFilling
  choose! F hF using hex
  have huniq : ∀ m < r, ∀ D, IsPLBallFilling 2 (polygonSet (l m)) D → D = F m := fun m hm D hD =>
    (hF m hm).eq_of_frontier_eq (hloop m hm).nonempty_plHomeo.some hD.isCompact
      hD.interior_nonempty hD.frontier_eq
  by_cases hdisj : ∀ m < r, ∀ m' < r, m ≠ m' → F m ∩ F m' ⊆ {q}
  swap
  · refine ⟨b, ⟨hab, le_rfl⟩, fun D Ds hD hDd _ => absurd ?_ hdisj⟩
    intro m hm m' hm' hmm
    rw [← huniq m hm (D m) (hD m hm), ← huniq m' hm' _ (hD m' hm')]
    exact hDd m hm m' hm' hmm
  have hql : ∀ m < r, q ∈ polygonSet (l m) := fun m _ =>
    mem_polygonSet_of_mem (by simp [hl, stackLoop])
  set V : List (Fin 2 → ℝ) := (List.range r).flatMap fun m =>
    [stackVertex P w a (α m) - q, stackVertex P w a (β m) - q] with hV
  obtain ⟨u, hu0, huV, hgap⟩ := exists_gap_segment hF hql hdisj V
  have hoffα : ∀ m < r, stackVertex P w a (α m) - q ≠ 0 := fun m hm =>
    sub_ne_zero.2 ((hoff (α m) (by have := hαβ m hm; omega)).2 ⟨m, hm, le_rfl, (hαβ m hm).1⟩)
  have hoffβ : ∀ m < r, stackVertex P w a (β m) - q ≠ 0 := fun m hm =>
    sub_ne_zero.2 ((hoff (β m) (by have := hαβ m hm; omega)).2 ⟨m, hm, (hαβ m hm).1, le_rfl⟩)
  have huα : ∀ m < r, u 0 * (stackVertex P w a (α m) - q) 1 -
      u 1 * (stackVertex P w a (α m) - q) 0 ≠ 0 := fun m hm =>
    huV _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, by simp⟩) (hoffα m hm)
  have huβ : ∀ m < r, u 0 * (stackVertex P w a (β m) - q) 1 -
      u 1 * (stackVertex P w a (β m) - q) 0 ≠ 0 := fun m hm =>
    huV _ (List.mem_flatMap.2 ⟨m, List.mem_range.2 hm, by simp⟩) (hoffβ m hm)
  -- the linear automorphism `B` sending `u` to `(1, 0)`
  have hurot : u 0 * u 0 - u 1 * -u 1 ≠ 0 := by
    intro h0
    apply hu0
    have h00 : u 0 = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)])
    have h11 : u 1 = 0 := mul_self_eq_zero.1 (by nlinarith [mul_self_nonneg (u 0), mul_self_nonneg (u 1)])
    ext j; fin_cases j <;> simp [h00, h11]
  obtain ⟨B, hB₁, -⟩ := exists_linearEquiv_pair (d := u) (e := ![-u 1, u 0]) (f := ![1, 0])
    (g := ![0, 1]) (by simpa using hurot) (by norm_num)
  have hBα : ∀ m < r, B (stackVertex P w a (α m) - q) 1 ≠ 0 := fun m hm =>
    apply_one_ne_zero_of_det hB₁ (huα m hm)
  have hBβ : ∀ m < r, B (stackVertex P w a (β m) - q) 1 ≠ 0 := fun m hm =>
    apply_one_ne_zero_of_det hB₁ (huβ m hm)
  -- the squash
  set σ := ∑ m ∈ Finset.range r,
    (|B (stackVertex P w a (α m) - q) 0| / |B (stackVertex P w a (α m) - q) 1| +
      |B (stackVertex P w a (β m) - q) 0| / |B (stackVertex P w a (β m) - q) 1|) with hσ
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg fun m _ => by positivity
  set ε := (4 * (1 + σ))⁻¹ with hεdef
  have hε : 0 < ε := by positivity
  have hsteep : ∀ d : Fin 2 → ℝ, B d 1 ≠ 0 → |B d 0| / |B d 1| ≤ σ →
      4 * |ε * B d 0| ≤ |B d 1| := by
    intro d hd hle
    have hd' : 0 < |B d 1| := abs_pos.2 hd
    rw [abs_mul, abs_of_pos hε, hεdef]
    have h1 : |B d 0| ≤ σ * |B d 1| := (div_le_iff₀ hd').1 hle
    rw [show 4 * ((4 * (1 + σ))⁻¹ * |B d 0|) = |B d 0| / (1 + σ) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hσα : ∀ m < r, |B (stackVertex P w a (α m) - q) 0| /
      |B (stackVertex P w a (α m) - q) 1| ≤ σ := fun m hm => by
    have := Finset.single_le_sum (f := fun m =>
      |B (stackVertex P w a (α m) - q) 0| / |B (stackVertex P w a (α m) - q) 1| +
        |B (stackVertex P w a (β m) - q) 0| / |B (stackVertex P w a (β m) - q) 1|)
      (fun m _ => by positivity) (Finset.mem_range.2 hm)
    have h2 : 0 ≤ |B (stackVertex P w a (β m) - q) 0| / |B (stackVertex P w a (β m) - q) 1| := by
      positivity
    linarith
  have hσβ : ∀ m < r, |B (stackVertex P w a (β m) - q) 0| /
      |B (stackVertex P w a (β m) - q) 1| ≤ σ := fun m hm => by
    have := Finset.single_le_sum (f := fun m =>
      |B (stackVertex P w a (α m) - q) 0| / |B (stackVertex P w a (α m) - q) 1| +
        |B (stackVertex P w a (β m) - q) 0| / |B (stackVertex P w a (β m) - q) 1|)
      (fun m _ => by positivity) (Finset.mem_range.2 hm)
    have h2 : 0 ≤ |B (stackVertex P w a (α m) - q) 0| / |B (stackVertex P w a (α m) - q) 1| := by
      positivity
    linarith
  set A := B.trans (squashEquiv ε hε.ne') with hA
  have hAapp : ∀ d, A d = ![ε * B d 0, B d 1] := fun d => rfl
  have hAu : A u = ![ε, 0] := by
    rw [hAapp, hB₁]
    simp
  -- the time scale
  set c := 4 * (1 + ∑ i ∈ Finset.range n, ‖A (w i)‖) with hc
  have hc0 : 0 < c := by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range n) => norm_nonneg (A (w i))
    positivity
  have hcd : ∀ τ, c * (a + τ / c - a) = τ := fun τ => by field_simp; ring
  have hrunBase : ∀ i, runBase P w a q A i = A (stackVertex P w a i - q) := fun i => rfl
  have hloop' : ∀ m < r, stackLoop (runBase P w a q A) (runDir w c A) 0 0 (α m) (β m) =
      (l m).map (runChart A q) := fun m _ => stackLoop_run P w a q A c (α m) (β m)
  obtain ⟨s', hs', hfill⟩ := h n (runBase P w a q A) (runDir w c A) (c * (b - a)) r α β hn
    (mul_pos hc0 (by linarith)) (hpl.run a q A c)
    (fun t ht => by
      rw [stackPolygon_run]
      refine (hsimple _ ⟨?_, ?_⟩).map_runChart A q
      · have := div_pos ht.1 hc0
        linarith
      · have := (div_le_iff₀ hc0).2 (ht.2.trans_eq (mul_comm _ _))
        linarith)
    (by rw [hrunBase, hq, sub_self, map_zero])
    hαβ hsep
    (fun i hi => by
      rw [hrunBase, ← hoff i hi, Ne, Ne, LinearEquiv.map_eq_zero_iff, sub_eq_zero])
    (fun m hm => by rw [hloop' m hm]; exact (hloop m hm).map_runChart A q)
    (fun m hm => by
      rw [hrunBase, hrunBase, hAapp, hAapp]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hsteep _ (hBα m hm) (hσα m hm), hsteep _ (hBβ m hm) (hσβ m hm)⟩)
    (fun i hi => by
      have hle : ‖A (w i)‖ ≤ ∑ j ∈ Finset.range n, ‖A (w j)‖ :=
        Finset.single_le_sum (f := fun j => ‖A (w j)‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.2 hi)
      rw [runDir, norm_smul, norm_inv, Real.norm_of_nonneg hc0.le,
        show 4 * (c⁻¹ * ‖A (w i)‖) = (4 * ‖A (w i)‖) / c by field_simp]
      exact (div_le_one hc0).2 (by linarith))
    ⟨ε, hε, fun m hm D hD ε' hε' hmem => by
      rw [hloop' m hm, polygonSet_map_runChart] at hD
      have hD' := hD.image (runChart A q).symm
      rw [ContinuousAffineEquiv.symm_image_image] at hD'
      have hDF := huniq m hm _ hD'
      have hθ : ε' / ε ∈ Ioc (0 : ℝ) 1 :=
        ⟨div_pos hε'.1 hε, (div_le_one hε).2 hε'.2⟩
      apply hgap m hm _ hθ
      rw [← hDF]
      refine ⟨![ε', 0], hmem, ?_⟩
      rw [ContinuousAffineEquiv.symm_apply_eq, runChart_apply, add_sub_cancel_left, map_smul, hAu]
      ext j; fin_cases j
      · simp [div_mul_cancel₀ _ hε.ne']
      · simp⟩
  refine ⟨a + s' / c, ⟨by have := div_pos hs'.1 hc0; linarith, ?_⟩,
    fun D Ds hD hDd hDs => ?_⟩
  · have := (div_le_iff₀ hc0).2 (hs'.2.trans_eq (mul_comm _ _))
    linarith
  obtain ⟨B', hB'⟩ := hfill (fun m => runChart A q '' D m) (runChart A q '' Ds)
    (fun m hm => by
      rw [hloop' m hm, polygonSet_map_runChart]
      exact (hD m hm).image (runChart A q))
    (fun m hm m' hm' hmm => by
      rw [← image_inter (runChart A q).injective]
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_singleton_iff.1 (hDd m hm m' hm' hmm hy), runChart_apply, sub_self, map_zero]
      rfl)
    (by
      rw [stackPolygon_run, polygonSet_map_runChart]
      exact hDs.image (runChart A q))
  refine ⟨(runChart3 c hc0.ne' A a q).symm '' B', ?_⟩
  have hU : (⋃ m < r, runChart A q '' D m) = runChart A q '' ⋃ m < r, D m := by
    rw [image_iUnion₂]
  have hS : (runChart3 c hc0.ne' A a q).symm '' stackSphere n (runBase P w a q A)
      (runDir w c A) 0 s' (⋃ m < r, runChart A q '' D m) (runChart A q '' Ds) =
      stackSphere n P w a (a + s' / c) (⋃ m < r, D m) Ds := by
    rw [hU, ContinuousAffineEquiv.image_symm,
      stackSphere_eq_preimage_run hc0 n P w a (a + s' / c) q A _ Ds, hcd]
  rw [← hS]
  exact hB'.image _

/-- **The pinched thin filling and the touching rim case reduce to the normal form.** -/
theorem rimTouchFillingZero_of_stackPinchThinFillingNormal (h : StackPinchThinFillingNormal) :
    RimTouchFillingZero :=
  rimTouchFillingZero_of_stackPinchThinFilling (stackPinchThinFilling_of_normal h)

end Normal

/-! ### Rotating a pinched stack -/

section Rotate

/-- Rotating the indices of a planar stack keeps it planar. -/
theorem IsStackPlanar.rotate {n : ℕ} {P w : ℕ → Fin 2 → ℝ} (hpl : IsStackPlanar n P w) (r : ℕ) :
    IsStackPlanar n (fun i => P ((i + r) % n)) (fun i => w ((i + r) % n)) := by
  intro i hi
  obtain ⟨u, a, b, h1, h2⟩ := hpl ((i + r) % n) (Nat.mod_lt _ (by omega))
  refine ⟨u, a, b, ?_, ?_⟩
  · simp only [cycSucc_add_mod hi r]
    exact h1
  · simp only [cycSucc_add_mod hi r]
    exact h2

/-- Rotating the indices of a stack does not change its capped sphere. -/
theorem stackSphere_rotate (n r : ℕ) (P w : ℕ → Fin 2 → ℝ) (a b : ℝ) (Da Db : Set (Fin 2 → ℝ)) :
    stackSphere n (fun i => P ((i + r) % n)) (fun i => w ((i + r) % n)) a b Da Db =
      stackSphere n P w a b Da Db := by
  rw [stackSphere, stackSphere, stackSide_rotate]

end Rotate

end FCT.Geometry
