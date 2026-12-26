module

public import FCT.Alexander.BoxRun
public import FCT.Alexander.Innermost

/-!
# The sides of a box cut

Planar side facts and the lid of the box cut of a stack with one run
(`StackRunThinFillingNormal`, `FCT.Alexander.BoxRun`), steps 1–4 and the topological half of
step 5 of the plan of the W3 brief §36a.

* **Frontiers of a disk cut by a box** (`frontier_sdiff_ball`, `frontier_union_closedBall`).
* **Bounded sets with frontier in a planar filling lie in it**
  (`IsPLBallFilling.subset_of_frontier_subset`, by Tau Ceti's Jordan curve theorem).
* **Sector dichotomy** (`IsPLBallFilling.sides_of_sphere`): if a PL circle crosses the boundary of
  a small box, with one point inside the box and one outside, the open arcs of the box boundary
  off the circle lie on opposite sides of it.
* **The two walled fillings** (`IsPLBallFilling.sdiff_ball_eq`,
  `IsPLBallFilling.union_closedBall_eq`): closing the outer part of the circle by an arc of the
  box boundary bounds the filling minus the box, or the filling plus the box.
* **Arcs of the box boundary** (`boxArc`): the left and right arcs between a point of the top side
  and a point of the bottom side cover the boundary, meet in the two points, and are arcs.
* **Box cuts** (`IsBoxCut`, `IsBoxCut.sides`, `IsBoxCut.sdiff_eq`, `IsBoxCut.union_eq`): the same
  for a polygon split into an outer path and an inner chain; `IsWallBox.isBoxCut`,
  `IsWallBox.isBoxCut_merged` and `IsWallBox.polygonSet_wall` place the level polygons, the merged
  bottom polygon and the walled polygons of a run (`exists_wallBox`) in this form.
* **Side consistency** (`exists_wallBox_sides`): the fillings of the bottom and of the level-`δ`
  polygon lie on the same side of the box cut, by the vertical segment over the midpoint of the
  right side in the walled ball.
* **The lid is a disk** (`IsPLBallFilling.exists_chart_lid`): a closed part of the cube boundary
  closing up an excised set bounding a ball is a PL disk with rim the trace of the set, by the disk
  cut of the cube boundary (`PLHomeo.hasDiskCut`) and a relative clopen argument.

Own proofs; the picture is that of Hatcher, *Notes on Basic 3-Manifold Topology*, proof of
Theorem 1.1. Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology Bornology TauCeti

namespace FCT.Geometry

/-! ### Frontiers of a disk cut by a box -/

section Frontier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The frontier of a closed set minus an open ball**: the part of the frontier outside the
ball, and the part of the set on the sphere. -/
theorem frontier_sdiff_ball {D : Set E} (hD : IsClosed D) (z : E) {δ : ℝ} (hδ : δ ≠ 0) :
    frontier (D \ ball z δ) = (frontier D \ ball z δ) ∪ (D ∩ sphere z δ) := by
  have hcl : IsClosed (D \ ball z δ) := hD.sdiff isOpen_ball
  have hint : interior (D \ ball z δ) = interior D \ closedBall z δ := by
    rw [Set.sdiff_eq, interior_inter, interior_compl, closure_ball z hδ, ← Set.sdiff_eq]
  rw [frontier, hcl.closure_eq, hint, hD.frontier_eq]
  ext y
  simp only [Set.mem_sdiff, mem_union, mem_inter_iff, mem_sphere, mem_ball, mem_closedBall,
    not_and, not_not, not_lt]
  constructor
  · rintro ⟨⟨hyD, hyb⟩, h⟩
    by_cases hyc : dist y z ≤ δ
    · exact Or.inr ⟨hyD, le_antisymm hyc hyb⟩
    · exact Or.inl ⟨⟨hyD, fun hi => hyc (h hi)⟩, hyb⟩
  · rintro (⟨⟨hyD, hyi⟩, hyb⟩ | ⟨hyD, hys⟩)
    · exact ⟨⟨hyD, hyb⟩, fun hi => absurd hi hyi⟩
    · exact ⟨⟨hyD, hys.ge⟩, fun _ => hys.le⟩

/-- A point of the sphere off a closed set is a limit of points outside both the set and the
closed ball (push it radially out). -/
theorem mem_closure_compl_union_closedBall {D : Set E} (hD : IsClosed D) {z u : E} {δ : ℝ}
    (hδ : 0 < δ) (hu : u ∈ sphere z δ) (huD : u ∉ D) :
    u ∈ closure (D ∪ closedBall z δ)ᶜ := by
  obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.1 hD.isOpen_compl u huD
  rw [Metric.mem_closure_iff]
  intro ε hε
  set η := min ε r / 2 with hη
  have hη0 : 0 < η := by positivity
  have hηε : η < ε := by have := min_le_left ε r; linarith
  have hηr : η < r := by have := min_le_right ε r; linarith
  have hu' : ‖u - z‖ = δ := by rw [← dist_eq_norm]; exact hu
  set p := u + (η / δ) • (u - z) with hp
  have hpu : dist u p = η := by
    rw [dist_eq_norm, hp, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hη0 hδ), hu', div_mul_cancel₀ _ hδ.ne']
  refine ⟨p, ?_, hpu.trans_lt hηε⟩
  simp only [mem_compl_iff, mem_union, not_or]
  refine ⟨fun hpD => hrD (by rw [mem_ball, dist_comm, hpu]; exact hηr) hpD, ?_⟩
  rw [mem_closedBall, dist_eq_norm, not_le,
    show p - z = (1 + η / δ) • (u - z) by rw [hp]; module, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity), hu', add_mul, one_mul, div_mul_cancel₀ _ hδ.ne']
  linarith

/-- **The frontier of a closed set plus a closed ball.** Let `U` be a part of the sphere off `D`,
such that every point of the sphere not inside `D` is in `D` or in the closure of `U`, and the
frontier of `D` meets the sphere only in the closure of `U`. Then the frontier of `D ∪ closedBall`
is the part of the frontier of `D` off the open ball, together with the closure of `U`. -/
theorem frontier_union_closedBall {D U : Set E} (hD : IsClosed D) (z : E) {δ : ℝ} (hδ : 0 < δ)
    (hUs : U ⊆ sphere z δ) (hUD : Disjoint U D)
    (hs : sphere z δ \ interior D ⊆ closure U ∪ D)
    (hC : frontier D ∩ sphere z δ ⊆ closure U) :
    frontier (D ∪ closedBall z δ) = (frontier D \ ball z δ) ∪ closure U := by
  have hcl : IsClosed (D ∪ closedBall z δ) := hD.union isClosed_closedBall
  have hUs' : closure U ⊆ sphere z δ := closure_minimal hUs isClosed_sphere
  have hR : closure U ⊆ (interior (D ∪ closedBall z δ))ᶜ := by
    rw [← closure_compl]
    exact closure_minimal (fun u hu => mem_closure_compl_union_closedBall hD hδ (hUs hu)
      (Set.disjoint_left.1 hUD hu)) isClosed_closure
  have hball : ball z δ ⊆ interior (D ∪ closedBall z δ) :=
    interior_maximal (ball_subset_closedBall.trans subset_union_right) isOpen_ball
  have hintD : interior D ⊆ interior (D ∪ closedBall z δ) := interior_mono subset_union_left
  rw [hD.frontier_eq, frontier, hcl.closure_eq]
  ext y
  constructor
  · rintro ⟨hy, hyi⟩
    have hyb : y ∉ ball z δ := fun h => hyi (hball h)
    by_cases hyD : y ∈ D
    · exact Or.inl ⟨⟨hyD, fun h => hyi (hintD h)⟩, hyb⟩
    · have hyc : y ∈ closedBall z δ := hy.resolve_left hyD
      have hys : y ∈ sphere z δ := by
        rw [mem_sphere]
        rw [mem_closedBall] at hyc
        rw [mem_ball, not_lt] at hyb
        exact le_antisymm hyc hyb
      rcases hs ⟨hys, fun h => hyD (interior_subset h)⟩ with h | h
      · exact Or.inr h
      · exact absurd h hyD
  · rintro (⟨⟨hyD, hyi⟩, hyb⟩ | hyU)
    · refine ⟨Or.inl hyD, fun h => ?_⟩
      by_cases hyc : y ∈ closedBall z δ
      · have hys : y ∈ sphere z δ := by
          rw [mem_sphere]
          rw [mem_closedBall] at hyc
          rw [mem_ball, not_lt] at hyb
          exact le_antisymm hyc hyb
        exact hR (hC ⟨by rw [hD.frontier_eq]; exact ⟨hyD, hyi⟩, hys⟩) h
      · refine hyi (interior_maximal (t := interior (D ∪ closedBall z δ) ∩ (closedBall z δ)ᶜ)
          (fun p ⟨hp, hpc⟩ => (interior_subset hp).resolve_right hpc)
          (isOpen_interior.inter isClosed_closedBall.isOpen_compl) ⟨h, hyc⟩)
    · exact ⟨Or.inr (sphere_subset_closedBall (hUs' hyU)), hR hyU⟩

end Frontier

/-! ### Sides of a box in a planar filling -/

section Sides

/-- A preconnected set meeting a set and its complement meets its frontier. -/
theorem inter_frontier_nonempty_of_isPreconnected {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsPreconnected s) (h₁ : (s ∩ t).Nonempty) (h₂ : (s \ t).Nonempty) :
    (s ∩ frontier t).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hf : ∀ p ∈ s, p ∉ frontier t := fun p hp hpf => (h.subset ⟨hp, hpf⟩ : p ∈ (∅ : Set X))
  obtain ⟨p, hps, hpt⟩ := h₁
  obtain ⟨q, hqs, hqt⟩ := h₂
  have hcover : s ⊆ interior t ∪ (closure t)ᶜ := fun r hr => by
    by_cases hrc : r ∈ closure t
    · exact Or.inl (by_contra fun hri => hf r hr ⟨hrc, hri⟩)
    · exact Or.inr hrc
  obtain ⟨r, -, hri, hrc⟩ := hs _ _ isOpen_interior isClosed_closure.isOpen_compl hcover
    ⟨p, hps, by_contra fun hpi => hf p hps ⟨subset_closure hpt, hpi⟩⟩
    ⟨q, hqs, fun hqc => hf q hqs ⟨hqc, fun hqi => hqt (interior_subset hqi)⟩⟩
  exact hrc (subset_closure (interior_subset hri))

/-- **A bounded set whose frontier lies in a planar filling lies in it.** A point outside the
filling lies in an unbounded connected set missing the filling (its component in the complement
of the circle, by the Jordan curve theorem), which cannot cross the frontier of the set. -/
theorem IsPLBallFilling.subset_of_frontier_subset {C D V : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 C D) (φ : PLHomeo C (diskBoundary 2)) (hV : IsBounded V)
    (hfr : frontier V ⊆ D) : V ⊆ D := by
  intro y hyV
  by_contra hyD
  set e := planeEquiv.toHomeomorph with he
  have hyC : y ∉ C := fun h => hyD (hD.subset h)
  have hey : e y ∉ filledHull (e '' C) := by
    rw [hD.filledHull_eq φ]
    exact fun h => hyD (e.injective.mem_set_image.1 h)
  set T' := connectedComponentIn (e '' C)ᶜ (e y) with hT'
  have hT'u : ¬ IsBounded T' := fun h => hey (mem_filledHull_iff.2 h)
  have heyC : e y ∈ (e '' C)ᶜ := fun h => hyC (e.injective.mem_set_image.1 h)
  have hyT' : e y ∈ T' := mem_connectedComponentIn heyC
  set T := e.symm '' T' with hT
  have hTpc : IsPreconnected T :=
    (isPreconnected_connectedComponentIn).image _ e.symm.continuous.continuousOn
  have hyT : y ∈ T := ⟨e y, hyT', e.symm_apply_apply y⟩
  have hTC : ∀ p ∈ T, p ∉ C := by
    rintro _ ⟨q, hq, rfl⟩ hqC
    have := connectedComponentIn_subset _ _ hq
    exact this ⟨_, hqC, e.apply_symm_apply q⟩
  have hTD : T ⊆ Dᶜ := by
    rcases hD.subset_or_subset hTpc hTC with h | h
    · exact absurd (interior_subset (h hyT)) hyD
    · exact h
  have hTV : T ⊆ V := by
    by_contra hsub
    obtain ⟨p, hpT, hpV⟩ := not_subset.1 hsub
    obtain ⟨q, hqT, hqf⟩ :=
      inter_frontier_nonempty_of_isPreconnected hTpc ⟨y, hyT, hyV⟩ ⟨p, hpT, hpV⟩
    exact hTD hqT (hfr hqf)
  apply hT'u
  have hT'eq : T' = e '' T := by rw [hT, e.image_symm, e.image_preimage]
  rw [hT'eq]
  exact (hV.isCompact_closure.image e.continuous).isBounded.subset
    (image_mono (hTV.trans subset_closure))

/-- **Sector dichotomy at a box.** Let a PL circle `C` of the plane, with filling `D`, have a
point inside the open box `ball z δ` and a point outside the closed box. Let the box boundary be
covered by `C` and two preconnected sets `U₁`, `U₂` missing `C` (the open arcs of the box
boundary off `C`). Then one of them is inside `D` and the other outside. -/
theorem IsPLBallFilling.sides_of_sphere {C D U₁ U₂ : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 C D) (φ : PLHomeo C (diskBoundary 2)) {z : Fin 2 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (h₁ : IsPreconnected U₁) (h₂ : IsPreconnected U₂)
    (hU : sphere z δ ⊆ U₁ ∪ U₂ ∪ C) (hC₁ : Disjoint U₁ C) (hC₂ : Disjoint U₂ C)
    (hc : (C ∩ ball z δ).Nonempty) (ho : (C \ closedBall z δ).Nonempty) :
    (U₁ ⊆ interior D ∧ U₂ ⊆ Dᶜ) ∨ (U₁ ⊆ Dᶜ ∧ U₂ ⊆ interior D) := by
  have hint : interior D = D \ C := hD.interior_eq
  have hs : ∀ U, IsPreconnected U → Disjoint U C → U ⊆ interior D ∨ U ⊆ Dᶜ :=
    fun U hU hUC => hD.subset_or_subset hU fun p hp hpC => Set.disjoint_left.1 hUC hp hpC
  obtain ⟨c, hcC, hcb⟩ := hc
  obtain ⟨o, hoC, hob⟩ := ho
  have hCint : ∀ p ∈ C, p ∉ interior D := fun p hp h => (hint ▸ h).2 hp
  rcases hs U₁ h₁ hC₁ with i₁ | o₁ <;> rcases hs U₂ h₂ hC₂ with i₂ | o₂
  · exfalso
    have hsD : sphere z δ ⊆ D := fun p hp => by
      rcases hU hp with (h | h) | h
      · exact interior_subset (i₁ h)
      · exact interior_subset (i₂ h)
      · exact hD.subset h
    have hbD := hD.subset_of_frontier_subset φ isBounded_ball
      (by rw [frontier_ball z hδ.ne']; exact hsD)
    exact hCint c hcC (interior_maximal hbD isOpen_ball hcb)
  · exact Or.inl ⟨i₁, o₂⟩
  · exact Or.inr ⟨o₁, i₂⟩
  · exfalso
    obtain ⟨p, hpb, hpi⟩ := hD.exists_mem_interior isOpen_ball hcb (hD.subset hcC)
    obtain ⟨q, hqc, hqi⟩ := hD.exists_mem_interior isClosed_closedBall.isOpen_compl hob
      (hD.subset hoC)
    obtain ⟨r, hri, hrf⟩ := inter_frontier_nonempty_of_isPreconnected hD.isPreconnected_interior
      (t := ball z δ) ⟨p, hpi, hpb⟩ ⟨q, hqi, fun h => hqc (ball_subset_closedBall h)⟩
    rw [frontier_ball z hδ.ne'] at hrf
    rcases hU hrf with (h | h) | h
    · exact o₁ h (interior_subset hri)
    · exact o₂ h (interior_subset hri)
    · exact hCint r h hri

/-- **The walled filling, inner side.** If a planar filling `D` of `C` meets the box boundary
exactly in `A`, and `B` fills the walled circle `(C \ ball z δ) ∪ A`, then `B = D \ ball z δ`. -/
theorem IsPLBallFilling.sdiff_ball_eq {C D W F : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 C D)
    (hF : IsPLBallFilling 2 W F) (φ : PLHomeo W (diskBoundary 2)) {z : Fin 2 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hW : W = (C \ ball z δ) ∪ (D ∩ sphere z δ))
    (ho : (C \ closedBall z δ).Nonempty) : D \ ball z δ = F := by
  refine hF.eq_of_frontier_eq φ (hD.isCompact.diff isOpen_ball) ?_ ?_
  · obtain ⟨o, hoC, hob⟩ := ho
    obtain ⟨p, hpc, hpi⟩ := hD.exists_mem_interior isClosed_closedBall.isOpen_compl hob
      (hD.subset hoC)
    refine ⟨p, interior_maximal (t := interior D ∩ (closedBall z δ)ᶜ) ?_
      (isOpen_interior.inter isClosed_closedBall.isOpen_compl) ⟨hpi, hpc⟩⟩
    exact fun q ⟨hq, hqc⟩ => ⟨interior_subset hq, fun h => hqc (ball_subset_closedBall h)⟩
  · rw [frontier_sdiff_ball hD.isCompact.isClosed z hδ.ne', hD.frontier_eq, hW]

/-- **The walled filling, outer side.** If a planar filling `D` of `C` misses the part `U` of the
box boundary, the rest of the box boundary being inside `D` or in the closure of `U`, and `C`
meets the box boundary only in the closure of `U`, then the filling of the walled circle
`(C \ ball z δ) ∪ closure U` is `D ∪ closedBall z δ`. -/
theorem IsPLBallFilling.union_closedBall_eq {C D W F U : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 C D) (hF : IsPLBallFilling 2 W F) (φ : PLHomeo W (diskBoundary 2))
    {z : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hUs : U ⊆ sphere z δ) (hUD : Disjoint U D)
    (hs : sphere z δ \ interior D ⊆ closure U ∪ D) (hC : C ∩ sphere z δ ⊆ closure U)
    (hW : W = (C \ ball z δ) ∪ closure U) : D ∪ closedBall z δ = F := by
  refine hF.eq_of_frontier_eq φ (hD.isCompact.union (isCompact_closedBall z δ)) ?_ ?_
  · exact ⟨z, interior_maximal (ball_subset_closedBall.trans subset_union_right) isOpen_ball
      (mem_ball_self hδ)⟩
  · rw [frontier_union_closedBall hD.isCompact.isClosed z hδ hUs hUD hs
      (by rw [hD.frontier_eq]; exact hC), hD.frontier_eq, hW]

end Sides

/-! ### Arcs of the box boundary -/

section Arc

/-- A segment minus one endpoint is preconnected. -/
theorem isPreconnected_segment_sdiff_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x a : E} (hxa : x ≠ a) :
    IsPreconnected (segment ℝ x a \ {x}) ∧ x ∈ closure (segment ℝ x a \ {x}) := by
  set f : ℝ → E := fun θ => x + θ • (a - x) with hf
  have hfc : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have heq : segment ℝ x a \ {x} = f '' Ioc 0 1 := by
    rw [segment_eq_image']
    ext y
    constructor
    · rintro ⟨⟨θ, hθ, rfl⟩, hy⟩
      refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 fun h => hy ?_, hθ.2⟩, rfl⟩
      simp [← h]
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨⟨θ, Ioc_subset_Icc_self hθ, rfl⟩, fun h => ?_⟩
      have : θ • (a - x) = 0 := by
        have h' : x + θ • (a - x) = x + 0 := by rw [add_zero]; exact h
        exact add_left_cancel h'
      rcases smul_eq_zero.1 this with h0 | h0
      · exact hθ.1.ne' h0
      · exact hxa (sub_eq_zero.1 h0).symm
  rw [heq]
  refine ⟨isPreconnected_Ioc.image f hfc.continuousOn, ?_⟩
  have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩
  have := image_closure_subset_closure_image hfc ⟨0, h0, rfl⟩
  simpa [hf] using this

/-- A coordinate along a segment lies between its values at the ends. -/
theorem apply_mem_Icc_of_mem_segment {a b y : Fin 2 → ℝ} (hy : y ∈ segment ℝ a b) (j : Fin 2)
    (h : a j ≤ b j) : a j ≤ y j ∧ y j ≤ b j := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hy
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show s = 1 - u by linarith]
  constructor <;> nlinarith

/-- Points of the plane on a segment, by coordinates. -/
theorem mem_segment_of_coord {a b y : Fin 2 → ℝ} {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    (h0 : y 0 = a 0 + θ * (b 0 - a 0)) (h1 : y 1 = a 1 + θ * (b 1 - a 1)) :
    y ∈ segment ℝ a b := by
  rw [segment_eq_image']
  refine ⟨θ, hθ, ?_⟩
  ext j; fin_cases j
  · simp [h0]
  · simp [h1]

/-- The boundary of the box `[-δ, δ]²` by coordinates. -/
theorem mem_sphere_zero_two {y : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    y ∈ sphere (0 : Fin 2 → ℝ) δ ↔ (|y 0| ≤ δ ∧ |y 1| ≤ δ) ∧ (|y 0| = δ ∨ |y 1| = δ) := by
  rw [mem_sphere_zero_iff_norm]
  constructor
  · intro h
    have hle := (norm_le_iff_two hδ.le).1 h.le
    refine ⟨hle, ?_⟩
    by_contra hne
    push Not at hne
    have : ‖y‖ < δ := by
      rw [pi_norm_lt_iff hδ, Fin.forall_fin_two]
      simp only [Real.norm_eq_abs]
      exact ⟨lt_of_le_of_ne hle.1 hne.1, lt_of_le_of_ne hle.2 hne.2⟩
    linarith
  · rintro ⟨hle, h | h⟩
    · exact le_antisymm ((norm_le_iff_two hδ.le).2 hle) (h ▸ abs_apply_le_norm_two y 0)
    · exact le_antisymm ((norm_le_iff_two hδ.le).2 hle) (h ▸ abs_apply_le_norm_two y 1)

/-- The **arc of the box boundary** `‖y‖ = δ` from a point `x` of the top side through the two
corners on the side `y₀ = c` to a point `x'` of the bottom side: the left arc for `c = -δ` (the
wall of `wallBase`), the right arc for `c = δ`. -/
def boxArc (x x' : Fin 2 → ℝ) (c δ : ℝ) : Set (Fin 2 → ℝ) :=
  pathSet [x, ![c, δ], ![c, -δ], x']

theorem boxArc_eq (x x' : Fin 2 → ℝ) (c δ : ℝ) : boxArc x x' c δ =
    segment ℝ x ![c, δ] ∪ segment ℝ ![c, δ] ![c, -δ] ∪ segment ℝ ![c, -δ] x' := by
  ext y
  simp only [boxArc, pathSet_cons_cons, pathSet_singleton, mem_union, mem_singleton_iff]
  constructor
  · rintro (h | h | h | rfl)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inr (right_mem_segment ℝ _ _)
  · rintro ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))

variable {x x' : Fin 2 → ℝ} {δ : ℝ}

theorem isCompact_boxArc (x x' : Fin 2 → ℝ) (c δ : ℝ) : IsCompact (boxArc x x' c δ) := by
  rw [boxArc_eq]
  exact ((isCompact_segment _ _).union (isCompact_segment _ _)).union (isCompact_segment _ _)

theorem left_mem_boxArc (c : ℝ) : x ∈ boxArc x x' c δ := by
  rw [boxArc_eq]; exact Or.inl (Or.inl (left_mem_segment ℝ _ _))

theorem right_mem_boxArc (c : ℝ) : x' ∈ boxArc x x' c δ := by
  rw [boxArc_eq]; exact Or.inr (right_mem_segment ℝ _ _)

/-- The arcs lie on the box boundary. -/
theorem boxArc_subset_sphere (hδ : 0 < δ) (hx1 : x 1 = δ) (hx0 : |x 0| < δ) (hx'1 : x' 1 = -δ)
    (hx'0 : |x' 0| < δ) {c : ℝ} (hc : |c| = δ) : boxArc x x' c δ ⊆ sphere (0 : Fin 2 → ℝ) δ := by
  have hball : ∀ y : Fin 2 → ℝ, |y 0| ≤ δ → |y 1| ≤ δ → y ∈ closedBall (0 : Fin 2 → ℝ) δ :=
    fun y h0 h1 => mem_closedBall_zero_iff.2 ((norm_le_iff_two hδ.le).2 ⟨h0, h1⟩)
  have habs : |δ| = δ := abs_of_pos hδ
  have hxQ := hball x hx0.le (by rw [hx1, habs])
  have hx'Q := hball x' hx'0.le (by rw [hx'1, abs_neg, habs])
  have hAQ := hball ![c, δ] (by simp [hc]) (by simp [habs])
  have hBQ := hball ![c, -δ] (by simp [hc]) (by simp [habs])
  have hconv := convex_closedBall (0 : Fin 2 → ℝ) δ
  have hon : ∀ y ∈ closedBall (0 : Fin 2 → ℝ) δ, (|y 0| = δ ∨ |y 1| = δ) →
      y ∈ sphere (0 : Fin 2 → ℝ) δ := fun y hy h =>
    (mem_sphere_zero_two hδ).2 ⟨(norm_le_iff_two hδ.le).1 (mem_closedBall_zero_iff.1 hy), h⟩
  rw [boxArc_eq]
  rintro y ((hy | hy) | hy)
  · refine hon y (hconv.segment_subset hxQ hAQ hy) (Or.inr ?_)
    rw [segment_apply_eq hx1 (by simp) hy, habs]
  · refine hon y (hconv.segment_subset hAQ hBQ hy) (Or.inl ?_)
    rw [segment_apply_eq (j := 0) (c := c) (by simp) (by simp) hy, hc]
  · refine hon y (hconv.segment_subset hBQ hx'Q hy) (Or.inr ?_)
    rw [segment_apply_eq (by simp) hx'1 hy, abs_neg, habs]

/-- The two arcs cover the box boundary. -/
theorem sphere_subset_boxArc_union (hδ : 0 < δ) (hx1 : x 1 = δ) (hx0 : |x 0| < δ)
    (hx'1 : x' 1 = -δ) (hx'0 : |x' 0| < δ) :
    sphere (0 : Fin 2 → ℝ) δ ⊆ boxArc x x' δ δ ∪ boxArc x x' (-δ) δ := by
  intro y hy
  obtain ⟨⟨h0, h1⟩, h | h⟩ := (mem_sphere_zero_two hδ).1 hy
  · rcases abs_eq hδ.le |>.1 h with h | h
    · refine Or.inl ?_
      rw [boxArc_eq]
      refine Or.inl (Or.inr (mem_segment_of_coord (θ := (δ - y 1) / (2 * δ)) ⟨?_, ?_⟩ ?_ ?_))
      · exact div_nonneg (by linarith [(abs_le.1 h1).2]) (by linarith)
      · rw [div_le_one (by linarith)]; linarith [(abs_le.1 h1).1]
      · simp [h]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp
        ring
    · refine Or.inr ?_
      rw [boxArc_eq]
      refine Or.inl (Or.inr (mem_segment_of_coord (θ := (δ - y 1) / (2 * δ)) ⟨?_, ?_⟩ ?_ ?_))
      · exact div_nonneg (by linarith [(abs_le.1 h1).2]) (by linarith)
      · rw [div_le_one (by linarith)]; linarith [(abs_le.1 h1).1]
      · simp [h]
      · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp
        ring
  · have hx0' := abs_lt.1 hx0
    have hx'0' := abs_lt.1 hx'0
    have h0' := abs_le.1 h0
    rcases abs_eq hδ.le |>.1 h with h | h
    · rcases le_total (x 0) (y 0) with hxy | hxy
      · refine Or.inl ?_
        rw [boxArc_eq]
        refine Or.inl (Or.inl (mem_segment_of_coord (θ := (y 0 - x 0) / (δ - x 0)) ⟨?_, ?_⟩
          ?_ ?_))
        · exact div_nonneg (by linarith) (by linarith)
        · rw [div_le_one (by linarith)]; linarith
        · simp only [Matrix.cons_val_zero]
          field_simp [show δ - x 0 ≠ 0 by linarith]
          ring
        · simp [h, hx1]
      · refine Or.inr ?_
        rw [boxArc_eq]
        refine Or.inl (Or.inl (mem_segment_of_coord (θ := (x 0 - y 0) / (x 0 + δ)) ⟨?_, ?_⟩
          ?_ ?_))
        · exact div_nonneg (by linarith) (by linarith)
        · rw [div_le_one (by linarith)]; linarith
        · simp only [Matrix.cons_val_zero]
          field_simp [show x 0 + δ ≠ 0 by linarith]
          ring
        · simp [h, hx1]
    · rcases le_total (x' 0) (y 0) with hxy | hxy
      · refine Or.inl ?_
        rw [boxArc_eq]
        refine Or.inr (mem_segment_of_coord (θ := (δ - y 0) / (δ - x' 0)) ⟨?_, ?_⟩ ?_ ?_)
        · exact div_nonneg (by linarith) (by linarith)
        · rw [div_le_one (by linarith)]; linarith
        · simp only [Matrix.cons_val_zero]
          field_simp [show δ - x' 0 ≠ 0 by linarith]
          ring
        · simp [h, hx'1]
      · refine Or.inr ?_
        rw [boxArc_eq]
        refine Or.inr (mem_segment_of_coord (θ := (y 0 + δ) / (x' 0 + δ)) ⟨?_, ?_⟩ ?_ ?_)
        · exact div_nonneg (by linarith) (by linarith)
        · rw [div_le_one (by linarith)]; linarith
        · simp only [Matrix.cons_val_zero]
          field_simp [show x' 0 + δ ≠ 0 by linarith]
          ring
        · simp [h, hx'1]

/-- The two arcs meet only in their ends. -/
theorem boxArc_inter_boxArc (hδ : 0 < δ) (hx1 : x 1 = δ) (hx0 : |x 0| < δ)
    (hx'1 : x' 1 = -δ) (hx'0 : |x' 0| < δ) :
    boxArc x x' δ δ ∩ boxArc x x' (-δ) δ ⊆ {x, x'} := by
  have hx0' := abs_lt.1 hx0
  have hx'0' := abs_lt.1 hx'0
  have hext : ∀ {y z : Fin 2 → ℝ}, y 0 = z 0 → y 1 = z 1 → y = z := fun h0 h1 => by
    ext j; fin_cases j
    · exact h0
    · exact h1
  rw [boxArc_eq, boxArc_eq]
  rintro y ⟨(hR | hR) | hR, (hL | hL) | hL⟩
  · -- both on the top side
    have h1 := segment_apply_eq hx1 (by simp) hR
    have hR0 := apply_mem_Icc_of_mem_segment hR 0 (by simp; linarith)
    rw [segment_symm] at hL
    have hL0 := apply_mem_Icc_of_mem_segment hL 0 (by simp; linarith)
    simp only [Matrix.cons_val_zero] at hR0 hL0
    exact Or.inl (hext (by linarith) (by rw [h1, hx1]))
  · have hR0 := apply_mem_Icc_of_mem_segment hR 0 (by simp; linarith)
    have := segment_apply_eq (j := 0) (c := -δ) (by simp) (by simp) hL
    linarith [hR0.1]
  · have h1 := segment_apply_eq hx1 (by simp) hR
    have h1' := segment_apply_eq (c := -δ) (by simp) hx'1 hL
    linarith
  · have h0 := segment_apply_eq (j := 0) (c := δ) (by simp) (by simp) hR
    rw [segment_symm] at hL
    have hL0 := apply_mem_Icc_of_mem_segment hL 0 (by simp; linarith)
    simp only [Matrix.cons_val_zero] at hL0
    linarith [hL0.2]
  · have h0 := segment_apply_eq (j := 0) (c := δ) (by simp) (by simp) hR
    have h0' := segment_apply_eq (j := 0) (c := -δ) (by simp) (by simp) hL
    linarith
  · have h0 := segment_apply_eq (j := 0) (c := δ) (by simp) (by simp) hR
    have hL0 := apply_mem_Icc_of_mem_segment hL 0 (by simp; linarith)
    simp only [Matrix.cons_val_zero] at hL0
    linarith [hL0.2]
  · have h1 := segment_apply_eq (c := -δ) (by simp) hx'1 hR
    have h1' := segment_apply_eq hx1 (by simp) hL
    linarith
  · rw [segment_symm] at hR
    have hR0 := apply_mem_Icc_of_mem_segment hR 0 (by simp; linarith)
    have := segment_apply_eq (j := 0) (c := -δ) (by simp) (by simp) hL
    simp only [Matrix.cons_val_zero] at hR0
    linarith [hR0.1]
  · -- both on the bottom side
    have h1 := segment_apply_eq (c := -δ) (by simp) hx'1 hR
    rw [segment_symm] at hR
    have hR0 := apply_mem_Icc_of_mem_segment hR 0 (by simp; linarith)
    have hL0 := apply_mem_Icc_of_mem_segment hL 0 (by simp; linarith)
    simp only [Matrix.cons_val_zero] at hR0 hL0
    exact Or.inr (hext (by linarith) (by rw [h1, hx'1]))

/-- **The open arc is preconnected, with both ends in its closure.** -/
theorem isPreconnected_boxArc_sdiff (hx1 : x 1 = δ) (hx0 : |x 0| < δ) (hx'1 : x' 1 = -δ)
    (hx'0 : |x' 0| < δ) {c : ℝ} (hc : |c| = δ) :
    IsPreconnected (boxArc x x' c δ \ {x, x'}) ∧ x ∈ closure (boxArc x x' c δ \ {x, x'}) ∧
      x' ∈ closure (boxArc x x' c δ \ {x, x'}) := by
  have hδ : 0 < δ := (abs_nonneg _).trans_lt hx0
  set cA : Fin 2 → ℝ := ![c, δ] with hcA
  set cB : Fin 2 → ℝ := ![c, -δ] with hcB
  have hne : ∀ {y z : Fin 2 → ℝ} (j : Fin 2), y j ≠ z j → y ≠ z := fun j h e => h (e ▸ rfl)
  have hxc : x 0 ≠ c := fun h => by rw [h, hc] at hx0; exact lt_irrefl _ hx0
  have hx'c : x' 0 ≠ c := fun h => by rw [h, hc] at hx'0; exact lt_irrefl _ hx'0
  have heq : boxArc x x' c δ \ {x, x'} =
      (segment ℝ x cA \ {x}) ∪ segment ℝ cA cB ∪ (segment ℝ x' cB \ {x'}) := by
    rw [boxArc_eq]
    ext y
    simp only [Set.mem_sdiff, mem_union, mem_insert_iff, mem_singleton_iff, not_or]
    constructor
    · rintro ⟨(h | h) | h, hyx, hyx'⟩
      · exact Or.inl (Or.inl ⟨h, hyx⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr ⟨by rwa [segment_symm], hyx'⟩
    · rintro ((⟨h, hyx⟩ | h) | ⟨h, hyx'⟩)
      · refine ⟨Or.inl (Or.inl h), hyx, hne 1 ?_⟩
        rw [segment_apply_eq hx1 (by simp [hcA]) h, hx'1]; linarith
      · have h0 := segment_apply_eq (j := 0) (c := c) (by simp [hcA]) (by simp [hcB]) h
        exact ⟨Or.inl (Or.inr h), hne 0 (by rw [h0]; exact hxc.symm),
          hne 0 (by rw [h0]; exact hx'c.symm)⟩
      · refine ⟨Or.inr (by rwa [segment_symm]), hne 1 ?_, hyx'⟩
        rw [segment_apply_eq hx'1 (by simp [hcB]) h, hx1]; linarith
  obtain ⟨h₁, hc₁⟩ := isPreconnected_segment_sdiff_left (hne 0 (by simp [hcA]; exact hxc) :
    x ≠ cA)
  obtain ⟨h₃, hc₃⟩ := isPreconnected_segment_sdiff_left (hne 0 (by simp [hcB]; exact hx'c) :
    x' ≠ cB)
  have hA : cA ∈ segment ℝ x cA \ {x} :=
    ⟨right_mem_segment ℝ _ _, hne 0 (by simp [hcA]; exact hxc.symm)⟩
  have hB : cB ∈ segment ℝ x' cB \ {x'} :=
    ⟨right_mem_segment ℝ _ _, hne 0 (by simp [hcB]; exact hx'c.symm)⟩
  rw [heq]
  refine ⟨?_, ?_, ?_⟩
  · refine IsPreconnected.union cB (Or.inr (right_mem_segment ℝ _ _)) hB
      (IsPreconnected.union cA hA (left_mem_segment ℝ _ _) h₁ (convex_segment _ _).isPreconnected)
      h₃
  · exact closure_mono (subset_union_left.trans subset_union_left) hc₁
  · exact closure_mono subset_union_right hc₃

/-- The closure of the open arc is the arc. -/
theorem closure_boxArc_sdiff (hx1 : x 1 = δ) (hx0 : |x 0| < δ) (hx'1 : x' 1 = -δ)
    (hx'0 : |x' 0| < δ) {c : ℝ} (hc : |c| = δ) :
    closure (boxArc x x' c δ \ {x, x'}) = boxArc x x' c δ := by
  obtain ⟨-, h, h'⟩ := isPreconnected_boxArc_sdiff hx1 hx0 hx'1 hx'0 hc
  refine (closure_minimal sdiff_subset (isCompact_boxArc x x' c δ).isClosed).antisymm
    fun y hy => ?_
  by_cases hyx : y = x
  · exact hyx ▸ h
  by_cases hyx' : y = x'
  · exact hyx' ▸ h'
  exact subset_closure ⟨hy, by simp [hyx, hyx']⟩

end Arc

/-! ### Cutting a polygon at two edge points -/

section Split

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem pathSet_append_singleton_of_eq {l l₁ : List E} {c : E} (hl : l = l₁ ++ [c]) (y : E) :
    pathSet (l ++ [y]) = pathSet l ∪ segment ℝ c y := by
  subst hl
  rw [List.append_assoc, List.singleton_append, pathSet_append_cons, pathSet_cons_cons,
    pathSet_singleton, union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ _ _))]

theorem pathSet_cons_of_eq {l l₀ : List E} {c : E} (hl : l = c :: l₀) (y : E) :
    pathSet (y :: l) = segment ℝ y c ∪ pathSet l := by
  subst hl; rfl

/-- **Cutting a polygon at two edge points.** If `x` lies on the edge `[f₁, c₀]` and `x'` on the
edge `[c₁, f₀]` of the polygon `f₀, G, f₁, C` (with `C` running from `c₀` to `c₁`), the polygon
is the union of the outer path `x', f₀, G, f₁, x` and the chain `x, C, x'`. -/
theorem polygonSet_split {f₀ f₁ c₀ c₁ x x' : E} {G C C₀ C₁ : List E} (hC₀ : C = c₀ :: C₀)
    (hC₁ : C = C₁ ++ [c₁]) (hx : x ∈ segment ℝ f₁ c₀) (hx' : x' ∈ segment ℝ c₁ f₀) :
    polygonSet (f₀ :: (G ++ f₁ :: C)) =
      pathSet (x' :: f₀ :: (G ++ [f₁, x])) ∪ pathSet (x :: (C ++ [x'])) := by
  have hL : polygonSet (f₀ :: (G ++ f₁ :: C)) =
      pathSet ((f₀ :: G) ++ [f₁]) ∪ (segment ℝ f₁ c₀ ∪ (pathSet C ∪ segment ℝ c₁ f₀)) := by
    change pathSet (f₀ :: (G ++ f₁ :: C ++ [f₀])) = _
    rw [show f₀ :: (G ++ f₁ :: C ++ [f₀]) = (f₀ :: G) ++ f₁ :: (C ++ [f₀]) by simp,
      pathSet_append_cons, pathSet_cons_of_eq (by rw [hC₀]; rfl : C ++ [f₀] = c₀ :: (C₀ ++ [f₀])),
      pathSet_append_singleton_of_eq hC₁]
  have hO : pathSet (x' :: f₀ :: (G ++ [f₁, x])) =
      segment ℝ x' f₀ ∪ (pathSet ((f₀ :: G) ++ [f₁]) ∪ segment ℝ f₁ x) := by
    rw [pathSet_cons_cons, show f₀ :: (G ++ [f₁, x]) = (f₀ :: G) ++ f₁ :: [x] by simp,
      pathSet_append_cons, pathSet_cons_cons, pathSet_singleton,
      union_eq_left.2 (singleton_subset_iff.2 (right_mem_segment ℝ f₁ x))]
  have hK : pathSet (x :: (C ++ [x'])) = segment ℝ x c₀ ∪ (pathSet C ∪ segment ℝ c₁ x') := by
    rw [pathSet_cons_of_eq (by rw [hC₀]; rfl : C ++ [x'] = c₀ :: (C₀ ++ [x'])),
      pathSet_append_singleton_of_eq hC₁]
  rw [hL, hO, hK, ← segment_union_segment_of_mem hx, ← segment_union_segment_of_mem hx']
  ext y
  simp only [mem_union]
  tauto

/-- A path whose points lie in a convex set lies in it. -/
theorem pathSet_subset_of_convex {S : Set E} (hS : Convex ℝ S) :
    ∀ {l : List E}, (∀ y ∈ l, y ∈ S) → pathSet l ⊆ S
  | [], _ => by simp
  | [p], h => by simpa using h p (by simp)
  | p :: q :: l, h => by
    rw [pathSet_cons_cons]
    exact union_subset (hS.segment_subset (h p (by simp)) (h q (by simp)))
      (pathSet_subset_of_convex hS fun y hy => h y (List.mem_cons_of_mem _ hy))

end Split

/-! ### Box cuts of planar polygons -/

section BoxCut

/-- A point of a segment on the sphere, with the other end strictly inside, is the first end. -/
theorem eq_of_mem_segment_of_norm_eq {a b y : Fin 2 → ℝ} {δ : ℝ} (hy : y ∈ segment ℝ a b)
    (ha : ‖a‖ ≤ δ) (hb : ‖b‖ < δ) (hyδ : ‖y‖ = δ) : y = a := by
  obtain ⟨s, u, hs, hu, hsu, rfl⟩ := hy
  rcases hu.eq_or_lt with hu0 | hu0
  · subst hu0
    rw [zero_smul, add_zero, show s = 1 by linarith, one_smul]
  · exfalso
    have : ‖s • a + u • b‖ < δ := by
      calc ‖s • a + u • b‖ ≤ ‖s • a‖ + ‖u • b‖ := norm_add_le _ _
        _ = s * ‖a‖ + u * ‖b‖ := by
          rw [norm_smul s, norm_smul u, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs,
            abs_of_nonneg hu]
        _ < s * δ + u * δ := by nlinarith [mul_le_mul_of_nonneg_left ha hs]
        _ = δ := by rw [← add_mul, hsu, one_mul]
    linarith

/-- A planar set `D` lies **on the left** of the cut of the box boundary at `x` (top side) and
`x'` (bottom side): the left open arc is inside `D` and the right one outside. -/
def IsBoxLeft (D : Set (Fin 2 → ℝ)) (x x' : Fin 2 → ℝ) (δ : ℝ) : Prop :=
  boxArc x x' (-δ) δ \ {x, x'} ⊆ interior D ∧ boxArc x x' δ δ \ {x, x'} ⊆ Dᶜ

/-- A planar set `D` lies **on the right** of the cut of the box boundary at `x` and `x'`. -/
def IsBoxRight (D : Set (Fin 2 → ℝ)) (x x' : Fin 2 → ℝ) (δ : ℝ) : Prop :=
  boxArc x x' (-δ) δ \ {x, x'} ⊆ Dᶜ ∧ boxArc x x' δ δ \ {x, x'} ⊆ interior D

/-- A **box cut** of a planar set `C` by the box `[-δ, δ]²`: `C` is the union of an outer part
`O`, meeting the box only in the points `x` (on the open top side) and `x'` (on the open bottom
side), and an inner part `K` in the box meeting its boundary only in `x` and `x'`; `K` reaches the
open box and `O` leaves the closed box. -/
structure IsBoxCut (C O K : Set (Fin 2 → ℝ)) (x x' : Fin 2 → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  x_one : x 1 = δ
  x_zero : |x 0| < δ
  x'_one : x' 1 = -δ
  x'_zero : |x' 0| < δ
  eq : C = O ∪ K
  left_mem : x ∈ O
  right_mem : x' ∈ O
  outer : O ∩ closedBall (0 : Fin 2 → ℝ) δ ⊆ {x, x'}
  inner : K ⊆ closedBall (0 : Fin 2 → ℝ) δ
  inner_sphere : K ∩ sphere (0 : Fin 2 → ℝ) δ ⊆ {x, x'}
  inner_ball : (K ∩ ball (0 : Fin 2 → ℝ) δ).Nonempty
  outer_out : (O \ closedBall (0 : Fin 2 → ℝ) δ).Nonempty

namespace IsBoxCut

variable {C O K : Set (Fin 2 → ℝ)} {x x' : Fin 2 → ℝ} {δ : ℝ}

theorem sdiff_ball (h : IsBoxCut C O K x x' δ) : C \ ball (0 : Fin 2 → ℝ) δ = O := by
  have hxs : ∀ y ∈ ({x, x'} : Set (Fin 2 → ℝ)), y ∉ ball (0 : Fin 2 → ℝ) δ := by
    rintro y (rfl | rfl) hy
    · have := abs_apply_le_norm_two y 1
      rw [h.x_one, abs_of_pos h.pos] at this
      exact absurd (mem_ball_zero_iff.1 hy) (not_lt.2 this)
    · have := abs_apply_le_norm_two y 1
      rw [h.x'_one, abs_neg, abs_of_pos h.pos] at this
      exact absurd (mem_ball_zero_iff.1 hy) (not_lt.2 this)
  rw [h.eq]
  ext y
  simp only [Set.mem_sdiff, mem_union]
  constructor
  · rintro ⟨hy | hy, hyb⟩
    · exact hy
    · have hys : y ∈ sphere (0 : Fin 2 → ℝ) δ := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.1 (h.inner hy))
          (not_lt.1 fun hlt => hyb (mem_ball_zero_iff.2 hlt))
      rcases h.inner_sphere ⟨hy, hys⟩ with rfl | rfl
      · exact h.left_mem
      · exact h.right_mem
  · intro hy
    refine ⟨Or.inl hy, fun hyb => ?_⟩
    exact hxs y (h.outer ⟨hy, ball_subset_closedBall hyb⟩) hyb

theorem inter_sphere (h : IsBoxCut C O K x x' δ) :
    C ∩ sphere (0 : Fin 2 → ℝ) δ ⊆ {x, x'} := by
  rintro y ⟨hy, hys⟩
  rw [h.eq] at hy
  rcases hy with hy | hy
  · exact h.outer ⟨hy, sphere_subset_closedBall hys⟩
  · exact h.inner_sphere ⟨hy, hys⟩

theorem disjoint_arc (h : IsBoxCut C O K x x' δ) (c : ℝ) (hc : |c| = δ) :
    Disjoint (boxArc x x' c δ \ {x, x'}) C := by
  rw [Set.disjoint_left]
  rintro y ⟨hyA, hyx⟩ hyC
  exact hyx (h.inter_sphere ⟨hyC, boxArc_subset_sphere h.pos h.x_one h.x_zero h.x'_one
    h.x'_zero hc hyA⟩)

theorem mem_left (h : IsBoxCut C O K x x' δ) : x ∈ C := h.eq ▸ Or.inl h.left_mem

theorem mem_right (h : IsBoxCut C O K x x' δ) : x' ∈ C := h.eq ▸ Or.inl h.right_mem

/-- **Sector dichotomy of a box cut**: of the two open arcs of the box boundary off the cut
points, one is inside the filling and the other outside. -/
theorem sides (h : IsBoxCut C O K x x' δ) {D : Set (Fin 2 → ℝ)} (hD : IsPLBallFilling 2 C D)
    (φ : PLHomeo C (diskBoundary 2)) : IsBoxLeft D x x' δ ∨ IsBoxRight D x x' δ := by
  have hδ := h.pos
  have hcL : |-δ| = δ := by rw [abs_neg, abs_of_pos hδ]
  have hcR : |δ| = δ := abs_of_pos hδ
  refine hD.sides_of_sphere φ (z := 0) hδ
    (isPreconnected_boxArc_sdiff h.x_one h.x_zero h.x'_one h.x'_zero hcL).1
    (isPreconnected_boxArc_sdiff h.x_one h.x_zero h.x'_one h.x'_zero hcR).1 ?_
    (h.disjoint_arc _ hcL) (h.disjoint_arc _ hcR) ?_ ?_
  · intro y hy
    by_cases hyx : y ∈ ({x, x'} : Set (Fin 2 → ℝ))
    · rcases hyx with rfl | rfl
      · exact Or.inr h.mem_left
      · exact Or.inr h.mem_right
    · rcases sphere_subset_boxArc_union hδ h.x_one h.x_zero h.x'_one h.x'_zero hy with hR | hL
      · exact Or.inl (Or.inr ⟨hR, hyx⟩)
      · exact Or.inl (Or.inl ⟨hL, hyx⟩)
  · obtain ⟨y, hyK, hyb⟩ := h.inner_ball
    exact ⟨y, h.eq ▸ Or.inr hyK, hyb⟩
  · obtain ⟨y, hyO, hyb⟩ := h.outer_out
    exact ⟨y, h.eq ▸ Or.inl hyO, hyb⟩

/-- **The walled filling of a box cut, inner side**: if the left open arc is inside the filling
`D` and the right one outside, the filling of the walled circle `O ∪` (left arc) is `D` minus the
open box. -/
theorem sdiff_eq (h : IsBoxCut C O K x x' δ) {D F : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 C D) (hL : boxArc x x' (-δ) δ \ {x, x'} ⊆ interior D)
    (hR : boxArc x x' δ δ \ {x, x'} ⊆ Dᶜ)
    (hF : IsPLBallFilling 2 (O ∪ boxArc x x' (-δ) δ) F)
    (φ : PLHomeo (O ∪ boxArc x x' (-δ) δ) (diskBoundary 2)) :
    D \ ball (0 : Fin 2 → ℝ) δ = F := by
  have hδ := h.pos
  have hcL : |-δ| = δ := by rw [abs_neg, abs_of_pos hδ]
  refine hD.sdiff_ball_eq hF φ hδ ?_ ?_
  · rw [h.sdiff_ball]
    congr 1
    ext y
    constructor
    · intro hy
      refine ⟨?_, boxArc_subset_sphere hδ h.x_one h.x_zero h.x'_one h.x'_zero hcL hy⟩
      by_cases hyx : y ∈ ({x, x'} : Set (Fin 2 → ℝ))
      · rcases hyx with rfl | rfl
        · exact hD.subset h.mem_left
        · exact hD.subset h.mem_right
      · exact interior_subset (hL ⟨hy, hyx⟩)
    · rintro ⟨hyD, hys⟩
      rcases sphere_subset_boxArc_union hδ h.x_one h.x_zero h.x'_one h.x'_zero hys with hy | hy
      · by_cases hyx : y ∈ ({x, x'} : Set (Fin 2 → ℝ))
        · rcases hyx with rfl | rfl
          · exact left_mem_boxArc _
          · exact right_mem_boxArc _
        · exact absurd hyD (hR ⟨hy, hyx⟩)
      · exact hy
  · obtain ⟨y, hyO, hyb⟩ := h.outer_out
    exact ⟨y, h.eq ▸ Or.inl hyO, hyb⟩

/-- **The walled filling of a box cut, outer side**: if the left open arc is outside the filling
`D` and the right one inside, the filling of the walled circle `O ∪` (left arc) is `D` plus the
closed box. -/
theorem union_eq (h : IsBoxCut C O K x x' δ) {D F : Set (Fin 2 → ℝ)}
    (hD : IsPLBallFilling 2 C D) (hL : boxArc x x' (-δ) δ \ {x, x'} ⊆ Dᶜ)
    (hR : boxArc x x' δ δ \ {x, x'} ⊆ interior D)
    (hF : IsPLBallFilling 2 (O ∪ boxArc x x' (-δ) δ) F)
    (φ : PLHomeo (O ∪ boxArc x x' (-δ) δ) (diskBoundary 2)) :
    D ∪ closedBall (0 : Fin 2 → ℝ) δ = F := by
  have hδ := h.pos
  have hcL : |-δ| = δ := by rw [abs_neg, abs_of_pos hδ]
  have hcl := closure_boxArc_sdiff h.x_one h.x_zero h.x'_one h.x'_zero hcL
  refine hD.union_closedBall_eq hF φ hδ (sdiff_subset.trans
    (boxArc_subset_sphere hδ h.x_one h.x_zero h.x'_one h.x'_zero hcL))
    (Set.disjoint_left.2 fun y hy hyD => hL hy hyD) ?_ ?_ ?_
  · rintro y ⟨hys, hyi⟩
    rw [hcl]
    rcases sphere_subset_boxArc_union hδ h.x_one h.x_zero h.x'_one h.x'_zero hys with hy | hy
    · by_cases hyx : y ∈ ({x, x'} : Set (Fin 2 → ℝ))
      · rcases hyx with rfl | rfl
        · exact Or.inl (left_mem_boxArc _)
        · exact Or.inl (right_mem_boxArc _)
      · exact absurd (hR ⟨hy, hyx⟩) hyi
    · exact Or.inl hy
  · intro y hy
    rw [hcl]
    rcases h.inter_sphere hy with rfl | rfl
    · exact left_mem_boxArc _
    · exact right_mem_boxArc _
  · rw [h.sdiff_ball, hcl]

end IsBoxCut

end BoxCut

/-! ### The box cut of the walled stack -/

section Wall

/-- The **top crossing point** of the walled stack at height `t` (vertex `k`). -/
noncomputable def wallCross (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (δ t : ℝ) : Fin 2 → ℝ :=
  stackVertex (wallBase P k δ) (wallDir P w k n) t k

/-- The **bottom crossing point** of the walled stack at height `t` (vertex `k + 3`). -/
noncomputable def wallCross' (P w : ℕ → Fin 2 → ℝ) (k n : ℕ) (δ t : ℝ) : Fin 2 → ℝ :=
  stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)

/-- **Box cuts from a cut polygon.** Cut the polygon `f₀, G, f₁, C` at `x ∈ [f₁, c₀]` on the open
top side and `x' ∈ [c₁, f₀]` on the open bottom side of the box `[-δ, δ]²`; if the chain `C` lies
in the open box, the outer path meets the closed box only in `x` and `x'`, and `f₀` lies outside
it, this is a box cut. -/
theorem isBoxCut_of_split {f₀ f₁ c₀ c₁ x x' : Fin 2 → ℝ} {G C C₀ C₁ : List (Fin 2 → ℝ)}
    {δ : ℝ} (hδ : 0 < δ) (hx1 : x 1 = δ) (hx0 : |x 0| < δ) (hx'1 : x' 1 = -δ)
    (hx'0 : |x' 0| < δ) (hC₀ : C = c₀ :: C₀) (hC₁ : C = C₁ ++ [c₁])
    (hx : x ∈ segment ℝ f₁ c₀) (hx' : x' ∈ segment ℝ c₁ f₀) (hCδ : ∀ c ∈ C, ‖c‖ < δ)
    (hout : ∀ y ∈ pathSet (x' :: f₀ :: (G ++ [f₁, x])), y ∈ closedBall (0 : Fin 2 → ℝ) δ →
      y = x ∨ y = x')
    (hf₀ : δ < ‖f₀‖) :
    IsBoxCut (polygonSet (f₀ :: (G ++ f₁ :: C))) (pathSet (x' :: f₀ :: (G ++ [f₁, x])))
      (pathSet (x :: (C ++ [x']))) x x' δ := by
  have habs : |δ| = δ := abs_of_pos hδ
  have hxn : ‖x‖ ≤ δ := (norm_le_iff_two hδ.le).2 ⟨hx0.le, by rw [hx1, habs]⟩
  have hx'n : ‖x'‖ ≤ δ := (norm_le_iff_two hδ.le).2 ⟨hx'0.le, by rw [hx'1, abs_neg, habs]⟩
  have hK : pathSet (x :: (C ++ [x'])) = segment ℝ x c₀ ∪ (pathSet C ∪ segment ℝ c₁ x') := by
    rw [pathSet_cons_of_eq (by rw [hC₀]; rfl : C ++ [x'] = c₀ :: (C₀ ++ [x'])),
      pathSet_append_singleton_of_eq hC₁]
  have hc₀ : c₀ ∈ C := by rw [hC₀]; exact List.mem_cons_self
  have hc₁ : c₁ ∈ C := by rw [hC₁]; simp
  have hCb : pathSet C ⊆ ball (0 : Fin 2 → ℝ) δ :=
    pathSet_subset_of_convex (convex_ball 0 δ) fun c hc => mem_ball_zero_iff.2 (hCδ c hc)
  refine ⟨hδ, hx1, hx0, hx'1, hx'0, polygonSet_split hC₀ hC₁ hx hx',
    mem_pathSet_of_mem (by simp), mem_pathSet_of_mem (by simp), fun y ⟨hy, hyb⟩ => hout y hy hyb,
    ?_, ?_, ?_, ?_⟩
  · refine pathSet_subset_of_convex (convex_closedBall 0 δ) fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | hy | rfl
    · exact hxn
    · exact (hCδ y hy).le
    · exact hx'n
  · rintro y ⟨hy, hys⟩
    rw [mem_sphere_zero_iff_norm] at hys
    rw [hK] at hy
    rcases hy with hy | hy | hy
    · exact Or.inl (eq_of_mem_segment_of_norm_eq hy hxn (hCδ c₀ hc₀) hys)
    · exact absurd hys (mem_ball_zero_iff.1 (hCb hy)).ne
    · rw [segment_symm] at hy
      exact Or.inr (eq_of_mem_segment_of_norm_eq hy hx'n (hCδ c₁ hc₁) hys)
  · exact ⟨c₀, mem_pathSet_of_mem (by simp [hc₀]), mem_ball_zero_iff.2 (hCδ c₀ hc₀)⟩
  · exact ⟨f₀, mem_pathSet_of_mem (by simp), fun h => absurd (mem_closedBall_zero_iff.1 h)
      (not_le.2 hf₀)⟩

variable {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ t : ℝ}

theorem IsWallBox.list_eq (h : IsWallBox n k P w δ t) :
    (List.range k).map (stackVertex P w t) = stackVertex P w t 0 ::
      ((List.range (k - 2)).map (fun i => stackVertex P w t (i + 1)) ++
        [stackVertex P w t (k - 1)]) := by
  have := map_range_eq_cons_append (stackVertex P w t) (k - 2)
  rwa [show k - 2 + 2 = k by have := h.two_le; omega,
    show k - 2 + 1 = k - 1 by have := h.two_le; omega] at this

theorem IsWallBox.outer_eq (h : IsWallBox n k P w δ t) (x x' : Fin 2 → ℝ) :
    x' :: stackVertex P w t 0 :: ((List.range (k - 2)).map (fun i => stackVertex P w t (i + 1)) ++
      [stackVertex P w t (k - 1), x]) = x' :: ((List.range k).map (stackVertex P w t) ++ [x]) := by
  rw [h.list_eq]; simp

theorem IsWallBox.norm_below (h : IsWallBox n k P w δ t) (hδ : 0 < δ) :
    δ < ‖stackVertex P w t 0‖ := by
  have := abs_apply_le_norm_two (stackVertex P w t 0) 1
  rw [abs_of_neg (by linarith [h.below])] at this
  linarith [h.below]

/-- **The walled polygon** is the outer path closed up by the left arc of the box boundary. -/
theorem IsWallBox.polygonSet_wall (h : IsWallBox n k P w δ t) :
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

/-- **The level polygon is box cut**: into the outer path and the chain
`x, v_k, …, v_{n-1}, x'` of the run. -/
theorem IsWallBox.isBoxCut (h : IsWallBox n k P w δ t) (hδ : 0 < δ) :
    IsBoxCut (polygonSet (stackPolygon n P w t))
      (pathSet (stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3) ::
        ((List.range k).map (stackVertex P w t) ++
          [stackVertex (wallBase P k δ) (wallDir P w k n) t k])))
      (pathSet (stackVertex (wallBase P k δ) (wallDir P w k n) t k ::
        ((List.range (n - k)).map (fun i => stackVertex P w t (k + i)) ++
          [stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)])))
      (stackVertex (wallBase P k δ) (wallDir P w k n) t k)
      (stackVertex (wallBase P k δ) (wallDir P w k n) t (k + 3)) δ := by
  have hk := h.two_le
  have hkn := h.lt
  set v := stackVertex P w t with hv
  set G := (List.range (k - 2)).map (fun i => v (i + 1))
  set C := (List.range (n - k)).map (fun i => v (k + i)) with hC
  have hl : stackPolygon n P w t = v 0 :: (G ++ v (k - 1) :: C) := by
    rw [stackPolygon, show n = k + (n - k) by omega, List.range_add, List.map_append, ← hv,
      h.list_eq, List.map_map]
    simp [hC, Function.comp_def]; exact ⟨rfl, rfl⟩
  have hC₀ : C = v k :: (List.range (n - k - 1)).map (fun i => v (k + (i + 1))) := by
    rw [hC, show n - k = n - k - 1 + 1 by omega, List.range_succ_eq_map]
    simp [Function.comp_def]
  have hC₁ : C = (List.range (n - k - 1)).map (fun i => v (k + i)) ++ [v (n - 1)] := by
    rw [hC, show n - k = n - k - 1 + 1 by omega, List.range_succ]
    simp [show k + (n - k - 1) = n - 1 by omega]
  have hCδ : ∀ c ∈ C, ‖c‖ < δ := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    have := h.run (k + i) (by omega) (by have := List.mem_range.1 hi; omega)
    linarith
  rw [hl, ← h.outer_eq]
  exact isBoxCut_of_split hδ h.x_one h.x_zero h.x'_one h.x'_zero hC₀ hC₁ h.mem_seg h.mem_seg' hCδ
    (fun y hy => h.outer y (by rwa [h.outer_eq] at hy)) (h.norm_below hδ)

/-- **The merged bottom polygon is box cut**: into the outer path and the chain `x, 0, x'`. -/
theorem IsWallBox.isBoxCut_merged (h : IsWallBox n k P w δ 0) (hδ : 0 < δ)
    (hrun : ∀ i, k ≤ i → i < n → P i = 0) :
    IsBoxCut (polygonSet (stackPolygon (k + 1) P w 0))
      (pathSet (stackVertex (wallBase P k δ) (wallDir P w k n) 0 (k + 3) ::
        ((List.range k).map (stackVertex P w 0) ++
          [stackVertex (wallBase P k δ) (wallDir P w k n) 0 k])))
      (pathSet [stackVertex (wallBase P k δ) (wallDir P w k n) 0 k, stackVertex P w 0 k,
          stackVertex (wallBase P k δ) (wallDir P w k n) 0 (k + 3)])
      (stackVertex (wallBase P k δ) (wallDir P w k n) 0 k)
      (stackVertex (wallBase P k δ) (wallDir P w k n) 0 (k + 3)) δ := by
  have hk := h.two_le
  have hkn := h.lt
  set v := stackVertex P w 0 with hv
  set G := (List.range (k - 2)).map (fun i => v (i + 1))
  have hl : stackPolygon (k + 1) P w 0 = v 0 :: (G ++ v (k - 1) :: [v k]) := by
    rw [stackPolygon, List.range_succ, List.map_append, ← hv, h.list_eq]
    simp; exact ⟨rfl, rfl⟩
  have hvn : v (n - 1) = v k := by
    simp [hv, stackVertex, hrun (n - 1) (by omega) (by omega), hrun k le_rfl hkn]
  have hseg' := h.mem_seg'
  rw [← hv, hvn] at hseg'
  rw [hl, ← h.outer_eq]
  exact isBoxCut_of_split (C₀ := []) (C₁ := []) hδ h.x_one h.x_zero h.x'_one h.x'_zero rfl rfl
    h.mem_seg hseg' (fun c hc => by
      rw [List.mem_singleton.1 hc]
      have := h.run k le_rfl hkn
      linarith)
    (fun y hy => h.outer y (by rwa [h.outer_eq] at hy)) (h.norm_below hδ)

end Wall

/-! ### Side consistency -/

section Consistency

/-- The test point `(δ, 0)`, the midpoint of the right side of the box, lies on the right open
arc. -/
theorem mem_boxArc_right_sdiff {x x' : Fin 2 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hx1 : x 1 = δ)
    (hx'1 : x' 1 = -δ) : ![δ, 0] ∈ boxArc x x' δ δ \ {x, x'} := by
  refine ⟨?_, ?_⟩
  · rw [boxArc_eq]
    refine Or.inl (Or.inr (mem_segment_of_coord (θ := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_))
    · simp
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  · rintro (h | h)
    · have := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith
    · have := congrFun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith

variable {n k : ℕ} {P w : ℕ → Fin 2 → ℝ} {δ t : ℝ}

/-- The test point `(δ, 0)` lies on no walled polygon. -/
theorem IsWallBox.notMem_polygonSet_wall (h : IsWallBox n k P w δ t) (hδ : 0 < δ) :
    ![δ, 0] ∉ polygonSet (stackPolygon (k + 4) (wallBase P k δ) (wallDir P w k n) t) := by
  have hR := mem_boxArc_right_sdiff hδ h.x_one h.x'_one
  rw [h.polygonSet_wall]
  rintro (hO | hA)
  · refine hR.2 ?_
    have hy : (![δ, 0] : Fin 2 → ℝ) ∈ closedBall (0 : Fin 2 → ℝ) δ :=
      mem_closedBall_zero_iff.2
        ((norm_le_iff_two hδ.le).2 ⟨by simp [abs_of_pos hδ], by simp [hδ.le]⟩)
    rcases h.outer _ hO hy with e | e
    · exact Or.inl e
    · exact Or.inr e
  · exact hR.2 (boxArc_inter_boxArc hδ h.x_one h.x_zero h.x'_one h.x'_zero ⟨hR.1, hA⟩)

/-- **Side consistency of the box cut of a run.** In the normal form of a run
(`StackRunThinFillingNormal`), for all small `δ` the box `[-δ, δ]²` cuts every level of the slab
`[0, δ]` (`IsWallBox`), and every filling `D` of the merged bottom polygon and `Dδ` of the level-`δ`
polygon lie on the **same** side of the box cut: both contain the left open arc of the box boundary
off the crossing points and miss the right one, or the other way round. The proof compares the
walled fillings at the two ends along the vertical segment over the midpoint `(δ, 0)` of the right
side (`IsPLBallFilling.mem_iff_mem_of_stackSphere`) in the walled ball
(`exists_stack_filling`). -/
theorem exists_wallBox_sides {b : ℝ} (hb : 0 < b) (hkn : k < n) (hpl : IsStackPlanar n P w)
    (hsimple : ∀ t ∈ Ioc 0 b, IsSimplePolygon (stackPolygon n P w t))
    (hrun : ∀ i, k ≤ i → i < n → P i = 0)
    (hM : IsSimplePolygon (stackPolygon (k + 1) P w 0))
    (hd₁ : 4 * |P (k - 1) 0| ≤ P (k - 1) 1) (hd₂ : 4 * |P 0 0| ≤ -P 0 1)
    (hw : ∀ i < n, 4 * ‖w i‖ ≤ 1) :
    ∃ δ₀ > 0, δ₀ < b ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → (∀ t ∈ Icc 0 δ, IsWallBox n k P w δ t) ∧
      ∀ D Dδ : Set (Fin 2 → ℝ), IsPLBallFilling 2 (polygonSet (stackPolygon (k + 1) P w 0)) D →
        IsPLBallFilling 2 (polygonSet (stackPolygon n P w δ)) Dδ →
        (IsBoxLeft D (wallCross P w k n δ 0) (wallCross' P w k n δ 0) δ ∧
          IsBoxLeft Dδ (wallCross P w k n δ δ) (wallCross' P w k n δ δ) δ) ∨
        (IsBoxRight D (wallCross P w k n δ 0) (wallCross' P w k n δ 0) δ ∧
          IsBoxRight Dδ (wallCross P w k n δ δ) (wallCross' P w k n δ δ) δ) := by
  obtain ⟨δ₀, hδ₀, hδ₀b, hbox⟩ := exists_wallBox hb hkn hpl hsimple hrun hM hd₁ hd₂ hw
  refine ⟨δ₀, hδ₀, hδ₀b, fun δ hδ hδδ₀ => ⟨hbox δ hδ hδδ₀, fun D Dδ hD hDδ => ?_⟩⟩
  have h0 := hbox δ hδ hδδ₀ 0 ⟨le_rfl, hδ.le⟩
  have hδ' := hbox δ hδ hδδ₀ δ ⟨hδ.le, le_rfl⟩
  have cut0 := h0.isBoxCut_merged hδ hrun
  have cutδ := hδ'.isBoxCut hδ
  obtain ⟨φ0⟩ := hM.nonempty_plHomeo
  obtain ⟨φδ⟩ := (hsimple δ ⟨hδ, hδδ₀.trans hδ₀b.le⟩).nonempty_plHomeo
  obtain ⟨F0, hF0⟩ := h0.simple.exists_isPLBallFilling
  obtain ⟨Fδ, hFδ⟩ := hδ'.simple.exists_isPLBallFilling
  have hF0' := h0.polygonSet_wall ▸ hF0
  have hFδ' := hδ'.polygonSet_wall ▸ hFδ
  obtain ⟨ψ0⟩ := h0.polygonSet_wall ▸ h0.simple.nonempty_plHomeo
  obtain ⟨ψδ⟩ := hδ'.polygonSet_wall ▸ hδ'.simple.nonempty_plHomeo
  -- the walled ball
  have h₁ : P (k - 1) 1 ≠ 0 := by
    have := h0.above
    simp only [stackVertex, zero_smul, add_zero] at this
    exact (hδ.trans this).ne'
  have h₂ : P 0 1 ≠ 0 := by
    have := h0.below
    simp only [stackVertex, zero_smul, add_zero] at this
    exact (this.trans (neg_lt_zero.2 hδ)).ne
  have hpl' := hpl.wall (by have := h0.two_le; omega) hkn (hrun k le_rfl hkn)
    (hrun (n - 1) (by have := h0.two_le; omega) (by omega)) h₁ h₂ δ
  obtain ⟨B, hB⟩ := exists_stack_filling hδ (fun t ht => (hbox δ hδ hδδ₀ t ht).simple) hpl' hF0
    hFδ
  have hiff := IsPLBallFilling.mem_iff_mem_of_stackSphere hδ hpl' hF0 hFδ hB
    (fun t ht => (hbox δ hδ hδδ₀ t ht).notMem_polygonSet_wall hδ)
  have hy0 := mem_boxArc_right_sdiff hδ h0.x_one h0.x'_one
  have hyδ := mem_boxArc_right_sdiff hδ hδ'.x_one hδ'.x'_one
  have hyQ : (![δ, 0] : Fin 2 → ℝ) ∈ closedBall (0 : Fin 2 → ℝ) δ :=
    mem_closedBall_zero_iff.2
      ((norm_le_iff_two hδ.le).2 ⟨by simp [abs_of_pos hδ], by simp [hδ.le]⟩)
  rcases cut0.sides hD φ0 with ⟨L0, R0⟩ | ⟨L0, R0⟩ <;>
    rcases cutδ.sides hDδ φδ with ⟨Lδ, Rδ⟩ | ⟨Lδ, Rδ⟩
  · exact Or.inl ⟨⟨L0, R0⟩, ⟨Lδ, Rδ⟩⟩
  · exfalso
    have e0 := cut0.sdiff_eq hD L0 R0 hF0' ψ0
    have eδ := cutδ.union_eq hDδ Lδ Rδ hFδ' ψδ
    have : (![δ, 0] : Fin 2 → ℝ) ∈ F0 := hiff.2 (eδ ▸ Or.inr hyQ)
    rw [← e0] at this
    exact R0 hy0 this.1
  · exfalso
    have e0 := cut0.union_eq hD L0 R0 hF0' ψ0
    have eδ := cutδ.sdiff_eq hDδ Lδ Rδ hFδ' ψδ
    have : (![δ, 0] : Fin 2 → ℝ) ∈ Fδ := hiff.1 (e0 ▸ Or.inr hyQ)
    rw [← eδ] at this
    exact Rδ hyδ this.1
  · exact Or.inr ⟨⟨L0, R0⟩, ⟨Lδ, Rδ⟩⟩

end Consistency

/-! ### The lid of a box excision -/

section Lid

/-- **Near a point of the cube boundary, a small ball minus the closed cube is preconnected**: it
is star-shaped about the point pushed out radially, when the radius is below the distances of the
coordinates of the point that are not extremal to the faces. -/
theorem isPreconnected_ball_sdiff_closedBall {m : ℕ} {z p : Fin m → ℝ} {δ r : ℝ} (hδ : 0 < δ)
    (hp : p ∈ sphere z δ) (hr : 0 < r) (hrδ : r < δ)
    (hr' : ∀ j, |p j - z j| < δ → r < δ - |p j - z j|) :
    IsPreconnected (ball p r \ closedBall z δ) := by
  have hpz : ‖p - z‖ = δ := by rw [← dist_eq_norm]; exact hp
  set c := p + (r / (2 * δ)) • (p - z) with hc
  have hcz : c - z = (1 + r / (2 * δ)) • (p - z) := by rw [hc]; module
  have hcp : ‖c - p‖ = r / 2 := by
    rw [hc, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hpz]
    field_simp
  have hcV : c ∈ ball p r \ closedBall z δ := by
    refine ⟨by rw [mem_ball, dist_eq_norm, hcp]; linarith, fun h => ?_⟩
    rw [mem_closedBall, dist_eq_norm, hcz, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      hpz] at h
    have : 0 < r / (2 * δ) * δ := by positivity
    nlinarith
  refine (StarConvex.isPathConnected (a := c) (s := ball p r \ closedBall z δ) ?_ hcV).isConnected
    |>.isPreconnected
  intro y ⟨hyb, hyc⟩ a b ha hb hab
  refine ⟨convex_ball p r hcV.1 hyb ha hb hab, fun hu => ?_⟩
  -- a coordinate of `y` leaves the cube; it is an extremal coordinate of `p`
  rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hδ.le] at hyc hu
  push Not at hyc
  obtain ⟨j, hj⟩ := hyc
  rw [Real.norm_eq_abs, Pi.sub_apply] at hj
  have hyp : |y j - p j| < r := by
    have := norm_le_pi_norm (y - p) j
    rw [Real.norm_eq_abs] at this
    have h2 : ‖y - p‖ < r := by rw [← dist_eq_norm]; exact hyb
    simp only [Pi.sub_apply] at this
    linarith
  have hpj : |p j - z j| = δ := by
    by_contra hne
    have hlt : |p j - z j| < δ := lt_of_le_of_ne (by
      have := norm_le_pi_norm (p - z) j
      rw [Real.norm_eq_abs, Pi.sub_apply] at this
      linarith) hne
    have := hr' j hlt
    have : |y j - z j| ≤ |y j - p j| + |p j - z j| := by
      rw [show y j - z j = (y j - p j) + (p j - z j) by ring]; exact abs_add_le _ _
    linarith
  have hu' := hu j
  simp only [Real.norm_eq_abs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu'
  have hcj : c j - z j = (1 + r / (2 * δ)) * (p j - z j) := by
    have := congrFun hcz j; simpa using this
  have hrd : 0 < r / (2 * δ) * δ := by positivity
  have hsplit : a * c j + b * y j - z j = a * (c j - z j) + b * (y j - z j) := by
    linear_combination (z j) * hab
  rcases abs_eq hδ.le |>.1 hpj with h | h
  · have hy' : δ < y j - z j := by
      rcases abs_lt.1 hyp with ⟨h1, -⟩
      rcases lt_abs.1 hj with h' | h'
      · exact h'
      · linarith
    have : δ < a * c j + b * y j - z j := by
      rw [hsplit, hcj, h]
      have hK : δ < (1 + r / (2 * δ)) * δ := by nlinarith
      rcases ha.eq_or_lt with ha0 | ha0
      · rw [← ha0] at hab ⊢; rw [zero_add] at hab; rw [hab]; linarith
      · nlinarith [mul_pos ha0 (sub_pos.2 hK), mul_nonneg hb (sub_pos.2 hy').le]
    linarith [le_abs_self (a * c j + b * y j - z j)]
  · have hy' : y j - z j < -δ := by
      rcases abs_lt.1 hyp with ⟨-, h2⟩
      rcases lt_abs.1 hj with h' | h'
      · linarith
      · linarith
    have : a * c j + b * y j - z j < -δ := by
      rw [hsplit, hcj, h]
      have hK : (1 + r / (2 * δ)) * -δ < -δ := by nlinarith
      rcases ha.eq_or_lt with ha0 | ha0
      · rw [← ha0] at hab ⊢; rw [zero_add] at hab; rw [hab]; linarith
      · nlinarith [mul_pos ha0 (sub_pos.2 hK), mul_nonneg hb (sub_pos.2 hy').le]
    linarith [neg_abs_le (a * c j + b * y j - z j)]

/-- A point of the cube boundary is not interior to a set missing the open cube. -/
theorem notMem_interior_of_mem_sphere {B : Set (Fin 3 → ℝ)} {z p : Fin 3 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hp : p ∈ sphere z δ) (hB : ∀ y ∈ ball z δ, y ∉ B) : p ∉ interior B := by
  intro hpi
  obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 isOpen_interior p hpi
  have hpz : ‖p - z‖ = δ := by rw [← dist_eq_norm]; exact hp
  set η := min (1 / 2) (ε / (2 * δ)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hηε : η * δ < ε := by
    have := min_le_right (1 / 2) (ε / (2 * δ))
    calc η * δ ≤ ε / (2 * δ) * δ := mul_le_mul_of_nonneg_right this hδ.le
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  set q := p - η • (p - z) with hq
  refine hB q ?_ (interior_subset (hεB ?_))
  · rw [mem_ball, dist_eq_norm, show q - z = (1 - η) • (p - z) by rw [hq]; module, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by linarith), hpz]
    nlinarith
  · rw [mem_ball, dist_eq_norm, show q - p = -(η • (p - z)) by rw [hq]; abel, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hη0, hpz]
    exact hηε

/-- **The lid of a box excision is a disk.** Let `S ⊆ ℝ³` be closed, let `L = S ∩ sphere z δ` be a
PL circle, and let `Lid ⊆ sphere z δ` be a closed set containing `L` and a point off `S`, and
missing a point of the cube boundary. If the excised set `(S \ ball z δ) ∪ Lid` bounds a ball
missing a point of the open cube, then `Lid` is a PL disk with rim `L`. The proof cuts the cube
boundary along `L` into two disks (`PLHomeo.hasDiskCut`) and shows that `Lid` is one of them: off
`L`, `Lid` is relatively open in the cube boundary, since near a point of `Lid \ L` the outside of
the cube lies inside the ball (the ball misses the open cube and its interior misses the cube
boundary). -/
theorem IsPLBallFilling.exists_chart_lid {S Lid B : Set (Fin 3 → ℝ)} {z : Fin 3 → ℝ} {δ : ℝ}
    (hδ : 0 < δ) (hS : IsClosed S) (hLid : Lid ⊆ sphere z δ) (hLidc : IsClosed Lid)
    (hL : S ∩ sphere z δ ⊆ Lid) (φ : PLHomeo (S ∩ sphere z δ) (diskBoundary 2))
    (hB : IsPLBallFilling 3 ((S \ ball z δ) ∪ Lid) B) (hout : ∃ y ∈ ball z δ, y ∉ B)
    (hq : ∃ q ∈ sphere z δ, q ∉ Lid) (hne : ∃ p ∈ Lid, p ∉ S) :
    ∃ d : PLHomeo Lid (closedDisk 2), chartRim d = S ∩ sphere z δ := by
  set L := S ∩ sphere z δ with hLdef
  have hXball : ∀ y ∈ ball z δ, y ∉ (S \ ball z δ) ∪ Lid := by
    rintro y hy (⟨-, hyb⟩ | hyL)
    · exact hyb hy
    · exact (ne_of_lt (mem_ball.1 hy)) (mem_sphere.1 (hLid hyL))
  have hmiss := hB.disjoint_ball hXball hout
  -- the ball meets the cube boundary exactly in the lid
  have hBs : ∀ p ∈ sphere z δ, p ∈ B → p ∈ Lid := fun p hp hpB => by
    have hpf : p ∈ frontier B := ⟨subset_closure hpB, notMem_interior_of_mem_sphere hδ hp hmiss⟩
    rw [hB.frontier_eq] at hpf
    rcases hpf with ⟨hpS, -⟩ | hpL
    · exact hL ⟨hpS, hp⟩
    · exact hpL
  -- off `L`, the lid is relatively open in the cube boundary
  have hopen : ∀ p ∈ Lid, p ∉ L → ∃ r > 0, ∀ p' ∈ sphere z δ, p' ∈ ball p r → p' ∈ Lid := by
    intro p hpL hpnL
    have hps := hLid hpL
    have hpS : p ∉ S := fun h => hpnL ⟨h, hps⟩
    obtain ⟨r₁, hr₁, hr₁S⟩ := Metric.isOpen_iff.1 hS.isOpen_compl p hpS
    -- the radius
    obtain ⟨r, hr, hrδ, hr', hrr₁⟩ : ∃ r > 0, r < δ ∧
        (∀ j, |p j - z j| < δ → r < δ - |p j - z j|) ∧ r ≤ r₁ := by
      set g : Fin 3 → ℝ := fun j => if |p j - z j| < δ then δ - |p j - z j| else δ with hg
      have hg0 : ∀ j, 0 < g j := fun j => by
        simp only [hg]
        split_ifs with h
        · linarith
        · exact hδ
      set m := Finset.univ.inf' ⟨0, Finset.mem_univ _⟩ g with hm
      have hm0 : 0 < m := (Finset.lt_inf'_iff _).2 fun j _ => hg0 j
      refine ⟨min (min (δ / 2) r₁) (m / 2), lt_min (lt_min (by linarith) hr₁) (by linarith),
        (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith)), fun j hj => ?_,
        (min_le_left _ _).trans (min_le_right _ _)⟩
      have hmj : m ≤ g j := Finset.inf'_le _ (Finset.mem_univ j)
      simp only [hg, hj, ↓reduceIte] at hmj
      have := min_le_right (min (δ / 2) r₁) (m / 2)
      linarith
    set V := ball p r \ closedBall z δ with hV
    have hVpc : IsPreconnected V := isPreconnected_ball_sdiff_closedBall hδ hps hr hrδ hr'
    have hVX : ∀ y ∈ V, y ∉ (S \ ball z δ) ∪ Lid := by
      rintro y ⟨hyb, hyc⟩ (⟨hyS, -⟩ | hyL)
      · exact hr₁S (ball_subset_ball hrr₁ hyb) hyS
      · exact hyc (sphere_subset_closedBall (hLid hyL))
    obtain ⟨u, hub, hui⟩ := hB.exists_mem_interior isOpen_ball (mem_ball_self hr)
      (hB.subset (Or.inr hpL))
    have huV : u ∈ V := by
      refine ⟨hub, fun huc => ?_⟩
      rcases (mem_closedBall.1 huc).lt_or_eq with h | h
      · exact hmiss u (mem_ball.2 h) (interior_subset hui)
      · exact notMem_interior_of_mem_sphere hδ (mem_sphere.2 h) hmiss hui
    have hVB : V ⊆ interior B := by
      rcases hB.subset_or_subset hVpc hVX with h | h
      · exact h
      · exact absurd (interior_subset hui) (h huV)
    refine ⟨r, hr, fun p' hp's hp'b => hBs p' hp's ?_⟩
    have hcl := mem_closure_compl_union_closedBall (D := (ball p r)ᶜ) isOpen_ball.isClosed_compl hδ
      hp's (fun h => h hp'b)
    have hVeq : ((ball p r)ᶜ ∪ closedBall z δ)ᶜ = V := by
      rw [hV, compl_union, compl_compl, Set.sdiff_eq]
    rw [hVeq] at hcl
    exact closure_minimal (hVB.trans interior_subset) hB.isClosed hcl
  -- cut the cube boundary along `L`
  obtain ⟨q, hqs, hqL⟩ := hq
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hI⟩ := PLHomeo.hasDiskCut (sphereChart z hδ) φ
    inter_subset_right hqs (fun h => hqL (hL h))
  have hsep : ∀ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)), chartRim d = L →
      D ⊆ sphere z δ → D \ L ⊆ Lid ∨ Disjoint (D \ L) Lid := by
    intro D d hd hDs
    have hpc := isPreconnected_sdiff_chartRim d
    rw [hd] at hpc
    have hdisj : (D \ L) ∩ (Lid ∩ closure (sphere z δ \ Lid)) = ∅ := by
      refine eq_empty_of_forall_notMem fun y ⟨⟨hyD, hyL⟩, hyLid, hycl⟩ => ?_
      obtain ⟨r, hr, hrL⟩ := hopen y hyLid hyL
      obtain ⟨y', ⟨hy's, hy'L⟩, hy'⟩ := Metric.mem_closure_iff.1 hycl r hr
      exact hy'L (hrL y' hy's (by rw [mem_ball, dist_comm]; exact hy'))
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpc Lid (closure (sphere z δ \ Lid))
      hLidc isClosed_closure (fun y ⟨hyD, _⟩ => by
        by_cases hy : y ∈ Lid
        · exact Or.inl hy
        · exact Or.inr (subset_closure ⟨hDs hyD, hy⟩)) hdisj with h | h
    · exact Or.inl h
    · refine Or.inr (Set.disjoint_left.2 fun y hy hyLid => ?_)
      have : y ∈ (D \ L) ∩ (Lid ∩ closure (sphere z δ \ Lid)) := ⟨hy, hyLid, h hy⟩
      rw [hdisj] at this
      exact this
  have hD₁s : D₁ ⊆ sphere z δ := hU ▸ subset_union_left
  have hD₂s : D₂ ⊆ sphere z δ := hU ▸ subset_union_right
  have hrim₁ : L ⊆ D₁ := h₁ ▸ chartRim_subset d₁
  have hrim₂ : L ⊆ D₂ := h₂ ▸ chartRim_subset d₂
  have key : ∀ (D D' : Set (Fin 3 → ℝ)), D ∪ D' = sphere z δ → L ⊆ D → D \ L ⊆ Lid →
      Disjoint (D' \ L) Lid → Lid = D := fun D D' hDD' hLD h h' => by
    ext y
    constructor
    · intro hy
      rcases (hDD'.symm ▸ hLid hy : y ∈ D ∪ D') with hyD | hyD'
      · exact hyD
      · by_cases hyL : y ∈ L
        · exact hLD hyL
        · exact absurd hy (Set.disjoint_left.1 h' ⟨hyD', hyL⟩)
    · intro hyD
      by_cases hyL : y ∈ L
      · exact hL hyL
      · exact h ⟨hyD, hyL⟩
  rcases hsep D₁ d₁ h₁ hD₁s with a₁ | a₁ <;> rcases hsep D₂ d₂ h₂ hD₂s with a₂ | a₂
  · exfalso
    rcases (hU.symm ▸ hqs : q ∈ D₁ ∪ D₂) with h | h
    · exact hqL (a₁ ⟨h, fun h' => hqL (hL h')⟩)
    · exact hqL (a₂ ⟨h, fun h' => hqL (hL h')⟩)
  · rw [key D₁ D₂ hU hrim₁ a₁ a₂]
    exact ⟨d₁, h₁⟩
  · rw [key D₂ D₁ (by rw [union_comm, hU]) hrim₂ a₂ a₁]
    exact ⟨d₂, h₂⟩
  · exfalso
    obtain ⟨p, hpL, hpS⟩ := hne
    have hpnL : p ∉ L := fun h => hpS h.1
    rcases (hU.symm ▸ hLid hpL : p ∈ D₁ ∪ D₂) with h | h
    · exact Set.disjoint_left.1 a₁ ⟨h, hpnL⟩ hpL
    · exact Set.disjoint_left.1 a₂ ⟨h, hpnL⟩ hpL

end Lid

end FCT.Geometry
