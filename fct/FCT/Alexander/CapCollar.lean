module

public import FCT.Alexander.CapSide
public import FCT.Alexander.LocalSide
public import TauCeti.Analysis.Convex.Extreme

/-!
# The collar of a flat cap from a cutting circle

Part (b) of the cone push of `FCT.Alexander.CapPush` asks for a PL disk `E'` of the sphere `S`
containing the flat cap `E`, thin and on one side of the level of the vertex `p`, which is a
neighbourhood of `E \ {p}` in `S` (`PetalCapCollarSideAt`, `FCT.Alexander.CapSide`). This file
recognises such a disk from a **cutting circle**: a PL circle `C ⊆ S` that cuts off a region `W`
of `S` around `E`. The disk is the side of `C` containing `E` (the planar Schoenflies theorem on
the sphere, `PLHomeo.hasDiskCut`), so no chart has to be built by hand.

* **Disks minus a point are preconnected** (`isPreconnected_closedDisk_two_sdiff_singleton`,
  `PLHomeo.isPreconnected_sdiff_singleton`): the square minus an interior point is the image of the
  punctured plane under the coordinatewise clamp; minus a boundary point it lies between the open
  square and its closure.
* **The cut** (`exists_disk_of_cuttingCircle`): let `W ⊆ S` be closed, `E ⊆ W` a PL disk, and
  `C ⊆ W` a PL circle meeting `E` in at most `p`, such that `S` is `W` near every point of
  `W \ C`. Then the side `E'` of `C` containing `E` lies in `W`, and the other side `F` is a
  polyhedral set containing `S \ E'` and meeting `E` in at most `p`. The two open sides are
  preconnected (`isPreconnected_sdiff_chartRim`) and `W \ C` is clopen in `S \ C`.
* **`PetalCapCircleSideAt`** (a named Prop: the cutting circle and its region, on the side of the
  cap) and **`petalCapCollarSideAt_of_circleSideAt`**, **`petalCapPushAt_of_circleSideAt`**.
* **The collar region of a triangulation** (`capCollarRegion`, with `p` made a vertex by
  `IsPolyhedralSet.exists_simplicialComplex_vertex`): all the properties of the region but the
  circle, so `PetalCapPushAt` follows from **`PetalCapFrontierCircleAt`** (its frontier in `S` is a
  PL circle).
* **The generic form** (`CapCollarCircleAt`, `exists_capCollar_of_capCollarCircleAt`): any PL
  sphere with the local properties used, and finitely many polyhedral cone caps to avoid.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric Filter Topology

namespace FCT.Geometry

/-! ### Disks minus a point -/

section Puncture

/-- The coordinatewise clamp of the plane onto the square. -/
noncomputable def squareClamp (y : Fin 2 → ℝ) : Fin 2 → ℝ := fun i => max (-1) (min 1 (y i))

theorem continuous_squareClamp : Continuous squareClamp := by
  refine continuous_pi fun i => ?_
  simp only [squareClamp]
  fun_prop

theorem abs_le_one_of_mem_closedDisk {w : Fin 2 → ℝ} (hw : w ∈ closedDisk 2) (i : Fin 2) :
    |w i| ≤ 1 := by
  have := norm_le_pi_norm w i
  rw [Real.norm_eq_abs] at this
  exact this.trans (mem_closedBall_zero_iff.1 hw)

theorem squareClamp_mem (y : Fin 2 → ℝ) : squareClamp y ∈ closedDisk 2 := by
  rw [closedDisk, mem_closedBall_zero_iff]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  simp only [squareClamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

theorem squareClamp_eq_self {w : Fin 2 → ℝ} (hw : w ∈ closedDisk 2) : squareClamp w = w := by
  funext i
  have := abs_le.1 (abs_le_one_of_mem_closedDisk hw i)
  simp only [squareClamp]
  rw [min_eq_right this.2, max_eq_right this.1]

/-- **The square minus a point is preconnected.** -/
theorem isPreconnected_closedDisk_two_sdiff_singleton (z : Fin 2 → ℝ) :
    IsPreconnected (closedDisk 2 \ {z}) := by
  by_cases hz : z ∈ ball (0 : Fin 2 → ℝ) 1
  · -- an interior point: the clamp of the punctured plane
    have hrank : 1 < Module.rank ℝ (Fin 2 → ℝ) := by
      rw [rank_fin_fun]; norm_num
    have himg : squareClamp '' {z}ᶜ = closedDisk 2 \ {z} := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨squareClamp_mem y, fun h => hy ?_⟩
        rw [mem_singleton_iff] at h ⊢
        have hz1 : ∀ i, |z i| < 1 := fun i => by
          have := norm_le_pi_norm z i
          rw [Real.norm_eq_abs] at this
          exact this.trans_lt (mem_ball_zero_iff.1 hz)
        funext i
        have hi := congrFun h i
        have := abs_lt.1 (hz1 i)
        simp only [squareClamp] at hi
        rcases le_total (y i) 1 with h1 | h1
        · rw [min_eq_right h1] at hi
          rcases le_total (-1) (y i) with h2 | h2
          · rwa [max_eq_right h2] at hi
          · rw [max_eq_left h2] at hi; linarith
        · rw [min_eq_left h1, max_eq_right (by norm_num)] at hi; linarith
      · rintro ⟨hw, hwz⟩
        exact ⟨w, hwz, squareClamp_eq_self hw⟩
    rw [← himg]
    exact (isConnected_compl_singleton_of_one_lt_rank hrank z).isPreconnected.image _
      continuous_squareClamp.continuousOn
  · -- a point off the open square: between the open square and its closure
    refine (convex_ball (0 : Fin 2 → ℝ) 1).isPreconnected.subset_closure
      (fun w hw => ⟨ball_subset_closedBall hw, fun h => hz (mem_singleton_iff.1 h ▸ hw)⟩) ?_
    rw [closure_ball (0 : Fin 2 → ℝ) one_ne_zero]
    exact sdiff_subset

/-- **A PL disk minus a point is preconnected.** -/
theorem PLHomeo.isPreconnected_sdiff_singleton {E : Set (Fin 3 → ℝ)}
    (Ψ : PLHomeo E (closedDisk 2)) (p : Fin 3 → ℝ) : IsPreconnected (E \ {p}) := by
  set G : closedDisk 2 → Fin 3 → ℝ := fun w => (Ψ.homeo.symm w : Fin 3 → ℝ)
  have hG : Continuous G := continuous_subtypeVal.comp Ψ.homeo.symm.continuous
  by_cases hp : p ∈ E
  · set z : Fin 2 → ℝ := (Ψ.homeo ⟨p, hp⟩ : Fin 2 → ℝ)
    set Z : Set (closedDisk 2) := Subtype.val ⁻¹' (closedDisk 2 \ {z})
    have hZ : IsPreconnected Z := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 sdiff_subset]
      exact isPreconnected_closedDisk_two_sdiff_singleton z
    have himg : G '' Z = E \ {p} := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨(Ψ.homeo.symm w).2, fun h => hw.2 ?_⟩
        rw [mem_singleton_iff] at h ⊢
        have : Ψ.homeo.symm w = ⟨p, hp⟩ := Subtype.ext h
        have hw' : w = Ψ.homeo ⟨p, hp⟩ := by rw [← this, Homeomorph.apply_symm_apply]
        rw [hw']
      · rintro ⟨hx, hxp⟩
        refine ⟨Ψ.homeo ⟨x, hx⟩, ⟨(Ψ.homeo ⟨x, hx⟩).2, fun h => hxp ?_⟩, by
          simp [G]⟩
        rw [mem_singleton_iff] at h ⊢
        have := Ψ.homeo.injective (Subtype.ext h : Ψ.homeo ⟨x, hx⟩ = Ψ.homeo ⟨p, hp⟩)
        exact congrArg Subtype.val this
    rw [← himg]
    exact hZ.image _ hG.continuousOn
  · have himg : range G = E \ {p} := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨(Ψ.homeo.symm w).2, fun h => hp (mem_singleton_iff.1 h ▸ (Ψ.homeo.symm w).2)⟩
      · rintro ⟨hx, -⟩
        exact ⟨Ψ.homeo ⟨x, hx⟩, by simp [G]⟩
    rw [← himg]
    have : PreconnectedSpace (closedDisk 2) :=
      Subtype.preconnectedSpace (convex_closedBall (0 : Fin 2 → ℝ) 1).isPreconnected
    exact isPreconnected_range hG

/-- A PL disk has a point other than any given point. -/
theorem PLHomeo.exists_mem_ne {E : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2))
    (p : Fin 3 → ℝ) : ∃ e ∈ E, e ≠ p := by
  have h0 : (0 : Fin 2 → ℝ) ∈ closedDisk 2 := mem_closedBall_self zero_le_one
  have h1 : (fun _ => 1 : Fin 2 → ℝ) ∈ closedDisk 2 := by
    rw [closedDisk, mem_closedBall_zero_iff, pi_norm_const, norm_one]
  set x₀ := (Ψ.homeo.symm ⟨0, h0⟩ : Fin 3 → ℝ)
  set x₁ := (Ψ.homeo.symm ⟨fun _ => 1, h1⟩ : Fin 3 → ℝ)
  have hne : x₀ ≠ x₁ := by
    intro h
    have := congrArg Subtype.val (Ψ.homeo.symm.injective (Subtype.ext h))
    have h' := congrFun this 0
    simp at h'
  by_cases h : x₀ = p
  · exact ⟨x₁, (Ψ.homeo.symm _).2, fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨x₀, (Ψ.homeo.symm _).2, h⟩

end Puncture

/-! ### The cut along a circle -/

section Cut

/-- The side of a cutting circle containing `E`, for a fixed labelling of the two sides. -/
theorem exists_disk_of_cuttingCircle_aux {S E W C D₁ D₂ : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (Ψ : PLHomeo E (closedDisk 2)) (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) (h₁ : chartRim d₁ = C) (hU : D₁ ∪ D₂ = S)
    (hI : D₁ ∩ D₂ = C) (hWS : W ⊆ S) (hWc : IsClosed W) (hEW : E ⊆ W) (hCW : C ⊆ W)
    (hEC : E ∩ C ⊆ {p}) (hopen : ∀ x ∈ W, x ∉ C → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ W)
    {e : Fin 3 → ℝ} (he : e ∈ E) (hep : e ≠ p) (heD : e ∈ D₁) :
    ∃ E' F : Set (Fin 3 → ℝ), Nonempty (PLHomeo E' (closedDisk 2)) ∧ E ⊆ E' ∧ E' ⊆ W ∧
      IsPolyhedralSet F ∧ S \ E' ⊆ F ∧ E ∩ F ⊆ {p} := by
  have heC : e ∉ C := fun h => hep (mem_singleton_iff.1 (hEC ⟨he, h⟩))
  have hcl₁ : IsClosed D₁ := (d₁.isCompact (isCompact_closedDisk 2)).isClosed
  have hcl₂ : IsClosed D₂ := (d₂.isCompact (isCompact_closedDisk 2)).isClosed
  -- points of `W \ C` are not limits of `S \ W`
  have hfr : ∀ x ∈ W, x ∉ C → x ∉ closure (S \ W) := fun x hxW hxC hx => by
    obtain ⟨N, hN, hNW⟩ := (hopen x hxW hxC).exists_mem
    obtain ⟨y, hyN, hyS, hyW⟩ := mem_closure_iff_nhds.1 hx N hN
    exact hyW (hNW y hyN hyS)
  -- the open side `D₁ \ C` lies in `W`
  have hD₁W : D₁ ⊆ W := by
    have hpre : IsPreconnected (D₁ \ C) := h₁ ▸ isPreconnected_sdiff_chartRim d₁
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hpre W (closure (S \ W)) hWc
        isClosed_closure
        (fun x hx => by
          have hxS : x ∈ S := hU ▸ Or.inl hx.1
          by_cases hxW : x ∈ W
          · exact Or.inl hxW
          · exact Or.inr (subset_closure ⟨hxS, hxW⟩))
        (eq_empty_of_forall_notMem fun x ⟨hx, hxW, hxc⟩ => hfr x hxW hx.2 hxc) with h | h
    · intro x hx
      by_cases hxC : x ∈ C
      · exact hCW hxC
      · exact h ⟨hx, hxC⟩
    · exact absurd (h ⟨heD, heC⟩) (hfr e (hEW he) heC)
  -- `E` lies on the side `D₁`
  have hEC' : IsPreconnected (E \ C) := by
    by_cases hpC : p ∈ C
    · have : E \ C = E \ {p} := by
        ext x
        refine ⟨fun ⟨hx, hxC⟩ => ⟨hx, fun h => hxC (mem_singleton_iff.1 h ▸ hpC)⟩,
          fun ⟨hx, hxp⟩ => ⟨hx, fun h => hxp (hEC ⟨hx, h⟩)⟩⟩
      rw [this]
      exact Ψ.isPreconnected_sdiff_singleton p
    · have : E \ C = E := sdiff_eq_left.2 (Set.disjoint_left.2 fun x hx hxC =>
        hpC (mem_singleton_iff.1 (hEC ⟨hx, hxC⟩) ▸ hxC))
      rw [this]
      exact Ψ.isPreconnected_of_closedDisk
  have hED₁ : E ⊆ D₁ := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hEC' D₁ D₂ hcl₁ hcl₂
        (fun x hx => by rw [hU]; exact hWS (hEW hx.1))
        (eq_empty_of_forall_notMem fun x ⟨hx, h₁x, h₂x⟩ => hx.2 (hI ▸ ⟨h₁x, h₂x⟩)) with h | h
    · intro x hx
      by_cases hxC : x ∈ C
      · exact (hI ▸ hxC : x ∈ D₁ ∩ D₂).1
      · exact h ⟨hx, hxC⟩
    · exact absurd (hI ▸ ⟨heD, h ⟨he, heC⟩⟩ : e ∈ C) heC
  refine ⟨D₁, D₂, ⟨d₁⟩, hED₁, hD₁W,
    (d₂.symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
      (isCompact_closedDisk 2)).1, fun x ⟨hxS, hx₁⟩ => ?_, fun x ⟨hxE, hx₂⟩ => ?_⟩
  · rw [← hU] at hxS
    exact hxS.resolve_left hx₁
  · exact hEC ⟨hxE, hI ▸ ⟨hED₁ hxE, hx₂⟩⟩

/-- **The collar from a cutting circle.** Let `S` be a PL 2-sphere, `E ⊆ S` a PL disk, and
`W ⊆ S` a closed set containing `E` and a PL circle `C` meeting `E` in at most `p`, such that
`S` is `W` near every point of `W \ C`. Then the side `E'` of `C` containing `E` is a PL disk in
`W`, and the other side `F` is polyhedral, contains `S \ E'`, and meets `E` in at most `p`. -/
theorem exists_disk_of_cuttingCircle {S E W C : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (R : PLHomeo S (diskBoundary 3)) (Ψ : PLHomeo E (closedDisk 2))
    (φ : PLHomeo C (diskBoundary 2)) (hWS : W ⊆ S) (hWc : IsClosed W) (hEW : E ⊆ W)
    (hCW : C ⊆ W) (hEC : E ∩ C ⊆ {p}) (hopen : ∀ x ∈ W, x ∉ C → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ W) :
    ∃ E' F : Set (Fin 3 → ℝ), Nonempty (PLHomeo E' (closedDisk 2)) ∧ E ⊆ E' ∧ E' ⊆ W ∧
      IsPolyhedralSet F ∧ S \ E' ⊆ F ∧ E ∩ F ⊆ {p} := by
  obtain ⟨e, he, hep⟩ := Ψ.exists_mem_ne p
  have heC : e ∉ C := fun h => hep (mem_singleton_iff.1 (hEC ⟨he, h⟩))
  have heS : e ∈ S := hWS (hEW he)
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hI⟩ := R.hasDiskCut φ (hCW.trans hWS) heS heC
  have he' : e ∈ D₁ ∪ D₂ := hU ▸ heS
  rcases he' with heD | heD
  · exact exists_disk_of_cuttingCircle_aux Ψ d₁ d₂ h₁ hU hI hWS hWc hEW hCW hEC hopen he hep heD
  · exact exists_disk_of_cuttingCircle_aux Ψ d₂ d₁ h₂ (union_comm D₁ D₂ ▸ hU)
      (inter_comm D₁ D₂ ▸ hI) hWS hWc hEW hCW hEC hopen he hep heD

end Cut

/-! ### Triangulations with a given vertex -/

section Triangulate

variable {m : ℕ}

/-- **Compact polyhedral sets are triangulated with a given point as a vertex**: a simplex whose
convex hull contains `p` has `p` among its vertices. The point is added as one more convex piece
before subdividing (as in `IsPolyhedralSet.exists_simplicialComplex`). -/
theorem IsPolyhedralSet.exists_simplicialComplex_vertex {S : Set (Fin m → ℝ)}
    (hS : IsPolyhedralSet S) (hc : IsCompact S) (p : Fin m → ℝ) :
    ∃ K : Geometry.SimplicialComplex ℝ (Fin m → ℝ), K.faces.Finite ∧ K.space = S ∧
      ∀ σ ∈ K.faces, p ∈ convexHull ℝ (σ : Set (Fin m → ℝ)) → p ∈ σ := by
  classical
  obtain ⟨N, P, hP, rfl⟩ := hS
  -- a finite complex whose space contains the set and the point
  obtain ⟨K₀, hK₀f, hK₀n, -⟩ :=
    Geometry.SimplicialComplex.exists_finite_space_mem_nhds_subset (x := (0 : Fin m → ℝ))
      Filter.univ_mem
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hK₀n
  obtain ⟨R, hR⟩ := (hc.union (isCompact_singleton (x := p))).isBounded.subset_ball
    (0 : Fin m → ℝ)
  set c : ℝ := (|R| + 1) / r
  have hc0 : 0 < c := div_pos (by positivity) hr
  let K := K₀.map (fun x => c • x) (fun x _ y _ h => smul_right_injective _ hc0.ne' h)
    fun _ _ => ⟨(c • LinearMap.id : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)).toAffineMap, fun _ _ => rfl⟩
  have hKf : K.faces.Finite := Geometry.SimplicialComplex.finite_faces_map_iff.2 hK₀f
  have hspace : K.space = (fun x => c • x) '' K₀.space := Geometry.SimplicialComplex.space_map
  have hSK : (⋃ i, P i) ∪ {p} ⊆ K.space := fun x hx => by
    rw [hspace]
    refine ⟨c⁻¹ • x, hball ?_, smul_inv_smul₀ hc0.ne' x⟩
    have hxR := hR hx
    rw [mem_ball_zero_iff] at hxR ⊢
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le), inv_mul_lt_iff₀ hc0]
    calc ‖x‖ < |R| + 1 := hxR.trans_le ((le_abs_self R).trans (le_add_of_nonneg_right zero_le_one))
      _ = c * r := by rw [div_mul_cancel₀ _ hr.ne']
  -- the pieces, with the point as an extra piece
  set Q : Option (Fin N) → Set (Fin m → ℝ) := fun j => j.elim {p} P
  have hQ : ∀ j, TauCeti.IsConvexPolyhedron (Q j) := by
    rintro (_ | i)
    · have := (Set.finite_singleton p).isConvexPolyhedron_convexHull
      rwa [convexHull_singleton] at this
    · exact hP i
  obtain ⟨K₁, hK₁, hK₁f, hsub⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty hKf hQ
  refine ⟨K₁.restrictConvexHull (⋃ i, P i), hK₁f.subset fun s hs =>
    (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hs).1,
    Subset.antisymm (Geometry.SimplicialComplex.space_restrictConvexHull_subset.trans
      inter_subset_right) fun x hx => ?_, fun σ hσ hpσ => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨s, ⟨hs, hxs⟩, -⟩ :=
      Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior
        (hK₁.space_eq ▸ hSK (Or.inl hx))
    exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s,
      Geometry.SimplicialComplex.mem_restrictConvexHull_faces.2 ⟨hs,
        (hsub s hs (some i) ⟨x, hxs, hi⟩).trans (subset_iUnion P i)⟩, intrinsicInterior_subset hxs⟩
  · have hσ₁ := (Geometry.SimplicialComplex.mem_restrictConvexHull_faces.1 hσ).1
    obtain ⟨t, ⟨ht, hpt⟩, -⟩ :=
      Geometry.SimplicialComplex.existsUnique_mem_intrinsicInterior
        (hK₁.space_eq ▸ hSK (Or.inr rfl))
    have htp : convexHull ℝ (t : Set (Fin m → ℝ)) ⊆ {p} := hsub t ht none ⟨p, hpt, rfl⟩
    have hint := K₁.inter_subset_convexHull hσ₁ ht ⟨hpσ, intrinsicInterior_subset hpt⟩
    obtain ⟨y, hyσ, hyt⟩ : ((σ : Set (Fin m → ℝ)) ∩ t).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, convexHull_empty] at hint
      exact hint
    have : y = p := htp (subset_convexHull ℝ _ hyt)
    exact this ▸ hyσ

end Triangulate

/-! ### The collar region of a triangulation -/

section Region

variable {T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {S E : Set (Fin 3 → ℝ)} {η : ℝ}

/-- **The collar region** of a flat cap `E` in a triangulation `T` of the sphere: `E` together
with the parts below the level `ℓ' p + η` of the simplices meeting `E \ {p}`. -/
def capCollarRegion (T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (p : Fin 3 → ℝ) (E : Set (Fin 3 → ℝ)) (η : ℝ) : Set (Fin 3 → ℝ) :=
  E ∪ ⋃ σ ∈ {σ ∈ T.faces | (convexHull ℝ (σ : Set (Fin 3 → ℝ)) ∩ (E \ {p})).Nonempty},
    convexHull ℝ (σ : Set (Fin 3 → ℝ)) ∩ {x | ℓ' x ≤ ℓ' p + η}

/-- **The frontier of the collar region in `S`**: the points of the region that are limits of
points of `S` outside it. -/
def capCollarFrontier (T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)) (ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ)
    (p : Fin 3 → ℝ) (E S : Set (Fin 3 → ℝ)) (η : ℝ) : Set (Fin 3 → ℝ) :=
  capCollarRegion T ℓ' p E η ∩ closure (S \ capCollarRegion T ℓ' p E η)

theorem mem_capCollarRegion_iff {x : Fin 3 → ℝ} :
    x ∈ capCollarRegion T ℓ' p E η ↔ x ∈ E ∨ ∃ σ ∈ T.faces,
      (convexHull ℝ (σ : Set (Fin 3 → ℝ)) ∩ (E \ {p})).Nonempty ∧
        x ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) ∧ ℓ' x ≤ ℓ' p + η := by
  simp only [capCollarRegion, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop,
    and_assoc]

/-- A vertex of a simplex through a point `q ≠ p` of the cap is not below the level: the points
of the simplex near `q` and off `E` are above it. -/
theorem le_apply_of_mem_convexHull (hTS : T.space = S) (hEl : E ⊆ {x | ℓ' x = ℓ' p})
    (hside : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x)
    {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ T.faces) {q : Fin 3 → ℝ} (hqE : q ∈ E) (hqp : q ≠ p)
    (hqσ : q ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) {v : Fin 3 → ℝ} (hv : v ∈ σ) :
    ℓ' p ≤ ℓ' v := by
  by_contra hlt
  push Not at hlt
  have hq : ℓ' q = ℓ' p := hEl hqE
  have hvσ : v ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) := subset_convexHull ℝ _ hv
  have hlim : Tendsto (fun t : ℝ => AffineMap.lineMap q v t) (𝓝[>] 0) (𝓝 q) := by
    have h := ((AffineMap.lineMap_continuous (p := q) (q := v)).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [AffineMap.lineMap_apply_zero] at h
  obtain ⟨t, ht, ht1⟩ := ((hlim.eventually (hside q hqE hqp)).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hlev : ℓ' (AffineMap.lineMap q v t) = ℓ' p + t * (ℓ' v - ℓ' p) := by
    rw [AffineMap.lineMap_apply_module', map_add, map_smul, map_sub, smul_eq_mul, hq]
    ring
  have hmem : AffineMap.lineMap q v t ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) :=
    (convex_convexHull ℝ _).lineMap_mem hqσ hvσ ⟨ht1.1.le, ht1.2⟩
  have hneg : ℓ' (AffineMap.lineMap q v t) < ℓ' p := by
    rw [hlev]
    nlinarith [ht1.1]
  have := ht (hTS ▸ Geometry.SimplicialComplex.convexHull_subset_space hσ hmem)
    (fun h => (hneg.ne (hEl h)))
  exact lt_asymm this hneg

/-- The simplices through a point `q ≠ p` of the cap lie above the level. -/
theorem convexHull_subset_of_mem (hTS : T.space = S) (hEl : E ⊆ {x | ℓ' x = ℓ' p})
    (hside : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x)
    {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ T.faces) {q : Fin 3 → ℝ} (hqE : q ∈ E) (hqp : q ≠ p)
    (hqσ : q ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ))) :
    convexHull ℝ (σ : Set (Fin 3 → ℝ)) ⊆ {x | ℓ' p ≤ ℓ' x} :=
  convexHull_min (fun _ hv => le_apply_of_mem_convexHull hTS hEl hside hσ hqE hqp hqσ hv)
    (convex_halfSpace_ge ℓ'.isLinear (ℓ' p))

theorem isClosed_capCollarRegion (hT : T.faces.Finite) (hEc : IsClosed E) :
    IsClosed (capCollarRegion T ℓ' p E η) := by
  refine hEc.union ((hT.subset (sep_subset _ _)).isClosed_biUnion fun σ _ => ?_)
  exact (σ.finite_toSet.isCompact_convexHull ℝ).isClosed.inter
    (isClosed_le ℓ'.continuous continuous_const)

theorem subset_capCollarRegion : E ⊆ capCollarRegion T ℓ' p E η := subset_union_left

theorem capCollarRegion_subset (hTS : T.space = S) (hES : E ⊆ S) :
    capCollarRegion T ℓ' p E η ⊆ S := by
  refine union_subset hES (iUnion₂_subset fun σ hσ => ?_)
  exact inter_subset_left.trans (hTS ▸ Geometry.SimplicialComplex.convexHull_subset_space hσ.1)

theorem capCollarRegion_subset_slab (hTS : T.space = S) (hEl : E ⊆ {x | ℓ' x = ℓ' p})
    (hside : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x) (hη : 0 ≤ η) :
    capCollarRegion T ℓ' p E η ⊆ {x | ℓ' p ≤ ℓ' x ∧ ℓ' x ≤ ℓ' p + η} := by
  intro x hx
  rcases mem_capCollarRegion_iff.1 hx with hxE | ⟨σ, hσ, ⟨q, hqσ, hqE, hqp⟩, hxσ, hxη⟩
  · have : ℓ' x = ℓ' p := hEl hxE
    exact ⟨this.ge, by linarith⟩
  · exact ⟨convexHull_subset_of_mem hTS hEl hside hσ hqE hqp hqσ hxσ, hxη⟩

/-- A convex subset of `S` in the level, through a point `q ≠ p` of the cap and with `p` on no
open segment of it, lies in the cap. -/
theorem subset_of_convex_of_level {X : Set (Fin 3 → ℝ)} (hEc : IsClosed E)
    (hcap : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → ℓ' x = ℓ' p → x ∈ E) (hX : Convex ℝ X)
    (hXS : X ⊆ S) (hXl : X ⊆ {x | ℓ' x = ℓ' p}) {q : Fin 3 → ℝ} (hqX : q ∈ X) (hqE : q ∈ E)
    (hqp : q ≠ p) (hext : ∀ y ∈ X, p ∈ segment ℝ q y → y = p) : X ⊆ E := by
  -- the points of `X` other than `p`
  have hne : ∀ y ∈ X, y ≠ p → y ∈ E := by
    intro y hyX hyp
    set U : Set (Fin 3 → ℝ) := {z | ∀ᶠ x in 𝓝 z, x ∈ S → ℓ' x = ℓ' p → x ∈ E}
    have hU : IsOpen U := isOpen_setOfPred_eventually_nhds
    have hseg : segment ℝ q y ⊆ X := hX.segment_subset hqX hyX
    have hUE : segment ℝ q y ∩ U ⊆ E := fun z ⟨hz, hzU⟩ =>
      (show ∀ᶠ x in 𝓝 z, x ∈ S → ℓ' x = ℓ' p → x ∈ E from hzU).self_of_nhds (hXS (hseg hz))
        (hXl (hseg hz))
    rcases isPreconnected_iff_subset_of_disjoint.1 (convex_segment q y).isPreconnected U Eᶜ hU
        hEc.isOpen_compl
        (fun z hz => by
          by_cases hzE : z ∈ E
          · refine Or.inl (hcap z hzE fun hzp => hyp (hext y hyX ?_))
            exact hzp ▸ hz
          · exact Or.inr hzE)
        (eq_empty_of_forall_notMem fun z ⟨hz, hzU, hzE⟩ => hzE (hUE ⟨hz, hzU⟩)) with h | h
    · exact hUE ⟨right_mem_segment ℝ q y, h (right_mem_segment ℝ q y)⟩
    · exact (h (left_mem_segment ℝ q y) hqE).elim
  intro y hyX
  by_cases hyp : y = p
  · -- `p` is a limit of points of the open segment from `q`
    subst hyp
    have hsub : openSegment ℝ q y ⊆ E := fun z hz => hne z
      (hX.segment_subset hqX hyX (openSegment_subset_segment ℝ q y hz))
      fun hzy => hqp ((right_mem_openSegment_iff (𝕜 := ℝ)).1 (hzy ▸ hz))
    exact (closure_minimal hsub hEc) (segment_subset_closure_openSegment (right_mem_segment ℝ q y))
  · exact hne y hyX hyp

theorem capCollarRegion_inter_level (hTS : T.space = S) (hEl : E ⊆ {x | ℓ' x = ℓ' p})
    (hEc : IsClosed E) (hside : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x)
    (hcap : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → ℓ' x = ℓ' p → x ∈ E)
    (hpT : ∀ σ ∈ T.faces, p ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) → p ∈ σ) :
    capCollarRegion T ℓ' p E η ∩ {x | ℓ' x = ℓ' p} ⊆ E := by
  rintro x ⟨hx, hxl⟩
  rcases mem_capCollarRegion_iff.1 hx with hxE | ⟨σ, hσ, ⟨q, hqσ, hqE, hqp⟩, hxσ, -⟩
  · exact hxE
  -- the level face of the simplex
  set A : Set (Fin 3 → ℝ) := {y | ℓ' p ≤ ℓ' y}
  set B : Set (Fin 3 → ℝ) := {y ∈ A | (-ℓ').toLinearMap y = -ℓ' p}
  have hAB : IsExtreme ℝ A B := LinearMap.isExtreme_setOf_eq_of_le _ fun y hy => by
    change -ℓ' y ≤ -ℓ' p
    exact neg_le_neg hy
  have hσA := convexHull_subset_of_mem hTS hEl hside hσ hqE hqp hqσ
  set τ : Set (Fin 3 → ℝ) := (σ : Set (Fin 3 → ℝ)) ∩ B
  set X := convexHull ℝ τ
  have hmemB : ∀ y, ℓ' y = ℓ' p → y ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) → y ∈ B :=
    fun y hy hyσ => ⟨hσA hyσ, by change -ℓ' y = -ℓ' p; rw [hy]⟩
  have hXσ : X ⊆ convexHull ℝ (σ : Set (Fin 3 → ℝ)) := convexHull_mono inter_subset_left
  have hxX : x ∈ X := hAB.convexHull_inter_subset hσA ⟨hxσ, hmemB x hxl hxσ⟩
  have hqX : q ∈ X := hAB.convexHull_inter_subset hσA ⟨hqσ, hmemB q (hEl hqE) hqσ⟩
  have hXl : X ⊆ {y | ℓ' y = ℓ' p} := convexHull_min (fun y hy => by
    have : -ℓ' y = -ℓ' p := hy.2.2
    exact neg_injective this) (by
      have := convex_hyperplane ℓ'.isLinear (ℓ' p)
      exact this)
  refine subset_of_convex_of_level hEc hcap (convex_convexHull ℝ τ)
    (hXσ.trans (hTS ▸ Geometry.SimplicialComplex.convexHull_subset_space hσ)) hXl hqX hqE hqp
    (fun y hyX hpy => ?_) hxX
  -- `p` is a vertex of the level face, hence extreme in it
  have hpX : p ∈ X := (convex_convexHull ℝ τ).segment_subset hqX hyX hpy
  have hpσ : p ∈ σ := hpT σ hσ (hXσ hpX)
  have hpτ : p ∈ τ := ⟨hpσ, hmemB p rfl (hXσ hpX)⟩
  have hind : AffineIndependent ℝ ((↑) : τ → Fin 3 → ℝ) :=
    (T.indep hσ).mono inter_subset_left
  have hext := hind.isExtreme_convexHull_inter {p}
  rw [inter_eq_right.2 (singleton_subset_iff.2 hpτ), convexHull_singleton] at hext
  rcases hext.mem_or_mem_of_mem_segment hqX hyX rfl hpy with h | h
  · exact absurd h hqp
  · exact h

/-- **Near a point `q ≠ p` of the cap, `S` lies in the collar region**: the simplices through `q`
are all in the region, and the others stay away from `q`. -/
theorem eventually_mem_capCollarRegion (hT : T.faces.Finite) (hTS : T.space = S) (hη : 0 < η)
    {q : Fin 3 → ℝ} (hqE : q ∈ E) (hqp : q ≠ p) (hEl : E ⊆ {x | ℓ' x = ℓ' p}) :
    ∀ᶠ y in 𝓝 q, y ∈ S → y ∈ capCollarRegion T ℓ' p E η := by
  set Bad := ⋃ σ ∈ {σ ∈ T.faces | q ∉ convexHull ℝ (σ : Set (Fin 3 → ℝ))},
    convexHull ℝ (σ : Set (Fin 3 → ℝ))
  have hBad : IsClosed Bad := (hT.subset (sep_subset _ _)).isClosed_biUnion fun σ _ =>
    (σ.finite_toSet.isCompact_convexHull ℝ).isClosed
  have hqBad : q ∉ Bad := by
    simp only [Bad, mem_iUnion, mem_ofPred_eq, exists_prop, not_exists, not_and]
    exact fun σ h => h.2
  have hlt : ∀ᶠ y in 𝓝 q, ℓ' y < ℓ' p + η :=
    (isOpen_lt ℓ'.continuous continuous_const).mem_nhds (by
      change ℓ' q < ℓ' p + η
      rw [show ℓ' q = ℓ' p from hEl hqE]
      linarith)
  filter_upwards [hBad.isOpen_compl.mem_nhds hqBad, hlt] with y hyBad hyη hyS
  obtain ⟨σ, hσ, hyσ⟩ := Geometry.SimplicialComplex.mem_space_iff.1 (hTS ▸ hyS)
  have hqσ : q ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) := by
    by_contra h
    exact hyBad (mem_biUnion (x := σ) ⟨hσ, h⟩ hyσ)
  exact mem_capCollarRegion_iff.2 (Or.inr ⟨σ, hσ, ⟨q, hqσ, hqE, hqp⟩, hyσ, hyη.le⟩)

theorem capCollarFrontier_subset : capCollarFrontier T ℓ' p E S η ⊆ capCollarRegion T ℓ' p E η :=
  inter_subset_left

/-- Off its frontier, the collar region is a neighbourhood in `S`. -/
theorem eventually_mem_capCollarRegion_of_notMem_frontier {x : Fin 3 → ℝ}
    (hx : x ∈ capCollarRegion T ℓ' p E η) (hxC : x ∉ capCollarFrontier T ℓ' p E S η) :
    ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ capCollarRegion T ℓ' p E η := by
  have : x ∉ closure (S \ capCollarRegion T ℓ' p E η) := fun h => hxC ⟨hx, h⟩
  rw [mem_closure_iff_nhds] at this
  push Not at this
  obtain ⟨N, hN, hNe⟩ := this
  filter_upwards [hN] with y hyN hyS
  by_contra hyW
  exact Set.eq_empty_iff_forall_notMem.1 hNe y ⟨hyN, hyS, hyW⟩

/-- The frontier meets the cap in at most `p`. -/
theorem inter_capCollarFrontier_subset (hT : T.faces.Finite) (hTS : T.space = S) (hη : 0 < η)
    (hEl : E ⊆ {x | ℓ' x = ℓ' p}) : E ∩ capCollarFrontier T ℓ' p E S η ⊆ {p} := by
  rintro q ⟨hqE, -, hqcl⟩
  by_contra hqp
  obtain ⟨N, hN, hNW⟩ := (eventually_mem_capCollarRegion hT hTS hη hqE hqp hEl).exists_mem
  obtain ⟨y, hyN, hyS, hyW⟩ := mem_closure_iff_nhds.1 hqcl N hN
  exact hyW (hNW y hyN hyS)

end Region

/-! ### The named steps -/

section Steps

variable {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
  {p : Fin 3 → ℝ} {δ : ℝ}

/-- **A cutting circle around a flat cap, on the side of the cap** (a named Prop). In a relaxed
thin piece with level data, let `E` be a cap in the level of `p` and `ℓ' ∈ {ℓ, -ℓ}` the side on
which `S` leaves `E` (`IsPetalThinInput.exists_side`). Then for every `ε > 0` there are a closed
region `W ⊆ S` around `E`, in `{ℓ' p ≤ ℓ' < ℓ' p + ε}` and meeting the level only in `E`, and a PL
circle `C ⊆ W` meeting `E` in at most `p`, such that `S` is `W` near every point of `W \ C`. -/
def PetalCapCircleSideAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → ∀ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) →
      (∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x) → ∀ ε > 0,
        ∃ W C : Set (Fin 3 → ℝ), IsClosed W ∧ E ⊆ W ∧ W ⊆ S ∧ W ∩ {x | ℓ' x = ℓ' p} ⊆ E ∧
          W ⊆ {x | ℓ' p ≤ ℓ' x ∧ ℓ' x < ℓ' p + ε} ∧ C ⊆ W ∧
          Nonempty (PLHomeo C (diskBoundary 2)) ∧ E ∩ C ⊆ {p} ∧
          ∀ x ∈ W, x ∉ C → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ W

/-- **The collar step on the side of the cap from a cutting circle** (`exists_disk_of_cuttingCircle`). -/
theorem petalCapCollarSideAt_of_circleSideAt (h : PetalCapCircleSideAt K₀ ℓ p δ) :
    PetalCapCollarSideAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD E hE hEl ℓ' hℓ' hside ε hε
  obtain ⟨W, C, hWc, hEW, hWS, hWl, hWslab, hCW, ⟨φ⟩, hEC, hopen⟩ :=
    h H a b c d S 𝓔 L P hI hD E hE hEl ℓ' hℓ' hside ε hε
  obtain ⟨R⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE
  obtain ⟨E', F, hE', hEE', hE'W, hF, hSF, hEF⟩ :=
    exists_disk_of_cuttingCircle R Ψ φ hWS hWc hEW hCW hEC hopen
  exact ⟨E', F, hE', hEE', hE'W.trans hWS, fun x hx => hWl ⟨hE'W hx.1, hx.2⟩,
    hE'W.trans hWslab, hF, hSF, hEF⟩

/-- **The push step from a cutting circle.** -/
theorem petalCapPushAt_of_circleSideAt (hℓ : ℓ ≠ 0) (h : PetalCapCircleSideAt K₀ ℓ p δ) :
    PetalCapPushAt K₀ ℓ p δ :=
  petalCapPushAt_of_collarSideAt hℓ (petalCapCollarSideAt_of_circleSideAt h)

/-- **The frontier of the collar region is a PL circle** (a named Prop). In the setting of
`PetalCapCircleSideAt`, for every triangulation `T` of `S` having `p` as a vertex wherever `p`
is in a simplex, the frontier in `S` of the collar region `capCollarRegion T ℓ' p E η` is a PL
circle for all small `η > 0`. -/
def PetalCapFrontierCircleAt (K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ))
    (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ) (δ : ℝ) : Prop :=
  ∀ H a b c d S 𝓔 (L P : Finset (List (Fin 3 → ℝ))), IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 →
    IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P →
    ∀ E ∈ 𝓔, E ⊆ {x | ℓ x = ℓ p} → ∀ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) →
      (∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x) →
      ∀ T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), T.faces.Finite → T.space = S →
        (∀ σ ∈ T.faces, p ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) → p ∈ σ) →
        ∃ η₀ > 0, ∀ η, 0 < η → η < η₀ →
          Nonempty (PLHomeo (capCollarFrontier T ℓ' p E S η) (diskBoundary 2))

/-- **The cutting circle from the frontier of the collar region.** The region is closed, lies in
`S` and in the slab, meets the level only in the cap (`capCollarRegion_inter_level`), and is a
neighbourhood of `E \ {p}` (`eventually_mem_capCollarRegion`). -/
theorem petalCapCircleSideAt_of_frontierCircleAt (h : PetalCapFrontierCircleAt K₀ ℓ p δ) :
    PetalCapCircleSideAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD E hE hEl ℓ' hℓ' hside ε hε
  obtain ⟨R⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE
  have hES : E ⊆ S := hI.caps.subset E hE
  have hEc : IsClosed E := (Ψ.isCompact (isCompact_closedDisk 2)).isClosed
  obtain ⟨hSpoly, hSc⟩ := R.isPolyhedralSet_of_diskBoundary
  obtain ⟨T, hT, hTS, hpT⟩ := hSpoly.exists_simplicialComplex_vertex hSc p
  have hlev : ∀ x, ℓ' x = ℓ' p ↔ ℓ x = ℓ p := fun x => by
    rcases hℓ' with rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun h => neg_injective h, fun h => by change -ℓ x = -ℓ p; rw [h]⟩
  have hEl' : E ⊆ {x | ℓ' x = ℓ' p} := fun x hx => (hlev x).2 (hEl hx)
  have hcap : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → ℓ' x = ℓ' p → x ∈ E := fun q hq hqp => by
    filter_upwards [hI.eventually_cap hD hE hEl hq hqp] with x hx hxS hxl
    exact (hx hxS).2 ((hlev x).1 hxl)
  obtain ⟨η₀, hη₀, hcirc⟩ := h H a b c d S 𝓔 L P hI hD E hE hEl ℓ' hℓ' hside T hT hTS hpT
  set η := min (η₀ / 2) (ε / 2)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η < ε := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨φ⟩ := hcirc η hη ((min_le_left _ _).trans_lt (by linarith))
  refine ⟨capCollarRegion T ℓ' p E η, capCollarFrontier T ℓ' p E S η,
    isClosed_capCollarRegion hT hEc, subset_capCollarRegion, capCollarRegion_subset hTS hES,
    capCollarRegion_inter_level hTS hEl' hEc hside hcap hpT, fun x hx => ?_,
    capCollarFrontier_subset, ⟨φ⟩, inter_capCollarFrontier_subset hT hTS hη hEl',
    fun x hx hxC => eventually_mem_capCollarRegion_of_notMem_frontier hx hxC⟩
  obtain ⟨h₁, h₂⟩ := capCollarRegion_subset_slab hTS hEl' hside hη.le hx
  exact ⟨h₁, by linarith⟩

/-- **The push step from the frontier circle of the collar region.** -/
theorem petalCapPushAt_of_frontierCircleAt (hℓ : ℓ ≠ 0) (h : PetalCapFrontierCircleAt K₀ ℓ p δ) :
    PetalCapPushAt K₀ ℓ p δ :=
  petalCapPushAt_of_circleSideAt hℓ (petalCapCircleSideAt_of_frontierCircleAt h)

/-! ### The generic form, with finitely many cone caps to avoid -/

/-- **The cutting circle for any sphere with the local properties used** (a named Prop, the
generic form of `PetalCapCircleSideAt`). `S` is a PL 2-sphere, `E ⊆ S` a PL disk in the level
of `p` for `ℓ'`; near every `q ∈ E \ {p}`, `S \ E` is strictly above the level and `S` meets the
level only in `E`; `𝓒` is a finite family of polyhedral sets meeting `E` in at most `p` (cone
caps). Then for every `ε > 0` there are a region `W` and a cutting circle `C` as in
`PetalCapCircleSideAt`, with `W` meeting every member of `𝓒` in at most `p`. -/
def CapCollarCircleAt : Prop :=
  ∀ (S E : Set (Fin 3 → ℝ)) (ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ) (p : Fin 3 → ℝ)
    (𝓒 : Set (Set (Fin 3 → ℝ))), Nonempty (PLHomeo S (diskBoundary 3)) →
    Nonempty (PLHomeo E (closedDisk 2)) → E ⊆ S → E ⊆ {x | ℓ' x = ℓ' p} →
    (∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x) →
    (∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → ℓ' x = ℓ' p → x ∈ E) →
    𝓒.Finite → (∀ C ∈ 𝓒, IsPolyhedralSet C ∧ C ∩ E ⊆ {p}) → ∀ ε > 0,
      ∃ W C : Set (Fin 3 → ℝ), IsClosed W ∧ E ⊆ W ∧ W ⊆ S ∧ W ∩ {x | ℓ' x = ℓ' p} ⊆ E ∧
        W ⊆ {x | ℓ' p ≤ ℓ' x ∧ ℓ' x < ℓ' p + ε} ∧ C ⊆ W ∧
        Nonempty (PLHomeo C (diskBoundary 2)) ∧ E ∩ C ⊆ {p} ∧
        (∀ x ∈ W, x ∉ C → ∀ᶠ y in 𝓝 x, y ∈ S → y ∈ W) ∧ ∀ C' ∈ 𝓒, W ∩ C' ⊆ {p}

/-- **The generic collar with cone caps**: from `CapCollarCircleAt`, a PL disk `E' ⊇ E` of `S`
on the side of the cap, thin, meeting the level only in `E` and every member of `𝓒` in at most
`p`, and a polyhedral `F ⊇ S \ E'` meeting `E` in at most `p`. This is the form that
`ConeCapCollarAt` (cone caps present) and `PetalCapCollarSideAt` (none) both need. -/
theorem exists_capCollar_of_capCollarCircleAt (h : CapCollarCircleAt) {S E : Set (Fin 3 → ℝ)}
    {ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ} {p : Fin 3 → ℝ} {𝓒 : Set (Set (Fin 3 → ℝ))}
    (R : PLHomeo S (diskBoundary 3)) (Ψ : PLHomeo E (closedDisk 2)) (hES : E ⊆ S)
    (hEl : E ⊆ {x | ℓ' x = ℓ' p})
    (hside : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → x ∉ E → ℓ' p < ℓ' x)
    (hcap : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → ℓ' x = ℓ' p → x ∈ E) (h𝓒 : 𝓒.Finite)
    (h𝓒E : ∀ C ∈ 𝓒, IsPolyhedralSet C ∧ C ∩ E ⊆ {p}) {ε : ℝ} (hε : 0 < ε) :
    ∃ E' F : Set (Fin 3 → ℝ), Nonempty (PLHomeo E' (closedDisk 2)) ∧ E ⊆ E' ∧ E' ⊆ S ∧
      E' ∩ {x | ℓ' x = ℓ' p} ⊆ E ∧ E' ⊆ {x | ℓ' p ≤ ℓ' x ∧ ℓ' x < ℓ' p + ε} ∧
      IsPolyhedralSet F ∧ S \ E' ⊆ F ∧ E ∩ F ⊆ {p} ∧ ∀ C ∈ 𝓒, E' ∩ C ⊆ {p} := by
  obtain ⟨W, C, hWc, hEW, hWS, hWl, hWslab, hCW, ⟨φ⟩, hEC, hopen, h𝓒W⟩ :=
    h S E ℓ' p 𝓒 ⟨R⟩ ⟨Ψ⟩ hES hEl hside hcap h𝓒 h𝓒E ε hε
  obtain ⟨E', F, hE', hEE', hE'W, hF, hSF, hEF⟩ :=
    exists_disk_of_cuttingCircle R Ψ φ hWS hWc hEW hCW hEC hopen
  exact ⟨E', F, hE', hEE', hE'W.trans hWS, fun x hx => hWl ⟨hE'W hx.1, hx.2⟩,
    hE'W.trans hWslab, hF, hSF, hEF, fun C' hC' x hx => h𝓒W C' hC' ⟨hE'W hx.1, hx.2⟩⟩

/-- The generic cutting circle gives the cutting circle of a relaxed thin piece (no cone caps). -/
theorem petalCapCircleSideAt_of_capCollarCircleAt (h : CapCollarCircleAt) :
    PetalCapCircleSideAt K₀ ℓ p δ := by
  intro H a b c d S 𝓔 L P hI hD E hE hEl ℓ' hℓ' hside ε hε
  obtain ⟨R⟩ := hI.sphere
  obtain ⟨Ψ⟩ := hI.caps.disk E hE
  have hlev : ∀ x, ℓ' x = ℓ' p ↔ ℓ x = ℓ p := fun x => by
    rcases hℓ' with rfl | rfl
    · exact Iff.rfl
    · exact ⟨fun h => neg_injective h, fun h => by change -ℓ x = -ℓ p; rw [h]⟩
  have hcap : ∀ q ∈ E, q ≠ p → ∀ᶠ x in 𝓝 q, x ∈ S → ℓ' x = ℓ' p → x ∈ E := fun q hq hqp => by
    filter_upwards [hI.eventually_cap hD hE hEl hq hqp] with x hx hxS hxl
    exact (hx hxS).2 ((hlev x).1 hxl)
  obtain ⟨W, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -⟩ :=
    h S E ℓ' p ∅ ⟨R⟩ ⟨Ψ⟩ (hI.caps.subset E hE) (fun x hx => (hlev x).2 (hEl hx)) hside hcap
      finite_empty (fun _ h => absurd h (notMem_empty _)) ε hε
  exact ⟨W, C, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩

/-- **The push step from the generic cutting circle.** -/
theorem petalCapPushAt_of_capCollarCircleAt (hℓ : ℓ ≠ 0) (h : CapCollarCircleAt) :
    PetalCapPushAt K₀ ℓ p δ :=
  petalCapPushAt_of_circleSideAt hℓ (petalCapCircleSideAt_of_capCollarCircleAt h)

end Steps

end FCT.Geometry
