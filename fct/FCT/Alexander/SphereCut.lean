module

public import FCT.Alexander.StandardDisk

/-!
# Cutting a PL 2-sphere along a PL circle

A PL circle `C` in a PL 2-sphere `S ⊆ ℝ³`, missing some point of `S`, cuts `S` into two PL disks
with rim `C` (`PLHomeo.hasDiskCut`): the planar Schoenflies theorem on the sphere. Conversely two
PL disks meeting exactly in their common rim form a PL 2-sphere (`exists_plHomeo_union`). These
are the two facts that make the pieces `S₁ ∪ E`, `S₂ ∪ E` of the height induction of the native
Alexander theorem (PLAN §5.2 W3, step 10) PL spheres.

* `PLHomeo.imageSet`, `PLHomeo.restrictImage`: images of subsets under a bi-PL homeomorphism,
  as sets of the ambient space, with the restricted bi-PL homeomorphism; `PLHomeo.transport`
  moves a disk chart along, and `chartRim_transport` its rim.
* `PLHomeo.rimChart`: the rim of a disk chart is a PL circle.
* `exists_pos_of_notMem`, `exists_neg_of_notMem`: a self-map of the cube boundary moving a compact
  set missing a point below the top face (the knot chart of `FCT.Alexander.CapLift`, as in
  `isStandardDisk`).
* `exists_disk_of_lt_one`: a PL circle of the cube boundary below the top face bounds a disk there
  (the cap chart into the plane, `ballFilling_two`).
* `exists_complement_disk`: the closure of the complement of a PL disk of the cube boundary is a PL
  disk with the same rim (`isStandardDisk`, the complement of the top face being `capDomain`).
* **`PLHomeo.hasDiskCut`**: the cutting lemma, and **`exists_plHomeo_union`**: the gluing lemma.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric TauCeti

namespace FCT.Geometry

/-! ### Images of subsets under bi-PL homeomorphisms -/

section ImageSet

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
  {S X X' : Set E} {T Y : Set F}

/-- The image of a subset `X` under a bi-PL homeomorphism `R : S ≅ T`, as a subset of the ambient
space of `T`: the points of `T` whose preimage lies in `X`. -/
def PLHomeo.imageSet (R : PLHomeo S T) (X : Set E) : Set F :=
  {y | ∃ h : y ∈ T, (R.homeo.symm ⟨y, h⟩ : E) ∈ X}

theorem PLHomeo.imageSet_subset (R : PLHomeo S T) (X : Set E) : R.imageSet X ⊆ T :=
  fun _ ⟨h, _⟩ => h

theorem PLHomeo.mem_imageSet (R : PLHomeo S T) (X : Set E) (x : S) :
    (R.homeo x : F) ∈ R.imageSet X ↔ (x : E) ∈ X := by
  constructor
  · rintro ⟨_, h⟩
    rwa [Subtype.coe_eta, Homeomorph.symm_apply_apply] at h
  · intro h
    refine ⟨(R.homeo x).2, ?_⟩
    rwa [Subtype.coe_eta, Homeomorph.symm_apply_apply]

theorem PLHomeo.mem_imageSet_iff (R : PLHomeo S T) (X : Set E) (y : T) :
    (y : F) ∈ R.imageSet X ↔ (R.homeo.symm y : E) ∈ X :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨y.2, h⟩⟩

theorem PLHomeo.imageSet_union (R : PLHomeo S T) (X X' : Set E) :
    R.imageSet (X ∪ X') = R.imageSet X ∪ R.imageSet X' := by
  ext y
  constructor
  · rintro ⟨h, h' | h'⟩
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨h, Or.inl h'⟩
    · exact ⟨h, Or.inr h'⟩

theorem PLHomeo.imageSet_inter (R : PLHomeo S T) (X X' : Set E) :
    R.imageSet (X ∩ X') = R.imageSet X ∩ R.imageSet X' := by
  ext y
  exact ⟨fun ⟨h, h₁, h₂⟩ => ⟨⟨h, h₁⟩, ⟨h, h₂⟩⟩, fun ⟨⟨h, h₁⟩, ⟨_, h₂⟩⟩ => ⟨h, h₁, h₂⟩⟩

theorem PLHomeo.imageSet_mono (R : PLHomeo S T) (h : X ⊆ X') : R.imageSet X ⊆ R.imageSet X' :=
  fun _ ⟨hy, hx⟩ => ⟨hy, h hx⟩

theorem PLHomeo.imageSet_self (R : PLHomeo S T) : R.imageSet S = T :=
  Subset.antisymm (R.imageSet_subset S) fun y hy => ⟨hy, (R.homeo.symm ⟨y, hy⟩).2⟩

theorem PLHomeo.symm_imageSet_imageSet (R : PLHomeo S T) (hX : X ⊆ S) :
    R.symm.imageSet (R.imageSet X) = X := by
  ext x
  constructor
  · rintro ⟨hx, h⟩
    have := (R.mem_imageSet X ⟨x, hx⟩).1
    exact this h
  · intro h
    exact ⟨hX h, (R.mem_imageSet X ⟨x, hX h⟩).2 h⟩

/-- The restriction of a bi-PL homeomorphism `R : S ≅ T` to subsets that correspond. -/
noncomputable def PLHomeo.restrictIff (R : PLHomeo S T) (hX : X ⊆ S) (hY : Y ⊆ T)
    (h : ∀ x : S, (R.homeo x : F) ∈ Y ↔ (x : E) ∈ X) : PLHomeo X Y where
  homeo :=
    { toFun := fun x => ⟨R.homeo ⟨x, hX x.2⟩, (h _).2 x.2⟩
      invFun := fun y => ⟨R.homeo.symm ⟨y, hY y.2⟩, by
        have := (h (R.homeo.symm ⟨y, hY y.2⟩)).1
        rw [Homeomorph.apply_symm_apply] at this
        exact this y.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtypeVal.comp (R.homeo.continuous.comp
          (continuous_inclusion hX))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtypeVal.comp (R.homeo.symm.continuous.comp
          (continuous_inclusion hY)) }
  isPLEquiv := by
    obtain ⟨⟨f, hf, hfR⟩, ⟨g, hg, hgR⟩⟩ := R.isPLEquiv
    exact ⟨⟨f, hf.mono hX, fun x => hfR ⟨x, hX x.2⟩⟩, ⟨g, hg.mono hY, fun y => hgR ⟨y, hY y.2⟩⟩⟩

theorem PLHomeo.restrictIff_apply (R : PLHomeo S T) (hX : X ⊆ S) (hY : Y ⊆ T)
    (h : ∀ x : S, (R.homeo x : F) ∈ Y ↔ (x : E) ∈ X) (x : X) :
    ((R.restrictIff hX hY h).homeo x : F) = R.homeo ⟨x, hX x.2⟩ := rfl

theorem PLHomeo.restrictIff_symm_apply (R : PLHomeo S T) (hX : X ⊆ S) (hY : Y ⊆ T)
    (h : ∀ x : S, (R.homeo x : F) ∈ Y ↔ (x : E) ∈ X) (y : Y) :
    ((R.restrictIff hX hY h).homeo.symm y : E) = R.homeo.symm ⟨y, hY y.2⟩ := rfl

/-- The restriction of `R : S ≅ T` to `X ⊆ S` and its image. -/
noncomputable def PLHomeo.restrictImage (R : PLHomeo S T) (hX : X ⊆ S) :
    PLHomeo X (R.imageSet X) :=
  R.restrictIff hX (R.imageSet_subset X) (R.mem_imageSet X)

theorem PLHomeo.restrictImage_apply (R : PLHomeo S T) (hX : X ⊆ S) (x : X) :
    ((R.restrictImage hX).homeo x : F) = R.homeo ⟨x, hX x.2⟩ := rfl

theorem PLHomeo.restrictImage_symm_apply (R : PLHomeo S T) (hX : X ⊆ S) (y : R.imageSet X) :
    ((R.restrictImage hX).homeo.symm y : E) = R.homeo.symm ⟨y, R.imageSet_subset X y.2⟩ := rfl

/-- A bi-PL homeomorphism `X ≅ Y` with `X ⊆ S` moved along `R : S ≅ T`. -/
noncomputable def PLHomeo.transport (R : PLHomeo S T) (hX : X ⊆ S) {Z : Set G} (d : PLHomeo X Z) :
    PLHomeo (R.imageSet X) Z :=
  (R.restrictImage hX).symm.trans d

theorem PLHomeo.transport_apply (R : PLHomeo S T) (hX : X ⊆ S) {Z : Set G} (d : PLHomeo X Z)
    (y : R.imageSet X) :
    ((R.transport hX d).homeo y : G) =
      d.homeo ⟨R.homeo.symm ⟨y, R.imageSet_subset X y.2⟩, y.2.2⟩ := rfl

end ImageSet

/-! ### Rims -/

section Rim

variable {D : Set (Fin 3 → ℝ)}

/-- The rim of a disk chart is a PL circle. -/
noncomputable def PLHomeo.rimChart (d : PLHomeo D (closedDisk 2)) :
    PLHomeo (chartRim d) (diskBoundary 2) :=
  d.restrictIff (chartRim_subset d) sphere_subset_closedBall
    fun x => ⟨fun h => ⟨x.2, h⟩, fun ⟨_, h⟩ => h⟩

theorem mem_chartRim_iff (d : PLHomeo D (closedDisk 2)) (x : D) :
    (x : Fin 3 → ℝ) ∈ chartRim d ↔ (d.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

/-- **The rim of a transported disk is the transported rim.** -/
theorem chartRim_transport {S T : Set (Fin 3 → ℝ)} (R : PLHomeo S T) (hD : D ⊆ S)
    (d : PLHomeo D (closedDisk 2)) : chartRim (R.transport hD d) = R.imageSet (chartRim d) := by
  ext y
  constructor
  · rintro ⟨hy, h⟩
    exact ⟨hy.1, hy.2, h⟩
  · rintro ⟨hy, hD', h⟩
    exact ⟨⟨hy, hD'⟩, h⟩

end Rim

/-! ### Disk cuts -/

/-- A set `C` **cuts** `S` into two PL disks: `S = D₁ ∪ D₂` with `D₁ ∩ D₂ = C`, both disks
having rim `C`. -/
def HasDiskCut (S C : Set (Fin 3 → ℝ)) : Prop :=
  ∃ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
    chartRim d₁ = C ∧ chartRim d₂ = C ∧ D₁ ∪ D₂ = S ∧ D₁ ∩ D₂ = C

/-- Disk cuts are transported by bi-PL homeomorphisms. -/
theorem HasDiskCut.of_imageSet {S T C : Set (Fin 3 → ℝ)} (R : PLHomeo S T) (hC : C ⊆ S)
    (h : HasDiskCut T (R.imageSet C)) : HasDiskCut S C := by
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hI⟩ := h
  have hD₁ : D₁ ⊆ T := hU ▸ subset_union_left
  have hD₂ : D₂ ⊆ T := hU ▸ subset_union_right
  refine ⟨_, _, R.symm.transport hD₁ d₁, R.symm.transport hD₂ d₂, ?_, ?_, ?_, ?_⟩
  · rw [chartRim_transport, h₁, R.symm_imageSet_imageSet hC]
  · rw [chartRim_transport, h₂, R.symm_imageSet_imageSet hC]
  · rw [← PLHomeo.imageSet_union, hU, R.symm.imageSet_self]
  · rw [← PLHomeo.imageSet_inter, hI, R.symm_imageSet_imageSet hC]

/-! ### Moving a compact set below the top face -/

theorem isCompact_capDomain : IsCompact capDomain :=
  capChart.isCompact (isCompact_closedBall 0 3)

/-- A self-map of the cube boundary moving a compact set `K`, missing a point `q` below the top
face, into the open upper half. -/
theorem exists_pos_of_notMem {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) {q : Fin 3 → ℝ}
    (hq : q ∈ diskBoundary 3) (hqK : q ∉ K) (hq1 : q 0 < 1) :
    ∃ L : PLHomeo (diskBoundary 3) (diskBoundary 3),
      ∀ x : diskBoundary 3, (x : Fin 3 → ℝ) ∈ K → 0 < (L.homeo x : Fin 3 → ℝ) 0 := by
  have hqc : q ∈ capDomain := mem_capDomain_of_lt hq hq1
  have hp3 : ‖capMap q‖ < 3 := (norm_capMap_lt_three_iff hqc).2 hq1
  set Z := capMap '' (K ∩ capDomain) with hZdef
  have hZ : IsClosed Z :=
    ((hK.inter_right isCompact_capDomain.isClosed).image_of_continuousOn
      (isPLOn_capMap _).continuousOn).isClosed
  have hqZ : capMap q ∉ Z := by
    rintro ⟨y, ⟨hyK, hyc⟩, he⟩
    exact hqK (capMap_injOn hyc hqc he ▸ hyK)
  obtain ⟨ε, hε, hεZ⟩ := Metric.isOpen_iff.1 hZ.isOpen_compl _ hqZ
  set δ := min (ε / 2) ((3 - ‖capMap q‖) / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδp : ‖capMap q‖ + δ < 3 := by
    have := min_le_right (ε / 2) ((3 - ‖capMap q‖) / 2); linarith
  let Ψ := knotChart hδ hδp
  have hΨ := knotChart_sphere_iff hδ hδp
  refine ⟨Ψ.capLift hΨ, fun y hyK => ?_⟩
  have hy1 : (y : Fin 3 → ℝ) 0 ≤ 1 := by
    have := mem_sphere_zero_iff_norm.1 y.2
    rw [norm_eq_max_abs_tail] at this
    exact (le_abs_self _).trans (this ▸ le_max_left _ _)
  rcases lt_or_eq_of_le hy1 with hy1 | hy1
  · have hyc : (y : Fin 3 → ℝ) ∈ capDomain := mem_capDomain_of_lt y.2 hy1
    have hnot : capMap y ∉ closedBall (capMap q) δ := fun h =>
      hεZ (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 h)
        (lt_of_le_of_lt (min_le_left _ _) (by linarith)))) ⟨y, ⟨hyK, hyc⟩, rfl⟩
    have hv : 2 < ‖knotSq (capMap q) δ (capMap y)‖ := by
      rw [← not_le, ← mem_closedBall_zero_iff, knotSq_mem_closedBall_two_iff hδ hδp]
      exact hnot
    have hvc : knotSq (capMap q) δ (capMap y) ∈ closedBall (0 : Fin 2 → ℝ) 3 :=
      (Ψ.homeo ⟨capMap y, capMap_mem hyc⟩).2
    rw [PLHomeo.capLift_apply_of_mem Ψ hΨ hyc]
    change 0 < capInv (knotSq (capMap q) δ (capMap y)) 0
    refine pos_of_two_lt_norm_capMap (capInv_mem hvc) ?_
    rwa [capMap_capInv]
  · have hyT : (y : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2) := by
      refine ⟨hy1, ?_⟩
      have := mem_sphere_zero_iff_norm.1 y.2
      rw [norm_eq_max_abs_tail] at this
      exact mem_closedBall_zero_iff.2 (this ▸ le_max_right _ _)
    rw [PLHomeo.capLift_apply_of_top Ψ hΨ hyT]
    have h1 : (Ψ.capUpper.homeo ⟨y, hyT⟩ : Fin 3 → ℝ) 0 = 1 := (Ψ.capUpper.homeo _).2.1
    rw [h1]
    exact one_pos

/-- A self-map of the cube boundary moving a compact set `K`, missing some point of the cube
boundary, into the open lower half. -/
theorem exists_neg_of_notMem {K : Set (Fin 3 → ℝ)} (hK : IsCompact K) {q : Fin 3 → ℝ}
    (hq : q ∈ diskBoundary 3) (hqK : q ∉ K) :
    ∃ L : PLHomeo (diskBoundary 3) (diskBoundary 3),
      ∀ x : diskBoundary 3, (x : Fin 3 → ℝ) ∈ K → (L.homeo x : Fin 3 → ℝ) 0 < 0 := by
  by_cases hq1 : q 0 < 1
  · obtain ⟨L, hL⟩ := exists_pos_of_notMem hK hq hqK hq1
    refine ⟨L.trans flipChart, fun x hx => ?_⟩
    change flipMap (L.homeo x : Fin 3 → ℝ) 0 < 0
    rw [flipMap_apply_zero]
    linarith [hL x hx]
  · have hfq : flipMap q ∈ diskBoundary 3 := (flipChart.homeo ⟨q, hq⟩).2
    have hfK : flipMap q ∉ flipMap '' K := by
      rintro ⟨y, hy, he⟩
      have := congrArg flipMap he
      rw [flipMap_flipMap, flipMap_flipMap] at this
      exact hqK (this ▸ hy)
    have hfq1 : flipMap q 0 < 1 := by
      rw [flipMap_apply_zero]; linarith
    obtain ⟨L, hL⟩ := exists_pos_of_notMem (hK.image flipMap.continuous) hfq hfK hfq1
    refine ⟨(flipChart.trans L).trans flipChart, fun x hx => ?_⟩
    change flipMap (L.homeo (flipChart.homeo x) : Fin 3 → ℝ) 0 < 0
    rw [flipMap_apply_zero]
    linarith [hL (flipChart.homeo x) (mem_image_of_mem flipMap hx)]

/-! ### A circle below the top face bounds a disk -/

/-- A compact set whose frontier lies in a closed ball lies in the ball. -/
theorem subset_closedBall_of_frontier_subset {n : ℕ} {B : Set (Fin n → ℝ)} (hB : IsCompact B)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (h : frontier B ⊆ closedBall 0 ρ) : B ⊆ closedBall 0 ρ := by
  rcases B.eq_empty_or_nonempty with rfl | hne
  · exact empty_subset _
  obtain ⟨z, hzB, hz⟩ := hB.exists_isMaxOn hne continuous_norm.continuousOn
  have hzρ : ‖z‖ ≤ ρ := by
    by_cases hz0 : z = 0
    · rw [hz0, norm_zero]; exact hρ
    refine mem_closedBall_zero_iff.1 (h ⟨subset_closure hzB, fun hi => ?_⟩)
    obtain ⟨ε, hε, hεB⟩ := Metric.isOpen_iff.1 isOpen_interior z hi
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    set c := ε / (2 * ‖z‖) with hc
    have hc0 : 0 < c := div_pos hε (by positivity)
    have hcz : c * ‖z‖ = ε / 2 := by rw [hc]; field_simp
    have hw : (1 + c) • z ∈ B := interior_subset (hεB (by
      rw [mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
        Real.norm_eq_abs, abs_of_pos hc0, hcz]
      linarith))
    have : ‖(1 + c) • z‖ ≤ ‖z‖ := hz hw
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)] at this
    nlinarith
  exact fun x hx => mem_closedBall_zero_iff.2 ((hz hx).trans hzρ)

theorem capInv_injective : Function.Injective capInv := fun z w h => by
  rw [← capMap_capInv z, ← capMap_capInv w, h]

/-- **A PL circle of the cube boundary below the top face bounds a disk.** -/
theorem exists_disk_of_lt_one {C : Set (Fin 3 → ℝ)} (φ : PLHomeo C (diskBoundary 2))
    (hC : C ⊆ diskBoundary 3) (h1 : ∀ x ∈ C, x 0 < 1) :
    ∃ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)), D ⊆ diskBoundary 3 ∧ chartRim d = C := by
  have hCc : C ⊆ capDomain := fun x hx => mem_capDomain_of_lt (hC hx) (h1 x hx)
  let κ := capChart.restrictImage hCc
  obtain ⟨B, hB⟩ := ballFilling_two ⟨κ.symm.trans φ⟩
  have hB3 : B ⊆ closedBall 0 3 := by
    refine subset_closedBall_of_frontier_subset hB.isCompact (by norm_num) ?_
    rw [hB.frontier_eq]
    exact capChart.imageSet_subset C
  have hBC : capChart.imageSet C ⊆ B := hB.subset
  let μ := capChart.symm.restrictImage hB3
  obtain ⟨-, Φ, hΦ⟩ := hB
  refine ⟨_, μ.symm.trans Φ, fun x hx => (capChart.symm.imageSet_subset B hx).1, ?_⟩
  ext x
  rw [← capChart.symm_imageSet_imageSet hCc]
  constructor
  · rintro ⟨hx, h⟩
    have h' := (hΦ _).1 h
    refine ⟨capChart.symm.imageSet_subset B hx, ?_⟩
    exact h'
  · rintro ⟨hxc, h⟩
    have hxB : x ∈ capChart.symm.imageSet B := ⟨hxc, hBC h⟩
    exact ⟨hxB, (hΦ _).2 h⟩

/-! ### The complement of a disk -/

theorem prism_one_closedDisk_inter_capDomain :
    FCT.Geometry.prism {1} (closedDisk 2) ∩ capDomain = FCT.Geometry.prism {1} (diskBoundary 2) := by
  ext x
  rw [mem_inter_iff, mem_capDomain_iff]
  simp only [mem_prism, mem_singleton_iff, closedDisk, mem_closedBall_zero_iff,
    diskBoundary, mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨⟨h0, -⟩, (⟨h0', -⟩ | ⟨-, ht'⟩)⟩
    · linarith
    · exact ⟨h0, ht'⟩
  · rintro ⟨h0, ht⟩
    exact ⟨⟨h0, ht.le⟩, Or.inr ⟨by rw [h0, abs_one], ht⟩⟩

theorem norm_capMap_eq_three_iff {x : Fin 3 → ℝ} (hx : x ∈ capDomain) :
    ‖capMap x‖ = 3 ↔ x 0 = 1 := by
  have h3 := mem_closedBall_zero_iff.1 (capMap_mem hx)
  have h1 : x 0 ≤ 1 := by
    have := mem_sphere_zero_iff_norm.1 hx.1
    rw [norm_eq_max_abs_tail] at this
    exact (le_abs_self _).trans (this ▸ le_max_left _ _)
  have := norm_capMap_lt_three_iff hx
  constructor
  · intro h
    by_contra h'
    linarith [this.2 (lt_of_le_of_ne h1 h')]
  · intro h
    by_contra h'
    linarith [this.1 (lt_of_le_of_ne h3 h')]

/-- The rim of the cap chart is the rim of the top face. -/
theorem chartRim_capChart :
    chartRim (capChart.trans PLHomeo.scaleThree.symm) = FCT.Geometry.prism {1} (diskBoundary 2) := by
  rw [← prism_one_closedDisk_inter_capDomain]
  ext x
  constructor
  · rintro ⟨hx, h⟩
    change (1 / 3 : ℝ) • capMap x ∈ diskBoundary 2 at h
    rw [diskBoundary, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num)] at h
    have h0 := (norm_capMap_eq_three_iff hx).1 (by linarith)
    refine ⟨⟨h0, ?_⟩, hx⟩
    have := mem_sphere_zero_iff_norm.1 hx.1
    rw [norm_eq_max_abs_tail] at this
    exact mem_closedBall_zero_iff.2 (this ▸ le_max_right _ _)
  · rintro ⟨hT, hx⟩
    refine ⟨hx, ?_⟩
    change (1 / 3 : ℝ) • capMap x ∈ diskBoundary 2
    rw [diskBoundary, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num), (norm_capMap_eq_three_iff hx).2 hT.1]
    norm_num

theorem capDomain_subset_diskBoundary : capDomain ⊆ diskBoundary 3 := fun _ h => h.1

/-- **The complement of a disk of the cube boundary is a disk with the same rim.** For every PL disk
`D` of the cube boundary there is a PL disk `D'` with `D ∪ D' = ∂cube` and `D ∩ D' = ∂D`, the rims
of the two charts being equal. -/
theorem exists_complement_disk {D : Set (Fin 3 → ℝ)} (d : PLHomeo D (closedDisk 2))
    (hD : D ⊆ diskBoundary 3) :
    ∃ (D' : Set (Fin 3 → ℝ)) (d' : PLHomeo D' (closedDisk 2)),
      chartRim d' = chartRim d ∧ D ∪ D' = diskBoundary 3 ∧ D ∩ D' = chartRim d := by
  obtain ⟨H, hH₁, hH₂⟩ := isStandardDisk d hD
  have eD : H.symm.imageSet (FCT.Geometry.prism {1} (closedDisk 2)) = D := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact (hH₁ ⟨x, hx⟩).1 h
    · intro h
      exact ⟨hD h, (hH₁ ⟨x, hD h⟩).2 h⟩
  have eR : H.symm.imageSet (FCT.Geometry.prism {1} (diskBoundary 2)) = chartRim d := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact (hH₂ ⟨x, hx⟩).1 h
    · intro h
      have hx := hD (chartRim_subset d h)
      exact ⟨hx, (hH₂ ⟨x, hx⟩).2 h⟩
  refine ⟨_, H.symm.transport capDomain_subset_diskBoundary
    (capChart.trans PLHomeo.scaleThree.symm), ?_, ?_, ?_⟩
  · rw [chartRim_transport, chartRim_capChart, eR]
  · rw [← eD, ← PLHomeo.imageSet_union, diskBoundary_three_eq_union, H.symm.imageSet_self]
  · calc D ∩ H.symm.imageSet capDomain
        = H.symm.imageSet (FCT.Geometry.prism {1} (closedDisk 2)) ∩ H.symm.imageSet capDomain := by
          rw [eD]
      _ = chartRim d := by
          rw [← PLHomeo.imageSet_inter, prism_one_closedDisk_inter_capDomain, eR]

/-! ### The cutting lemma -/

theorem hasDiskCut_of_lt_one {C : Set (Fin 3 → ℝ)} (φ : PLHomeo C (diskBoundary 2))
    (hC : C ⊆ diskBoundary 3) (h1 : ∀ x ∈ C, x 0 < 1) : HasDiskCut (diskBoundary 3) C := by
  obtain ⟨D, d, hD, hrim⟩ := exists_disk_of_lt_one φ hC h1
  obtain ⟨D', d', h₁, h₂, h₃⟩ := exists_complement_disk d hD
  exact ⟨D, D', d, d', hrim, h₁.trans hrim, h₂, h₃.trans hrim⟩

/-- **Cutting the cube boundary along a PL circle.** A PL circle `C` of the cube boundary missing
some point of it cuts it into two PL disks with rim `C`. -/
theorem hasDiskCut_diskBoundary {C : Set (Fin 3 → ℝ)} (φ : PLHomeo C (diskBoundary 2))
    (hC : C ⊆ diskBoundary 3) {q : Fin 3 → ℝ} (hq : q ∈ diskBoundary 3) (hqC : q ∉ C) :
    HasDiskCut (diskBoundary 3) C := by
  obtain ⟨L, hL⟩ := exists_neg_of_notMem (φ.isCompact (isCompact_sphere 0 1)) hq hqC
  refine HasDiskCut.of_imageSet L hC (hasDiskCut_of_lt_one ((L.restrictImage hC).symm.trans φ)
    (L.imageSet_subset C) fun y ⟨hy, hyC⟩ => ?_)
  have := hL _ hyC
  rw [Homeomorph.apply_symm_apply] at this
  linarith

/-- **Cutting a PL sphere along a PL circle** (planar Schoenflies on the sphere). Let `S ⊆ ℝ³` be
bi-PL homeomorphic to the cube boundary and `C ⊆ S` bi-PL homeomorphic to the square boundary,
missing some point of `S`. Then `S = D₁ ∪ D₂` for two PL disks with `D₁ ∩ D₂ = C`, the rims of
both charts being `C`. -/
theorem PLHomeo.hasDiskCut {S C : Set (Fin 3 → ℝ)} (R : PLHomeo S (diskBoundary 3))
    (φ : PLHomeo C (diskBoundary 2)) (hCS : C ⊆ S) {q : Fin 3 → ℝ} (hq : q ∈ S) (hqC : q ∉ C) :
    HasDiskCut S C :=
  HasDiskCut.of_imageSet R hCS (hasDiskCut_diskBoundary ((R.restrictImage hCS).symm.trans φ)
    (R.imageSet_subset C) (R.homeo ⟨q, hq⟩).2 fun h => hqC ((R.mem_imageSet C ⟨q, hq⟩).1 h))

/-! ### Two disks with a common rim form a sphere -/

/-- **Two PL disks meeting exactly in their common rim form a PL sphere.** -/
theorem exists_plHomeo_union {D₁ D₂ : Set (Fin 3 → ℝ)} (d₁ : PLHomeo D₁ (closedDisk 2))
    (d₂ : PLHomeo D₂ (closedDisk 2)) (hrim : chartRim d₁ = chartRim d₂)
    (hI : D₁ ∩ D₂ = chartRim d₁) : Nonempty (PLHomeo (D₁ ∪ D₂) (diskBoundary 3)) := by
  let ρ : PLHomeo (diskBoundary 2) (diskBoundary 2) :=
    d₁.rimChart.symm.trans ((PLHomeo.ofEq hrim).trans d₂.rimChart)
  obtain ⟨Φ, -, hΦρ⟩ := (isPLBallFilling_closedDisk 2).exists_extend ρ
  let HK : PLHomeo D₁ capDomain := ((d₁.trans Φ).trans PLHomeo.scaleThree).trans capChart.symm
  have hHK : ∀ x : D₁, (HK.homeo x : Fin 3 → ℝ) =
      capInv ((3 : ℝ) • (Φ.homeo (d₁.homeo x) : Fin 2 → ℝ)) := fun _ => rfl
  let HD : PLHomeo D₂ (FCT.Geometry.prism {1} (closedDisk 2)) :=
    d₂.trans (PLHomeo.levelPrism 1 (closedDisk 2)).symm
  have hHD : ∀ x : D₂, (HD.homeo x : Fin 3 → ℝ) = Fin.cons 1 (d₂.homeo x : Fin 2 → ℝ) :=
    fun _ => rfl
  have hB₁ : IsPolyhedralSet D₁ :=
    (d₁.symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
      (isCompact_closedDisk 2)).1
  have hB₂ : IsPolyhedralSet D₂ :=
    (d₂.symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
      (isCompact_closedDisk 2)).1
  have hag : ∀ x (h₁ : x ∈ D₂) (h₂ : x ∈ D₁),
      (HD.homeo ⟨x, h₁⟩ : Fin 3 → ℝ) = HK.homeo ⟨x, h₂⟩ := fun x h₁ h₂ => by
    have hxr : x ∈ chartRim d₁ := hI ▸ ⟨h₂, h₁⟩
    have hu : (d₁.homeo ⟨x, h₂⟩ : Fin 2 → ℝ) ∈ diskBoundary 2 := (mem_chartRim_iff d₁ _).1 hxr
    rw [hHD, hHK]
    have e₁ : (Φ.homeo (d₁.homeo ⟨x, h₂⟩) : Fin 2 → ℝ) = ρ.homeo ⟨_, hu⟩ := hΦρ ⟨_, hu⟩
    have e₂ : (ρ.homeo ⟨_, hu⟩ : Fin 2 → ℝ) = d₂.homeo ⟨x, h₁⟩ := by
      have hs : (d₁.rimChart.homeo.symm ⟨_, hu⟩ : Fin 3 → ℝ) = x := by
        change ((d₁.homeo.symm ⟨(d₁.homeo ⟨x, h₂⟩ : Fin 2 → ℝ), _⟩ : D₁) : Fin 3 → ℝ) = x
        rw [Subtype.coe_eta, Homeomorph.symm_apply_apply]
      change (d₂.homeo ⟨(d₁.rimChart.homeo.symm ⟨_, hu⟩ : Fin 3 → ℝ), _⟩ : Fin 2 → ℝ) = _
      congr 2
      exact Subtype.ext hs
    rw [e₁, e₂]
    have hu₂ : (d₂.homeo ⟨x, h₁⟩ : Fin 2 → ℝ) ∈ diskBoundary 2 :=
      (mem_chartRim_iff d₂ _).1 (hrim ▸ hxr)
    rw [capInv_smul_three hu₂]
  have hYB : ∀ y (h₁ : y ∈ FCT.Geometry.prism {1} (closedDisk 2)), y ∈ capDomain →
      (HD.homeo.symm ⟨y, h₁⟩ : Fin 3 → ℝ) ∈ D₁ := fun y h₁ h₂ => by
    have hyR : y ∈ FCT.Geometry.prism {1} (diskBoundary 2) :=
      prism_one_closedDisk_inter_capDomain ▸ ⟨h₁, h₂⟩
    set p := HD.homeo.symm ⟨y, h₁⟩
    have h : Fin.tail (HD.homeo p : Fin 3 → ℝ) = Fin.tail y := by
      rw [HD.homeo.apply_symm_apply]
    rw [hHD, Fin.tail_cons] at h
    have hp : (p : Fin 3 → ℝ) ∈ chartRim d₂ := (mem_chartRim_iff d₂ p).2 (h ▸ hyR.2)
    exact chartRim_subset d₁ (hrim ▸ hp)
  let G := HD.glue HK hB₂ hB₁ isPolyhedralSet_topFace isPolyhedralSet_capDomain hag hYB
  exact ⟨((PLHomeo.ofEq (union_comm D₁ D₂)).trans G).trans
    (PLHomeo.ofEq diskBoundary_three_eq_union)⟩

/-- **Splitting a PL sphere along a spanning disk.** Let `S ⊆ ℝ³` be a PL sphere and `E` a PL disk
meeting `S` exactly in the rim `C` of its chart, with some point of `S` off `C`. Then
`S = D₁ ∪ D₂` with `D₁ ∩ D₂ = C`, both PL disks with rim `C`, and `D₁ ∪ E`, `D₂ ∪ E` are PL
spheres. This is the compression step of the height induction. -/
theorem PLHomeo.exists_split {S E : Set (Fin 3 → ℝ)} (R : PLHomeo S (diskBoundary 3))
    (e : PLHomeo E (closedDisk 2)) (hES : E ∩ S = chartRim e) {q : Fin 3 → ℝ} (hq : q ∈ S)
    (hqC : q ∉ chartRim e) :
    ∃ (D₁ D₂ : Set (Fin 3 → ℝ)) (d₁ : PLHomeo D₁ (closedDisk 2)) (d₂ : PLHomeo D₂ (closedDisk 2)),
      chartRim d₁ = chartRim e ∧ chartRim d₂ = chartRim e ∧ D₁ ∪ D₂ = S ∧ D₁ ∩ D₂ = chartRim e ∧
      Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧ Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) := by
  have hCS : chartRim e ⊆ S := hES ▸ inter_subset_right
  obtain ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hI⟩ := R.hasDiskCut e.rimChart hCS hq hqC
  have key : ∀ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)), D ⊆ S →
      chartRim d = chartRim e → D ∩ E = chartRim d := fun D d hDS hd => by
    rw [hd]
    refine Subset.antisymm (fun x ⟨hxD, hxE⟩ => hES ▸ ⟨hxE, hDS hxD⟩) fun x hx => ?_
    exact ⟨chartRim_subset d (hd ▸ hx), chartRim_subset e hx⟩
  refine ⟨D₁, D₂, d₁, d₂, h₁, h₂, hU, hI, exists_plHomeo_union d₁ e h₁ (key D₁ d₁ (hU ▸ subset_union_left) h₁),
    exists_plHomeo_union d₂ e h₂ (key D₂ d₂ (hU ▸ subset_union_right) h₂)⟩

end FCT.Geometry
