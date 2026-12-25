module

public import FCT.Alexander.CapLift

/-!
# Disks in PL 2-spheres are standard

Step 7 of the native Alexander theorem (PLAN §5.2 W3): **every PL disk in the boundary of the
cube of `ℝ³` can be carried onto the top face by a bi-PL self-map of the cube boundary**
(`isStandardDisk`), the rim of its chart going onto the rim of the face. Hence for every filling
`(S, B)` and every PL disk `D ⊆ S` some filling chart of `B` carries `D` onto the top face
(`IsPLBallFilling.exists_chart_top`), and two fillings meeting exactly in a PL disk of their
boundaries glue to a filling (`IsPLBallFilling.union`), with no chart hypotheses: steps 6 and 7
together.

The proof brings the disk into the position of `exists_plHomeo_diskBoundary_of_upper_subset`
(`FCT.Alexander.SphereDisk`: the disk contains the open upper half and its rim lies in the lower
half) by three moves, each transported along the disk (`exists_transport`,
`IsStandardDisk.of_transport`):

* a flip, if needed, so that the centre of the chart lies below the top face;
* a planar knot map (`knotChart`) lifted to the cube boundary (`PLHomeo.capLift`), spreading a
  small square around the centre, inside the planar picture of the disk (invariance of domain,
  `capMap_mem_frontier_interior_image`), over the lower half;
* a flip exchanging the halves.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric TauCeti

namespace FCT.Geometry

variable {D : Set (Fin 3 → ℝ)}

/-- A PL disk `D` of the cube boundary, with chart `d`, is **standard** when a bi-PL self-map of
the cube boundary carries it exactly onto the top face and the rim of `d` exactly onto the rim of
the face. -/
def IsStandardDisk (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)) : Prop :=
  ∃ H : PLHomeo (diskBoundary 3) (diskBoundary 3),
    (∀ x : diskBoundary 3,
      (H.homeo x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2) ↔ (x : Fin 3 → ℝ) ∈ D) ∧
    ∀ x : diskBoundary 3,
      (H.homeo x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (diskBoundary 2) ↔
        (x : Fin 3 → ℝ) ∈ chartRim d

/-! ### Transport of disks -/

/-- **Transport of a disk.** The image of a PL disk `D ⊆ S` under a bi-PL map
`R : S ≅ diskBoundary 3` is a PL disk of the cube boundary, with the transported chart, whose rim
is the image of the rim. -/
theorem exists_transport {S : Set (Fin 3 → ℝ)} (R : PLHomeo S (diskBoundary 3))
    (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ S) :
    ∃ (D' : Set (Fin 3 → ℝ)) (d' : PLHomeo D' (closedDisk 2)), D' ⊆ diskBoundary 3 ∧
      (∀ x : S, (R.homeo x : Fin 3 → ℝ) ∈ D' ↔ (x : Fin 3 → ℝ) ∈ D) ∧
      ∀ x : S, (R.homeo x : Fin 3 → ℝ) ∈ chartRim d' ↔ (x : Fin 3 → ℝ) ∈ chartRim d := by
  obtain ⟨⟨rf, hrf, hrfR⟩, ⟨rg, hrg, hrgR⟩⟩ := R.isPLEquiv
  obtain ⟨⟨f, hf, hfd⟩, ⟨g, hg, hgd⟩⟩ := d.isPLEquiv
  have hrgrf : ∀ x ∈ S, rg (rf x) = x := fun x hx => by
    rw [hrfR ⟨x, hx⟩, hrgR, Homeomorph.symm_apply_apply]
  have hrfm : ∀ x ∈ S, rf x ∈ diskBoundary 3 := fun x hx => by
    rw [hrfR ⟨x, hx⟩]; exact Subtype.prop _
  have hgD : ∀ u ∈ closedDisk 2, g u ∈ D := fun u hu => by
    rw [hgd ⟨u, hu⟩]; exact Subtype.prop _
  have hfm : ∀ x ∈ D, f x ∈ closedDisk 2 := fun x hx => by
    rw [hfd ⟨x, hx⟩]; exact Subtype.prop _
  have hgf : ∀ x ∈ D, g (f x) = x := fun x hx => by
    rw [hfd ⟨x, hx⟩, hgd, Homeomorph.symm_apply_apply]
  have hfg : ∀ u ∈ closedDisk 2, f (g u) = u := fun u hu => by
    rw [hgd ⟨u, hu⟩, hfd, Homeomorph.apply_symm_apply]
  have hD' : rf '' D ⊆ diskBoundary 3 := by
    rintro _ ⟨x, hx, rfl⟩; exact hrfm x (hD hx)
  let d' : PLHomeo (rf '' D) (closedDisk 2) := PLHomeo.ofIsPLOn (f ∘ rg) (rf ∘ g)
    (hf.comp (hrg.mono hD') (by
      rintro _ ⟨x, hx, rfl⟩
      change rg (rf x) ∈ D
      rw [hrgrf x (hD hx)]; exact hx))
    (hrf.comp hg fun u hu => hD (hgD u hu))
    (by
      rintro _ ⟨x, hx, rfl⟩
      change f (rg (rf x)) ∈ closedDisk 2
      rw [hrgrf x (hD hx)]; exact hfm x hx)
    (fun u hu => ⟨g u, hgD u hu, rfl⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      change rf (g (f (rg (rf x)))) = rf x
      rw [hrgrf x (hD hx), hgf x hx])
    (fun u hu => by
      change f (rg (rf (g u))) = u
      rw [hrgrf _ (hD (hgD u hu)), hfg u hu])
  have hmem : ∀ x : S, (R.homeo x : Fin 3 → ℝ) ∈ rf '' D ↔ (x : Fin 3 → ℝ) ∈ D := fun x => by
    rw [← hrfR x]
    constructor
    · rintro ⟨y, hy, he⟩
      have := congrArg rg he
      rw [hrgrf y (hD hy), hrgrf x x.2] at this
      exact this ▸ hy
    · exact fun h => ⟨x, h, rfl⟩
  refine ⟨rf '' D, d', hD', hmem, fun x => ?_⟩
  constructor
  · rintro ⟨h, hr⟩
    have hx := (hmem x).1 h
    refine ⟨hx, ?_⟩
    change f (rg (R.homeo x : Fin 3 → ℝ)) ∈ diskBoundary 2 at hr
    rw [← hrfR x, hrgrf x x.2, hfd ⟨x, hx⟩] at hr
    exact hr
  · rintro ⟨hx, hr⟩
    refine ⟨(hmem x).2 hx, ?_⟩
    change f (rg (R.homeo x : Fin 3 → ℝ)) ∈ diskBoundary 2
    rw [← hrfR x, hrgrf x x.2, hfd ⟨x, hx⟩]
    exact hr

/-- Standardness is invariant under transport. -/
theorem IsStandardDisk.of_transport (R : PLHomeo (diskBoundary 3) (diskBoundary 3))
    (d : PLHomeo D (closedDisk 2)) {D' : Set (Fin 3 → ℝ)} {d' : PLHomeo D' (closedDisk 2)}
    (h₁ : ∀ x : diskBoundary 3, (R.homeo x : Fin 3 → ℝ) ∈ D' ↔ (x : Fin 3 → ℝ) ∈ D)
    (h₂ : ∀ x : diskBoundary 3,
      (R.homeo x : Fin 3 → ℝ) ∈ chartRim d' ↔ (x : Fin 3 → ℝ) ∈ chartRim d)
    (h : IsStandardDisk D' d') : IsStandardDisk D d := by
  obtain ⟨H, hH₁, hH₂⟩ := h
  exact ⟨R.trans H, fun x => (hH₁ (R.homeo x)).trans (h₁ x),
    fun x => (hH₂ (R.homeo x)).trans (h₂ x)⟩

/-! ### Repositioning -/

theorem pos_of_two_lt_norm_capMap {x : Fin 3 → ℝ} (hx : x ∈ capDomain) (h : 2 < ‖capMap x‖) :
    0 < x 0 :=
  not_le.1 fun h' => not_lt.2 (norm_capMap_le_two hx h') h

theorem flipChart_flipChart (x : diskBoundary 3) :
    (flipChart.homeo ⟨flipMap x, (flipChart.homeo x).2⟩ : Fin 3 → ℝ) = x :=
  flipMap_flipMap x

/-- A disk containing the closed lower half, with rim in the open upper half, is standard. -/
theorem isStandardDisk_of_lower_subset (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ diskBoundary 3)
    (hlow : ∀ x ∈ diskBoundary 3, x 0 ≤ 0 → x ∈ D) (hrim : ∀ x ∈ chartRim d, 0 < x 0) :
    IsStandardDisk D d := by
  obtain ⟨D', d', hD', h₁, h₂⟩ := exists_transport flipChart d hD
  refine IsStandardDisk.of_transport flipChart d h₁ h₂ ?_
  have hfb : ∀ x ∈ diskBoundary 3, flipMap x ∈ diskBoundary 3 := fun x hx =>
    (flipChart.homeo ⟨x, hx⟩).2
  refine exists_plHomeo_diskBoundary_of_upper_subset d' hD' (fun x hx h0 => ?_) fun x hx => ?_
  · have := (h₁ ⟨flipMap x, hfb x hx⟩).2 (hlow (flipMap x) (hfb x hx) (by rw [flipMap_apply_zero]; linarith))
    rwa [flipChart_flipChart ⟨x, hx⟩] at this
  · have hxb := hD' (chartRim_subset d' hx)
    have h := (h₂ ⟨flipMap x, hfb x hxb⟩)
    rw [flipChart_flipChart ⟨x, hxb⟩] at h
    have := hrim (flipMap x) (h.1 hx)
    rw [flipMap_apply_zero] at this
    linarith

/-- A disk with a chart interior point below the top face is standard. -/
theorem isStandardDisk_of_mem (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ diskBoundary 3)
    {q : Fin 3 → ℝ} (hqD : q ∈ D) (hq1 : q 0 < 1) (hqr : q ∉ chartRim d) :
    IsStandardDisk D d := by
  obtain ⟨hfrY, hintY⟩ := capMap_mem_frontier_interior_image d hD
  set Y := capMap '' (D ∩ {x | x 0 < 1}) with hY
  have hqc : q ∈ capDomain := mem_capDomain_of_lt (hD hqD) hq1
  have hp := hintY q hqD hq1 hqr
  have hp3 : ‖capMap q‖ < 3 := (norm_capMap_lt_three_iff hqc).2 hq1
  obtain ⟨ε, hε, hεY⟩ := Metric.isOpen_iff.1 isOpen_interior _ hp
  set δ := min (ε / 2) ((3 - ‖capMap q‖) / 2) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδp : ‖capMap q‖ + δ < 3 := by
    have := min_le_right (ε / 2) ((3 - ‖capMap q‖) / 2); linarith
  have hball : closedBall (capMap q) δ ⊆ interior Y := fun z hz =>
    hεY (lt_of_le_of_lt (mem_closedBall.1 hz) (lt_of_le_of_lt (min_le_left _ _) (by linarith)))
  let Ψ := knotChart hδ hδp
  have hΨ := knotChart_sphere_iff hδ hδp
  let L := Ψ.capLift hΨ
  obtain ⟨D', d', hD', h₁, h₂⟩ := exists_transport L d hD
  refine IsStandardDisk.of_transport L d h₁ h₂ (isStandardDisk_of_lower_subset d' hD'
    (fun x hx h0 => ?_) fun x hx => ?_)
  · -- the closed lower half is covered
    have hxc : x ∈ capDomain := mem_capDomain_of_lt hx (by linarith)
    have hz2 := norm_capMap_le_two hxc h0
    set w := knotSqInv (capMap q) δ (capMap x) with hw
    have hkw : knotSq (capMap q) δ w = capMap x := funext fun i =>
      knotMap_knotMap knotOK_two (knotOK_of_norm_add_lt hδ hδp i) _
    have hwB : w ∈ closedBall (capMap q) δ := by
      rw [← knotSq_mem_closedBall_two_iff hδ hδp, hkw, mem_closedBall_zero_iff]; exact hz2
    obtain ⟨y, ⟨hyD, hy1⟩, hyw⟩ := interior_subset (hball hwB)
    have hyc : y ∈ capDomain := mem_capDomain_of_lt (hD hyD) hy1
    have hLy : (L.homeo ⟨y, hD hyD⟩ : Fin 3 → ℝ) = x := by
      rw [PLHomeo.capLift_apply_of_mem Ψ hΨ hyc]
      change capInv (knotSq (capMap q) δ (capMap y)) = x
      rw [hyw, hkw, capInv_capMap hxc]
    have := (h₁ ⟨y, hD hyD⟩).2 hyD
    rwa [hLy] at this
  · -- the rim is in the open upper half
    have hxb := hD' (chartRim_subset d' hx)
    set y := L.homeo.symm ⟨x, hxb⟩ with hydef
    have hLy : L.homeo y = ⟨x, hxb⟩ := L.homeo.apply_symm_apply _
    have hyr : (y : Fin 3 → ℝ) ∈ chartRim d := by
      rw [← h₂ y, hLy]; exact hx
    have hy1 : (y : Fin 3 → ℝ) 0 ≤ 1 := by
      have := mem_sphere_zero_iff_norm.1 y.2
      rw [norm_eq_max_abs_tail] at this
      exact (le_abs_self _).trans (this ▸ le_max_left _ _)
    rcases lt_or_eq_of_le hy1 with hy1 | hy1
    · have hyc : (y : Fin 3 → ℝ) ∈ capDomain := mem_capDomain_of_lt y.2 hy1
      have hfr := hfrY _ hyr hy1
      have hnot : capMap y ∉ closedBall (capMap q) δ := fun h => hfr.2 (hball h)
      have hv : 2 < ‖knotSq (capMap q) δ (capMap y)‖ := by
        rw [← not_le, ← mem_closedBall_zero_iff, knotSq_mem_closedBall_two_iff hδ hδp]
        exact hnot
      have hx' : x = capInv (knotSq (capMap q) δ (capMap y)) := by
        have := congrArg Subtype.val hLy
        rw [PLHomeo.capLift_apply_of_mem Ψ hΨ hyc] at this
        exact this.symm
      have hvc : knotSq (capMap q) δ (capMap y) ∈ closedBall (0 : Fin 2 → ℝ) 3 :=
        (Ψ.homeo ⟨capMap y, capMap_mem hyc⟩).2
      rw [hx']
      refine pos_of_two_lt_norm_capMap (capInv_mem hvc) ?_
      rwa [capMap_capInv]
    · have hyT : (y : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2) := by
        refine ⟨hy1, ?_⟩
        have := mem_sphere_zero_iff_norm.1 y.2
        rw [norm_eq_max_abs_tail] at this
        exact mem_closedBall_zero_iff.2 (this ▸ le_max_right _ _)
      have := congrArg Subtype.val hLy
      rw [PLHomeo.capLift_apply_of_top Ψ hΨ hyT] at this
      have h1 : (x : Fin 3 → ℝ) 0 = 1 := by
        have e : (Ψ.capUpper.homeo ⟨y, hyT⟩ : Fin 3 → ℝ) = x := this
        rw [← e]; exact (Ψ.capUpper.homeo _).2.1
      rw [h1]; exact one_pos

/-- **Disks in the cube boundary are standard.** Every PL disk of the boundary of the cube of
`ℝ³` is carried onto the top face, and the rim of its chart onto the rim of the face, by a bi-PL
self-map of the cube boundary. -/
theorem isStandardDisk (d : PLHomeo D (closedDisk 2)) (hD : D ⊆ diskBoundary 3) :
    IsStandardDisk D d := by
  set q := (d.homeo.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩ : Fin 3 → ℝ) with hq
  have hqD : q ∈ D := Subtype.prop _
  have hqr : q ∉ chartRim d := by
    rintro ⟨h, hr⟩
    rw [show (⟨q, h⟩ : D) = d.homeo.symm ⟨0, Metric.mem_closedBall_self zero_le_one⟩ from rfl,
      Homeomorph.apply_symm_apply] at hr
    simp [diskBoundary] at hr
  by_cases hq1 : q 0 < 1
  · exact isStandardDisk_of_mem d hD hqD hq1 hqr
  · obtain ⟨D', d', hD', h₁, h₂⟩ := exists_transport flipChart d hD
    refine IsStandardDisk.of_transport flipChart d h₁ h₂ ?_
    have hqb := hD hqD
    refine isStandardDisk_of_mem d' hD' ((h₁ ⟨q, hqb⟩).2 hqD) ?_ fun h => hqr ((h₂ ⟨q, hqb⟩).1 h)
    change flipMap q 0 < 1
    rw [flipMap_apply_zero]
    have := mem_sphere_zero_iff_norm.1 hqb
    rw [norm_eq_max_abs_tail] at this
    have h0 := (le_max_left |q 0| ‖Fin.tail q‖).trans this.le
    rw [abs_le] at h0
    linarith

/-! ### Fillings -/

/-- A filling has a boundary chart: the restriction of a filling chart. -/
theorem IsPLBallFilling.nonempty_plHomeo_diskBoundary {n : ℕ} {S B : Set (Fin n → ℝ)}
    (h : IsPLBallFilling n S B) : Nonempty (PLHomeo S (diskBoundary n)) := by
  have hSB := h.subset
  obtain ⟨-, F, hF⟩ := h
  obtain ⟨⟨f, hf, hfF⟩, ⟨g, hg, hgF⟩⟩ := F.isPLEquiv
  have hbd : diskBoundary n ⊆ closedDisk n := sphere_subset_closedBall
  have hgB : ∀ z ∈ closedDisk n, g z ∈ B := fun z hz => by
    rw [hgF ⟨z, hz⟩]; exact Subtype.prop _
  have hfg : ∀ z ∈ closedDisk n, f (g z) = z := fun z hz => by
    rw [hgF ⟨z, hz⟩, hfF, Homeomorph.apply_symm_apply]
  have hgf : ∀ x ∈ B, g (f x) = x := fun x hx => by
    rw [hfF ⟨x, hx⟩, hgF, Homeomorph.symm_apply_apply]
  refine ⟨PLHomeo.ofIsPLOn f g (hf.mono hSB) (hg.mono hbd) (fun x hx => ?_) (fun z hz => ?_)
    (fun x hx => hgf x (hSB hx)) (fun z hz => hfg z (hbd hz))⟩
  · rw [hfF ⟨x, hSB hx⟩]; exact (hF ⟨x, hSB hx⟩).2 hx
  · have := (hF ⟨g z, hgB z (hbd hz)⟩).1
    rw [← hfF ⟨g z, hgB z (hbd hz)⟩, hfg z (hbd hz)] at this
    exact this hz

theorem topFace_subset_diskBoundary :
    FCT.Geometry.prism {1} (closedDisk 2) ⊆ diskBoundary 3 :=
  diskBoundary_three_eq_union ▸ subset_union_left

/-- **Step 7: a disk in the boundary of a filling goes onto a face.** If `B` fills `S ⊆ ℝ³` and
`D ⊆ S` is a PL disk with chart `d`, some filling chart of `B` carries `S` exactly onto the cube
boundary, `D` exactly onto the top face and the rim of `d` exactly onto the rim of the face. -/
theorem IsPLBallFilling.exists_chart_top {S B : Set (Fin 3 → ℝ)} (h : IsPLBallFilling 3 S B)
    (d : PLHomeo D (closedDisk 2)) (hDS : D ⊆ S) :
    ∃ Φ : PLHomeo B (closedDisk 3),
      (∀ x : B, (Φ.homeo x : Fin 3 → ℝ) ∈ diskBoundary 3 ↔ (x : Fin 3 → ℝ) ∈ S) ∧
      (∀ x : B, (Φ.homeo x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (closedDisk 2) ↔
        (x : Fin 3 → ℝ) ∈ D) ∧
      ∀ x : B, (Φ.homeo x : Fin 3 → ℝ) ∈ FCT.Geometry.prism {1} (diskBoundary 2) ↔
        (x : Fin 3 → ℝ) ∈ chartRim d := by
  obtain ⟨ψ⟩ := h.nonempty_plHomeo_diskBoundary
  obtain ⟨D', d', hD', h₁, h₂⟩ := exists_transport ψ d hDS
  obtain ⟨H, hH₁, hH₂⟩ := isStandardDisk d' hD'
  obtain ⟨Φ, hΦS, hΦφ⟩ := h.exists_extend (ψ.trans H)
  have hval : ∀ x (hx : x ∈ S), (Φ.homeo ⟨x, h.subset hx⟩ : Fin 3 → ℝ) =
      H.homeo (ψ.homeo ⟨x, hx⟩) := fun x hx => hΦφ ⟨x, hx⟩
  have hrimT : FCT.Geometry.prism {1} (diskBoundary 2) ⊆ FCT.Geometry.prism {1} (closedDisk 2) :=
    fun y hy => ⟨hy.1, sphere_subset_closedBall hy.2⟩
  have key : ∀ (P : Set (Fin 3 → ℝ)) (Q : Set (Fin 3 → ℝ)), P ⊆ diskBoundary 3 → Q ⊆ S →
      (∀ x : S, (H.homeo (ψ.homeo x) : Fin 3 → ℝ) ∈ P ↔ (x : Fin 3 → ℝ) ∈ Q) →
      ∀ x : B, (Φ.homeo x : Fin 3 → ℝ) ∈ P ↔ (x : Fin 3 → ℝ) ∈ Q := by
    intro P Q hP hQ hPQ ⟨x, hxB⟩
    constructor
    · intro hx
      have hxS := (hΦS ⟨x, hxB⟩).1 (hP hx)
      rw [show (⟨x, hxB⟩ : B) = ⟨x, h.subset hxS⟩ from rfl, hval x hxS] at hx
      exact (hPQ ⟨x, hxS⟩).1 hx
    · intro hx
      rw [show (⟨x, hxB⟩ : B) = ⟨x, h.subset (hQ hx)⟩ from rfl, hval x (hQ hx)]
      exact (hPQ ⟨x, hQ hx⟩).2 hx
  refine ⟨Φ, hΦS, key _ _ topFace_subset_diskBoundary hDS fun x => (hH₁ _).trans (h₁ x),
    key _ _ (hrimT.trans topFace_subset_diskBoundary) ((chartRim_subset d).trans hDS)
      fun x => (hH₂ _).trans (h₂ x)⟩

/-- The flip of the cube, exchanging its top and bottom faces. -/
noncomputable def flipCube : PLHomeo (closedDisk 3) (closedDisk 3) :=
  PLHomeo.ofIsPLOn flipMap flipMap (TauCeti.isPLOn_continuousAffineMap flipMap.toContinuousAffineMap _)
    (TauCeti.isPLOn_continuousAffineMap flipMap.toContinuousAffineMap _)
    (fun x hx => by
      rw [closedDisk, mem_closedBall_zero_iff, norm_flipMap]; exact mem_closedBall_zero_iff.1 hx)
    (fun x hx => by
      rw [closedDisk, mem_closedBall_zero_iff, norm_flipMap]; exact mem_closedBall_zero_iff.1 hx)
    (fun x _ => flipMap_flipMap x) (fun x _ => flipMap_flipMap x)

theorem flipMap_mem_prism_iff {t : ℝ} {X : Set (Fin 2 → ℝ)} (x : Fin 3 → ℝ) :
    flipMap x ∈ FCT.Geometry.prism {-t} X ↔ x ∈ FCT.Geometry.prism {t} X := by
  rw [mem_prism, mem_prism, flipMap_apply_zero, tail_flipMap, mem_singleton_iff, mem_singleton_iff,
    neg_inj]

/-- **Gluing two fillings along a disk of their boundaries** (steps 6 and 7). If `B₁` fills
`S₁`, `B₂` fills `S₂`, and `B₁ ∩ B₂ = D` is a PL disk of `S₁ ∩ S₂` with chart `d`, then
`B₁ ∪ B₂` fills `(S₁ ∪ S₂) \ (D \ chartRim d)`: the two spheres with the open disk removed. -/
theorem IsPLBallFilling.union {S₁ S₂ B₁ B₂ : Set (Fin 3 → ℝ)} (h₁ : IsPLBallFilling 3 S₁ B₁)
    (h₂ : IsPLBallFilling 3 S₂ B₂) (d : PLHomeo D (closedDisk 2)) (hD₁ : D ⊆ S₁) (hD₂ : D ⊆ S₂)
    (hB : B₁ ∩ B₂ = D) :
    IsPLBallFilling 3 ((S₁ ∪ S₂) \ (D \ chartRim d)) (B₁ ∪ B₂) := by
  obtain ⟨Φ₁, -, hT₁, hR₁⟩ := h₁.exists_chart_top d hD₁
  obtain ⟨Φ₂, -, hT₂, -⟩ := h₂.exists_chart_top d hD₂
  have := PLHomeo.isPLBallFilling_union_of_face (n := 2) Φ₁ (Φ₂.trans flipCube) hT₁
    (fun x => by
      change flipMap (Φ₂.homeo x) ∈ FCT.Geometry.prism {-1} (closedDisk 2) ↔ _
      rw [flipMap_mem_prism_iff]
      exact hT₂ x) hR₁ hB
  rwa [h₁.frontier_eq, h₂.frontier_eq] at this

end FCT.Geometry
