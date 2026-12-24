module

public import FCT.Alexander.CapChart
public import FCT.Alexander.PlanarDisk
public import FCT.Alexander.PlanarJordan
public import FCT.Alexander.PLCircle

/-!
# A disk of the cube boundary containing the upper half is standard

Step 7 of the native Alexander theorem (PLAN §5.2 W3) asks for a bi-PL self-map of the boundary
of the cube of `ℝ³` carrying a given PL disk `D` onto a face. This file proves it when `D`
contains the open upper half `{x 0 > 0}` of the cube boundary and its rim (the points sent to
the square boundary by a chart `d : D ≅ closedDisk 2`, `chartRim d`) lies in the lower half
(`exists_plHomeo_diskBoundary_of_upper_subset`). The self-map carries `D` exactly onto the top
face `{1} × closedDisk 2` and `chartRim d` exactly onto its rim `{1} × diskBoundary 2`.

The proof needs no annulus and no taper. The complement `K = (∂cube \ D) ∪ chartRim d` misses the
open top face, so the cap chart (`capChart`, `FCT.Alexander.CapChart`) carries it into the plane,
onto the closure of the bounded open set `U = capMap '' (∂cube \ D)`.

* **The frontier of `U` is the image `Γ` of the rim** (`frontier_capOutside`). A rim point is a
  frontier point of `D` seen in the plane, and an interior point of the chart is an interior
  point of the planar picture of `D`: both are invariance of domain
  (`PLHomeo.coe_apply_mem_frontier_iff`, `PLHomeo.coe_apply_mem_interior_iff`) for the planar
  homeomorphism `capMap ∘ d⁻¹` on the part of the chart below the top face.
* **`Γ` is a PL circle**, so it bounds a filling `G` (`ballFilling_two`), and by the Jordan curve
  theorem `closure U = G` (`IsPLBallFilling.closure_eq_of_isOpen`, `FCT.Alexander.PlanarJordan`).
  So `K` is a PL disk with rim `chartRim d`.
* **Gluing**: `D` goes onto the top face by its chart, `K` onto `capDomain` (the cube boundary
  without the open top face) by an extension over `G` of the boundary map forced on `Γ`
  (`IsPLBallFilling.exists_extend`), and the two agree on `chartRim d` (`PLHomeo.glue`).

The hypothesis is what a repositioning of a general disk will supply: a neighbourhood of a point
of the chart interior, spread over the upper half. That repositioning, and the passage from the
cube boundary to a filling (`IsPLBallFilling.exists_extend_mem_iff`), are the rest of step 7.

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric TauCeti

namespace FCT.Geometry

/-! ### Helpers -/

section Helpers

theorem capMap_injOn : InjOn capMap capDomain := fun x hx y hy h => by
  rw [← capInv_capMap hx, ← capInv_capMap hy, h]

theorem norm_capMap_le_two {x : Fin 3 → ℝ} (hx : x ∈ capDomain) (h : x 0 ≤ 0) :
    ‖capMap x‖ ≤ 2 := by
  rw [norm_capMap hx]
  rcases mem_capDomain_iff.1 hx with ⟨h0, ht⟩ | ⟨h0, ht⟩ <;> linarith

theorem capInv_lt_one {z : Fin 2 → ℝ} (hz : ‖z‖ < 3) : capInv z 0 < 1 := by
  have hc := capInv_mem (mem_closedBall_zero_iff.2 hz.le)
  rw [← norm_capMap_lt_three_iff hc, capMap_capInv]
  exact hz

/-- A point of the rim of the top face, in the cap chart: `capInv (3 • y) = (1, y)`. -/
theorem capInv_smul_three {y : Fin 2 → ℝ} (hy : y ∈ diskBoundary 2) :
    capInv ((3 : ℝ) • y) = Fin.cons 1 y := by
  have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 hy
  have hp : (Fin.cons 1 y : Fin 3 → ℝ) ∈ capDomain := by
    rw [mem_capDomain_iff]
    right
    simp [hy1]
  have := capMap_of_top (x := Fin.cons 1 y) (by simp) (by simp [hy1])
  rw [Fin.tail_cons] at this
  rw [← this, capInv_capMap hp]

theorem diskBoundary_three_eq_union :
    prism {1} (closedDisk 2) ∪ capDomain = diskBoundary 3 := by
  ext x
  simp only [mem_union, capDomain, mem_sdiff, diskBoundary, mem_sphere_zero_iff_norm, mem_prism,
    mem_singleton_iff, closedDisk, mem_closedBall_zero_iff, mem_ball_zero_iff,
    norm_eq_max_abs_tail x]
  constructor
  · rintro (⟨h0, ht⟩ | ⟨h, -⟩)
    · rw [h0, abs_one, max_eq_left ht]
    · exact h
  · intro h
    by_cases htop : x 0 = 1 ∧ ‖Fin.tail x‖ < 1
    · exact Or.inl ⟨htop.1, htop.2.le⟩
    · exact Or.inr ⟨h, htop⟩

/-- Scaling by `3`, from the unit square onto the square of radius `3`. -/
noncomputable def PLHomeo.scaleThree : PLHomeo (closedDisk 2) (closedBall (0 : Fin 2 → ℝ) 3) :=
  PLHomeo.ofIsPLOn (fun u => (3 : ℝ) • u) (fun z => (1 / 3 : ℝ) • z)
    (TauCeti.isPLOn_continuousAffineMap
      ((3 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).toContinuousAffineMap _)
    (TauCeti.isPLOn_continuousAffineMap
      ((1 / 3 : ℝ) • ContinuousLinearMap.id ℝ (Fin 2 → ℝ)).toContinuousAffineMap _)
    (fun u hu => by
      rw [closedDisk, mem_closedBall_zero_iff] at hu
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith)
    (fun z hz => by
      rw [mem_closedBall_zero_iff] at hz
      rw [closedDisk, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by norm_num)]
      linarith)
    (fun u _ => by rw [smul_smul]; norm_num)
    (fun z _ => by rw [smul_smul]; norm_num)

@[simp]
theorem PLHomeo.scaleThree_apply (u : closedDisk 2) :
    (PLHomeo.scaleThree.homeo u : Fin 2 → ℝ) = (3 : ℝ) • (u : Fin 2 → ℝ) := rfl

end Helpers

/-! ### The disk theorem -/

section Cap

variable {D : Set (Fin 3 → ℝ)}

/-- The rim of a chart `d : D ≅ closedDisk 2`: the points sent to the square boundary. -/
def chartRim (d : PLHomeo D (closedDisk 2)) : Set (Fin 3 → ℝ) :=
  {x | ∃ h : x ∈ D, (d.homeo ⟨x, h⟩ : Fin 2 → ℝ) ∈ diskBoundary 2}

theorem chartRim_subset (d : PLHomeo D (closedDisk 2)) : chartRim d ⊆ D := fun _ ⟨h, _⟩ => h

/-- **The planar picture of a disk below the top face.** For a disk `D` of the cube boundary with
chart `d`, the cap chart carries the part of `D` below the top face onto a planar set `Y` whose
frontier contains the rim and whose interior contains the chart interior (invariance of domain
for the planar homeomorphism `capMap ∘ d⁻¹`). -/
theorem capMap_mem_frontier_interior_image (d : PLHomeo D (closedDisk 2))
    (hD : D ⊆ diskBoundary 3) :
    (∀ x ∈ chartRim d, x 0 < 1 → capMap x ∈ frontier (capMap '' (D ∩ {x | x 0 < 1}))) ∧
      ∀ x ∈ D, x 0 < 1 → x ∉ chartRim d → capMap x ∈ interior (capMap '' (D ∩ {x | x 0 < 1})) := by
  obtain ⟨⟨f, hf, hfd⟩, ⟨g, hg, hgd⟩⟩ := d.isPLEquiv
  have hgD : ∀ u ∈ closedDisk 2, g u ∈ D := fun u hu => by
    rw [hgd ⟨u, hu⟩]; exact Subtype.prop _
  have hfm : ∀ x ∈ D, f x ∈ closedDisk 2 := fun x hx => by
    rw [hfd ⟨x, hx⟩]; exact Subtype.prop _
  have hgf : ∀ x ∈ D, g (f x) = x := fun x hx => by
    rw [hfd ⟨x, hx⟩, hgd, Homeomorph.symm_apply_apply]
  have hfg : ∀ u ∈ closedDisk 2, f (g u) = u := fun u hu => by
    rw [hgd ⟨u, hu⟩, hfd, Homeomorph.apply_symm_apply]
  have hrim_iff : ∀ x (hx : x ∈ D), x ∈ chartRim d ↔ f x ∈ diskBoundary 2 := fun x hx => by
    rw [hfd ⟨x, hx⟩]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
  set X : Set (Fin 2 → ℝ) := {u | u ∈ closedDisk 2 ∧ g u 0 < 1} with hXdef
  set Y : Set (Fin 2 → ℝ) := capMap '' (D ∩ {x | x 0 < 1}) with hYdef
  have hgc : ∀ u ∈ X, g u ∈ capDomain := fun u hu => mem_capDomain_of_lt (hD (hgD u hu.1)) hu.2
  let θ : PLHomeo X Y := PLHomeo.ofIsPLOn (capMap ∘ g) (f ∘ capInv)
    ((isPLOn_capMap univ).comp (hg.mono fun u hu => hu.1) fun _ _ => mem_univ _)
    (hf.comp (isPLOn_capInv Y) (by
      rintro _ ⟨x, hx, rfl⟩
      change capInv (capMap x) ∈ D
      rw [capInv_capMap (mem_capDomain_of_lt (hD hx.1) hx.2)]
      exact hx.1))
    (fun u hu => ⟨g u, ⟨hgD u hu.1, hu.2⟩, rfl⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      have hxc := mem_capDomain_of_lt (hD hx.1) hx.2
      refine ⟨?_, ?_⟩
      · change f (capInv (capMap x)) ∈ closedDisk 2
        rw [capInv_capMap hxc]; exact hfm x hx.1
      · change g (f (capInv (capMap x))) 0 < 1
        rw [capInv_capMap hxc, hgf x hx.1]; exact hx.2)
    (fun u hu => by
      change f (capInv (capMap (g u))) = u
      rw [capInv_capMap (hgc u hu), hfg u hu.1])
    (by
      rintro _ ⟨x, hx, rfl⟩
      change capMap (g (f (capInv (capMap x)))) = capMap x
      rw [capInv_capMap (mem_capDomain_of_lt (hD hx.1) hx.2), hgf x hx.1])
  have hθ : ∀ x (hx : x ∈ D) (h1 : x 0 < 1),
      (θ.homeo ⟨f x, hfm x hx, by rw [hgf x hx]; exact h1⟩ : Fin 2 → ℝ) = capMap x :=
    fun x hx _ => by
      change capMap (g (f x)) = capMap x
      rw [hgf x hx]
  -- rim points are frontier points of the picture
  have hfrY : ∀ x ∈ chartRim d, x 0 < 1 → capMap x ∈ frontier Y := fun x hxr h1 => by
    have hxD := chartRim_subset d hxr
    have hu := (hrim_iff x hxD).1 hxr
    rw [← hθ x hxD h1, θ.coe_apply_mem_frontier_iff]
    refine ⟨subset_closure ⟨hfm x hxD, by rw [hgf x hxD]; exact h1⟩, fun hi => ?_⟩
    have := interior_mono (show X ⊆ closedBall (0 : Fin 2 → ℝ) 1 from fun u hu => hu.1) hi
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at this
    exact this.ne (mem_sphere_zero_iff_norm.1 hu)
  -- chart interior points are interior points of the picture
  have hintY : ∀ x ∈ D, x 0 < 1 → x ∉ chartRim d → capMap x ∈ interior Y := fun x hxD h1 hxr => by
    rw [← hθ x hxD h1, θ.coe_apply_mem_interior_iff]
    have hub : f x ∈ ball (0 : Fin 2 → ℝ) 1 := by
      have h := hfm x hxD
      rw [closedDisk, mem_closedBall_zero_iff] at h
      rw [mem_ball_zero_iff]
      refine lt_of_le_of_ne h fun h' => hxr ((hrim_iff x hxD).2 ?_)
      exact mem_sphere_zero_iff_norm.2 h'
    have hcont : ContinuousOn (fun u => g u 0) (ball (0 : Fin 2 → ℝ) 1) :=
      (continuous_apply 0).comp_continuousOn (hg.continuousOn.mono ball_subset_closedBall)
    have hV := hcont.isOpen_inter_preimage isOpen_ball (isOpen_Iio (a := (1 : ℝ)))
    refine interior_maximal (s := X) (t := ball 0 1 ∩ (fun u => g u 0) ⁻¹' Iio 1)
      (fun u hu => ⟨ball_subset_closedBall hu.1, hu.2⟩) hV ⟨hub, ?_⟩
    change g (f x) 0 < 1
    rw [hgf x hxD]; exact h1
  exact ⟨hfrY, hintY⟩

/-- **A disk of the cube boundary containing the upper half is standard.** Let `D` be a subset of
the cube boundary with a bi-PL chart `d : D ≅ closedDisk 2`, containing every point of the cube
boundary with positive height, with the rim of `d` at nonpositive height. Then a bi-PL self-map of
the cube boundary carries `D` exactly onto the top face and the rim exactly onto the rim of the
top face. -/
theorem exists_plHomeo_diskBoundary_of_upper_subset (d : PLHomeo D (closedDisk 2))
    (hD : D ⊆ diskBoundary 3) (hup : ∀ x ∈ diskBoundary 3, 0 < x 0 → x ∈ D)
    (hrim : ∀ x ∈ chartRim d, x 0 ≤ 0) :
    ∃ H : PLHomeo (diskBoundary 3) (diskBoundary 3),
      (∀ x : diskBoundary 3,
        (H.homeo x : Fin 3 → ℝ) ∈ prism {1} (closedDisk 2) ↔ (x : Fin 3 → ℝ) ∈ D) ∧
      ∀ x : diskBoundary 3,
        (H.homeo x : Fin 3 → ℝ) ∈ prism {1} (diskBoundary 2) ↔ (x : Fin 3 → ℝ) ∈ chartRim d := by
  obtain ⟨⟨f, hf, hfd⟩, ⟨g, hg, hgd⟩⟩ := d.isPLEquiv
  -- the formulas of the chart
  have hgD : ∀ u ∈ closedDisk 2, g u ∈ D := fun u hu => by
    rw [hgd ⟨u, hu⟩]; exact Subtype.prop _
  have hfm : ∀ x ∈ D, f x ∈ closedDisk 2 := fun x hx => by
    rw [hfd ⟨x, hx⟩]; exact Subtype.prop _
  have hgf : ∀ x ∈ D, g (f x) = x := fun x hx => by
    rw [hfd ⟨x, hx⟩, hgd, Homeomorph.symm_apply_apply]
  have hfg : ∀ u ∈ closedDisk 2, f (g u) = u := fun u hu => by
    rw [hgd ⟨u, hu⟩, hfd, Homeomorph.apply_symm_apply]
  have hrim_iff : ∀ x (hx : x ∈ D), x ∈ chartRim d ↔ f x ∈ diskBoundary 2 := fun x hx => by
    rw [hfd ⟨x, hx⟩]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hx, h⟩⟩
  have hDc : IsCompact D := d.isCompact (isCompact_closedDisk 2)
  have hout : ∀ x ∈ diskBoundary 3, x ∉ D → x 0 ≤ 0 := fun x hx hxD =>
    not_lt.1 fun h => hxD (hup x hx h)
  have hrimD := chartRim_subset d
  have hrimc : ∀ x ∈ chartRim d, x ∈ capDomain := fun x hx =>
    mem_capDomain_of_lt (hD (hrimD hx)) (by linarith [hrim x hx])
  have houtc : ∀ x ∈ diskBoundary 3, x ∉ D → x ∈ capDomain := fun x hx hxD =>
    mem_capDomain_of_lt hx (by linarith [hout x hx hxD])
  -- the planar picture of the outside of `D`
  set U := capMap '' (diskBoundary 3 \ D) with hUdef
  set Γ := capMap '' chartRim d with hΓdef
  have hU_eq : U = ball 0 3 ∩ capInv ⁻¹' Dᶜ := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩
      have hxc := houtc x hx hxD
      refine ⟨mem_ball_zero_iff.2 ((norm_capMap_le_two hxc (hout x hx hxD)).trans_lt
        (by norm_num)), ?_⟩
      change capInv (capMap x) ∉ D
      rw [capInv_capMap hxc]
      exact hxD
    · rintro ⟨hz, hzD⟩
      exact ⟨capInv z, ⟨(capInv_mem (ball_subset_closedBall hz)).1, hzD⟩, capMap_capInv z⟩
  have hUo : IsOpen U := by
    rw [hU_eq]
    exact isOpen_ball.inter (continuousOn_univ.1 (isPLOn_capInv univ).continuousOn |>.isOpen_preimage
      _ hDc.isClosed.isOpen_compl)
  have hU2 : U ⊆ closedBall 0 2 := by
    rintro _ ⟨x, ⟨hx, hxD⟩, rfl⟩
    exact mem_closedBall_zero_iff.2 (norm_capMap_le_two (houtc x hx hxD) (hout x hx hxD))
  have hUb : Bornology.IsBounded U := isBounded_closedBall.subset hU2
  -- the planar picture of `D` below the top face
  set Y : Set (Fin 2 → ℝ) := capMap '' (D ∩ {x | x 0 < 1}) with hYdef
  obtain ⟨hfrY', hintY⟩ := capMap_mem_frontier_interior_image d hD
  have hfrY : ∀ x ∈ chartRim d, capMap x ∈ frontier Y := fun x hxr =>
    hfrY' x hxr (by linarith [hrim x hxr])
  have hYU : Disjoint Y U := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', ⟨hx', hx'D⟩, he⟩
    exact hx'D (capMap_injOn (houtc x' hx' hx'D) (mem_capDomain_of_lt (hD hx.1) hx.2) he ▸ hx.1)
  -- **the frontier of `U` is `Γ`**
  have hfrU : frontier U = Γ := by
    rw [hUo.frontier_eq]
    ext z
    constructor
    · rintro ⟨hzc, hzU⟩
      have hz2 : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.1 (closure_minimal hU2 isClosed_closedBall hzc)
      have hxc : capInv z ∈ capDomain :=
        capInv_mem (mem_closedBall_zero_iff.2 (by linarith))
      have hzx : capMap (capInv z) = z := capMap_capInv z
      have hx1 : capInv z 0 < 1 := capInv_lt_one (by linarith)
      have hxD : capInv z ∈ D := by
        by_contra hxD
        exact hzU ⟨capInv z, ⟨hxc.1, hxD⟩, hzx⟩
      refine ⟨capInv z, ?_, hzx⟩
      by_contra hxr
      have hi := hintY _ hxD hx1 hxr
      rw [hzx] at hi
      obtain ⟨w, hwY, hwU⟩ := mem_closure_iff.1 hzc _ isOpen_interior hi
      exact Set.disjoint_left.1 hYU (interior_subset hwY) hwU
    · rintro ⟨x, hxr, rfl⟩
      have hxD := hrimD hxr
      have hxc := hrimc x hxr
      refine ⟨?_, ?_⟩
      · have hball : capMap x ∈ ball (0 : Fin 2 → ℝ) 3 :=
          mem_ball_zero_iff.2 ((norm_capMap_le_two hxc (hrim x hxr)).trans_lt (by norm_num))
        have h1 : capMap x ∈ closure Yᶜ := by
          have := hfrY x hxr
          rw [frontier_eq_closure_inter_closure] at this
          exact this.2
        refine closure_mono ?_ (isOpen_ball.inter_closure ⟨hball, h1⟩)
        rintro w ⟨hw, hwY⟩
        rw [hU_eq]
        refine ⟨hw, fun hD' => hwY ⟨capInv w, ⟨hD', capInv_lt_one (mem_ball_zero_iff.1 hw)⟩,
          capMap_capInv w⟩⟩
      · rintro ⟨x', ⟨hx', hx'D⟩, he⟩
        exact hx'D (capMap_injOn (houtc x' hx' hx'D) hxc he ▸ hxD)
  -- `Γ` is a PL circle
  have hΓD : ∀ z ∈ Γ, capInv z ∈ chartRim d := by
    rintro _ ⟨x, hx, rfl⟩
    rw [capInv_capMap (hrimc x hx)]; exact hx
  let γ : PLHomeo Γ (diskBoundary 2) := PLHomeo.ofIsPLOn (f ∘ capInv) (capMap ∘ g)
    (hf.comp (isPLOn_capInv Γ) fun z hz => hrimD (hΓD z hz))
    ((isPLOn_capMap univ).comp (hg.mono sphere_subset_closedBall) fun _ _ => mem_univ _)
    (fun z hz => (hrim_iff _ (hrimD (hΓD z hz))).1 (hΓD z hz))
    (fun w hw => by
      have hgw := hgD w (sphere_subset_closedBall hw)
      refine ⟨g w, (hrim_iff _ hgw).2 ?_, rfl⟩
      rw [hfg w (sphere_subset_closedBall hw)]; exact hw)
    (fun z hz => by
      change capMap (g (f (capInv z))) = z
      rw [hgf _ (hrimD (hΓD z hz)), capMap_capInv])
    (fun w hw => by
      have hgw := hgD w (sphere_subset_closedBall hw)
      have hr : g w ∈ chartRim d := (hrim_iff _ hgw).2 (by
        rw [hfg w (sphere_subset_closedBall hw)]; exact hw)
      change f (capInv (capMap (g w))) = w
      rw [capInv_capMap (hrimc _ hr), hfg w (sphere_subset_closedBall hw)])
  -- its filling is the closure of `U`
  obtain ⟨G, hG⟩ := ballFilling_two ⟨γ⟩
  have hclU : closure U = G := hG.closure_eq_of_isOpen γ hUo hUb hfrU
  -- the complement `K` of the open disk, carried onto `G`
  set K := (diskBoundary 3 \ D) ∪ chartRim d with hKdef
  have hKc : ∀ x ∈ K, x ∈ capDomain := by
    rintro x (⟨hx, hxD⟩ | hx)
    · exact houtc x hx hxD
    · exact hrimc x hx
  have hGK : G = capMap '' K := by
    rw [← hclU, closure_eq_self_union_frontier, hfrU, hKdef, image_union]
  let k : PLHomeo K G := PLHomeo.ofIsPLOn capMap capInv (isPLOn_capMap _) (isPLOn_capInv _)
    (fun x hx => hGK ▸ mem_image_of_mem _ hx)
    (fun z hz => by
      rw [hGK] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      rw [capInv_capMap (hKc x hx)]; exact hx)
    (fun x hx => capInv_capMap (hKc x hx)) (fun z _ => capMap_capInv z)
  obtain ⟨Φ, hΦb, hΦγ⟩ := hG.exists_extend γ
  let HK : PLHomeo K capDomain := ((k.trans Φ).trans PLHomeo.scaleThree).trans capChart.symm
  have hHK : ∀ x : K, (HK.homeo x : Fin 3 → ℝ) =
      capInv ((3 : ℝ) • (Φ.homeo ⟨capMap x, hGK ▸ mem_image_of_mem _ x.2⟩ : Fin 2 → ℝ)) :=
    fun _ => rfl
  let HD : PLHomeo D (prism {1} (closedDisk 2)) := d.trans (PLHomeo.levelPrism 1 (closedDisk 2)).symm
  have hHD : ∀ x : D, (HD.homeo x : Fin 3 → ℝ) = Fin.cons 1 (d.homeo x : Fin 2 → ℝ) := fun _ => rfl
  -- polyhedrality
  have hB₁ : IsPolyhedralSet D :=
    (d.symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
      (isCompact_closedDisk 2)).1
  have hB₂' := (k.trans Φ).symm.isPolyhedralSet (isConvexPolyhedron_closedDisk 2).isPolyhedralSet
    (isCompact_closedDisk 2)
  have hY₁ := (HD.isPolyhedralSet hB₁ hDc).1
  have hY₂ := (HK.isPolyhedralSet hB₂'.1 hB₂'.2).1
  -- agreement on the rim
  have hag : ∀ x (h₁ : x ∈ D) (h₂ : x ∈ K),
      (HD.homeo ⟨x, h₁⟩ : Fin 3 → ℝ) = HK.homeo ⟨x, h₂⟩ := fun x h₁ h₂ => by
    have hxr : x ∈ chartRim d := h₂.resolve_left fun h => h.2 h₁
    rw [hHD, hHK]
    have hxΓ : capMap x ∈ Γ := mem_image_of_mem _ hxr
    have := hΦγ ⟨capMap x, hxΓ⟩
    simp only at this
    rw [this]
    change Fin.cons 1 (d.homeo ⟨x, h₁⟩ : Fin 2 → ℝ) = capInv ((3 : ℝ) • f (capInv (capMap x)))
    rw [capInv_capMap (hrimc x hxr), hfd ⟨x, h₁⟩, capInv_smul_three hxr.2]
  have hYB : ∀ y (h₁ : y ∈ prism {1} (closedDisk 2)), y ∈ capDomain →
      (HD.homeo.symm ⟨y, h₁⟩ : Fin 3 → ℝ) ∈ K := fun y h₁ h₂ => by
    right
    have ht : Fin.tail y ∈ diskBoundary 2 := by
      rcases mem_capDomain_iff.1 h₂ with ⟨h0, -⟩ | ⟨-, ht⟩
      · have := h₁.1; rw [mem_singleton_iff] at this; linarith
      · exact mem_sphere_zero_iff_norm.2 ht
    set p := HD.homeo.symm ⟨y, h₁⟩
    have h : Fin.tail (HD.homeo p : Fin 3 → ℝ) = Fin.tail y := by
      rw [HD.homeo.apply_symm_apply]
    rw [hHD, Fin.tail_cons] at h
    refine ⟨p.2, ?_⟩
    change (d.homeo p : Fin 2 → ℝ) ∈ diskBoundary 2
    rw [h]
    exact ht
  let Hg := HD.glue HK hB₁ hB₂'.1 hY₁ hY₂ hag hYB
  have hDK : D ∪ K = diskBoundary 3 := by
    ext x
    constructor
    · rintro (h | ⟨h, -⟩ | h)
      · exact hD h
      · exact h
      · exact hD (hrimD h)
    · intro hx
      by_cases hxD : x ∈ D
      · exact Or.inl hxD
      · exact Or.inr (Or.inl ⟨hx, hxD⟩)
  let H : PLHomeo (diskBoundary 3) (diskBoundary 3) :=
    ((PLHomeo.ofEq hDK.symm).trans Hg).trans (PLHomeo.ofEq diskBoundary_three_eq_union)
  have hHout : ∀ x (hx : x ∈ diskBoundary 3), x ∉ D → (H.homeo ⟨x, hx⟩ : Fin 3 → ℝ) 0 < 1 :=
    fun x hx hxD => by
      have h₂ : x ∈ K := Or.inl ⟨hx, hxD⟩
      have e : (H.homeo ⟨x, hx⟩ : Fin 3 → ℝ) = HK.homeo ⟨x, h₂⟩ :=
        PLHomeo.glue_apply_right HD HK (hB₁ := hB₁) (hB₂ := hB₂'.1) (hY₁ := hY₁) (hY₂ := hY₂) (hag := hag) (hYB := hYB) h₂
      rw [e, hHK]
      refine capInv_lt_one ?_
      have hxU : capMap x ∉ Γ := by
        rw [← hfrU, hUo.frontier_eq]
        exact fun h => h.2 ⟨x, ⟨hx, hxD⟩, rfl⟩
      have hb := (hΦb ⟨capMap x, hGK ▸ mem_image_of_mem _ h₂⟩).not.2 hxU
      have hle : ‖(Φ.homeo ⟨capMap x, hGK ▸ mem_image_of_mem _ h₂⟩ : Fin 2 → ℝ)‖ ≤ 1 :=
        mem_closedBall_zero_iff.1 (Φ.homeo ⟨capMap x, hGK ▸ mem_image_of_mem _ h₂⟩).2
      replace hb : ‖(Φ.homeo ⟨capMap x, hGK ▸ mem_image_of_mem _ h₂⟩ : Fin 2 → ℝ)‖ ≠ 1 :=
        fun h => hb (mem_sphere_zero_iff_norm.2 h)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have := lt_of_le_of_ne hle hb
      linarith
  have hHin : ∀ x (hx : x ∈ diskBoundary 3) (hxD : x ∈ D),
      (H.homeo ⟨x, hx⟩ : Fin 3 → ℝ) = Fin.cons 1 (d.homeo ⟨x, hxD⟩ : Fin 2 → ℝ) :=
    fun x hx hxD => PLHomeo.glue_apply_left HD HK (hB₁ := hB₁) (hB₂ := hB₂'.1) (hY₁ := hY₁) (hY₂ := hY₂) (hag := hag) (hYB := hYB) hxD
  refine ⟨H, fun ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ => ?_⟩
  · by_cases hxD : x ∈ D
    · rw [hHin x hx hxD]
      exact ⟨fun _ => hxD, fun _ => levelMap_mem_prism rfl (d.homeo ⟨x, hxD⟩).2⟩
    · exact ⟨fun h => absurd (mem_singleton_iff.1 h.1) (hHout x hx hxD).ne, fun h => absurd h hxD⟩
  · by_cases hxD : x ∈ D
    · rw [hHin x hx hxD, mem_prism, Fin.cons_zero, Fin.tail_cons]
      exact ⟨fun h => ⟨hxD, h.2⟩, fun ⟨_, h⟩ => ⟨rfl, h⟩⟩
    · exact ⟨fun h => absurd (mem_singleton_iff.1 h.1) (hHout x hx hxD).ne,
        fun h => absurd (hrimD h) hxD⟩

end Cap

end FCT.Geometry
