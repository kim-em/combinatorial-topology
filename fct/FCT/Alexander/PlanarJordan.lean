module

public import FCT.Alexander.Gluing
public import TauCeti.Analysis.Complex.PlaneSeparation.Inside

/-!
# Uniqueness of planar fillings (the Jordan curve theorem)

A PL circle of `ℝ²` bounds exactly one compact set with nonempty interior: Tau Ceti's Jordan
curve theorem in `ℂ` (`TauCeti.IsJordanCurve.filledHull_frontier_eq`,
`TauCeti.IsJordanCurve.eq_filledHull_sdiff_of_isOpen_of_isBounded`), moved to `Fin 2 → ℝ` by the
linear equivalence `planeEquiv`.

* `eq_of_frontier_eq_of_isJordanCurve`: two compact subsets of `ℝ²` with nonempty interiors and
  the same frontier, a Jordan curve, are equal.
* `isJordanCurve_diskBoundary_two`, `PLHomeo.isJordanCurve`: PL circles are Jordan curves.
* `PLHomeo.interior_nonempty`: a set with a chart onto the cube has nonempty interior (invariance of
  domain, `PLHomeo.coe_apply_mem_interior_iff`).
* **`IsPLBallFilling.eq_of_frontier_eq`**: a filling of a PL circle `C ⊆ ℝ²` is the only compact
  set with nonempty interior and frontier `C`.
* **`IsPLBallFilling.closure_eq_of_isOpen`**: a bounded open set of `ℝ²` with frontier `C` has the
  filling of `C` as its closure.

This identifies fillings found abstractly (`ballFilling_two`) with regions defined geometrically,
which is how the complement of a disk in the cube boundary is recognised as a disk in step 7 of
the native Alexander theorem (PLAN §5.2 W3, `FCT.Alexander.SphereDisk`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set TauCeti Bornology

namespace FCT.Geometry

/-- The plane `Fin 2 → ℝ` as `ℂ`. -/
noncomputable def planeEquiv : (Fin 2 → ℝ) ≃L[ℝ] ℂ :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).trans Complex.equivRealProdCLM.symm

/-- **Planar sets are determined by their Jordan frontier.** Two compact subsets of `ℝ²` with
nonempty interiors and the same frontier, a Jordan curve, are equal. -/
theorem eq_of_frontier_eq_of_isJordanCurve {D₁ D₂ : Set (Fin 2 → ℝ)}
    (hJ : IsJordanCurve (frontier D₁)) (h₁ : IsCompact D₁) (h₂ : IsCompact D₂)
    (hi₁ : (interior D₁).Nonempty) (hi₂ : (interior D₂).Nonempty)
    (h : frontier D₁ = frontier D₂) : D₁ = D₂ := by
  let e := planeEquiv.toHomeomorph
  have key : ∀ D : Set (Fin 2 → ℝ), IsJordanCurve (frontier D) → IsCompact D →
      (interior D).Nonempty → filledHull (e '' frontier D) = e '' D := fun D hJ hc hi => by
    have hJ' : IsJordanCurve (frontier (e '' D)) := by
      rw [← e.image_frontier]; exact hJ.image_homeomorph e
    rw [e.image_frontier]
    refine hJ'.filledHull_frontier_eq (hc.image e.continuous) ?_
    rw [← e.image_interior]
    exact hi.image _
  have e₁ := key D₁ hJ h₁ hi₁
  have e₂ := key D₂ (h ▸ hJ) h₂ hi₂
  rw [h] at e₁
  exact e.injective.image_injective (e₁.symm.trans e₂)

theorem zero_mem_interior_closedDisk (n : ℕ) : (0 : Fin n → ℝ) ∈ interior (closedDisk n) := by
  rw [closedDisk, interior_closedBall _ one_ne_zero]
  exact Metric.mem_ball_self one_pos

theorem isJordanCurve_diskBoundary_two : IsJordanCurve (diskBoundary 2) := by
  let e := planeEquiv.toHomeomorph
  have hc : Convex ℝ (e '' closedDisk 2) :=
    (convex_closedBall (0 : Fin 2 → ℝ) 1).linear_image (planeEquiv : (Fin 2 → ℝ) →ₗ[ℝ] ℂ)
  have hb : IsBounded (e '' closedDisk 2) := ((isCompact_closedDisk 2).image e.continuous).isBounded
  have hi : (interior (e '' closedDisk 2)).Nonempty := by
    rw [← e.image_interior]
    exact ⟨e 0, mem_image_of_mem _ (zero_mem_interior_closedDisk 2)⟩
  have := isJordanCurve_frontier_of_convex hc hi hb
  rw [← e.image_frontier, frontier_closedDisk] at this
  exact (isJordanCurve_image_homeomorph_iff e).1 this

/-- A set bi-PL homeomorphic to the square boundary is a Jordan curve. -/
theorem PLHomeo.isJordanCurve {m : ℕ} {C : Set (Fin m → ℝ)} (φ : PLHomeo C (diskBoundary 2)) :
    IsJordanCurve C :=
  isJordanCurve_diskBoundary_two.of_homeomorph φ.homeo.symm

/-- **Charts determine interiors** (invariance of domain). -/
theorem PLHomeo.coe_apply_mem_interior_iff {m : ℕ} {X Y : Set (Fin m → ℝ)} (χ : PLHomeo X Y)
    (x : X) : (χ.homeo x : Fin m → ℝ) ∈ interior Y ↔ (x : Fin m → ℝ) ∈ interior X :=
  Homeomorph.coe_apply_mem_interior_iff (E := Fin m → ℝ) (F := Fin m → ℝ) χ.homeo rfl x

/-- The centre of a chart lies in the interior. -/
theorem PLHomeo.symm_zero_mem_interior {n : ℕ} {B : Set (Fin n → ℝ)}
    (Φ : PLHomeo B (closedDisk n)) :
    (Φ.homeo.symm ⟨0, (Metric.mem_closedBall_self zero_le_one : (0 : Fin n → ℝ) ∈ closedDisk n)⟩ :
      Fin n → ℝ) ∈ interior B := by
  exact (Φ.symm.coe_apply_mem_interior_iff ⟨0, Metric.mem_closedBall_self zero_le_one⟩).2
    (zero_mem_interior_closedDisk n)

theorem PLHomeo.interior_nonempty {n : ℕ} {B : Set (Fin n → ℝ)} (Φ : PLHomeo B (closedDisk n)) :
    (interior B).Nonempty :=
  ⟨_, Φ.symm_zero_mem_interior⟩

theorem IsPLBallFilling.isCompact {n : ℕ} {S B : Set (Fin n → ℝ)} (h : IsPLBallFilling n S B) :
    IsCompact B :=
  h.2.choose.isCompact (isCompact_closedDisk n)

theorem IsPLBallFilling.interior_nonempty {n : ℕ} {S B : Set (Fin n → ℝ)}
    (h : IsPLBallFilling n S B) : (interior B).Nonempty :=
  h.2.choose.interior_nonempty

/-- **Uniqueness of planar fillings.** If `B` fills the PL circle `C ⊆ ℝ²`, every compact set with
nonempty interior and frontier `C` is `B`. -/
theorem IsPLBallFilling.eq_of_frontier_eq {C B B' : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 C B)
    (φ : PLHomeo C (diskBoundary 2)) (hc : IsCompact B') (hi : (interior B').Nonempty)
    (hfr : frontier B' = C) : B' = B :=
  eq_of_frontier_eq_of_isJordanCurve (hfr ▸ φ.isJordanCurve) hc h.isCompact hi
    h.interior_nonempty (hfr.trans h.frontier_eq.symm)

/-- **The closure of a planar region bounded by a PL circle is its filling.** If `B` fills the PL
circle `C ⊆ ℝ²` and `U` is a bounded open set with frontier `C`, then `closure U = B`. -/
theorem IsPLBallFilling.closure_eq_of_isOpen {C B U : Set (Fin 2 → ℝ)} (h : IsPLBallFilling 2 C B)
    (φ : PLHomeo C (diskBoundary 2)) (hU : IsOpen U) (hUb : IsBounded U)
    (hfr : frontier U = C) : closure U = B := by
  let e := planeEquiv.toHomeomorph
  have hJ : IsJordanCurve (frontier (e '' U)) := by
    rw [← e.image_frontier, hfr]; exact φ.isJordanCurve.image_homeomorph e
  have hUo : IsOpen (e '' U) := e.isOpenMap U hU
  have hUb' : IsBounded (e '' U) := by
    obtain ⟨r, hr⟩ := hUb.subset_closedBall 0
    exact ((isCompact_closedBall (0 : Fin 2 → ℝ) r).image e.continuous).isBounded.subset
      (image_mono hr)
  have hin := hJ.eq_filledHull_sdiff_of_isOpen_of_isBounded hUo hUb'
  have hcl : closure (e '' U) = filledHull (e '' C) := by
    rw [hin, hJ.closure_filledHull_sdiff, ← e.image_frontier, hfr]
  have hB : filledHull (e '' C) = e '' B := by
    have hJB : IsJordanCurve (frontier (e '' B)) := by
      rw [← e.image_frontier, h.frontier_eq]; exact φ.isJordanCurve.image_homeomorph e
    rw [← h.frontier_eq, e.image_frontier]
    refine hJB.filledHull_frontier_eq (h.isCompact.image e.continuous) ?_
    rw [← e.image_interior]
    exact h.interior_nonempty.image _
  rw [← e.image_closure, hB] at hcl
  exact e.injective.image_injective hcl

end FCT.Geometry
