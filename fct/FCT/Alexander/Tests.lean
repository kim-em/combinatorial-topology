module

public import FCT.Alexander.Ambient
public import FCT.Alexander.PseudoRadial
public import FCT.Alexander.StarMove
public import FCT.Alexander.Prism
public import FCT.Alexander.Ear
public import FCT.Alexander.MarkedArc
public import FCT.Alexander.PlanarDisk
public import FCT.Alexander.StandardDisk
public import FCT.Alexander.ConeNbhd
public import FCT.Alexander.Triangulation
public import FCT.Alexander.Measure
public import FCT.Alexander.Slice
public import FCT.Alexander.Innermost
public import FCT.Alexander.SliceStability
public import FCT.Alexander.Cancellation
public import FCT.Alexander.LocalCone
public import FCT.Alexander.LocalSide
public import FCT.Alexander.LocalCollar
public import FCT.Alexander.DiskCancel
public import FCT.Alexander.CompressionSide
public import FCT.Alexander.HeightInduction
public import FCT.Alexander.CapInduction
public import FCT.Alexander.ExtremalPiece
public import FCT.Alexander.Supply
public import FCT.Alexander.PetalCount
public import FCT.Alexander.ThinOffLevel
public import FCT.Alexander.SaddlePiece
public import FCT.Alexander.SaddleRelax
public import FCT.Alexander.CapPush

public import FCT.Alexander.RimStack

public import FCT.Alexander.RimStack
public import FCT.Alexander.SaddleRelax
public import FCT.Alexander.RimCap
public import FCT.Alexander.RimDisk

public import FCT.Alexander.RimStack
public import FCT.Alexander.CapSide
public import FCT.Alexander.ConeCapRelax

public import FCT.Alexander.CapCollar
public import FCT.Alexander.CapCollarDisk

public import FCT.Alexander.RimStack
public import FCT.Alexander.CapSide
public import FCT.Alexander.ConeCapRelax
public import FCT.Alexander.RimCap
public import FCT.Alexander.RimDisk
public import FCT.Alexander.CapCollar
public import FCT.Alexander.CapCollarDisk

/-!
# Checks for the ball filling: a tetrahedron and two cubes glued along a square

PLAN §5.2 W3 asks for the steps of the Alexander proof to be tested on a tetrahedron and on two
balls glued along a marked disk.

* **Tetrahedron.** `tetra = {x | -xᵢ ≤ 1, x₀ + x₁ + x₂ ≤ 1}`, the simplex with vertices
  `(3, -1, -1)`, `(-1, 3, -1)`, `(-1, -1, 3)`, `(-1, -1, -1)` around the origin, is a PL convex body
  (`isPLConvexBody_tetra`), so every bi-PL chart of its frontier onto the cube boundary extends to a
  filling (`tetra_isPLBallFilling`). Its vertices lie on the frontier and the origin does not.
* **Two balls glued along a marked disk.** The cubes `lowerCube = [-2, 0] × [-1, 1]²` and
  `upperCube = [0, 2] × [-1, 1]²` (translates of `closedDisk 3`) meet exactly in the square
  `seam = 0 × [-1, 1]²`, which lies in both frontiers. Their union is the box
  `[-2, 2] × [-1, 1]²`, whose frontier is the union of the two frontiers with the open square
  removed (`frontier_box`): this is the boundary bookkeeping of the planar disk gluing step. The
  box, image of the cube under a linear stretch, is filled unconditionally by coordinate transport
  (`box_isPLBallFilling`), as are both cubes.
* **Unconditional tetrahedron** (step 2). The simplex/cube comparison gives a chart of the
  tetrahedral sphere (`tetra_exists_plHomeo`), so the tetrahedron fills its frontier with no
  hypothesis (`tetra_isPLBallFilling'`), and the tetrahedral sphere satisfies the conclusion of
  `BallFilling 3`.
* **A triangle with a marked edge** (base case of step 5). The triangle `triangle` with vertices
  `(-1, -1)`, `(1, -1)`, `(0, 1)` has a filling chart carrying its bottom edge exactly onto the
  bottom face of the square (`triangle_marked_chart`), from the marked-face form of the
  simplex/cube comparison.
* **Gluing along the marked square** (steps 3–4). The cubes are prisms over the square
  `closedDisk 2` and the seam is the level `0` (`lowerCube_eq_prism`, `upperCube_eq_prism`,
  `seam_eq_prism`). For every bi-PL self-homeomorphism `h` of the square, the twisted chart
  `h.prism` of the upper cube is adjusted along the seam to agree with the identity chart of the
  lower cube, and the two charts paste to a bi-PL self-homeomorphism of the box which is the
  identity on the lower cube (`exists_glued_chart`); when `h` preserves the boundary of the square,
  the adjusted chart still carries the frontier of the upper cube onto itself
  (`exists_adjusted_chart_frontier`).
* **Ambient standardness.** The tetrahedron and the box are solid polytopes, so their frontiers
  are PL-standard (`tetra_isPLStandard`, `box_isPLStandard`); the tetrahedral sphere is filled
  inside the ball of radius `4` (`tetra_exists_filling_subset_ball`) and is a compact polyhedral
  set (`isPolyhedralSet_frontier_tetra`).
* **An ear move** (step 5). The star move of the square from its centre to the midpoint of the
  diagonal between `(-1, 0)` and `(0, 1)` is supported in the open square and carries the two radii
  to the two halves of the diagonal (`ear_move`).
* **A polygon with a reflex vertex** (step 5). The dart with vertex cycle `(0, 1)`, `(-2, 0)`,
  `(0, 2)`, `(2, 0)` (reflex at `(0, 1)`) has a clean ear at `(-2, 0)`; cutting it off leaves a
  triangle, so the dart is PL-standard and filled unconditionally (`dart_isPLStandard`,
  `dart_exists_isPLBallFilling`), by the ear induction's two moves.
* **PL circles** (step 5). Polygon extraction applied to the identity chart presents the square
  boundary as a simple polygon (`diskBoundary_two_exists_isSimplePolygon`); the image of the square
  boundary under any ambient bi-PL automorphism of the plane, for instance a star move, bounds a
  PL disk (`plAuto_image_diskBoundary_isPLStandard`, `plAuto_image_diskBoundary_exists_filling`,
  instances of `BallFilling 2`).
* **A marked arc** (relative step 5). The square has a filling chart carrying the arc
  `squareLoop '' [0, 4]` (right and top sides) exactly onto the right side
  (`square_marked_arc`); the top side `squareLoop '' [2, 4]`, an arc not starting at the base
  point, is carried onto the right side by a chart from `PLHomeo.exists_isPLBallFilling_of_arc`
  (`square_top_side_marked`).
* **Two cubes glued along the marked square** (step 6). The cubes `[-2, 0] × [-1, 1]²` and
  `[0, 2] × [-1, 1]²`, with charts onto the half cubes squeezing the first coordinate, and the
  second chart twisted by an arbitrary bi-PL self-homeomorphism of the square, glue to a filling of
  the union of their frontiers minus the open seam (`glued_cubes_isPLBallFilling`); with the
  untwisted charts this recovers `frontier_box` through invariance of domain
  (`frontier_lowerCube_union_upperCube`).
* **A planar disk in `ℝ³`** (input to steps 6–8). The square boundary placed in the level
  `x₀ = 5` bounds a disk in that level (`level_square_exists_disk`).
* **Gluing along an arbitrary disk** (steps 6–7). The seam, with the chart from its level, is a
  disk in both cube frontiers, so `IsPLBallFilling.union` glues the cubes with no chart hypotheses
  (`cubes_union_isPLBallFilling`); the top face of the standard cube is standard
  and the cap chart is the identity on the bottom face.
* **A cone neighbourhood** (step 8). The cone from `(1, 0, 0)` over the seam is a PL ball with
  boundary the seam and the cone over its rim (`seam_cone_isPLBallFilling`); coning off the seam
  of the lower cube gives a "house", the lower cube with a pyramid roof
  (`house_isPLBallFilling`).
* **A triangulated sphere** (step 9, first part). The cube boundary is the space of a finite
  complex with a linear height injective on its vertices.
* **Links and local sides** (collar plan, steps B and C). At the corner `(1, 1, 1)` of the cube, the
  trace of the cube boundary on every small cube about the corner is a PL circle and the boundary is
  the cone over it; the cube meets the small cube in a PL ball bounded by two PL disks meeting in
  the link.
* **Pyramid charts and small-disk cancellation** (collar plan, step D, single chart). At the corner
  of the cube there are pyramid charts of all small radii, and every PL disk of the cube boundary
  close enough to the corner along which a ball is attached can be cancelled.
* **Disk cancellation** (collar plan, step D, complete). A ball attached to the cube along any PL
  disk of its boundary can be cancelled.
-/

public noncomputable section

open Set Metric

namespace FCT.Geometry.AlexanderTests

/-! ### Coordinates in `ℝ³` -/

theorem mem_closedDisk_three (y : Fin 3 → ℝ) :
    y ∈ closedDisk 3 ↔ |y 0| ≤ 1 ∧ |y 1| ≤ 1 ∧ |y 2| ≤ 1 := by
  simp [closedDisk, pi_norm_le_iff_of_nonneg, Fin.forall_fin_succ, Real.norm_eq_abs]

theorem mem_diskBoundary_three (y : Fin 3 → ℝ) :
    y ∈ diskBoundary 3 ↔
      (|y 0| ≤ 1 ∧ |y 1| ≤ 1 ∧ |y 2| ≤ 1) ∧ ¬(|y 0| < 1 ∧ |y 1| < 1 ∧ |y 2| < 1) := by
  rw [← mem_closedDisk_three, diskBoundary, mem_sphere_zero_iff_norm, closedDisk,
    mem_closedBall_zero_iff]
  have : ‖y‖ < 1 ↔ |y 0| < 1 ∧ |y 1| < 1 ∧ |y 2| < 1 := by
    simp [pi_norm_lt_iff, Fin.forall_fin_succ, Real.norm_eq_abs]
  rw [← this]
  exact ⟨fun h => ⟨h.le, h.not_lt⟩, fun h => le_antisymm h.1 (not_lt.1 h.2)⟩

theorem mem_image_of_apply_eq {e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)} {x y : Fin 3 → ℝ} (h : e y = x)
    (X : Set (Fin 3 → ℝ)) : x ∈ e '' X ↔ y ∈ X := by
  rw [← h]
  exact e.toHomeomorph.injective.mem_set_image

theorem frontier_image (e : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ)) (X : Set (Fin 3 → ℝ)) :
    frontier (e '' X) = e '' frontier X :=
  (e.toHomeomorph.image_frontier X).symm

/-! ### A tetrahedron -/

/-- The `i`-th coordinate. -/
def pr (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- The four facet forms of the tetrahedron. -/
def tetraForm : Fin 4 → (Fin 3 → ℝ) →L[ℝ] ℝ := ![-pr 0, -pr 1, -pr 2, pr 0 + pr 1 + pr 2]

/-- The tetrahedron with vertices `(3, -1, -1)`, `(-1, 3, -1)`, `(-1, -1, 3)`, `(-1, -1, -1)`. -/
def tetra : Set (Fin 3 → ℝ) := {x | ∀ k, tetraForm k x ≤ 1}

theorem tetraForm_apply (x : Fin 3 → ℝ) :
    tetraForm 0 x = -x 0 ∧ tetraForm 1 x = -x 1 ∧ tetraForm 2 x = -x 2 ∧
      tetraForm 3 x = x 0 + x 1 + x 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [tetraForm, pr]

theorem mem_tetra (x : Fin 3 → ℝ) :
    x ∈ tetra ↔ -x 0 ≤ 1 ∧ -x 1 ≤ 1 ∧ -x 2 ≤ 1 ∧ x 0 + x 1 + x 2 ≤ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := tetraForm_apply x
  constructor
  · intro h
    exact ⟨h0 ▸ h 0, h1 ▸ h 1, h2 ▸ h 2, h3 ▸ h 3⟩
  · rintro ⟨a, b, c, d⟩ k
    fin_cases k
    · exact h0 ▸ a
    · exact h1 ▸ b
    · exact h2 ▸ c
    · exact h3 ▸ d

theorem tetra_subset_closedBall : tetra ⊆ closedBall 0 3 := by
  intro x hx
  obtain ⟨h0, h1, h2, h3⟩ := (mem_tetra x).1 hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> linarith

theorem isPLConvexBody_tetra : IsPLConvexBody tetra :=
  isPLConvexBody_setOf_forall_le_one tetraForm (isBounded_closedBall.subset tetra_subset_closedBall)

/-- Every bi-PL chart of the tetrahedral sphere onto the cube boundary extends to a filling. -/
theorem tetra_isPLBallFilling (φ : PLHomeo (frontier tetra) (diskBoundary 3)) :
    IsPLBallFilling 3 (frontier tetra) tetra :=
  isPLConvexBody_tetra.isPLBallFilling φ

theorem gauge_tetra (x : Fin 3 → ℝ) : gauge tetra x = polyGauge tetraForm x :=
  gauge_setOf_forall_le_one tetraForm x

/-- A vertex of the tetrahedron lies on its frontier. -/
theorem vertex_mem_frontier_tetra : (![3, -1, -1] : Fin 3 → ℝ) ∈ frontier tetra := by
  rw [← isPLConvexBody_tetra.gauge_eq_one_iff, gauge_tetra]
  obtain ⟨h0, h1, h2, h3⟩ := tetraForm_apply ![3, -1, -1]
  refine le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨zero_le_one, fun k => ?_⟩) ?_
  · fin_cases k
    · simp only [Fin.zero_eta] at h0 ⊢; rw [h0]; norm_num
    · simp only [Fin.mk_one] at h1 ⊢; rw [h1]; norm_num
    · change tetraForm 2 _ ≤ 1; rw [h2]; norm_num
    · change tetraForm 3 _ ≤ 1; rw [h3]; norm_num
  · have := le_polyGauge tetraForm ![3, -1, -1] 3
    rw [h3] at this
    norm_num at this
    exact this

/-- The origin is interior. -/
theorem zero_notMem_frontier_tetra : (0 : Fin 3 → ℝ) ∉ frontier tetra := by
  rw [← isPLConvexBody_tetra.gauge_eq_one_iff, gauge_zero]
  norm_num

/-! ### Two cubes glued along a square -/

/-- Translation by `t` in the first coordinate. -/
def shift (t : ℝ) : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
  ContinuousAffineEquiv.constVAdd ℝ (Fin 3 → ℝ) (t • Pi.single 0 1)

/-- Stretching the first coordinate by `2`. -/
def stretch : (Fin 3 → ℝ) ≃ᴬ[ℝ] (Fin 3 → ℝ) :=
  (LinearEquiv.piCongrRight fun i : Fin 3 =>
    LinearEquiv.smulOfNeZero ℝ ℝ (if i = 0 then 2 else 1) (by split_ifs <;> norm_num)
      ).toContinuousLinearEquiv.toContinuousAffineEquiv

theorem shift_apply (t : ℝ) (x : Fin 3 → ℝ) : shift t x = t • Pi.single 0 1 + x := by
  change (shift t).toAffineEquiv x = _
  rw [shift, ContinuousAffineEquiv.constVAdd_coe, AffineEquiv.constVAdd_apply, vadd_eq_add]

theorem stretch_apply (x : Fin 3 → ℝ) :
    stretch x = fun i => (if i = 0 then (2 : ℝ) else 1) • x i := by
  simp only [stretch, ContinuousLinearEquiv.coe_toContinuousAffineEquiv,
    LinearEquiv.coe_toContinuousLinearEquiv']
  rfl

/-- The cube `[-2, 0] × [-1, 1]²`. -/
def lowerCube : Set (Fin 3 → ℝ) := shift (-1) '' closedDisk 3

/-- The cube `[0, 2] × [-1, 1]²`. -/
def upperCube : Set (Fin 3 → ℝ) := shift 1 '' closedDisk 3

/-- The box `[-2, 2] × [-1, 1]²`. -/
def box : Set (Fin 3 → ℝ) := stretch '' closedDisk 3

/-- The marked square `0 × [-1, 1]²` along which the cubes are glued. -/
def seam : Set (Fin 3 → ℝ) := {x | x 0 = 0 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1}

/-- The open square `0 × (-1, 1)²`. -/
def openSeam : Set (Fin 3 → ℝ) := {x | x 0 = 0 ∧ |x 1| < 1 ∧ |x 2| < 1}

theorem shift_symm_point (t : ℝ) (x : Fin 3 → ℝ) : shift t (x - t • Pi.single 0 1) = x := by
  rw [shift_apply]; abel

theorem sub_single_apply (t : ℝ) (x : Fin 3 → ℝ) :
    (x - t • (Pi.single 0 1 : Fin 3 → ℝ)) 0 = x 0 - t ∧
      (x - t • (Pi.single 0 1 : Fin 3 → ℝ)) 1 = x 1 ∧
      (x - t • (Pi.single 0 1 : Fin 3 → ℝ)) 2 = x 2 := by
  simp

theorem mem_shift_closedDisk (t : ℝ) (x : Fin 3 → ℝ) :
    x ∈ shift t '' closedDisk 3 ↔ |x 0 - t| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
  obtain ⟨h0, h1, h2⟩ := sub_single_apply t x
  rw [mem_image_of_apply_eq (shift_symm_point t x), mem_closedDisk_three, h0, h1, h2]

theorem mem_frontier_shift_closedDisk (t : ℝ) (x : Fin 3 → ℝ) :
    x ∈ frontier (shift t '' closedDisk 3) ↔
      (|x 0 - t| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1) ∧ ¬(|x 0 - t| < 1 ∧ |x 1| < 1 ∧ |x 2| < 1) := by
  obtain ⟨h0, h1, h2⟩ := sub_single_apply t x
  rw [frontier_image, frontier_closedDisk, mem_image_of_apply_eq (shift_symm_point t x),
    mem_diskBoundary_three, h0, h1, h2]

theorem stretch_point (x : Fin 3 → ℝ) :
    stretch (fun i => (if i = 0 then (1 / 2 : ℝ) else 1) * x i) = x := by
  rw [stretch_apply]
  funext i
  split_ifs <;> simp [smul_eq_mul]

theorem mem_box (x : Fin 3 → ℝ) : x ∈ box ↔ |x 0| ≤ 2 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
  rw [box, mem_image_of_apply_eq (stretch_point x), mem_closedDisk_three]
  simp only [↓reduceIte, one_ne_zero, Fin.reduceEq, one_mul, one_div, abs_mul,
    abs_inv, abs_two]
  rw [inv_mul_le_iff₀ two_pos, mul_one]

theorem mem_frontier_box (x : Fin 3 → ℝ) :
    x ∈ frontier box ↔
      (|x 0| ≤ 2 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1) ∧ ¬(|x 0| < 2 ∧ |x 1| < 1 ∧ |x 2| < 1) := by
  rw [box, frontier_image, frontier_closedDisk, mem_image_of_apply_eq (stretch_point x),
    mem_diskBoundary_three]
  simp only [↓reduceIte, one_ne_zero, Fin.reduceEq, one_mul, one_div, abs_mul,
    abs_inv, abs_two]
  rw [inv_mul_le_iff₀ two_pos, mul_one, inv_mul_lt_iff₀ two_pos, mul_one]

/-- The two cubes make up the box. -/
theorem lowerCube_union_upperCube : lowerCube ∪ upperCube = box := by
  ext x
  rw [mem_union, lowerCube, upperCube, mem_shift_closedDisk, mem_shift_closedDisk, mem_box]
  simp only [sub_neg_eq_add, abs_le]
  constructor
  · rintro (⟨⟨h1, h2⟩, hb, hc⟩ | ⟨⟨h1, h2⟩, hb, hc⟩)
    · exact ⟨⟨by linarith, by linarith⟩, hb, hc⟩
    · exact ⟨⟨by linarith, by linarith⟩, hb, hc⟩
  · rintro ⟨⟨h1, h2⟩, hb, hc⟩
    rcases le_or_gt (x 0) 0 with h | h
    · exact Or.inl ⟨⟨by linarith, by linarith⟩, hb, hc⟩
    · exact Or.inr ⟨⟨by linarith, by linarith⟩, hb, hc⟩

/-- The two cubes meet exactly in the marked square. -/
theorem lowerCube_inter_upperCube : lowerCube ∩ upperCube = seam := by
  ext x
  rw [mem_inter_iff, lowerCube, upperCube, mem_shift_closedDisk, mem_shift_closedDisk]
  simp only [seam, mem_ofPred_eq, sub_neg_eq_add]
  constructor
  · rintro ⟨⟨h1, hb, hc⟩, h2, -⟩
    rw [abs_le] at h1 h2
    exact ⟨by linarith [h1.1, h2.2], hb, hc⟩
  · rintro ⟨h0, hb, hc⟩
    rw [h0]
    exact ⟨⟨by norm_num, hb, hc⟩, by norm_num, hb, hc⟩

/-- The marked square lies on the boundary of both cubes. -/
theorem seam_subset_frontier : seam ⊆ frontier lowerCube ∩ frontier upperCube := by
  rintro x ⟨h0, hb, hc⟩
  refine ⟨?_, ?_⟩
  · rw [lowerCube, mem_frontier_shift_closedDisk, h0]
    exact ⟨⟨by norm_num, hb, hc⟩, fun h => by norm_num at h⟩
  · rw [upperCube, mem_frontier_shift_closedDisk, h0]
    exact ⟨⟨by norm_num, hb, hc⟩, fun h => by norm_num at h⟩

theorem frontier_box_aux (a b c : ℝ) :
    ((|a| ≤ 2 ∧ |b| ≤ 1 ∧ |c| ≤ 1) ∧ ¬(|a| < 2 ∧ |b| < 1 ∧ |c| < 1)) ↔
      ((((|a + 1| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1) ∧ ¬(|a + 1| < 1 ∧ |b| < 1 ∧ |c| < 1)) ∨
        ((|a - 1| ≤ 1 ∧ |b| ≤ 1 ∧ |c| ≤ 1) ∧ ¬(|a - 1| < 1 ∧ |b| < 1 ∧ |c| < 1))) ∧
        ¬(a = 0 ∧ |b| < 1 ∧ |c| < 1)) := by
  simp only [abs_le, abs_lt]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hb, hc⟩, hn⟩
    refine ⟨?_, fun ⟨h0, hb', hc'⟩ => hn ⟨⟨by linarith, by linarith⟩, hb', hc'⟩⟩
    rcases le_or_gt a 0 with ha | ha
    · exact Or.inl ⟨⟨⟨by linarith, by linarith⟩, hb, hc⟩, fun ⟨⟨h3, h4⟩, hb', hc'⟩ =>
        hn ⟨⟨by linarith, by linarith⟩, hb', hc'⟩⟩
    · exact Or.inr ⟨⟨⟨by linarith, by linarith⟩, hb, hc⟩, fun ⟨⟨h3, h4⟩, hb', hc'⟩ =>
        hn ⟨⟨by linarith, by linarith⟩, hb', hc'⟩⟩
  · rintro ⟨h | h, hs⟩
    · obtain ⟨⟨⟨h3, h4⟩, hb, hc⟩, hn⟩ := h
      refine ⟨⟨⟨by linarith, by linarith⟩, hb, hc⟩, fun ⟨⟨h5, h6⟩, hb', hc'⟩ => ?_⟩
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · exact hn ⟨⟨by linarith, by linarith⟩, hb', hc'⟩
      · exact hs ⟨rfl, hb', hc'⟩
      · linarith
    · obtain ⟨⟨⟨h3, h4⟩, hb, hc⟩, hn⟩ := h
      refine ⟨⟨⟨by linarith, by linarith⟩, hb, hc⟩, fun ⟨⟨h5, h6⟩, hb', hc'⟩ => ?_⟩
      rcases lt_trichotomy a 0 with ha | rfl | ha
      · linarith
      · exact hs ⟨rfl, hb', hc'⟩
      · exact hn ⟨⟨by linarith, by linarith⟩, hb', hc'⟩

/-- **Boundary of the glued ball.** The frontier of the box is the union of the frontiers of the
two cubes with the open marked square removed. -/
theorem frontier_box : frontier box = (frontier lowerCube ∪ frontier upperCube) \ openSeam := by
  ext x
  rw [mem_frontier_box, mem_sdiff, mem_union, lowerCube, upperCube, mem_frontier_shift_closedDisk,
    mem_frontier_shift_closedDisk, sub_neg_eq_add, frontier_box_aux]
  rfl

theorem openSeam_subset_seam : openSeam ⊆ seam := fun _ ⟨h0, hb, hc⟩ => ⟨h0, hb.le, hc.le⟩

/-- The glued ball is filled, by transport of the cube along the stretch. -/
theorem box_isPLBallFilling : IsPLBallFilling 3 (frontier box) box := by
  have h := (isPLBallFilling_closedDisk 3).image stretch
  have e := h.frontier_eq
  rw [← e] at h
  exact h

/-- Each cube is filled, by transport of the standard cube along a translation. -/
theorem shift_isPLBallFilling (t : ℝ) :
    IsPLBallFilling 3 (frontier (shift t '' closedDisk 3)) (shift t '' closedDisk 3) := by
  have h := (isPLBallFilling_closedDisk 3).image (shift t)
  have e := h.frontier_eq
  rw [← e] at h
  exact h

theorem lowerCube_isPLBallFilling : IsPLBallFilling 3 (frontier lowerCube) lowerCube :=
  shift_isPLBallFilling (-1)

theorem upperCube_isPLBallFilling : IsPLBallFilling 3 (frontier upperCube) upperCube :=
  shift_isPLBallFilling 1

/-! ### The tetrahedron, unconditionally -/

theorem tetra_exists_plHomeo : Nonempty (PLHomeo (frontier tetra) (diskBoundary 3)) :=
  ⟨(exists_plHomeo_frontier_diskBoundary (isBounded_closedBall.subset tetra_subset_closedBall)).choose⟩

/-- The tetrahedron fills its frontier, with no chart hypothesis. -/
theorem tetra_isPLBallFilling' : IsPLBallFilling 3 (frontier tetra) tetra :=
  isPLBallFilling_setOf_forall_le_one (isBounded_closedBall.subset tetra_subset_closedBall)

/-- The tetrahedral sphere satisfies the hypothesis and the conclusion of `BallFilling 3`. -/
theorem tetra_ballFilling :
    Nonempty (PLHomeo (frontier tetra) (diskBoundary 3)) ∧ ∃ B, IsPLBallFilling 3 (frontier tetra) B :=
  ⟨tetra_exists_plHomeo, tetra, tetra_isPLBallFilling'⟩

/-! ### The cubes as prisms over the square -/

theorem mem_closedDisk_two (y : Fin 2 → ℝ) : y ∈ closedDisk 2 ↔ |y 0| ≤ 1 ∧ |y 1| ≤ 1 := by
  simp [closedDisk, pi_norm_le_iff_of_nonneg, Fin.forall_fin_two, Real.norm_eq_abs]

theorem mem_prism_closedDisk_two (I : Set ℝ) (x : Fin 3 → ℝ) :
    x ∈ prism I (closedDisk 2) ↔ x 0 ∈ I ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1 := by
  rw [mem_prism, mem_closedDisk_two]
  rfl

theorem upperCube_eq_prism : upperCube = prism (Icc 0 2) (closedDisk 2) := by
  ext x
  rw [upperCube, mem_shift_closedDisk, mem_prism_closedDisk_two, abs_le, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hb⟩; exact ⟨⟨by linarith, by linarith⟩, hb⟩
  · rintro ⟨⟨h1, h2⟩, hb⟩; exact ⟨⟨by linarith, by linarith⟩, hb⟩

theorem lowerCube_eq_prism : lowerCube = prism (Icc (-2) 0) (closedDisk 2) := by
  ext x
  rw [lowerCube, mem_shift_closedDisk, mem_prism_closedDisk_two, sub_neg_eq_add, abs_le, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hb⟩; exact ⟨⟨by linarith, by linarith⟩, hb⟩
  · rintro ⟨⟨h1, h2⟩, hb⟩; exact ⟨⟨by linarith, by linarith⟩, hb⟩

theorem seam_eq_prism : seam = prism {0} (closedDisk 2) := by
  ext x
  rw [mem_prism_closedDisk_two, mem_singleton_iff]
  rfl

theorem isPolyhedralSet_prism_Icc (a b : ℝ) : IsPolyhedralSet (prism (Icc a b) (closedDisk 2)) :=
  ((isConvexPolyhedron_Icc a b).prism (isConvexPolyhedron_closedDisk 2)).isPolyhedralSet

/-! ### Gluing a twisted chart along the seam -/

/-- **Two charts glued along the marked square.** For every bi-PL self-homeomorphism `h` of the
square, the twisted chart `h.prism` of the upper cube, adjusted on the seam (step 4), pastes with
the identity chart of the lower cube (step 3) to a bi-PL self-homeomorphism of the box that is the
identity on the lower cube. -/
theorem exists_glued_chart (h : PLHomeo (closedDisk 2) (closedDisk 2)) :
    ∃ Φ : PLHomeo (prism (Icc (-2) 0) (closedDisk 2) ∪ prism (Icc 0 2) (closedDisk 2))
        (prism (Icc (-2) 0) (closedDisk 2) ∪ prism (Icc 0 2) (closedDisk 2)),
      ∀ x (hx : x ∈ prism (Icc (-2) 0) (closedDisk 2)), (Φ.homeo ⟨x, Or.inl hx⟩ : Fin 3 → ℝ) = x := by
  set L := prism (Icc (-2 : ℝ) 0) (closedDisk 2)
  set U := prism (Icc (0 : ℝ) 2) (closedDisk 2)
  set S := prism ({0} : Set ℝ) (closedDisk 2)
  have hSL : S ⊆ L := fun x hx => ⟨by rw [mem_singleton_iff.1 hx.1]; norm_num, hx.2⟩
  have hSU : S ⊆ U := fun x hx => ⟨by rw [mem_singleton_iff.1 hx.1]; norm_num, hx.2⟩
  have hLU : ∀ x, x ∈ L → x ∈ U → x ∈ S := fun x hL hU =>
    ⟨mem_singleton_iff.2 (le_antisymm hL.1.2 hU.1.1), hL.2⟩
  let χ₁ : PLHomeo L L := PLHomeo.refl L
  let χ₂ : PLHomeo U U := h.prism (Icc 0 2)
  have hD₁ : ∀ x : L, (χ₁.homeo x : Fin 3 → ℝ) ∈ S ↔ (x : Fin 3 → ℝ) ∈ S := fun _ => Iff.rfl
  have hD₂ : ∀ x : U, (χ₂.homeo x : Fin 3 → ℝ) ∈ S ↔ (x : Fin 3 → ℝ) ∈ S :=
    h.prism_mem_prism_iff (Icc 0 2) (fun y => iff_of_true (h.homeo y).2 y.2) {0}
  let χ₂' := χ₁.adjust χ₂ hD₁ hD₂ hSL hSU (by norm_num) (by norm_num)
  refine ⟨χ₁.glue χ₂' (isPolyhedralSet_prism_Icc _ _) (isPolyhedralSet_prism_Icc _ _)
    (isPolyhedralSet_prism_Icc _ _) (isPolyhedralSet_prism_Icc _ _) (fun x h₁ h₂ => ?_)
    (fun y h₁ h₂ => hSU (hLU y h₁ h₂)), fun x hx => PLHomeo.glue_apply_left _ _ hx⟩
  exact (χ₁.adjust_apply_of_mem χ₂ x h₁ h₂ (hLU x h₁ h₂)).symm

/-- **The adjusted chart keeps the boundary.** For a bi-PL self-homeomorphism `h` of the square
preserving its boundary, the twisted chart `h.prism` of the upper cube, adjusted on the seam to
agree with the identity chart of the lower cube, still carries the frontier of the upper cube
exactly onto itself. -/
theorem exists_adjusted_chart_frontier (h : PLHomeo (closedDisk 2) (closedDisk 2))
    (hfr : ∀ y, (h.homeo y : Fin 2 → ℝ) ∈ frontier (closedDisk 2) ↔
      (y : Fin 2 → ℝ) ∈ frontier (closedDisk 2)) :
    ∃ χ : PLHomeo (prism (Icc 0 2) (closedDisk 2)) (prism (Icc 0 2) (closedDisk 2)),
      (∀ x (hx : x ∈ prism (Icc 0 2) (closedDisk 2)), x 0 = 0 → (χ.homeo ⟨x, hx⟩ : Fin 3 → ℝ) = x) ∧
      ∀ x, (χ.homeo x : Fin 3 → ℝ) ∈ frontier (prism (Icc 0 2) (closedDisk 2)) ↔
        (x : Fin 3 → ℝ) ∈ frontier (prism (Icc 0 2) (closedDisk 2)) := by
  set L := prism (Icc (-2 : ℝ) 0) (closedDisk 2)
  set U := prism (Icc (0 : ℝ) 2) (closedDisk 2)
  set S := prism ({0} : Set ℝ) (closedDisk 2)
  have hSL : S ⊆ L := fun x hx => ⟨by rw [mem_singleton_iff.1 hx.1]; norm_num, hx.2⟩
  have hSU : S ⊆ U := fun x hx => ⟨by rw [mem_singleton_iff.1 hx.1]; norm_num, hx.2⟩
  let χ₁ : PLHomeo L L := PLHomeo.refl L
  let χ₂ : PLHomeo U U := h.prism (Icc 0 2)
  have hD₁ : ∀ x : L, (χ₁.homeo x : Fin 3 → ℝ) ∈ S ↔ (x : Fin 3 → ℝ) ∈ S := fun _ => Iff.rfl
  have hD₂ : ∀ x : U, (χ₂.homeo x : Fin 3 → ℝ) ∈ S ↔ (x : Fin 3 → ℝ) ∈ S :=
    h.prism_mem_prism_iff (Icc 0 2) (fun y => iff_of_true (h.homeo y).2 y.2) {0}
  have hcl : IsClosed (closedDisk 2) := isClosed_closedBall
  refine ⟨χ₁.adjust χ₂ hD₁ hD₂ hSL hSU (by norm_num) (by norm_num), fun x hx h0 => ?_,
    fun x => ?_⟩
  · have hxS : x ∈ S := ⟨mem_singleton_iff.2 h0, hx.2⟩
    exact χ₁.adjust_apply_of_mem χ₂ x (hSL hxS) hx hxS
  · rw [χ₁.adjust_mem_frontier_iff χ₂ isClosed_Icc hcl (E := prism {0} (frontier (closedDisk 2)))
      (fun _ => Iff.rfl) (h.prism_mem_prism_iff (Icc 0 2) hfr {0}) x]
    exact h.prism_mem_frontier_iff isClosed_Icc hcl hcl hfr x

/-! ### Ambient standardness -/

theorem isSolidPolytope_tetra : IsSolidPolytope tetra :=
  isSolidPolytope_setOf_forall_le_one (isBounded_closedBall.subset tetra_subset_closedBall)

/-- The tetrahedral sphere is PL-standard. -/
theorem tetra_isPLStandard : IsPLStandard 3 (frontier tetra) :=
  isSolidPolytope_tetra.isPLStandard_frontier

/-- The box sphere is PL-standard: the box is an affine image of the cube. -/
theorem box_isPLStandard : IsPLStandard 3 (frontier box) :=
  ((isSolidPolytope_closedDisk 3).image stretch).isPLStandard_frontier

/-- The tetrahedral sphere is filled inside the ball of radius `4`. -/
theorem tetra_exists_filling_subset_ball :
    ∃ B ⊆ ball (0 : Fin 3 → ℝ) 4, IsPLBallFilling 3 (frontier tetra) B :=
  tetra_isPLStandard.exists_isPLBallFilling_subset isOpen_ball (convex_ball 0 4)
    ((isPLConvexBody_tetra.frontier_subset.trans tetra_subset_closedBall).trans
      (closedBall_subset_ball (by norm_num)))

/-- The tetrahedral sphere is a compact polyhedral set, from its chart onto the cube boundary. -/
theorem isPolyhedralSet_frontier_tetra :
    IsPolyhedralSet (frontier tetra) ∧ IsCompact (frontier tetra) :=
  tetra_exists_plHomeo.some.isPolyhedralSet_of_diskBoundary

/-! ### A triangle with a marked edge -/

/-- The coordinate forms of the plane. -/
def pr2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

/-- The three edge forms of the triangle. -/
def triForm : Fin 3 → (Fin 2 → ℝ) →L[ℝ] ℝ := ![-pr2 1, 2 • pr2 0 + pr2 1, -(2 • pr2 0) + pr2 1]

/-- The triangle with vertices `(-1, -1)`, `(1, -1)`, `(0, 1)`. -/
def triangle : Set (Fin 2 → ℝ) := {x | ∀ j, triForm j x ≤ 1}

/-- Its bottom edge. -/
def bottomEdge : Set (Fin 2 → ℝ) := {x | x 1 = -1 ∧ |x 0| ≤ 1}

theorem triForm_apply (x : Fin 2 → ℝ) :
    triForm 0 x = -x 1 ∧ triForm 1 x = 2 * x 0 + x 1 ∧ triForm 2 x = -(2 * x 0) + x 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [triForm, pr2]

theorem polyGauge_triForm_le_iff (x : Fin 2 → ℝ) (r : ℝ) :
    polyGauge triForm x ≤ r ↔ 0 ≤ r ∧ -x 1 ≤ r ∧ 2 * x 0 + x 1 ≤ r ∧ -(2 * x 0) + x 1 ≤ r := by
  obtain ⟨h0, h1, h2⟩ := triForm_apply x
  rw [polyGauge_le_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h0, h1, h2]

theorem triangle_subset_closedDisk : triangle ⊆ closedDisk 2 := by
  intro x hx
  have h := fun j => hx j
  obtain ⟨h0, h1, h2⟩ := triForm_apply x
  have a := h 0; have b := h 1; have c := h 2
  rw [h0] at a; rw [h1] at b; rw [h2] at c
  rw [mem_closedDisk_two, abs_le, abs_le]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem isBounded_triangle : Bornology.IsBounded triangle :=
  isBounded_closedBall.subset triangle_subset_closedDisk

/-- The part of the frontier of the triangle in the cone over the bottom face of the square is
the bottom edge. -/
theorem frontier_triangle_inter_gaugeRegion :
    frontier triangle ∩ gaugeRegion (cubeForm 2) (1, false) = bottomEdge := by
  ext x
  rw [triangle, frontier_setOf_forall_le_one isBounded_triangle, mem_inter_iff, mem_ofPred_eq]
  have hreg : x ∈ gaugeRegion (cubeForm 2) (1, false) ↔ 0 ≤ -x 1 ∧ |x 0| ≤ -x 1 ∧ |x 1| ≤ -x 1 := by
    simp only [gaugeRegion, mem_ofPred_eq, Prod.forall, Fin.forall_fin_two, Bool.forall_bool,
      cubeForm_apply, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨h, ⟨a, b⟩, c, d⟩
      exact ⟨h, abs_le.2 ⟨by linarith, b⟩, abs_le.2 ⟨by linarith, d⟩⟩
    · rintro ⟨h, a, b⟩
      rw [abs_le] at a b
      exact ⟨h, ⟨by linarith, a.2⟩, by linarith, b.2⟩
  rw [hreg]
  have hge := le_polyGauge triForm x 0
  obtain ⟨h0, -, -⟩ := triForm_apply x
  rw [h0] at hge
  constructor
  · rintro ⟨h1, h2, h3, -⟩
    rw [abs_le] at h3
    have : polyGauge triForm x ≤ -x 1 := by
      rw [polyGauge_triForm_le_iff]
      refine ⟨h2, le_rfl, ?_, ?_⟩ <;> linarith [h3.1, h3.2]
    exact ⟨by linarith, by rw [abs_le]; constructor <;> linarith [h3.1, h3.2]⟩
  · rintro ⟨h1, h2⟩
    have hle : polyGauge triForm x ≤ 1 := by
      rw [polyGauge_triForm_le_iff, h1]
      rw [abs_le] at h2
      exact ⟨zero_le_one, by norm_num, by linarith, by linarith⟩
    refine ⟨le_antisymm hle (by rw [h1] at hge; linarith), by rw [h1]; norm_num, by
      rw [h1]; norm_num; exact h2, by rw [h1]; norm_num⟩

/-- **The triangle with its marked bottom edge.** A filling chart of the triangle carries the bottom
edge exactly onto the bottom face of the square. -/
theorem triangle_marked_chart :
    ∃ Φ : PLHomeo triangle (closedDisk 2),
      (∀ x, (Φ.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (x : Fin 2 → ℝ) ∈ frontier triangle) ∧
      ∀ x, (Φ.homeo x : Fin 2 → ℝ) ∈ cubeFace 2 (1, false) ↔ (x : Fin 2 → ℝ) ∈ bottomEdge := by
  obtain ⟨Φ, h1, h2⟩ := exists_plHomeo_closedDisk_cubeFace isBounded_triangle
  refine ⟨Φ, h1, fun x => ?_⟩
  exact (h2 x (1, false)).trans (Set.ext_iff.1 frontier_triangle_inter_gaugeRegion x)

/-! ### An ear move in the square -/

/-- Two frontier points of the square and the midpoint of the diagonal between them. -/
def earA : Fin 2 → ℝ := ![-1, 0]

def earC : Fin 2 → ℝ := ![0, 1]

def earM : Fin 2 → ℝ := ![-1 / 2, 1 / 2]

theorem earM_eq_midpoint : earM = (1 / 2 : ℝ) • (earA + earC) := by
  ext i; fin_cases i <;> norm_num [earM, earA, earC]

theorem cubeForm_earM_lt (k : Fin 2 × Bool) : cubeForm 2 k earM < 1 := by
  obtain ⟨i, b⟩ := k
  fin_cases i <;> cases b <;> simp [cubeForm_apply, earM] <;> norm_num

theorem polyGauge_earA : polyGauge (cubeForm 2) earA = 1 :=
  le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨zero_le_one, by
    rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [cubeForm_apply, earA]⟩)
    (by simpa [cubeForm_apply, earA] using le_polyGauge (cubeForm 2) earA (0, false))

theorem polyGauge_earC : polyGauge (cubeForm 2) earC = 1 :=
  le_antisymm ((polyGauge_le_iff _ _ _).2 ⟨zero_le_one, by
    rintro ⟨i, b⟩; fin_cases i <;> cases b <;> simp [cubeForm_apply, earC]⟩)
    (by simpa [cubeForm_apply, earC] using le_polyGauge (cubeForm 2) earC (1, true))

/-- **An ear move.** The star move of the square from its centre to the midpoint `earM` of the
diagonal `[earA, earC]` is supported in the open square and carries the two radii `[0, earA]`,
`[0, earC]` onto the two halves `[earM, earA]`, `[earM, earC]` of the diagonal. -/
theorem ear_move :
    ∃ g : PLAuto (Fin 2 → ℝ), g.IsSupportedIn (ball 0 1) ∧
      g '' segment ℝ 0 earA = segment ℝ earM earA ∧ g '' segment ℝ 0 earC = segment ℝ earM earC := by
  refine ⟨starMove cubeForm_earM_lt, (starMove_isSupportedIn cubeForm_earM_lt).mono fun x hx => ?_,
    image_segment_starMove cubeForm_earM_lt polyGauge_earA,
    image_segment_starMove cubeForm_earM_lt polyGauge_earC⟩
  rw [mem_ball_zero_iff, ← polyGauge_cubeForm x]
  exact hx

/-! ### A polygon with a reflex vertex -/

/-- The reflex vertex `(0, 1)` of the dart. -/
def dartP : Fin 2 → ℝ := ![0, 1]

/-- The left vertex `(-2, 0)` of the dart (its ear). -/
def dartL : Fin 2 → ℝ := ![-2, 0]

/-- The top vertex `(0, 2)` of the dart. -/
def dartT : Fin 2 → ℝ := ![0, 2]

/-- The right vertex `(2, 0)` of the dart. -/
def dartR : Fin 2 → ℝ := ![2, 0]

/-- The vertex cycle of the dart. -/
def dart : List (Fin 2 → ℝ) := [dartP, dartL, dartT, dartR]

/-- **The dart is PL-standard**: cut off the clean ear at `(-2, 0)` (the triangle lies in
`x₀ ≤ 0`, which the two other edges meet only in their endpoints `(0, 2)`, `(0, 1)`), leaving the
triangle `(0, 1)`, `(0, 2)`, `(2, 0)`. -/
theorem dart_isPLStandard : IsPLStandard 2 (polygonSet dart) := by
  rw [dart, polygonSet_cons_cons_cons]
  refine IsPLStandard.of_ear ?_ (isSegmentUnion_pathSet _) ?_ ?_
  · rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [dartP, dartL, dartT] at h0 h1
    constructor <;> linarith
  · have hhull : convexHull ℝ {dartP, dartL, dartT} ⊆ {x : Fin 2 → ℝ | x 0 ≤ 0} := by
      refine convexHull_min ?_ fun x hx y hy a b ha hb hab => ?_
      · rintro x (rfl | rfl | rfl) <;> simp [dartP, dartL, dartT]
      · simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
        nlinarith
    rintro x ⟨hx, hxh⟩
    have hx0 : x 0 ≤ 0 := hhull hxh
    simp only [List.cons_append, List.nil_append, pathSet_cons_cons, pathSet_singleton] at hx
    rcases hx with ⟨s, t, hs, ht, hst, rfl⟩ | ⟨s, t, hs, ht, hst, rfl⟩ | rfl
    · simp [dartT, dartR] at hx0
      have ht0 : t = 0 := by linarith
      subst ht0
      rw [add_zero] at hst
      subst hst
      simp
    · simp [dartR, dartP] at hx0
      have hs0 : s = 0 := by linarith
      subst hs0
      rw [zero_add] at hst
      subst hst
      simp
    · simp
  · rw [← polygonSet_cons_cons, polygonSet_triple]
    refine isPLStandard_triangle ?_
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [dartP, dartT, dartR] at h0 h1
    constructor <;> linarith

/-- The dart is filled. -/
theorem dart_exists_isPLBallFilling : ∃ B, IsPLBallFilling 2 (polygonSet dart) B :=
  dart_isPLStandard.exists_isPLBallFilling

/-! ### PL circles and marked arcs -/

/-- Polygon extraction for the identity chart: the square boundary is a simple polygon. -/
theorem diskBoundary_two_exists_isSimplePolygon :
    ∃ l, IsSimplePolygon l ∧ polygonSet l = diskBoundary 2 :=
  (PLHomeo.refl _).exists_isSimplePolygon

/-- The image of the square boundary under an ambient bi-PL automorphism of the plane is
PL-standard. -/
theorem plAuto_image_diskBoundary_isPLStandard (h : PLAuto (Fin 2 → ℝ)) :
    IsPLStandard 2 (h '' diskBoundary 2) :=
  (h.restrict rfl).symm.isPLStandard

/-- The image of the square boundary under an ambient bi-PL automorphism of the plane bounds a
PL disk (an instance of `BallFilling 2`). -/
theorem plAuto_image_diskBoundary_exists_filling (h : PLAuto (Fin 2 → ℝ)) :
    ∃ B, IsPLBallFilling 2 (h '' diskBoundary 2) B :=
  ballFilling_two ⟨(h.restrict rfl).symm⟩

/-- **A marked arc on the square.** A filling chart of the square carries the arc
`squareLoop '' [0, 4]` (the right and the top side) exactly onto the right side. -/
theorem square_marked_arc :
    ∃ B, frontier B = diskBoundary 2 ∧ ∃ Φ : PLHomeo B (closedDisk 2),
      (∀ x : B, (Φ.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (x : Fin 2 → ℝ) ∈ diskBoundary 2) ∧
      ∀ x : B, (Φ.homeo x : Fin 2 → ℝ) ∈ {y : Fin 2 → ℝ | y 0 = 1 ∧ |y 1| ≤ 1} ↔
        (x : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 4 := by
  obtain ⟨B, hB, Φ, hΦ, harc⟩ :=
    (PLHomeo.refl (diskBoundary 2)).exists_isPLBallFilling_arc (q := 4) ⟨by norm_num, by norm_num⟩
  refine ⟨B, hB, Φ, hΦ, fun x => ?_⟩
  rw [← image_squareLoop_Icc_zero_two, harc x]
  have hsub : squareLoop '' Icc 0 4 ⊆ diskBoundary 2 := by
    rw [← image_squareLoop]
    exact image_mono (Icc_subset_Icc le_rfl (by norm_num))
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub h, h⟩⟩

/-- **An arc away from the base point.** A filling chart of the square carries the top side
`squareLoop '' [2, 4]` exactly onto the right side. -/
theorem square_top_side_marked :
    ∃ B, frontier B = diskBoundary 2 ∧ ∃ Φ : PLHomeo B (closedDisk 2),
      (∀ x : B, (Φ.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 ↔ (x : Fin 2 → ℝ) ∈ diskBoundary 2) ∧
      ∀ x : B, (Φ.homeo x : Fin 2 → ℝ) ∈ squareLoop '' Icc 0 2 ↔
        (x : Fin 2 → ℝ) ∈ squareLoop '' Icc 2 4 := by
  have hcont : ContinuousOn squareLoop (Icc 2 4) :=
    isPiecewiseAffineOn_squareLoop.isPLOn.continuousOn.mono (Icc_subset_Icc (by norm_num)
      (by norm_num))
  refine (PLHomeo.refl (diskBoundary 2)).exists_isPLBallFilling_of_arc ?_
    (isCompact_Icc.image_of_continuousOn hcont) (isPreconnected_Icc.image _ hcont) ?_ ?_
  · rw [← image_squareLoop]
    exact image_mono (Icc_subset_Icc (by norm_num) (by norm_num))
  · refine ⟨squareLoop 2, mem_image_of_mem _ ⟨le_rfl, by norm_num⟩, squareLoop 4,
      mem_image_of_mem _ ⟨by norm_num, le_rfl⟩, fun h => ?_⟩
    have := injOn_squareLoop ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ h
    norm_num at this
  · intro h
    have h0 : squareLoop 0 ∈ diskBoundary 2 := mapsTo_squareLoop ⟨le_rfl, by norm_num⟩
    rw [← h, squareLoop_mem_image_Icc_iff' ⟨le_rfl, by norm_num⟩ (by norm_num) (by norm_num)] at h0
    norm_num at h0

/-! ### Two cubes glued along the marked square -/

/-- The chart of `[-2, 0] × [-1, 1]²` onto the lower half cube, squeezing the first coordinate. -/
def lowerChart : PLHomeo (prism (Icc (-2) 0) (closedDisk 2)) (lowerHalf 2) :=
  (PLHomeo.prismIcc (by norm_num : (0 : ℝ) < 1 / 2) 0 (-2) 0 (closedDisk 2)).trans
    (PLHomeo.ofEq (by rw [lowerHalf]; norm_num))

/-- The chart of `[0, 2] × [-1, 1]²` onto the upper half cube, squeezing the first coordinate and
twisting the levels by `h`. -/
def upperChart (h : PLHomeo (closedDisk 2) (closedDisk 2)) :
    PLHomeo (prism (Icc 0 2) (closedDisk 2)) (upperHalf 2) :=
  ((PLHomeo.prismIcc (by norm_num : (0 : ℝ) < 1 / 2) 0 0 2 (closedDisk 2)).trans
    (PLHomeo.ofEq (by norm_num))).trans (h.prism (Icc 0 1))

theorem lowerChart_mem_iff {Z : Set (Fin 2 → ℝ)} (x : prism (Icc (-2) 0) (closedDisk 2)) :
    (lowerChart.homeo x : Fin 3 → ℝ) ∈ prism {0} Z ↔ (x : Fin 3 → ℝ) ∈ prism {0} Z := by
  have e := firstAffine_mem_prism_singleton_iff (c := (1 / 2 : ℝ)) (d := 0) (t := 0) (Z := Z)
    (by norm_num) (x : Fin 3 → ℝ)
  rw [show (1 / 2 : ℝ) * 0 + 0 = 0 by norm_num] at e
  exact e

theorem upperChart_mem_iff (h : PLHomeo (closedDisk 2) (closedDisk 2))
    (x : prism (Icc 0 2) (closedDisk 2)) :
    ((upperChart h).homeo x : Fin 3 → ℝ) ∈ prism {0} (closedDisk 2) ↔
      (x : Fin 3 → ℝ) ∈ prism {0} (closedDisk 2) := by
  change ((h.prism (Icc 0 1)).homeo _ : Fin 3 → ℝ) ∈ prism {0} (closedDisk 2) ↔ _
  rw [h.prism_mem_prism_iff (Icc 0 1) (fun y => iff_of_true (h.homeo y).2 y.2) {0}]
  have e := firstAffine_mem_prism_singleton_iff (c := (1 / 2 : ℝ)) (d := 0) (t := 0)
    (Z := closedDisk 2) (by norm_num) (x : Fin 3 → ℝ)
  rw [show (1 / 2 : ℝ) * 0 + 0 = 0 by norm_num] at e
  exact e

theorem prism_inter_prism :
    prism (Icc (-2) 0) (closedDisk 2) ∩ prism (Icc 0 2) (closedDisk 2) =
      prism {0} (closedDisk 2) := by
  ext x
  simp only [mem_inter_iff, mem_prism, mem_Icc, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, h⟩, ⟨h2, -⟩, -⟩
    exact ⟨le_antisymm h1 h2, h⟩
  · rintro ⟨h0, h⟩
    rw [h0]
    exact ⟨⟨⟨by norm_num, le_rfl⟩, h⟩, ⟨le_rfl, by norm_num⟩, h⟩

/-- **Gluing two cubes along the marked square** (step 6). With any twist `h` of the second chart,
the two cubes glue to a filling of the union of their frontiers with the open seam removed. -/
theorem glued_cubes_isPLBallFilling (h : PLHomeo (closedDisk 2) (closedDisk 2)) :
    IsPLBallFilling 3
      ((frontier (prism (Icc (-2) 0) (closedDisk 2)) ∪ frontier (prism (Icc 0 2) (closedDisk 2))) \
        (prism {0} (closedDisk 2) \ prism {0} (diskBoundary 2)))
      (prism (Icc (-2) 0) (closedDisk 2) ∪ prism (Icc 0 2) (closedDisk 2)) :=
  lowerChart.isPLBallFilling_union (upperChart h) lowerChart_mem_iff (upperChart_mem_iff h)
    lowerChart_mem_iff prism_inter_prism

/-- The frontier of the glued box, read off from the gluing theorem (compare `frontier_box`). -/
theorem frontier_lowerCube_union_upperCube :
    frontier (lowerCube ∪ upperCube) =
      (frontier lowerCube ∪ frontier upperCube) \
        (prism {0} (closedDisk 2) \ prism {0} (diskBoundary 2)) := by
  rw [lowerCube_eq_prism, upperCube_eq_prism]
  exact (glued_cubes_isPLBallFilling (PLHomeo.refl _)).frontier_eq

/-! ### A planar disk in `ℝ³` -/

/-- The square boundary placed in the level `x₀ = 5` of `ℝ³` bounds a disk in that level. -/
theorem level_square_exists_disk :
    ∃ P B, IsPLBallFilling 2 P B ∧ prism {5} (diskBoundary 2) = prism {5} P ∧
      ∃ Ψ : PLHomeo (prism {5} B) (closedDisk 2),
        ∀ x : prism {5} B, (Ψ.homeo x : Fin 2 → ℝ) ∈ diskBoundary 2 ↔
          (x : Fin 3 → ℝ) ∈ prism {5} (diskBoundary 2) :=
  (PLHomeo.levelPrism 5 (diskBoundary 2)).exists_isPLDisk_level ballFilling_two fun _ hx => hx.1

/-! ### Gluing along an arbitrary disk -/

/-- The seam with the chart from its level. -/
def seamChart : PLHomeo seam (closedDisk 2) :=
  (PLHomeo.ofEq seam_eq_prism).trans (PLHomeo.levelPrism 0 (closedDisk 2))

/-- **Gluing two cubes along the seam** (steps 6–7), with no hypothesis on the charts of the
cubes: `IsPLBallFilling.union` only needs a chart of the seam. -/
theorem cubes_union_isPLBallFilling :
    IsPLBallFilling 3 ((frontier lowerCube ∪ frontier upperCube) \ (seam \ chartRim seamChart))
      (lowerCube ∪ upperCube) :=
  lowerCube_isPLBallFilling.union upperCube_isPLBallFilling seamChart
    (fun _ hx => (seam_subset_frontier hx).1) (fun _ hx => (seam_subset_frontier hx).2)
    lowerCube_inter_upperCube

/-- The top face of the cube, with its level chart, is a standard disk. -/
example : IsStandardDisk (prism {1} (closedDisk 2)) (PLHomeo.levelPrism 1 (closedDisk 2)) :=
  isStandardDisk _ topFace_subset_diskBoundary

/-- The cap chart is the identity on the tail of the bottom face. -/
example : capMap ![-1, 1 / 2, 0] = ![1 / 2, 0] :=
  (capMap_of_bottom rfl).trans (by ext i; fin_cases i <;> rfl)

/-! ### A cone neighbourhood -/

/-- The apex `(1, 0, 0)` above the seam. -/
def roofApex : Fin 3 → ℝ := Pi.single 0 1

theorem roofApex_zero : roofApex 0 = 1 := by simp [roofApex]

/-- **The cone over the seam is a PL ball** (step 8), with boundary the seam and the cone over its
rim. -/
theorem seam_cone_isPLBallFilling :
    IsPLBallFilling 3 (seam ∪ convexJoin ℝ {roofApex} (chartRim seamChart))
      (convexJoin ℝ {roofApex} seam) :=
  isPLBallFilling_convexJoin_of_level (n := 2)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) (r := 0)
    (fun _ (hx : _ ∈ seam) => hx.1) (by simp [roofApex_zero]) seamChart

theorem lowerCube_inter_seam_cone : lowerCube ∩ convexJoin ℝ {roofApex} seam = seam := by
  have hseam : seam ⊆ lowerCube := fun x hx =>
    (lowerCube_inter_upperCube.symm ▸ hx : x ∈ lowerCube ∩ upperCube).1
  refine Subset.antisymm (fun y ⟨hyB, hyC⟩ => ?_) fun x hx =>
    ⟨hseam hx, subset_convexJoin_right (singleton_nonempty _) hx⟩
  obtain ⟨x, hx, s, hs, rfl⟩ := mem_convexJoin_singleton_iff.1 hyC
  rw [lowerCube_eq_prism] at hyB
  have h0 : ((1 - s) • roofApex + s • x) 0 = 1 - s := by
    simp [roofApex_zero, hx.1]
  have hs1 : s = 1 := le_antisymm hs.2 (by linarith [h0 ▸ hyB.1.2])
  rw [hs1]
  simpa using hx

/-- **A house**: coning off the seam of the lower cube from `(1, 0, 0)` gives a PL ball, the lower
cube with a pyramid roof, whose boundary is the frontier of the cube with the open seam replaced
by the cone over the rim of the seam (steps 6–8). -/
theorem house_isPLBallFilling :
    IsPLBallFilling 3 ((frontier lowerCube \ (seam \ chartRim seamChart)) ∪
      convexJoin ℝ {roofApex} (chartRim seamChart)) (lowerCube ∪ convexJoin ℝ {roofApex} seam) :=
  lowerCube_isPLBallFilling.union_convexJoin
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) (r := 0)
    (fun _ (hx : _ ∈ seam) => hx.1) (by simp [roofApex_zero]) seamChart
    (fun _ hx => (seam_subset_frontier hx).1) lowerCube_inter_seam_cone

/-- The cube boundary is triangulated, with a generic height (step 9, first part). -/
example : ∃ K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), K.faces.Finite ∧
    K.space = diskBoundary 3 ∧ ∃ ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ, InjOn ℓ K.vertices :=
  (PLHomeo.refl (diskBoundary 3)).exists_triangulation_injOn

/-- The tetrahedral sphere is locally planar (step 9). -/
example : IsLocallyPlanar (frontier tetra) :=
  isLocallyPlanar_of_homeomorph_diskBoundary tetra_exists_plHomeo.some.homeo

/-- Every triangulation of the cube boundary is a surface: each edge lies in exactly two
triangles (step 9). -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hK : K.space = diskBoundary 3) {a b : Fin 3 → ℝ} (hab : a ≠ b)
    (he : ({a, b} : Finset (Fin 3 → ℝ)) ∈ K.faces) :
    ∃ c d : Fin 3 → ℝ, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      ({a, b, c} : Finset (Fin 3 → ℝ)) ∈ K.faces ∧ ({a, b, d} : Finset (Fin 3 → ℝ)) ∈ K.faces ∧
      ∀ s ∈ K.faces, ({a, b} : Finset (Fin 3 → ℝ)) ⊆ s →
        s = {a, b} ∨ s = {a, b, c} ∨ s = {a, b, d} :=
  (hK ▸ isLocallyPlanar_diskBoundary_three).edge_faces (by norm_num) hKf hab he

/-- Slices of a triangulated cube boundary at non-vertex levels are disjoint simple polygons, each
bounding a planar PL disk (step 9). -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hK : K.space = diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) :
    ∃ L : Finset (List (Fin 3 → ℝ)), (∀ l ∈ L, IsSimplePolygon l ∧
        ∃ D, polygonSet l ⊆ D ∧ D ⊆ {x | ℓ x = r} ∧ Nonempty (PLHomeo D (closedDisk 2))) ∧
      (L : Set (List (Fin 3 → ℝ))).PairwiseDisjoint polygonSet ∧
      ⋃ l ∈ L, polygonSet l = diskBoundary 3 ∩ {x | ℓ x = r} := by
  obtain ⟨L, hL, hdisj, hU⟩ :=
    exists_slice_polygons_of_homeomorph hKf (Homeomorph.setCongr hK) ℓ hoff
  refine ⟨L, fun l hl => ⟨hL l hl, ?_⟩, hdisj, hK ▸ hU⟩
  have hlev : polygonSet l ⊆ {x | ℓ x = r} := fun x hx =>
    (hU ▸ mem_biUnion hl hx : x ∈ K.space ∩ {x | ℓ x = r}).2
  obtain ⟨-, D, hlD, hD, Ψ, -⟩ := (hL l hl).exists_isPLDisk_of_level hℓ hlev
  exact ⟨D, hlD, hD, ⟨Ψ⟩⟩

/-- The equator of the cube boundary cuts it into two PL disks (cutting lemma). -/
example : HasDiskCut (diskBoundary 3) (prism {0} (diskBoundary 2)) := by
  have hsub : prism {0} (diskBoundary 2) ⊆ diskBoundary 3 := fun x hx => by
    rw [diskBoundary, mem_sphere_zero_iff_norm, norm_eq_max_abs_tail,
      mem_singleton_iff.1 hx.1, abs_zero, mem_sphere_zero_iff_norm.1 hx.2]
    norm_num
  have hq : (Fin.cons 1 0 : Fin 3 → ℝ) ∈ diskBoundary 3 := by
    rw [diskBoundary, mem_sphere_zero_iff_norm, norm_eq_max_abs_tail]
    simp
  exact (PLHomeo.refl _).hasDiskCut (PLHomeo.levelPrism 0 (diskBoundary 2)) hsub hq
    fun h => by simpa using h.1

/-- The top face and its complement, two PL disks with a common rim, form a PL sphere (gluing
lemma). -/
example : Nonempty (PLHomeo (prism {1} (closedDisk 2) ∪ capDomain) (diskBoundary 3)) := by
  have hrim : chartRim (PLHomeo.levelPrism 1 (closedDisk 2)) = prism {1} (diskBoundary 2) := by
    ext x
    exact ⟨fun ⟨h, hr⟩ => ⟨h.1, hr⟩, fun h => ⟨⟨h.1, sphere_subset_closedBall h.2⟩, h.2⟩⟩
  exact exists_plHomeo_union _ (capChart.trans PLHomeo.scaleThree.symm)
    (hrim.trans chartRim_capChart.symm) (prism_one_closedDisk_inter_capDomain.trans hrim.symm)

/-- Compression of a triangulated cube boundary along an innermost slice disk at a non-vertex
level (steps 9–10). -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hK : K.space = diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r : ℝ}
    (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r) (hne : (diskBoundary 3 ∩ {x | ℓ x = r}).Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (Ψ : PLHomeo E (closedDisk 2)) (D₁ D₂ : Set (Fin 3 → ℝ)),
      E ⊆ {x | ℓ x = r} ∧ E ∩ diskBoundary 3 = chartRim Ψ ∧ D₁ ∪ D₂ = diskBoundary 3 ∧
        D₁ ∩ D₂ = chartRim Ψ ∧ Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
          Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) := by
  have := exists_compression hKf (PLHomeo.ofEq hK) hℓ hoff (hK ▸ hne)
  rwa [hK] at this

/-- Two distinct points have two components (`ncard_componentsIn_union`). -/
example {a b : Fin 3 → ℝ} (hab : a ≠ b) : (componentsIn ({a} ∪ {b} : Set (Fin 3 → ℝ))).ncard = 2 := by
  have hd : Disjoint ({a} : Set (Fin 3 → ℝ)) {b} := Set.disjoint_singleton.2 hab
  rw [ncard_componentsIn_union isClosed_singleton isClosed_singleton hd, componentsIn,
    componentsIn, Set.image_singleton, Set.image_singleton, Set.ncard_singleton,
    Set.ncard_singleton]
  rw [componentsIn_union isClosed_singleton isClosed_singleton hd, componentsIn, componentsIn,
    Set.image_singleton, Set.image_singleton]
  exact (Set.finite_singleton _).union (Set.finite_singleton _)

/-- Compression of a triangulated cube boundary lowers the height measure (step 10): the two new
spheres share out the slice components at the other levels, and the compression level carries
at least one. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hK : K.space = diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {R : Finset ℝ}
    (hoff : ∀ r ∈ R, ∀ v ∈ K.vertices, ℓ v ≠ r) {r₀ : ℝ} (hr₀ : r₀ ∈ R)
    (hne : (diskBoundary 3 ∩ {x | ℓ x = r₀}).Nonempty) :
    ∃ (E : Set (Fin 3 → ℝ)) (D₁ D₂ : Set (Fin 3 → ℝ)),
      Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
        Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) ∧
          levelMeasure (D₁ ∪ E) ℓ (R.erase r₀) + levelMeasure (D₂ ∪ E) ℓ (R.erase r₀) <
            levelMeasure (diskBoundary 3) ℓ R := by
  obtain ⟨E, -, D₁, D₂, -, -, -, -, h₁, h₂, hsum, hle⟩ :=
    exists_compression_measure hKf (PLHomeo.ofEq hK) hℓ hoff hr₀ (hK ▸ hne)
  rw [hK] at hsum hle
  exact ⟨E, D₁, D₂, h₁, h₂, by omega⟩

/-- Slice stability for a triangulated cube boundary: the number of slice components is constant
over a closed slab containing no vertex height. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hK : K.space = diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {a b : ℝ}
    (hv : ∀ v ∈ K.vertices, ℓ v ∉ Set.Icc a b) {t t' : ℝ} (ht : t ∈ Set.Icc a b)
    (ht' : t' ∈ Set.Icc a b) :
    levelCount (diskBoundary 3) ℓ t = levelCount (diskBoundary 3) ℓ t' := by
  rw [← hK]
  exact levelCount_eq_of_slab hKf hv Set.Subset.rfl
    (fun x _ _ => (connectedComponentIn_subset _ _).trans Set.inter_subset_left) ht ht'

/-- Compression of a triangulated cube boundary lowers the measure of **each** new sphere, after
moving the levels by less than `1` off any prescribed finite set of heights (step 10). -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hK : K.space = diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {R : Finset ℝ}
    (hoff : ∀ r ∈ R, ∀ v ∈ K.vertices, ℓ v ≠ r) {r₀ : ℝ} (hr₀ : r₀ ∈ R)
    (hne : (diskBoundary 3 ∩ {x | ℓ x = r₀}).Nonempty) (H : Finset ℝ) :
    ∃ E D₁ D₂ : Set (Fin 3 → ℝ),
      Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
        Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) ∧
          (∃ f : ℝ → ℝ, (∀ r ∈ R, |f r - r| < 1 ∧ f r ∉ H) ∧
            levelMeasure (D₁ ∪ E) ℓ (R.image f) < levelMeasure (diskBoundary 3) ℓ R) ∧
          ∃ f : ℝ → ℝ, (∀ r ∈ R, |f r - r| < 1 ∧ f r ∉ H) ∧
            levelMeasure (D₂ ∪ E) ℓ (R.image f) < levelMeasure (diskBoundary 3) ℓ R := by
  obtain ⟨E, -, D₁, D₂, -, -, -, -, -, -, -, -, h₁, h₂, hdec⟩ :=
    exists_compression_decrease hKf (PLHomeo.ofEq hK) hℓ hoff hr₀ (hK ▸ hne)
  obtain ⟨⟨f₁, hf₁, hm₁⟩, f₂, hf₂, hm₂⟩ := hdec 1 one_pos H
  rw [hK] at hm₁ hm₂
  exact ⟨E, D₁, D₂, h₁, h₂, ⟨f₁, hf₁, hm₁⟩, f₂, hf₂, hm₂⟩

/-! ### Cancellation from a collar -/

theorem prism_Icc_union_prism_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    prism (Icc a b) (closedDisk 2) ∪ prism (Icc b c) (closedDisk 2) =
      prism (Icc a c) (closedDisk 2) := by
  rw [← Set.Icc_union_Icc_eq_Icc hab hbc]
  ext x
  simp only [mem_union, mem_prism]
  tauto

theorem prism_Icc_inter_prism_Icc {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    prism (Icc a b) (closedDisk 2) ∩ prism (Icc b c) (closedDisk 2) =
      prism {b} (closedDisk 2) := by
  rw [← Set.Icc_inter_Icc_eq_singleton hab hbc]
  ext x
  simp only [mem_inter_iff, mem_prism]
  tauto

/-- Any prism `[a, b] × closedDisk 2` with `a < b` is bi-PL homeomorphic to the cube. -/
def prismChart {a b : ℝ} (hab : a < b) :
    PLHomeo (prism (Icc a b) (closedDisk 2)) (closedDisk 3) := by
  have hc : 0 < 2 / (b - a) := div_pos two_pos (sub_pos.2 hab)
  have e : prism (Icc (2 / (b - a) * a + -((a + b) / (b - a)))
      (2 / (b - a) * b + -((a + b) / (b - a)))) (closedDisk 2) = closedDisk 3 := by
    have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
    rw [closedDisk_succ_eq_prism (n := 2)]
    congr 2 <;> field_simp <;> ring
  exact (PLHomeo.prismIcc hc _ a b (closedDisk 2)).trans (PLHomeo.ofEq e)

theorem prism_Icc_isPLBallFilling {a b : ℝ} (hab : a < b) :
    IsPLBallFilling 3 (frontier (prism (Icc a b) (closedDisk 2))) (prism (Icc a b) (closedDisk 2)) :=
  (prismChart hab).isPLBallFilling_frontier

theorem level_subset_frontier_prism_Icc {a b t : ℝ} (hab : a ≤ b) (ht : t = a ∨ t = b) :
    prism {t} (closedDisk 2) ⊆ frontier (prism (Icc a b) (closedDisk 2)) := fun x hx => by
  have hx0 : x 0 = t := hx.1
  refine (mem_frontier_prism_Icc hab).2 ⟨⟨?_, hx.2⟩, Or.inr (hx0 ▸ ht)⟩
  rcases ht with rfl | rfl
  · exact ⟨hx0.ge, hx0.le.trans hab⟩
  · exact ⟨hab.trans hx0.ge, hx0.le⟩

/-- **Cancellation from a collar** (Hatcher's Lemma 1.3, given the collar): the box
`[-2, 0] × closedDisk 2`, with the ball `[0, 1] × closedDisk 2` attached along the face `{0} × D`
and the collar `[-1, 0] × closedDisk 2` of that face, is a PL ball. -/
example : IsPLBallFilling 3 (frontier (prism (Icc (-2) 0) (closedDisk 2)))
    (prism (Icc (-2) 0) (closedDisk 2)) := by
  have hR : prism (Icc (-2 : ℝ) (-1)) (closedDisk 2) ∪ prism (Icc (-1) 0) (closedDisk 2) =
      prism (Icc (-2) 0) (closedDisk 2) := prism_Icc_union_prism_Icc (by norm_num) (by norm_num)
  have hMW : prism (Icc (-2 : ℝ) 0) (closedDisk 2) ∪ prism (Icc 0 1) (closedDisk 2) =
      prism (Icc (-2) 1) (closedDisk 2) := prism_Icc_union_prism_Icc (by norm_num) (by norm_num)
  refine isPLBallFilling_frontier_of_collar (R := prism (Icc (-2) (-1)) (closedDisk 2))
    ⟨(PLHomeo.ofEq hMW).trans (prismChart (by norm_num))⟩ (prism_Icc_isPLBallFilling one_pos)
    (prism_Icc_isPLBallFilling (by norm_num : (-1 : ℝ) < 0)) (PLHomeo.levelPrism 0 (closedDisk 2))
    (PLHomeo.levelPrism (-1) (closedDisk 2)) (level_subset_frontier_prism_Icc zero_le_one
      (Or.inl rfl)) (level_subset_frontier_prism_Icc (by norm_num) (Or.inr rfl))
    (level_subset_frontier_prism_Icc (by norm_num) (Or.inl rfl)) ?_
    (prism_Icc_inter_prism_Icc (by norm_num) zero_le_one) hR
    (prism_Icc_inter_prism_Icc (by norm_num) (by norm_num)) ?_
    (isPolyhedralSet_prism_Icc_closedDisk (-2) (-1))
  · rintro x ⟨hx0, hx1⟩
    have h0 : x 0 = 0 := hx0.1
    have h1 : x 0 = -1 := hx1.1
    linarith
  · rintro x ⟨hx0, hx1⟩
    have h0 : x 0 ≤ -1 := hx0.1.2
    have h1 : 0 ≤ x 0 := hx1.1.1
    linarith

/-- The cube is the cone from its centre over its trace on every small cube boundary. -/
example : ∃ δ > 0, ∀ δ' ∈ Set.Ioc 0 δ, closedDisk 3 ∩ Metric.closedBall 0 δ' =
    insert 0 (convexJoin ℝ {0} (closedDisk 3 ∩ Metric.sphere 0 δ')) :=
  isPolyhedralSet_closedDisk_three.exists_cone_nbhd (by simp [closedDisk])

/-! ### Links and local sides at a corner of the cube (collar plan, steps B and C) -/

theorem corner_mem_diskBoundary : (![1, 1, 1] : Fin 3 → ℝ) ∈ diskBoundary 3 := by
  rw [mem_diskBoundary_three]
  norm_num

/-- The trace of the cube boundary on every small cube about a corner is a PL circle, and the
cube boundary is the cone over it there. -/
example : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
    diskBoundary 3 ∩ closedBall ![1, 1, 1] δ =
        insert ![1, 1, 1] (convexJoin ℝ {![1, 1, 1]} (diskBoundary 3 ∩ sphere ![1, 1, 1] δ)) ∧
      Nonempty (PLHomeo (diskBoundary 3 ∩ sphere ![1, 1, 1] δ) (diskBoundary 2)) :=
  (PLHomeo.refl _).eventually_link_plHomeo corner_mem_diskBoundary

/-- Near a corner, the cube meets a small cube about the corner in a PL ball, bounded by two PL
disks: its trace on the small cube boundary and the trace of the cube boundary, meeting in the
link. -/
example : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∃ (D : Set (Fin 3 → ℝ))
    (d : PLHomeo D (closedDisk 2)) (e : PLHomeo (diskBoundary 3 ∩ closedBall ![1, 1, 1] δ) (closedDisk 2)),
    closedDisk 3 ∩ sphere ![1, 1, 1] δ = D ∧ chartRim d = diskBoundary 3 ∩ sphere ![1, 1, 1] δ ∧
    chartRim e = diskBoundary 3 ∩ sphere ![1, 1, 1] δ ∧
    D ∩ (diskBoundary 3 ∩ closedBall ![1, 1, 1] δ) = diskBoundary 3 ∩ sphere ![1, 1, 1] δ ∧
    IsPLBallFilling 3 (D ∪ (diskBoundary 3 ∩ closedBall ![1, 1, 1] δ))
      (closedDisk 3 ∩ closedBall ![1, 1, 1] δ) := by
  refine eventually_local_ball isPolyhedralSet_closedDisk_three (frontier_closedDisk 3)
    isLocallyPlanar_diskBoundary_three (isPolyhedralSet_diskBoundary 3) (isCompact_diskBoundary 3)
    corner_mem_diskBoundary ?_
  rw [show closedDisk 3 = closedBall 0 1 from rfl, interior_closedBall _ one_ne_zero,
    closure_ball _ one_ne_zero]
  exact sphere_subset_closedBall corner_mem_diskBoundary

/-- Every simple polygon in `ℝ³`, planar or not, is a PL circle. -/
example (l : List (Fin 3 → ℝ)) (hl : IsSimplePolygon l) :
    Nonempty (PLHomeo (polygonSet l) (diskBoundary 2)) :=
  hl.nonempty_plHomeo

/-! ### Pyramid charts and small-disk cancellation at a corner of the cube (collar plan, step D) -/

theorem corner_mem_closure_interior :
    (![1, 1, 1] : Fin 3 → ℝ) ∈ closure (interior (closedDisk 3)) := by
  rw [show closedDisk 3 = closedBall 0 1 from rfl, interior_closedBall _ one_ne_zero,
    closure_ball _ one_ne_zero]
  exact sphere_subset_closedBall corner_mem_diskBoundary

/-- The cube has pyramid charts of all small radii at a corner. -/
example : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
    ∃ σ, IsPyramidChart (closedDisk 3) (diskBoundary 3) ![1, 1, 1] δ σ :=
  eventually_isPyramidChart isPolyhedralSet_closedDisk_three (frontier_closedDisk 3)
    isLocallyPlanar_diskBoundary_three (isPolyhedralSet_diskBoundary 3) (isCompact_diskBoundary 3)
    corner_mem_diskBoundary corner_mem_closure_interior

/-- A ball attached to the cube along a PL disk of the boundary close enough to a corner can be
cancelled. -/
example : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0), ∀ {W Δ S₂ : Set (Fin 3 → ℝ)}
    (_ : PLHomeo Δ (closedDisk 2)), Δ ⊆ diskBoundary 3 → Δ ⊆ ball ![1, 1, 1] δ →
      Nonempty (PLHomeo (closedDisk 3 ∪ W) (closedDisk 3)) → IsPLBallFilling 3 S₂ W → Δ ⊆ S₂ →
        closedDisk 3 ∩ W ⊆ Δ → Nonempty (PLHomeo (closedDisk 3) (closedDisk 3)) :=
  eventually_cancel isPolyhedralSet_closedDisk_three (frontier_closedDisk 3)
    isLocallyPlanar_diskBoundary_three (isPolyhedralSet_diskBoundary 3) (isCompact_diskBoundary 3)
    corner_mem_diskBoundary corner_mem_closure_interior

/-- The closure of the cube minus a face slab is polyhedral. -/
example : IsPolyhedralSet (closure (closedDisk 3 \ FCT.Geometry.prism (Icc 0 1) (closedDisk 2))) :=
  isPolyhedralSet_closedDisk_three.closure_sdiff (isPolyhedralSet_prism_Icc_closedDisk 0 1)


/-! ### Cancelling a ball attached to the cube along any PL disk (collar plan, step D) -/

/-- A ball attached to the cube along any PL disk of its boundary can be cancelled. -/
example {W Δ S₂ : Set (Fin 3 → ℝ)} (dΔ : PLHomeo Δ (closedDisk 2)) (hΔS : Δ ⊆ diskBoundary 3)
    (hB : Nonempty (PLHomeo (closedDisk 3 ∪ W) (closedDisk 3))) (hW : IsPLBallFilling 3 S₂ W)
    (hΔ₂ : Δ ⊆ S₂) (hMW : closedDisk 3 ∩ W ⊆ Δ) :
    IsPLBallFilling 3 (diskBoundary 3) (closedDisk 3) := by
  refine isPLBallFilling_of_attached isPolyhedralSet_closedDisk_three (frontier_closedDisk 3)
    isLocallyPlanar_diskBoundary_three (isPolyhedralSet_diskBoundary 3) (isCompact_diskBoundary 3)
    dΔ hΔS (fun x hx => ?_) hB hW hΔ₂ hMW
  rw [show closedDisk 3 = closedBall 0 1 from rfl, interior_closedBall _ one_ne_zero,
    closure_ball _ one_ne_zero]
  exact sphere_subset_closedBall (hΔS hx)

/-! ### The side analysis of a compression (step 10) -/

/-- The first coordinate, as a height. -/
noncomputable def heightZeroCLM : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0

theorem heightZeroCLM_ne_zero : heightZeroCLM ≠ 0 := fun h => by
  have := congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] ℝ => f (Pi.single 0 1)) h
  simp [heightZeroCLM] at this

/-- The complement of the seam is connected. -/
example : IsPreconnected seamᶜ :=
  isPreconnected_compl_of_subset_level heightZeroCLM_ne_zero
    (seamChart.isCompact (isCompact_closedDisk 2)) (r := 0) fun _ hx => hx.1

/-- The interior of the lower cube is connected, and the cube is the closure of its interior. -/
example : IsPreconnected (interior lowerCube) ∧ lowerCube ⊆ closure (interior lowerCube) :=
  ⟨lowerCube_isPLBallFilling.isPreconnected_interior,
    lowerCube_isPLBallFilling.subset_closure_interior⟩

/-- **The compression step for every triangulation of the cube boundary**: at a non-vertex level
meeting it, the cube boundary is compressed into two PL spheres of smaller measure, and it bounds a
PL ball as soon as both of them do. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hK : K.space = diskBoundary 3) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) {r₀ : ℝ}
    (hoff : ∀ v ∈ K.vertices, ℓ v ≠ r₀) (hne : (diskBoundary 3 ∩ {x | ℓ x = r₀}).Nonempty) :
    ∃ E D₁ D₂ : Set (Fin 3 → ℝ),
      Nonempty (PLHomeo (D₁ ∪ E) (diskBoundary 3)) ∧
        Nonempty (PLHomeo (D₂ ∪ E) (diskBoundary 3)) ∧
          ((∃ B₁, IsPLBallFilling 3 (D₁ ∪ E) B₁) → (∃ B₂, IsPLBallFilling 3 (D₂ ∪ E) B₂) →
            ∃ B, IsPLBallFilling 3 (diskBoundary 3) B) := by
  obtain ⟨E, -, D₁, D₂, -, -, -, h₁, h₂, -, hstep⟩ :=
    exists_compression_step hKf (PLHomeo.ofEq hK) hℓ (R := {r₀}) (fun r hr => by
      rw [Finset.mem_singleton] at hr
      exact hr ▸ hoff) (Finset.mem_singleton_self r₀) (hK ▸ hne)
  rw [hK] at hstep
  exact ⟨E, D₁, D₂, h₁, h₂, hstep⟩

/-- The two cubes glued along the seam, read as the union case of the side analysis: the interior
of the upper cube misses the lower cube. -/
example : ∀ x ∈ interior upperCube, x ∉ lowerCube := fun x hx hxl => by
  have h : x ∈ seam := by
    rw [← lowerCube_inter_upperCube]
    exact ⟨hxl, interior_subset hx⟩
  exact upperCube_isPLBallFilling.notMem_interior (seam_subset_frontier h).2 hx

/-- **The height induction on the tetrahedral sphere**: given the base case, the frontier of the
tetrahedron bounds a PL ball (through `ballFilling_three_of_baseCase`, not the convex case). -/
example (hB : AlexanderBaseCase) : ∃ B, IsPLBallFilling 3 (frontier tetra) B :=
  ballFilling_three_of_baseCase hB tetra_exists_plHomeo

/-- The cube boundary, through the height induction. -/
example (hB : AlexanderBaseCase) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_baseCase hB ⟨PLHomeo.refl _⟩

/-- A slab missing finitely many levels: two levels outside the height range of the cube boundary. -/
example : ∃ a b : ℝ, (∀ x ∈ diskBoundary 3, a < x 0 ∧ x 0 < b) ∧
    ∀ r ∈ ({-2, 2} : Finset ℝ), r ∉ Ioo a b := by
  have hR : ∀ r ∈ ({-2, 2} : Finset ℝ),
      diskBoundary 3 ∩ {x | (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ) x = r} = ∅ := by
    intro r hr
    refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hxr⟩ => ?_
    have h0 : |x 0| ≤ 1 := by
      have := norm_le_pi_norm x 0
      rw [diskBoundary, mem_sphere_zero_iff_norm] at hx
      rw [Real.norm_eq_abs] at this
      linarith
    simp only [ContinuousLinearMap.proj_apply, mem_ofPred_eq] at hxr
    rw [hxr] at h0
    rcases Finset.mem_insert.1 hr with rfl | hr
    · norm_num at h0
    · rw [Finset.mem_singleton] at hr
      subst hr
      norm_num at h0
  exact exists_slab_of_inter_level_eq_empty (isCompact_diskBoundary 3)
    (PLHomeo.refl _).isPreconnected_of_diskBoundary_three
    (PLHomeo.refl _).nonempty_of_diskBoundary_three hR

/-! ### Session 18b: cap families, the vertex-free base case, the one-vertex reduction -/

/-- The cube boundary is not planar. -/
example (h : ℝ) : ¬ diskBoundary 3 ⊆ {x : Fin 3 → ℝ | x 0 = h} :=
  not_subset_level isLocallyPlanar_diskBoundary_three (isCompact_diskBoundary 3)
    (diskBoundary_nonempty 3) h

/-- A closed copy of the cube boundary inside the cube boundary is all of it. -/
example {S : Set (Fin 3 → ℝ)} (φ : PLHomeo S (diskBoundary 3)) (hS : S ⊆ diskBoundary 3) :
    S = diskBoundary 3 :=
  (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo).eq_of_subset
    isLocallyPlanar_diskBoundary_three hS φ.isPolyhedralSet_of_diskBoundary.2.isClosed
    (PLHomeo.refl _).isPreconnected_of_diskBoundary_three φ.nonempty_of_diskBoundary_three

/-- **The vertex-free case on the cube boundary.** If a triangulated PL sphere `K₀` with no vertex
height in `(-2, 2)` contains the open lateral part of the cube boundary, then the cube boundary,
read as that lateral part capped by its top and bottom faces (a cap family at the heights `±1`),
bounds a PL ball by `exists_isPLBallFilling_of_vertexFree`. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    (hv : ∀ v ∈ K₀.vertices, v 0 ∉ Ioo (-2) 2)
    (hlat : diskBoundary 3 ∩ {x | |x 0| < 1} ⊆ K₀.space) :
    ∃ B, IsPLBallFilling 3 (diskBoundary 3) B := by
  classical
  have hℓ : heightZero ≠ 0 := fun h => by
    have := congrArg (fun f : (Fin 3 → ℝ) →L[ℝ] ℝ => f (Pi.single 0 1)) h
    simp [heightZero_apply] at this
  have hface : ∀ s : ℝ, |s| = 1 → FCT.Geometry.prism {s} (closedDisk 2) ⊆ diskBoundary 3 := by
    intro s hs x hx
    have h0 : x 0 = s := hx.1
    have ht : ‖Fin.tail x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx.2
    rw [diskBoundary, mem_sphere_zero_iff_norm]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_) ?_
    · refine Fin.cases ?_ (fun j => ?_) i
      · rw [Real.norm_eq_abs, h0, hs]
      · exact (norm_le_pi_norm (Fin.tail x) j).trans ht
    · have := norm_le_pi_norm x 0
      rw [Real.norm_eq_abs, h0, hs] at this
      exact this
  refine exists_isPLBallFilling_of_vertexFree (H := {-1, 1})
    (𝓔 := {FCT.Geometry.prism {-1} (closedDisk 2), FCT.Geometry.prism {1} (closedDisk 2)})
    hK₀f hK₀ hℓ hv ⟨PLHomeo.refl _⟩ (fun x hx => ?_) ⟨toFinite _, ?_, ?_, ?_, ?_⟩ ?_
  · have := norm_le_pi_norm x 0
    rw [mem_sphere_zero_iff_norm.1 hx, Real.norm_eq_abs] at this
    rw [mem_ofPred_eq, heightZero_apply]
    constructor <;> linarith [abs_le.1 this]
  · rintro E (rfl | rfl)
    · exact hface (-1) (by norm_num)
    · exact hface 1 (by norm_num)
  · rintro E (rfl | rfl)
    · exact ⟨-1, by simp, fun x hx => hx.1⟩
    · exact ⟨1, by simp, fun x hx => hx.1⟩
  · rintro E (rfl | rfl) <;> exact ⟨PLHomeo.levelPrism _ _⟩
  · refine (pairwiseDisjoint_singleton _ _).insert fun E hE _ => ?_
    rw [mem_singleton_iff.1 hE]
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 : x 0 = -1 := hx.1
    have h2 : x 0 = 1 := hx'.1
    linarith
  · intro x hx
    by_cases hx0 : |x 0| < 1
    · exact Or.inl (hlat ⟨hx, hx0⟩)
    · right
      have hle : |x 0| ≤ 1 := by
        have := norm_le_pi_norm x 0
        rwa [mem_sphere_zero_iff_norm.1 hx, Real.norm_eq_abs] at this
      have ht : ‖Fin.tail x‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
        have := norm_le_pi_norm x j.succ
        rwa [mem_sphere_zero_iff_norm.1 hx] at this
      rcases abs_eq (zero_le_one' ℝ) |>.1 (le_antisymm hle (not_lt.1 hx0)) with h | h
      · exact mem_sUnion.2 ⟨_, Or.inr rfl, ⟨h, mem_closedBall_zero_iff.2 ht⟩⟩
      · exact mem_sUnion.2 ⟨_, Or.inl rfl, ⟨h, mem_closedBall_zero_iff.2 ht⟩⟩

/-- **The cube boundary from the one-vertex base case**, through the height induction with cap
families. -/
example (h : AlexanderOneVertexCase) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_oneVertexCase h ⟨PLHomeo.refl _⟩

/-- The base case of HeightInduction.lean follows from the one-vertex base case. -/
example (h : AlexanderOneVertexCase) : AlexanderBaseCase :=
  alexanderBaseCase_of_oneVertexCase h

/-! ### Session 19b: the thin-piece reduction and the chamber form -/

/-- **The cube boundary from the thin-piece case**, through the two-level compression induction,
the one-vertex case and the height induction with cap families. -/
example (h : AlexanderThinPieceCase) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_thinPieceCase h ⟨PLHomeo.refl _⟩

/-- The one-vertex case follows from the thin-piece case. -/
example (h : AlexanderThinPieceCase) : AlexanderOneVertexCase :=
  alexanderOneVertexCase_of_thinPieceCase h

/-- The chamber of the closed cube is its interior, and its closure is the cube (unconditional). -/
example : closure (interior (closedDisk 3)) = closedDisk 3 ∧
    interior (closedDisk 3) ∪ (closedDisk 3)ᶜ = (diskBoundary 3)ᶜ :=
  ⟨(isPLBallFilling_closedDisk 3).chamber.2.2.2.2.2.2.2,
    (isPLBallFilling_closedDisk 3).chamber.2.2.2.2.2.1⟩

/-- **The chamber form for the cube boundary, conditional on the thin-piece case.** -/
example (h : AlexanderThinPieceCase) : ∃ U V : Set (Fin 3 → ℝ), IsOpen U ∧ IsOpen V ∧
    IsConnected U ∧ Bornology.IsBounded U ∧ Disjoint U V ∧ U ∪ V = (diskBoundary 3)ᶜ ∧
    closure U = U ∪ diskBoundary 3 ∧ IsPLBallFilling 3 (diskBoundary 3) (closure U) :=
  plSchoenfliesChamber_of_thinPieceCase h ⟨PLHomeo.refl _⟩

/-! ### Session 20a: the petal count and the petal induction -/

/-- **The petal count does not depend on the triangulation**: at a vertex `p` alone at its level,
the petal count of a triangulated PL sphere is the number of petals of the S1 slice, and twice it is
the number of crossing points of the opposite edges of the triangles at `p`. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (R : PLHomeo K.space (diskBoundary 3)) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {p : Fin 3 → ℝ}
    (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p) :
    2 * petalCount K.space ∅ ℓ p = {y | y ∈ slicePoints K ℓ (ℓ p) ∧ y ≠ p ∧ ∃ t ∈ K.faces,
      t.card = 3 ∧ p ∈ t ∧ y ∈ convexHull ℝ (t : Set (Fin 3 → ℝ))}.ncard := by
  obtain ⟨L, P, hL, hP, hLd, hLP, hPP, hU, hcount⟩ :=
    exists_vertex_slice_polygons_of_homeomorph hKf R.homeo ℓ hpK hoff
  rw [petalCount_eq_card hL hP hLd hLP hPP hU, hcount]

/-- A sphere missing the vertex has no petals there. -/
example (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (A : Set (Fin 3 → ℝ)) : petalCount (diskBoundary 3) A ℓ 0 = 0 :=
  petalCount_eq_zero_of_notMem (isCompact_diskBoundary 3).isClosed A ℓ (by simp [diskBoundary])

/-- **The cube boundary from the petal reduction**, through the petal induction and the thin-piece
reduction. -/
example (h : AlexanderPetalReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_petalReduction h ⟨PLHomeo.refl _⟩

/-- The thin-piece case follows from the petal reduction. -/
example (h : AlexanderPetalReduction) : AlexanderThinPieceCase :=
  alexanderThinPieceCase_of_petalReduction h

/-! ### Session 21a: relaxed caps and free compressions at the vertex level -/

/-- **The S1 slice of a triangulated sphere at a vertex is level data**, with the counts of the
petal induction. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (R : PLHomeo K.space (diskBoundary 3)) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {p : Fin 3 → ℝ}
    (hpK : p ∈ K.vertices) (hoff : ∀ v ∈ K.vertices, v ≠ p → ℓ v ≠ ℓ p) :
    ∃ L P : Finset (List (Fin 3 → ℝ)), IsVertexLevelData K.space ∅ ℓ p L P ∧
      levelPieceCount K.space ∅ ℓ p = (L ∪ P).card ∧ petalCount K.space ∅ ℓ p = P.card := by
  obtain ⟨L, P, hL, hP, hLd, hLP, hPP, hU, -⟩ :=
    exists_vertex_slice_polygons_of_homeomorph hKf R.homeo ℓ hpK hoff
  have hD := IsVertexLevelData.of_slice hL hP hLd hLP hPP hU
  exact ⟨L, P, hD, hD.levelPieceCount_eq, hD.petalCount_eq⟩

/-- A cap family is a relaxed cap family, at any vertex. -/
example (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) (H : Finset ℝ) (S : Set (Fin 3 → ℝ))
    (𝓔 : Set (Set (Fin 3 → ℝ))) (h : IsCapFamily ℓ H S 𝓔) (p : Fin 3 → ℝ) :
    IsPetalCapFamily ℓ H p S 𝓔 :=
  h.isPetalCapFamily p

/-- The relaxed thin-piece statement gives the thin-piece statement. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} (h : AlexanderPetalThinAt K₀ ℓ p δ) : AlexanderThinPieceAt K₀ ℓ p δ :=
  alexanderThinPieceAt_of_petalThinAt h

/-- **The cube boundary from the relaxed petal reduction**, through the free compressions, the
relaxed petal induction and the one-vertex reduction without caps at the vertex level. -/
example (h : AlexanderPetalBlockedReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_petalBlockedReduction h ⟨PLHomeo.refl _⟩

/-- The relaxed petal reduction is equivalent to Alexander's theorem, and so to the petal reduction
of session 20a. -/
example : AlexanderPetalBlockedReduction ↔ AlexanderPetalReduction :=
  alexanderPetalBlockedReduction_iff.trans alexanderPetalReduction_iff.symm

/-! ### Session 20b: the thin piece at local extrema -/

/-- **The thin piece at the top vertex bounds a ball, unconditionally**: a vertex of highest height
of a triangulated PL sphere is a local maximum. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices)
    (htop : ∀ v ∈ K₀.vertices, ℓ v ≤ ℓ p) : ∃ δ > 0, AlexanderThinPieceAt K₀ ℓ p δ :=
  alexanderThinPieceAt_of_localMax hK₀f hK₀ hℓ hp fun σ hσ _ v hv hvp => by
    have hvK : v ∈ K₀.vertices := K₀.down_closed hσ (Finset.singleton_subset_iff.2 hv) (by simp)
    exact lt_of_le_of_ne (htop v hvK) fun he => hvp (hinj hvK hp he)

/-- The thin piece at the bottom vertex bounds a ball, unconditionally. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices)
    (hbot : ∀ v ∈ K₀.vertices, ℓ p ≤ ℓ v) : ∃ δ > 0, AlexanderThinPieceAt K₀ ℓ p δ :=
  alexanderThinPieceAt_of_localMin hK₀f hK₀ hℓ hp fun σ hσ _ v hv hvp => by
    have hvK : v ∈ K₀.vertices := K₀.down_closed hσ (Finset.singleton_subset_iff.2 hv) (by simp)
    exact lt_of_le_of_ne (hbot v hvK) fun he => hvp (hinj hp hvK he).symm

/-- **The cube boundary from the saddle-piece case.** -/
example (h : AlexanderSaddlePieceCase) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddlePieceCase h ⟨PLHomeo.refl _⟩

/-- The thin-piece case follows from the saddle-piece case. -/
example (h : AlexanderSaddlePieceCase) : AlexanderThinPieceCase :=
  alexanderThinPieceCase_of_saddlePieceCase h

/-- The vertex-free stack bridge of SlabStack.lean through the edge condition. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) {a b : ℝ} (hv : ∀ v ∈ K.vertices, v 0 ∉ Icc a b) (hab : a ≤ b)
    {x : Fin 3 → ℝ} (hx : x ∈ K.space) (hxab : x 0 ∈ Icc a b) :
    ∃ n p w, IsStackPlanar n p w ∧ (∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n p w t)) ∧
      connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x = stackSide n p w a b :=
  exists_stack_of_slab_of_edge hKf (fun _ _ => hS.isSurfaceEdgeAt (by norm_num) hKf) hv hab hx hxab

/-! ### Session 21b: the merged lines, the saddle bridge and the components off the vertex -/

/-- **The cube boundary from the petal reduction at the saddle vertices.** -/
example (h : AlexanderSaddlePetalReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddlePetalReduction h ⟨PLHomeo.refl _⟩

/-- **The cube boundary from the core reduction at the saddle vertices.** -/
example (h : AlexanderSaddleCoreReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleCoreReduction h ⟨PLHomeo.refl _⟩

/-- The saddle bridge: the two Props of the petal induction at the saddles give the saddle case. -/
example (h : AlexanderSaddlePetalReduction) : AlexanderSaddlePieceCase :=
  alexanderSaddlePieceCase_of_saddlePetalReduction h

/-- Nothing is removed by the faces off the empty set. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} : (offComplex K ∅).faces = K.faces := by
  ext s
  simp [mem_offComplex_faces]

/-- **The components of a slab through a vertex, off the component of the vertex, are stacks**,
for any triangulated surface. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} {a b : ℝ} (hpK : p ∈ K.space)
    (hpI : p 0 ∈ Icc a b) (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {x : Fin 3 → ℝ}
    (hx : x ∈ K.space) (hxI : x 0 ∈ Icc a b) (hxN : x ∉ vertexComponent K heightZero p a b) :
    ∃ n q w, IsStackPlanar n q w ∧ (∀ t ∈ Icc a b, IsSimplePolygon (stackPolygon n q w t)) ∧
      connectedComponentIn (K.space ∩ {y | y 0 ∈ Icc a b}) x = stackSide n q w a b :=
  exists_stack_of_slab_offComplex hKf (fun _ _ => hS.isSurfaceEdgeAt (by norm_num) hKf) hpK hpI hv
    hx hxI hxN

/-- The petal-free thin pieces at any vertex follow from the core. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hK₀f : K₀.faces.Finite)
    (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3))) {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ} (hp : p ∈ K₀.vertices) {δ : ℝ} (hδ : 0 < δ)
    (hc : ThinPieceCoreAt K₀ ℓ p δ) : ∃ δ > 0, ThinPiecePetalFreeAt K₀ ℓ p δ :=
  exists_thinPiecePetalFreeAt_of_core hK₀f hK₀ hℓ hinj hp ⟨δ, hδ, hc⟩

/-- **The cube boundary from the relaxed reduction at the saddle vertices** (session 21a on top of
21b): the level-cap step is not needed. -/
example (h : AlexanderSaddleRelaxReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRelaxReduction h ⟨PLHomeo.refl _⟩

/-! ### Session 22b: the tube argument inside the component of the vertex -/

/-- The core of the thin piece at any vertex follows from the rim-stack case. -/
example (h : RimStackFillingZero) {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ}
    (hp : p ∈ K₀.vertices) : ∃ δ > 0, ThinPieceCoreAt K₀ ℓ p δ :=
  exists_thinPieceCoreAt_of_rimStackFilling h hK₀f hK₀ hℓ hinj hp

/-- The cube boundary bounds a ball, from the rim reduction. -/
example (h : AlexanderSaddleRimReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRimReduction h ⟨PLHomeo.refl _⟩

/-- **The tube argument above a vertex** for any triangulated surface: a sphere with a point
above the vertex off the cap heights bounds a ball or contains a rim stack. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} {a b : ℝ} (hpI : p 0 ∈ Icc a b)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b) {x : Fin 3 → ℝ}
    (hxS : x ∈ S) (hpx : p 0 < x 0) (hcov : S ⊆ K.space) :
    (∃ B, IsPLBallFilling 3 S B) ∨ ∃ n E β, IsRimStack K p b S ∅ n E β :=
  exists_isPLBallFilling_or_isRimStack_zero hKf hKS hpI hv φ hSab (IsCapFamily.empty _ ∅ S)
    (fun _ hy => Or.inl (hcov hy)) hxS (Finset.notMem_empty _) hpx

/-! ### Session 22a: pushing a level cap off its level -/

/-- The fibre profile of the push is inverted by the drop profile, for all parameters. -/
example (c u t : ℝ) : (t + capLiftAmt c u t) - capDropAmt c u (t + capLiftAmt c u t) = t := by
  rw [capDropAmt_add_capLiftAmt]; ring

/-- **The cone push of a half-space.** Pushing the closed upper half-space `{0 ≤ x₀}` off its
boundary plane with the height `min (1/2) ‖y‖` (a cone from the origin) and thickness `1` gives a
set meeting the plane only in the origin. -/
example : ∃ (v : Fin 3 → ℝ) (hv : ContinuousLinearMap.proj (R := ℝ) 0 v = 1)
    (hg : TauCeti.IsPLOn (fun _ : Fin 3 → ℝ => (1 : ℝ)) univ)
    (hφ : TauCeti.IsPLOn (fun y : Fin 3 → ℝ => min (1 / 2) ‖y‖) univ),
    levelPush hv 0 hg hφ '' {x | 0 ≤ x 0} ∩ {x | ContinuousLinearMap.proj (R := ℝ) 0 x = 0} =
      {0} := by
  set ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hv : ℓ (Pi.single 0 1) = 1 := by simp [ℓ]
  have hg : TauCeti.IsPLOn (fun _ : Fin 3 → ℝ => (1 : ℝ)) univ := isPLOn_const 1 univ
  have hφ : TauCeti.IsPLOn (fun y : Fin 3 → ℝ => min (1 / 2) ‖y‖) univ :=
    (isPLOn_const _ univ).min (isPLOn_norm_fin univ)
  refine ⟨Pi.single 0 1, hv, hg, hφ, ?_⟩
  have hproj : ∀ x : Fin 3 → ℝ, ℓ x = 0 → pushProj ℓ (Pi.single 0 1) x = x := fun x hx => by
    rw [pushProj, hx, zero_smul, sub_zero]
  have hd : IsCapPushData ℓ (Pi.single 0 1) 0 1 (fun _ => 1) (fun y => min (1 / 2) ‖y‖)
      {x | 0 ≤ x 0} {x | x 0 = 0} {x | 0 ≤ x 0 ∧ x 0 < 1} 0 :=
    { subset_collar := fun x hx =>
        ⟨(show x 0 = 0 from hx).ge, by rw [show x 0 = 0 from hx]; norm_num⟩
      collar_subset := fun x hx => hx.1
      level := fun x hx => hx
      collar_level := fun x hx => hx.2
      collar_ge := fun x hx => hx.1
      collar_lt := fun x hx => by change x 0 < 0 + 1; linarith [hx.2]
      le_eps := fun _ => le_rfl
      pos := fun x hx hx0 => by
        rw [hproj x hx]
        exact lt_min (by norm_num) (norm_pos_iff.2 hx0)
      at_vertex := by rw [hproj 0 (map_zero ℓ), norm_zero, min_eq_right (by norm_num)]
      half := fun x _ => by
        have := min_le_left (1 / 2 : ℝ) ‖pushProj ℓ (Pi.single 0 1) x‖
        linarith
      fix := fun x hx hxE => Or.inr (by
        have hx1 : 1 ≤ x 0 := by
          by_contra h'
          exact hxE ⟨hx, by linarith⟩
        rw [show ℓ x - 0 = x 0 by simp [ℓ], abs_of_nonneg (by linarith)]
        exact hx1) }
  rw [hd.image_inter_level]
  ext x
  simp only [mem_union, mem_sdiff, mem_inter_iff, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro (⟨⟨_, h₁⟩, h₂⟩ | ⟨_, h₃⟩)
    · exact absurd (show x 0 = 0 by simpa [ℓ] using h₁) h₂
    · exact h₃
  · rintro rfl
    exact Or.inr ⟨by simp, rfl⟩

/-- **The cone-cap push from the named local step**: a flat cap at the level of `p` is replaced
by a cone cap, with the ball equivalence and the new slice. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} (hpush : PetalCapPushAt K₀ ℓ p δ) {H : Finset ℝ} {a b c d : ℝ}
    {S : Set (Fin 3 → ℝ)} {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) {ε : ℝ} (hε : 0 < ε) (hεa : a ≤ ℓ p - ε) (hεb : ℓ p + ε ≤ b)
    (hεc : c < ℓ p - ε) (hεd : ℓ p + ε < d) :
    ∃ S', ((∃ B, IsPLBallFilling 3 S B) ↔ ∃ B, IsPLBallFilling 3 S' B) ∧
      S' ∩ {x | ℓ x = ℓ p} = ((S ∩ {x | ℓ x = ℓ p}) \ E) ∪ (E ∩ {p}) := by
  obtain ⟨E', S', C, hC, -⟩ :=
    exists_isConeCapPush_of_petalCapPushAt hpush hI hD hE hEl hε hεa hεb hεc hεd
  exact ⟨S', hC.filling_iff, hC.inter_level⟩

/-- **The cube boundary from the relaxed reduction at the saddle vertices** (session 21a on top of
21b): the level-cap step is not needed. -/
example (h : AlexanderSaddleRelaxReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRelaxReduction h ⟨PLHomeo.refl _⟩

/-! ### Session 23b: rim stacks end on a level cap -/

/-- The rim-stack case from the rim-cap case. -/
example (h : RimCapFillingZero) : RimStackFillingZero := rimStackFillingZero_of_rimCapFilling h

/-- The cube boundary from the rim-cap reduction on the relaxed line. -/
example (h : AlexanderSaddleRimCapReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRimCapReduction h ⟨PLHomeo.refl _⟩

/-- **Finitely many petals** at a vertex of any triangulated surface, for a sphere lying near the
vertex in the surface (no cap through the vertex). -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices)
    (hoff : ∀ v ∈ K.vertices, v ≠ p → v 0 ≠ p 0) {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) (hSK : S ⊆ K.space) :
    {C ∈ componentsIn (vertexLevelRest S ∅ heightZero p) | p ∈ closure C}.Finite :=
  finite_petals_of_inter_subset hKf hKS hpK (ℓ := heightZero) hoff
    (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo)
    φ.isPolyhedralSet_of_diskBoundary.2.isClosed isPolyhedralSet_empty (empty_subset _)
    isOpen_univ (mem_univ p) (fun _ hx => Or.inl (hSK hx.1)) (fun _ hx => hx.1)

/-- **The surface itself has a petal at a saddle-type vertex**: a vertex with a face through it
meeting its level elsewhere. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices)
    (hoff : ∀ v ∈ K.vertices, v ≠ p → v 0 ≠ p 0) {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K.faces)
    (hpσ : p ∈ σ) {y : Fin 3 → ℝ} (hy : y ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)))
    (hyl : y 0 = p 0) (hyp : y ≠ p) : petalCount K.space ∅ heightZero p ≠ 0 :=
  petalCount_ne_zero_of_inter_eq hKf hKS hpK (ℓ := heightZero) hoff isOpen_univ (mem_univ p)
    (fun _ hx => hx.1) (fun _ hx => hx.1) (empty_disjoint _) hσ hpσ hy hyl hyp

/-! ### Session 22b: the tube argument inside the component of the vertex -/

/-- The core of the thin piece at any vertex follows from the rim-stack case. -/
example (h : RimStackFillingZero) {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)}
    (hK₀f : K₀.faces.Finite) (hK₀ : Nonempty (PLHomeo K₀.space (diskBoundary 3)))
    {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) (hinj : InjOn ℓ K₀.vertices) {p : Fin 3 → ℝ}
    (hp : p ∈ K₀.vertices) : ∃ δ > 0, ThinPieceCoreAt K₀ ℓ p δ :=
  exists_thinPieceCoreAt_of_rimStackFilling h hK₀f hK₀ hℓ hinj hp

/-- The cube boundary bounds a ball, from the rim reduction. -/
example (h : AlexanderSaddleRimReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRimReduction h ⟨PLHomeo.refl _⟩

/-- **The tube argument above a vertex** for any triangulated surface: a sphere with a point
above the vertex off the cap heights bounds a ball or contains a rim stack. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} {a b : ℝ} (hpI : p 0 ∈ Icc a b)
    (hv : ∀ v ∈ K.vertices, v ≠ p → v 0 ∉ Icc a b) {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) (hSab : ∀ x ∈ S, a < x 0 ∧ x 0 < b) {x : Fin 3 → ℝ}
    (hxS : x ∈ S) (hpx : p 0 < x 0) (hcov : S ⊆ K.space) :
    (∃ B, IsPLBallFilling 3 S B) ∨ ∃ n E β, IsRimStack K p b S ∅ n E β :=
  exists_isPLBallFilling_or_isRimStack_zero hKf hKS hpI hv φ hSab (IsCapFamily.empty _ ∅ S)
    (fun _ hy => Or.inl (hcov hy)) hxS (Finset.notMem_empty _) hpx

/-! ### Session 23a: the thickness, the height and the side of the cone push -/

/-- The square boundary minus a point is preconnected (a circle minus a compact preconnected
set). -/
example (w : Fin 2 → ℝ) : IsPreconnected (diskBoundary 2 \ {w}) := by
  have h := isPreconnected_sdiff_of_homeomorph (Homeomorph.refl (diskBoundary 2))
    (inter_subset_left (s := diskBoundary 2) (t := {w}))
    ((Set.finite_singleton w).subset inter_subset_right).isCompact
    (Set.Subsingleton.isPreconnected (subsingleton_singleton.anti inter_subset_right))
  rwa [Set.sdiff_self_inter] at h

/-- **The functions of the cone push for a flat square cap** with nothing else around: the height
is positive on the cap off the apex. -/
example : ∃ g φ : (Fin 3 → ℝ) → ℝ, TauCeti.IsPLOn g univ ∧ TauCeti.IsPLOn φ univ ∧
    (∀ y, g y ≤ 1) ∧ ∀ x ∈ {x : Fin 3 → ℝ | x 0 = 0 ∧ ‖x‖ ≤ 1}, x ≠ 0 →
      0 < φ (pushProj (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0)
        (Pi.single 0 1) x) := by
  set E : Set (Fin 3 → ℝ) := {x | x 0 = 0 ∧ ‖x‖ ≤ 1}
  have hcl : IsClosed E := by
    have := (isClosed_eq (continuous_apply (0 : Fin 3)) (continuous_const (y := (0 : ℝ)))).inter
      (isClosed_le (continuous_norm (E := Fin 3 → ℝ)) (continuous_const (y := (1 : ℝ))))
    exact this
  have hEc : IsCompact E := (isCompact_closedBall (0 : Fin 3 → ℝ) 1).of_isClosed_subset hcl
    fun x hx => mem_closedBall_zero_iff.2 hx.2
  have hcone : IsLocalCone E 0 1 := fun w _ t ht htw hw => by
    rw [zero_add] at hw ⊢
    refine ⟨?_, htw⟩
    change t * w 0 = 0
    rw [hw.1, mul_zero]
  obtain ⟨g, φ, hg, hφ, hgε, hpos, -⟩ := exists_capPush_functions
    (ℓ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) (v := Pi.single 0 1)
    (p := 0) (F := ∅) hEc isClosed_empty (fun x hx => by
      change x 0 = (0 : Fin 3 → ℝ) 0
      exact hx.1) (by simp) one_pos hcone
    (fun _ _ _ _ _ h => absurd h (notMem_empty _)) one_pos
  exact ⟨g, φ, hg, hφ, hgε, hpos⟩

/-- **The sphere leaves a flat cap at the level of the vertex on one side**, the same along the
cap. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} {L P : Finset (List (Fin 3 → ℝ))}
    (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔)
    (hD : IsVertexLevelData S (levelCaps 𝓔 ℓ p) ℓ p L P) {E : Set (Fin 3 → ℝ)} (hE : E ∈ 𝓔)
    (hEl : E ⊆ {x | ℓ x = ℓ p}) :
    ∃ ℓ' : (Fin 3 → ℝ) →L[ℝ] ℝ, (ℓ' = ℓ ∨ ℓ' = -ℓ) ∧
      ∀ q ∈ E, q ≠ p → ∀ᶠ x in nhds q, x ∈ S → x ∉ E → ℓ' p < ℓ' x :=
  hI.exists_side hℓ hD hE hEl

/-- **The push step from the collar step on the side of the cap**, and from the collar step. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} (h : PetalCapCollarSideAt K₀ ℓ p δ) :
    PetalCapCollarAt K₀ ℓ p δ ∧ PetalCapPushAt K₀ ℓ p δ :=
  ⟨petalCapCollarAt_of_collarSideAt hℓ h, petalCapPushAt_of_collarSideAt hℓ h⟩


/-! ### Session 24b: the bottom of a rim stack lies in the level cap -/

/-- The rim-cap case from the rim-disk case. -/
example (h : RimDiskFillingZero) : RimCapFillingZero := rimCapFillingZero_of_rimDiskFilling h

/-- The cube boundary from the rim-disk reduction on the relaxed line. -/
example (h : AlexanderSaddleRimDiskReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRimDiskReduction h ⟨PLHomeo.refl _⟩

/-- **A horizontal disk of the cube boundary is not flat in a segment**: the open piece of the
plane `{x₀ = 1}` near the centre of the top face is not a segment. -/
example (x y : Fin 3 → ℝ) :
    ¬ ball (![1, 0, 0] : Fin 3 → ℝ) (1 / 2) ∩ {w | w 0 = 1} ⊆ segment ℝ x y :=
  not_ball_inter_level_subset_segment (by norm_num) (by simp)

/-- **Lower pages**: a convex set inside the cube boundary lies in a closed subset of it that is
locally planar, or misses it, when the two agree near the set (here, the whole sphere). -/
example {L : Set (Fin 3 → ℝ)} (hL : IsPreconnected L) (hLS : L ⊆ diskBoundary 3) :
    L ⊆ diskBoundary 3 ∨ Disjoint L (diskBoundary 3) :=
  subset_or_disjoint_of_isPreconnected isLocallyPlanar_diskBoundary_three
    isLocallyPlanar_diskBoundary_three isClosed_sphere isOpen_univ (fun _ hx => hx.1) hL hLS
    (subset_univ _)

/-! ### Session 24d: cone caps in the relaxed petal induction -/

/-- The square minus its centre is preconnected, and the centre is in its closure. -/
example : IsPreconnected (closedDisk 2 \ {0}) ∧ (0 : Fin 2 → ℝ) ∈ closure (closedDisk 2 \ {0}) :=
  ⟨isPreconnected_closedDisk_two_sdiff 0,
    closedDisk_two_subset_closure_sdiff 0 (Metric.mem_closedBall_self zero_le_one)⟩

/-- **A PL disk on one side of two closed sets meeting on it in one point**: the square and the
closed half-planes `x₀ + x₁ ≥ -2`, `x₀ + x₁ ≤ -2`, which meet on it in the corner `(-1, -1)`. -/
example : closedDisk 2 ⊆ {x : Fin 2 → ℝ | -2 ≤ x 0 + x 1} ∨
    closedDisk 2 ⊆ {x : Fin 2 → ℝ | x 0 + x 1 ≤ -2} := by
  refine (PLHomeo.refl (closedDisk 2)).subset_or_subset_of_puncture_closedDisk
    (isClosed_le continuous_const ((continuous_apply 0).add (continuous_apply 1)))
    (isClosed_le ((continuous_apply 0).add (continuous_apply 1)) continuous_const) ?_
    (q := ![-1, -1]) ?_
  · intro x _
    rcases le_total (-2) (x 0 + x 1) with h | h
    · exact Or.inl h
    · exact Or.inr h
  · rintro x ⟨hx, h₁, h₂⟩
    change -2 ≤ x 0 + x 1 at h₁
    change x 0 + x 1 ≤ -2 at h₂
    have hx' : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have h0 : -1 ≤ x 0 := by
      have := norm_le_pi_norm x 0; rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (x 0)]
    have h1 : -1 ≤ x 1 := by
      have := norm_le_pi_norm x 1; rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (x 1)]
    ext i
    fin_cases i <;> simp <;> linarith

/-- A relaxed thin piece is a thin piece with no cone caps, and back. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    {p : Fin 3 → ℝ} {δ : ℝ} {H : Finset ℝ} {a b c d : ℝ} {S : Set (Fin 3 → ℝ)}
    {𝓔 : Set (Set (Fin 3 → ℝ))} (hI : IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔) :
    IsPetalThinInput K₀ ℓ p δ H a b c d S 𝓔 :=
  hI.isConeThinInput.isPetalThinInput

/-- **Every relaxed thin piece with level data bounds a ball** from the cone-cap Props, and the
blocked Prop and the push step of 22a follow. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} (hf : ThinPiecePetalFreeAt K₀ ℓ p δ)
    (hc : ConeCapPetalFreeAt K₀ ℓ p δ) (hpush : ConeCapPushAt K₀ ℓ p δ) :
    PetalThinBlockedAt K₀ ℓ p δ ∧ PetalCapPushAt K₀ ℓ p δ :=
  ⟨petalThinBlockedAt_of_coneThin hℓ (coneThinFreeAt_of_petalFree_of_coneFree hf hc) hpush,
    petalCapPushAt_of_coneCapPushAt hpush⟩

/-- **Alexander's theorem from the cone-cap reduction at the saddle vertices.** -/
example (h : AlexanderSaddleConeReduction) : BallFilling 3 :=
  ballFilling_three_of_saddleConeReduction h

example (h : AlexanderSaddleConeCollarReduction) : BallFilling 3 :=
  ballFilling_three_of_saddleConeCollarReduction h

/-! ### Session 24a: the collar of a flat cap from a cutting circle -/

/-- The square minus any point, and a PL disk minus any point, are preconnected. -/
example (z : Fin 2 → ℝ) : IsPreconnected (closedDisk 2 \ {z}) :=
  isPreconnected_closedDisk_two_sdiff_singleton z

example {E : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2)) (p : Fin 3 → ℝ) :
    IsPreconnected (E \ {p}) :=
  Ψ.isPreconnected_sdiff_singleton p

/-- **The cube boundary is triangulated with the origin of a face as a vertex.** -/
example : ∃ T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), T.faces.Finite ∧
    T.space = diskBoundary 3 ∧ ∀ σ ∈ T.faces,
      (Pi.single 0 1 : Fin 3 → ℝ) ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) →
        (Pi.single 0 1 : Fin 3 → ℝ) ∈ σ :=
  (isPolyhedralSet_diskBoundary 3).exists_simplicialComplex_vertex (isCompact_diskBoundary 3) _

/-- **The cutting circle**: for a PL disk `E` in a PL 2-sphere and a region `W ⊇ E` of `S` cut
off by a PL circle `C` meeting `E` in at most `p`, the side of `C` containing `E` is a PL disk in
`W`. -/
example {S E W C : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (R : PLHomeo S (diskBoundary 3))
    (Ψ : PLHomeo E (closedDisk 2)) (φ : PLHomeo C (diskBoundary 2)) (hWS : W ⊆ S)
    (hWc : IsClosed W) (hEW : E ⊆ W) (hCW : C ⊆ W) (hEC : E ∩ C ⊆ {p})
    (hopen : ∀ x ∈ W, x ∉ C → ∀ᶠ y in nhds x, y ∈ S → y ∈ W) :
    ∃ E' : Set (Fin 3 → ℝ), Nonempty (PLHomeo E' (closedDisk 2)) ∧ E ⊆ E' ∧ E' ⊆ W := by
  obtain ⟨E', -, hE', hEE', hE'W, -⟩ := exists_disk_of_cuttingCircle R Ψ φ hWS hWc hEW hCW hEC hopen
  exact ⟨E', hE', hEE', hE'W⟩

/-- **The push step from the frontier circle of the collar region**, through the cutting circle
and the collar on the side of the cap. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} (h : PetalCapFrontierCircleAt K₀ ℓ p δ) :
    PetalCapCircleSideAt K₀ ℓ p δ ∧ PetalCapCollarSideAt K₀ ℓ p δ ∧ PetalCapPushAt K₀ ℓ p δ :=
  ⟨petalCapCircleSideAt_of_frontierCircleAt h,
    petalCapCollarSideAt_of_circleSideAt (petalCapCircleSideAt_of_frontierCircleAt h),
    petalCapPushAt_of_frontierCircleAt hℓ h⟩

/-- **The push step from the generic cutting circle** (the form that also serves cone caps). -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} (h : CapCollarCircleAt) : PetalCapPushAt K₀ ℓ p δ :=
  petalCapPushAt_of_capCollarCircleAt hℓ h

/-- **The cube boundary from the relaxed reduction at the saddle vertices** (session 21a on top of
21b): the level-cap step is not needed. -/
example (h : AlexanderSaddleRelaxReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRelaxReduction h ⟨PLHomeo.refl _⟩

/-! ### Session 23b: rim stacks end on a level cap -/

/-- The rim-stack case from the rim-cap case. -/
example (h : RimCapFillingZero) : RimStackFillingZero := rimStackFillingZero_of_rimCapFilling h

/-- The cube boundary from the rim-cap reduction on the relaxed line. -/
example (h : AlexanderSaddleRimCapReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRimCapReduction h ⟨PLHomeo.refl _⟩

/-- **Finitely many petals** at a vertex of any triangulated surface, for a sphere lying near the
vertex in the surface (no cap through the vertex). -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices)
    (hoff : ∀ v ∈ K.vertices, v ≠ p → v 0 ≠ p 0) {S : Set (Fin 3 → ℝ)}
    (φ : PLHomeo S (diskBoundary 3)) (hSK : S ⊆ K.space) :
    {C ∈ componentsIn (vertexLevelRest S ∅ heightZero p) | p ∈ closure C}.Finite :=
  finite_petals_of_inter_subset hKf hKS hpK (ℓ := heightZero) hoff
    (isLocallyPlanar_of_homeomorph_diskBoundary φ.homeo)
    φ.isPolyhedralSet_of_diskBoundary.2.isClosed isPolyhedralSet_empty (empty_subset _)
    isOpen_univ (mem_univ p) (fun _ hx => Or.inl (hSK hx.1)) (fun _ hx => hx.1)

/-- **The surface itself has a petal at a saddle-type vertex**: a vertex with a face through it
meeting its level elsewhere. -/
example {K : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} (hKf : K.faces.Finite)
    (hKS : IsLocallyPlanar K.space) {p : Fin 3 → ℝ} (hpK : p ∈ K.vertices)
    (hoff : ∀ v ∈ K.vertices, v ≠ p → v 0 ≠ p 0) {σ : Finset (Fin 3 → ℝ)} (hσ : σ ∈ K.faces)
    (hpσ : p ∈ σ) {y : Fin 3 → ℝ} (hy : y ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)))
    (hyl : y 0 = p 0) (hyp : y ≠ p) : petalCount K.space ∅ heightZero p ≠ 0 :=
  petalCount_ne_zero_of_inter_eq hKf hKS hpK (ℓ := heightZero) hoff isOpen_univ (mem_univ p)
    (fun _ hx => hx.1) (fun _ hx => hx.1) (empty_disjoint _) hσ hpσ hy hyl hyp


/-! ### Session 24b: the bottom of a rim stack lies in the level cap -/

/-- The rim-cap case from the rim-disk case. -/
example (h : RimDiskFillingZero) : RimCapFillingZero := rimCapFillingZero_of_rimDiskFilling h

/-- The cube boundary from the rim-disk reduction on the relaxed line. -/
example (h : AlexanderSaddleRimDiskReduction) : ∃ B, IsPLBallFilling 3 (diskBoundary 3) B :=
  ballFilling_three_of_saddleRimDiskReduction h ⟨PLHomeo.refl _⟩

/-- **A horizontal disk of the cube boundary is not flat in a segment**: the open piece of the
plane `{x₀ = 1}` near the centre of the top face is not a segment. -/
example (x y : Fin 3 → ℝ) :
    ¬ ball (![1, 0, 0] : Fin 3 → ℝ) (1 / 2) ∩ {w | w 0 = 1} ⊆ segment ℝ x y :=
  not_ball_inter_level_subset_segment (by norm_num) (by simp)

/-- **Lower pages**: a convex set inside the cube boundary lies in a closed subset of it that is
locally planar, or misses it, when the two agree near the set (here, the whole sphere). -/
example {L : Set (Fin 3 → ℝ)} (hL : IsPreconnected L) (hLS : L ⊆ diskBoundary 3) :
    L ⊆ diskBoundary 3 ∨ Disjoint L (diskBoundary 3) :=
  subset_or_disjoint_of_isPreconnected isLocallyPlanar_diskBoundary_three
    isLocallyPlanar_diskBoundary_three isClosed_sphere isOpen_univ (fun _ hx => hx.1) hL hLS
    (subset_univ _)

/-! ### Session 24a: the collar of a flat cap from a cutting circle -/

/-- The square minus any point, and a PL disk minus any point, are preconnected. -/
example (z : Fin 2 → ℝ) : IsPreconnected (closedDisk 2 \ {z}) :=
  isPreconnected_closedDisk_two_sdiff_singleton z

example {E : Set (Fin 3 → ℝ)} (Ψ : PLHomeo E (closedDisk 2)) (p : Fin 3 → ℝ) :
    IsPreconnected (E \ {p}) :=
  Ψ.isPreconnected_sdiff_singleton p

/-- **The cube boundary is triangulated with the origin of a face as a vertex.** -/
example : ∃ T : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ), T.faces.Finite ∧
    T.space = diskBoundary 3 ∧ ∀ σ ∈ T.faces,
      (Pi.single 0 1 : Fin 3 → ℝ) ∈ convexHull ℝ (σ : Set (Fin 3 → ℝ)) →
        (Pi.single 0 1 : Fin 3 → ℝ) ∈ σ :=
  (isPolyhedralSet_diskBoundary 3).exists_simplicialComplex_vertex (isCompact_diskBoundary 3) _

/-- **The cutting circle**: for a PL disk `E` in a PL 2-sphere and a region `W ⊇ E` of `S` cut
off by a PL circle `C` meeting `E` in at most `p`, the side of `C` containing `E` is a PL disk in
`W`. -/
example {S E W C : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ} (R : PLHomeo S (diskBoundary 3))
    (Ψ : PLHomeo E (closedDisk 2)) (φ : PLHomeo C (diskBoundary 2)) (hWS : W ⊆ S)
    (hWc : IsClosed W) (hEW : E ⊆ W) (hCW : C ⊆ W) (hEC : E ∩ C ⊆ {p})
    (hopen : ∀ x ∈ W, x ∉ C → ∀ᶠ y in nhds x, y ∈ S → y ∈ W) :
    ∃ E' : Set (Fin 3 → ℝ), Nonempty (PLHomeo E' (closedDisk 2)) ∧ E ⊆ E' ∧ E' ⊆ W := by
  obtain ⟨E', -, hE', hEE', hE'W, -⟩ := exists_disk_of_cuttingCircle R Ψ φ hWS hWc hEW hCW hEC hopen
  exact ⟨E', hE', hEE', hE'W⟩

/-- **The push step from the frontier circle of the collar region**, through the cutting circle
and the collar on the side of the cap. -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} (h : PetalCapFrontierCircleAt K₀ ℓ p δ) :
    PetalCapCircleSideAt K₀ ℓ p δ ∧ PetalCapCollarSideAt K₀ ℓ p δ ∧ PetalCapPushAt K₀ ℓ p δ :=
  ⟨petalCapCircleSideAt_of_frontierCircleAt h,
    petalCapCollarSideAt_of_circleSideAt (petalCapCircleSideAt_of_frontierCircleAt h),
    petalCapPushAt_of_frontierCircleAt hℓ h⟩

/-- **The push step from the generic cutting circle** (the form that also serves cone caps). -/
example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} (h : CapCollarCircleAt) : PetalCapPushAt K₀ ℓ p δ :=
  petalCapPushAt_of_capCollarCircleAt hℓ h

/-! ### Session 25a: the collar of a flat cap, unconditionally -/

/-- **The generic cutting circle holds**, so the push of a flat cap needs no hypothesis. -/
example : CapCollarCircleAt := capCollarCircleAt

example {K₀ : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ)} {ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0)
    {p : Fin 3 → ℝ} {δ : ℝ} :
    PetalCapCircleSideAt K₀ ℓ p δ ∧ PetalCapCollarSideAt K₀ ℓ p δ ∧ PetalCapPushAt K₀ ℓ p δ :=
  ⟨petalCapCircleSideAt, petalCapCollarSideAt, petalCapPushAt hℓ⟩

/-- **The complementary disk of the top face of the cube boundary.** -/
example : ∃ (D : Set (Fin 3 → ℝ)) (d : PLHomeo D (closedDisk 2)),
    chartRim d = chartRim (PLHomeo.levelPrism 1 (closedDisk 2)) ∧
      FCT.Geometry.prism {1} (closedDisk 2) ∪ D = diskBoundary 3 ∧
      FCT.Geometry.prism {1} (closedDisk 2) ∩ D =
        chartRim (PLHomeo.levelPrism 1 (closedDisk 2)) :=
  (PLHomeo.refl (diskBoundary 3)).exists_sphere_complement_disk _ topFace_subset_diskBoundary

/-- **The wedge polygon around the corner** for the diagonal segment from the corner. -/
example : ∃ D₀ : Set (Fin 2 → ℝ), Nonempty (PLHomeo (frontier D₀) (diskBoundary 2)) ∧
    IsClosed D₀ ∧ D₀ ⊆ closedDisk 2 ∧ D₀ ∩ diskBoundary 2 ⊆ {![1, -1]} := by
  obtain ⟨D₀, h₁, h₂, h₃, h₄, -⟩ := exists_squareWedge (Z := {![1, -1]}) isCompact_singleton
    (singleton_subset_iff.2 (sphere_subset_closedBall squareCorner_mem_diskBoundary))
    inter_subset_left one_pos (fun w _ t _ _ h => by
      simp only [mem_singleton_iff, add_eq_left] at h ⊢
      rw [h, smul_zero])
  exact ⟨D₀, h₁, h₂, h₃, h₄⟩

end FCT.Geometry.AlexanderTests
