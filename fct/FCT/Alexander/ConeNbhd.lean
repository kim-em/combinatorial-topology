module

public import FCT.Alexander.StandardDisk
public import TauCeti.Topology.PL.Cone
public import Mathlib.Analysis.Convex.Join

/-!
# Cone neighbourhoods

Step 8 of the native Alexander theorem (PLAN §5.2 W3): **the cone `p * L` from a point `p` over a
PL disk `L` of a hyperplane missing `p` is a PL ball** whose boundary sphere is `L ∪ p * ∂L`
(`isPLBallFilling_convexJoin`, `isPLBallFilling_convexJoin_of_level`), in every dimension `n + 1`
with `n ≠ 0`. Combined with the gluing of steps 6–7 (`IsPLBallFilling.union`), a PL disk `L` of a
PL 2-sphere `S = ∂B` in a plane of `ℝ³` can be **coned off**: if `p * L` meets `B` only in `L`,
then `B ∪ p * L` fills `(S \ (L \ ∂L)) ∪ p * ∂L` (`IsPLBallFilling.union_convexJoin`). This is
the zero case of the height induction: the part of a sphere above a level just below its top
vertex is such a cone.

The cone is a ball because it is bi-PL homeomorphic to the **pyramid**
`{w | w₀ ≤ 1, ‖tail w‖ ≤ w₀}` over the top face of the cube (`pyramid`), a solid polytope
(`isSolidPolytope_pyramid`) and hence filled by its frontier, its base and its lateral wall
(`frontier_pyramid`). The homeomorphism (`exists_plHomeo_convexJoin_pyramid`) cones the chart
`d : L ≅ closedDisk n`: in the cone coordinates `(1 - s) • p + s • x ↦ (s • x, s)` (`coneCoord`, an
affine map built from an affine function `σ` with `σ p = 0` and `σ = 1` on `L`), it is the radial
extension of `d` (Tau Ceti `coneMap`, PL on the cone over a compact base by `IsPLOn.coneMap`), and
its inverse is the radial extension of `d⁻¹` followed by Tau Ceti's `coneToJoin`. The boundary of
the cone is read off from the frontier of the pyramid by invariance of domain
(`PLHomeo.coe_apply_mem_frontier_iff`).

Only Mathlib and `TauCeti` are imported (with siblings in `FCT.Alexander`).
-/

@[expose] public section

open Set Metric TauCeti

namespace FCT.Geometry

variable {n : ℕ}

/-! ### The pyramid -/

/-- The **pyramid** of `ℝⁿ⁺¹` with apex `0` over the top face `{1} × closedDisk n`. -/
def pyramid (n : ℕ) : Set (Fin (n + 1) → ℝ) := {w | w 0 ≤ 1 ∧ ‖Fin.tail w‖ ≤ w 0}

theorem continuous_tail : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
  continuous_pi fun i => continuous_apply i.succ

theorem pyramid_eq_setOf :
    pyramid n = {w | max (w 0 - 1) (‖Fin.tail w‖ - w 0) ≤ 0} := by
  ext w
  simp [pyramid, max_le_iff]

theorem isClosed_pyramid : IsClosed (pyramid n) := by
  rw [pyramid_eq_setOf]
  exact isClosed_le (((continuous_apply 0).sub continuous_const).max
    (continuous_tail.norm.sub (continuous_apply 0))) continuous_const

theorem isOpen_setOf_max_lt :
    IsOpen {w : Fin (n + 1) → ℝ | max (w 0 - 1) (‖Fin.tail w‖ - w 0) < 0} :=
  isOpen_lt (((continuous_apply 0).sub continuous_const).max
    (continuous_tail.norm.sub (continuous_apply 0))) continuous_const

theorem tail_add_single_zero (w : Fin (n + 1) → ℝ) (t : ℝ) :
    Fin.tail (w + Pi.single 0 t) = Fin.tail w := by
  funext i
  simp [Fin.tail]

/-- The frontier of the pyramid: its base and its lateral wall. -/
theorem frontier_pyramid :
    frontier (pyramid n) = {w | w ∈ pyramid n ∧ (w 0 = 1 ∨ ‖Fin.tail w‖ = w 0)} := by
  ext w
  rw [isClosed_pyramid.frontier_eq, mem_sdiff]
  constructor
  · rintro ⟨hw, hint⟩
    refine ⟨hw, ?_⟩
    by_contra h
    push Not at h
    apply hint
    have hlt : w ∈ {w : Fin (n + 1) → ℝ | max (w 0 - 1) (‖Fin.tail w‖ - w 0) < 0} :=
      show max (w 0 - 1) (‖Fin.tail w‖ - w 0) < 0 from
        max_lt (by linarith [lt_of_le_of_ne hw.1 h.1]) (by linarith [lt_of_le_of_ne hw.2 h.2])
    refine interior_maximal (fun v hv => ?_) isOpen_setOf_max_lt hlt
    rw [pyramid_eq_setOf]
    exact le_of_lt (show max (v 0 - 1) (‖Fin.tail v‖ - v 0) < 0 from hv)
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun hint => ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
    have hmem : ∀ t : ℝ, |t| < ε → w + Pi.single 0 t ∈ pyramid n := fun t ht => by
      refine hball ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Pi.norm_single, Real.norm_eq_abs]
      exact ht
    have hε2 : |ε / 2| < ε := by rw [abs_of_pos (half_pos hε)]; linarith
    have hε2' : |-(ε / 2)| < ε := by rwa [abs_neg]
    rcases h with h | h
    · have := (hmem _ hε2).1
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      linarith
    · have := (hmem _ hε2').2
      rw [tail_add_single_zero] at this
      simp only [Pi.add_apply, Pi.single_eq_same] at this
      linarith

theorem nonneg_of_mem_pyramid {w : Fin (n + 1) → ℝ} (hw : w ∈ pyramid n) : 0 ≤ w 0 :=
  (norm_nonneg _).trans hw.2

/-- The pyramid is a solid polytope. -/
theorem isSolidPolytope_pyramid : IsSolidPolytope (pyramid n) := by
  let g : Fin n × Bool → (Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ := fun j =>
    ((if j.2 then (1 : ℝ) else -1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j.1.succ -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) 0).toContinuousAffineMap
  have hg₁ : ∀ i w, g (i, true) w = w i.succ - w 0 := fun i w => by simp [g]
  have hg₂ : ∀ i w, g (i, false) w = -w i.succ - w 0 := fun i w => by simp [g]
  have heq : pyramid n = ({w | (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ)
      0).toContinuousAffineMap w ≤ ContinuousAffineMap.const ℝ (Fin (n + 1) → ℝ) 1 w} ∩
      {w | ContinuousAffineMap.const ℝ (Fin (n + 1) → ℝ) 0 w ≤
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).toContinuousAffineMap
          w}) ∩ {w | ∀ j, g j w ≤ 0} := by
    ext w
    simp only [mem_inter_iff, mem_ofPred_eq, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearMap.proj_apply, ContinuousAffineMap.coe_const, Function.const_apply, hg₁,
      hg₂, Prod.forall, Bool.forall_bool, pyramid]
    constructor
    · rintro ⟨h1, h2⟩
      have h0 : 0 ≤ w 0 := (norm_nonneg _).trans h2
      refine ⟨⟨h1, h0⟩, fun i => ?_⟩
      have := (norm_le_pi_norm (Fin.tail w) i).trans h2
      rw [Real.norm_eq_abs, abs_le] at this
      exact ⟨by simp [Fin.tail] at this; linarith, by simp [Fin.tail] at this; linarith⟩
    · rintro ⟨⟨h1, h0⟩, h⟩
      refine ⟨h1, (pi_norm_le_iff_of_nonneg h0).2 fun i => ?_⟩
      rw [Real.norm_eq_abs, abs_le]
      have := h i
      exact ⟨by simp [Fin.tail]; linarith [this.1], by simp [Fin.tail]; linarith [this.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact ((TauCeti.isConvexPolyhedron_setOf_apply_le_apply _ _).inter
      (TauCeti.isConvexPolyhedron_setOf_apply_le_apply _ _)).inter
      (TauCeti.isConvexPolyhedron_setOf_forall g)
  · refine (isBounded_closedBall (x := (0 : Fin (n + 1) → ℝ)) (r := 1)).subset fun w hw => ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    have h0 := nonneg_of_mem_pyramid hw
    intro i
    rw [Real.norm_eq_abs, abs_le]
    refine Fin.cases ⟨by linarith, hw.1⟩ (fun i => ?_) i
    have := (norm_le_pi_norm (Fin.tail w) i).trans hw.2
    rw [Real.norm_eq_abs, abs_le] at this
    exact ⟨by simp [Fin.tail] at this; linarith [hw.1], by simp [Fin.tail] at this; linarith [hw.1]⟩
  · refine ⟨Pi.single 0 (1 / 2), interior_maximal (fun v hv => ?_) isOpen_setOf_max_lt ?_⟩
    · rw [pyramid_eq_setOf]
      exact le_of_lt (show max (v 0 - 1) (‖Fin.tail v‖ - v 0) < 0 from hv)
    · show max _ _ < 0
      have : Fin.tail (Pi.single 0 (1 / 2) : Fin (n + 1) → ℝ) = 0 := by
        funext i; simp [Fin.tail]
      rw [this]
      norm_num

/-! ### Cones over sets of a hyperplane -/

section Cone

variable {m : ℕ}

theorem mem_convexJoin_singleton_iff {p y : Fin m → ℝ} {L : Set (Fin m → ℝ)} :
    y ∈ convexJoin ℝ {p} L ↔ ∃ x ∈ L, ∃ s ∈ Icc (0 : ℝ) 1, y = (1 - s) • p + s • x := by
  rw [convexJoin_singleton_left, mem_iUnion₂]
  simp only [segment_eq_image, mem_image]
  constructor
  · rintro ⟨x, hx, s, hs, rfl⟩
    exact ⟨x, hx, s, hs, rfl⟩
  · rintro ⟨x, hx, s, hs, rfl⟩
    exact ⟨x, hx, s, hs, rfl⟩

theorem apply_lineMap_of_eq (σ : (Fin m → ℝ) →ᴬ[ℝ] ℝ) {p x : Fin m → ℝ} (hp : σ p = 0)
    (hx : σ x = 1) (s : ℝ) : σ ((1 - s) • p + s • x) = s := by
  have := σ.toAffineMap.apply_lineMap p x s
  rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module] at this
  simp only [ContinuousAffineMap.coe_toAffineMap, hp, hx] at this
  rw [this]
  simp

/-- Cone coordinates: the affine map `y ↦ (y + (σ y - 1) • p, σ y)`, carrying
`(1 - s) • p + s • x` to `(s • x, s)` when `σ p = 0` and `σ x = 1`. -/
noncomputable def coneCoord (σ : (Fin m → ℝ) →ᴬ[ℝ] ℝ) (p : Fin m → ℝ) :
    (Fin m → ℝ) →ᴬ[ℝ] (Fin m → ℝ) × ℝ :=
  (ContinuousAffineMap.id ℝ (Fin m → ℝ) +
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) p).toContinuousAffineMap.comp
      (σ - ContinuousAffineMap.const ℝ (Fin m → ℝ) 1)).prod σ

theorem coneCoord_apply (σ : (Fin m → ℝ) →ᴬ[ℝ] ℝ) (p y : Fin m → ℝ) :
    coneCoord σ p y = (y + (σ y - 1) • p, σ y) := by
  simp [coneCoord, sub_smul]

theorem coneCoord_lineMap (σ : (Fin m → ℝ) →ᴬ[ℝ] ℝ) {p x : Fin m → ℝ} (hp : σ p = 0)
    (hx : σ x = 1) (s : ℝ) : coneCoord σ p ((1 - s) • p + s • x) = (s • x, s) := by
  rw [coneCoord_apply, apply_lineMap_of_eq σ hp hx]
  congr 1
  module

end Cone

/-! ### The cone chart -/

section ConeChart

/-- `(z, s) ↦ (s, z)`, from cone coordinates over `ℝⁿ` to `ℝⁿ⁺¹`. -/
noncomputable def consSwap (n : ℕ) : (Fin n → ℝ) × ℝ →L[ℝ] (Fin (n + 1) → ℝ) :=
  (prismCLE n : ℝ × (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)).comp
    (ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) ℝ : (Fin n → ℝ) × ℝ →L[ℝ] ℝ × (Fin n → ℝ))

theorem consSwap_apply (q : (Fin n → ℝ) × ℝ) : consSwap n q = Fin.cons q.2 q.1 := rfl

/-- `w ↦ (tail w, w 0)`, the inverse of `consSwap`. -/
noncomputable def tailSwap (n : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin n → ℝ) × ℝ :=
  (ContinuousLinearEquiv.prodComm ℝ ℝ (Fin n → ℝ) : ℝ × (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) × ℝ).comp
    ((prismCLE n).symm : (Fin (n + 1) → ℝ) →L[ℝ] ℝ × (Fin n → ℝ))

theorem tailSwap_apply (w : Fin (n + 1) → ℝ) : tailSwap n w = (Fin.tail w, w 0) := by
  simp [tailSwap]

theorem smul_cons_apply_zero (s : ℝ) (z : Fin n → ℝ) :
    (s • Fin.cons 1 z : Fin (n + 1) → ℝ) 0 = s := by
  simp

theorem tail_smul_cons (s : ℝ) (z : Fin n → ℝ) :
    Fin.tail (s • Fin.cons 1 z : Fin (n + 1) → ℝ) = s • z := by
  funext i
  simp [Fin.tail]

theorem cons_smul_eq_smul_cons (s : ℝ) (z : Fin n → ℝ) :
    (Fin.cons s (s • z) : Fin (n + 1) → ℝ) = s • Fin.cons 1 z := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem smul_cons_mem_pyramid {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {z : Fin n → ℝ}
    (hz : z ∈ closedDisk n) : (s • Fin.cons 1 z : Fin (n + 1) → ℝ) ∈ pyramid n := by
  refine ⟨by rw [smul_cons_apply_zero]; exact hs.2, ?_⟩
  rw [tail_smul_cons, smul_cons_apply_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  exact mul_le_of_le_one_right hs.1 (mem_closedBall_zero_iff.1 hz)

theorem exists_eq_smul_cons_of_mem_pyramid {w : Fin (n + 1) → ℝ} (hw : w ∈ pyramid n) :
    w 0 ∈ Icc (0 : ℝ) 1 ∧ ∃ z ∈ closedDisk n, w = w 0 • Fin.cons 1 z := by
  have h0 := nonneg_of_mem_pyramid hw
  refine ⟨⟨h0, hw.1⟩, ?_⟩
  rcases h0.eq_or_lt with h | h
  · refine ⟨0, mem_closedBall_self zero_le_one, ?_⟩
    have ht : Fin.tail w = 0 := norm_le_zero_iff.1 (h ▸ hw.2)
    rw [← h, zero_smul, ← Fin.cons_self_tail w, ht, ← h]
    funext i
    refine Fin.cases rfl (fun i => rfl) i
  · refine ⟨(w 0)⁻¹ • Fin.tail w, ?_, ?_⟩
    · rw [closedDisk, mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs,
        abs_of_pos h]
      exact inv_mul_le_one_of_le₀ hw.2 h.le
    · rw [← cons_smul_eq_smul_cons, smul_inv_smul₀ h.ne']
      exact (Fin.cons_self_tail w).symm

/-- **The cone chart.** Let `σ` be an affine function vanishing at `p` and equal to `1` on `L`
(so `L` lies in a hyperplane missing `p`). A bi-PL chart `d : L ≅ closedDisk n` cones to a bi-PL
homeomorphism from the cone `p * L` onto the pyramid, carrying `(1 - s) • p + s • x` to
`s • (1, d x)`. -/
theorem exists_plHomeo_convexJoin_pyramid {L : Set (Fin (n + 1) → ℝ)} {p : Fin (n + 1) → ℝ}
    (σ : (Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ) (hσp : σ p = 0) (hσL : ∀ x ∈ L, σ x = 1)
    (d : PLHomeo L (closedDisk n)) :
    ∃ Φ : PLHomeo (convexJoin ℝ {p} L) (pyramid n), ∀ (y : convexJoin ℝ {p} L) (x : L) (s : ℝ),
      (y : Fin (n + 1) → ℝ) = (1 - s) • p + s • (x : Fin (n + 1) → ℝ) →
      (Φ.homeo y : Fin (n + 1) → ℝ) = s • Fin.cons 1 (d.homeo x : Fin n → ℝ) := by
  obtain ⟨⟨f, hf, hfd⟩, ⟨g, hg, hgd⟩⟩ := d.isPLEquiv
  have hLc : IsCompact L := d.isCompact (isCompact_closedDisk n)
  have hfL : ∀ x ∈ L, f x ∈ closedDisk n := fun x hx => by
    rw [hfd ⟨x, hx⟩]; exact Subtype.prop _
  have hgD : ∀ z ∈ closedDisk n, g z ∈ L := fun z hz => by
    rw [hgd ⟨z, hz⟩]; exact Subtype.prop _
  have hgf : ∀ x ∈ L, g (f x) = x := fun x hx => by
    rw [hfd ⟨x, hx⟩, hgd, Homeomorph.symm_apply_apply]
  have hfg : ∀ z ∈ closedDisk n, f (g z) = z := fun z hz => by
    rw [hgd ⟨z, hz⟩, hfd, Homeomorph.apply_symm_apply]
  let F : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun y =>
    consSwap n (coneMap ℝ f (coneCoord σ p y))
  let G : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun w =>
    coneToJoin p (coneMap ℝ g (tailSwap n w))
  have hF : ∀ x ∈ L, ∀ s : ℝ, F ((1 - s) • p + s • x) = s • Fin.cons 1 (f x) := by
    intro x hx s
    simp only [F]
    rw [coneCoord_lineMap σ hσp (hσL x hx), coneMap_smul, consSwap_apply, cons_smul_eq_smul_cons]
  have hG : ∀ z : Fin n → ℝ, ∀ s : ℝ, G (s • Fin.cons 1 z) = (1 - s) • p + s • g z := by
    intro z s
    simp only [G]
    rw [tailSwap_apply, tail_smul_cons, smul_cons_apply_zero, coneMap_smul, coneToJoin_apply]
    module
  have hC : ∀ y ∈ convexJoin ℝ {p} L, ∃ x ∈ L, ∃ s ∈ Icc (0 : ℝ) 1, y = (1 - s) • p + s • x :=
    fun y hy => mem_convexJoin_singleton_iff.1 hy
  refine ⟨PLHomeo.ofIsPLOn F G ?_ ?_ ?_ ?_ ?_ ?_, ?_⟩
  · refine ((hf.coneMap hLc).comp (TauCeti.isPLOn_continuousAffineMap (coneCoord σ p) _)
      fun y hy => ?_).clm_comp (consSwap n)
    obtain ⟨x, hx, s, hs, rfl⟩ := hC y hy
    rw [mem_preimage, coneCoord_lineMap σ hσp (hσL x hx)]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, zero_smul]
      exact zero_mem_cone _
    · exact (smul_mem_cone_iff x h).2 hx
  · refine (TauCeti.isPLOn_continuousAffineMap (coneToJoin p) univ).comp
      ((hg.coneMap (isCompact_closedDisk n)).comp
        (TauCeti.isPLOn_continuousAffineMap (tailSwap n).toContinuousAffineMap _) fun w hw => ?_)
      fun _ _ => mem_univ _
    obtain ⟨hs, z, hz, hwz⟩ := exists_eq_smul_cons_of_mem_pyramid hw
    rw [mem_preimage, hwz, tailSwap_apply, tail_smul_cons, smul_cons_apply_zero]
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, zero_smul]
      exact zero_mem_cone _
    · exact (smul_mem_cone_iff z h).2 hz
  · intro y hy
    obtain ⟨x, hx, s, hs, rfl⟩ := hC y hy
    rw [hF x hx s]
    exact smul_cons_mem_pyramid hs (hfL x hx)
  · intro w hw
    obtain ⟨hs, z, hz, hwz⟩ := exists_eq_smul_cons_of_mem_pyramid hw
    rw [hwz, hG]
    exact mem_convexJoin_singleton_iff.2 ⟨g z, hgD z hz, w 0, hs, rfl⟩
  · intro y hy
    obtain ⟨x, hx, s, hs, rfl⟩ := hC y hy
    rw [hF x hx s, hG, hgf x hx]
  · intro w hw
    obtain ⟨hs, z, hz, hwz⟩ := exists_eq_smul_cons_of_mem_pyramid hw
    rw [hwz, hG, hF _ (hgD z hz), hfg z hz]
  · intro y x s hy
    change F y = _
    rw [hy, hF x x.2 s, hfd]

/-- The rim of a chart onto the cube: the points carried onto the cube boundary. -/
def chartBoundary {m k : ℕ} {L : Set (Fin m → ℝ)} (d : PLHomeo L (closedDisk k)) :
    Set (Fin m → ℝ) :=
  {x | ∃ h : x ∈ L, (d.homeo ⟨x, h⟩ : Fin k → ℝ) ∈ diskBoundary k}

theorem chartBoundary_subset {m k : ℕ} {L : Set (Fin m → ℝ)} (d : PLHomeo L (closedDisk k)) :
    chartBoundary d ⊆ L := fun _ ⟨h, _⟩ => h

theorem chartBoundary_eq_chartRim {L : Set (Fin 3 → ℝ)} (d : PLHomeo L (closedDisk 2)) :
    chartBoundary d = chartRim d := rfl

theorem diskBoundary_nonempty (k : ℕ) [NeZero k] : (diskBoundary k).Nonempty :=
  ⟨fun _ => 1, by rw [diskBoundary, mem_sphere_zero_iff_norm, pi_norm_const, norm_one]⟩

theorem chartBoundary_nonempty {m k : ℕ} [NeZero k] {L : Set (Fin m → ℝ)}
    (d : PLHomeo L (closedDisk k)) : (chartBoundary d).Nonempty := by
  obtain ⟨z, hz⟩ := diskBoundary_nonempty k
  refine ⟨d.homeo.symm ⟨z, sphere_subset_closedBall hz⟩, Subtype.prop _, ?_⟩
  simpa using hz

theorem isCompact_pyramid : IsCompact (pyramid n) :=
  isCompact_of_isClosed_isBounded isClosed_pyramid isSolidPolytope_pyramid.isBounded

/-- **Cone neighbourhoods** (step 8). Let `σ` be an affine function vanishing at `p` and equal to
`1` on `L` (`L` lies in a hyperplane missing `p`), and let `d : L ≅ closedDisk n` be a bi-PL
chart (`n ≠ 0`). Then the cone `p * L` is a PL ball whose boundary sphere is `L` together with the
cone `p * ∂L` over the rim of `d`. -/
theorem isPLBallFilling_convexJoin [NeZero n] {L : Set (Fin (n + 1) → ℝ)} {p : Fin (n + 1) → ℝ}
    (σ : (Fin (n + 1) → ℝ) →ᴬ[ℝ] ℝ) (hσp : σ p = 0) (hσL : ∀ x ∈ L, σ x = 1)
    (d : PLHomeo L (closedDisk n)) :
    IsPLBallFilling (n + 1) (L ∪ convexJoin ℝ {p} (chartBoundary d)) (convexJoin ℝ {p} L) := by
  obtain ⟨Φ, hΦ⟩ := exists_plHomeo_convexJoin_pyramid σ hσp hσL d
  obtain ⟨-, Ψ, -⟩ := (isSolidPolytope_pyramid (n := n)).isPLBallFilling
  have hCc : IsClosed (convexJoin ℝ {p} L) := (Φ.isCompact isCompact_pyramid).isClosed
  have hLC : L ⊆ convexJoin ℝ {p} L := subset_convexJoin_right (singleton_nonempty p)
  convert (Φ.trans Ψ).isPLBallFilling_frontier using 1
  ext y
  constructor
  · intro hy
    have hyC : y ∈ convexJoin ℝ {p} L := hy.elim (fun h => hLC h)
      (fun h => convexJoin_mono_right (chartBoundary_subset d) h)
    rw [← Φ.coe_apply_mem_frontier_iff ⟨y, hyC⟩, frontier_pyramid]
    refine ⟨(Φ.homeo _).2, ?_⟩
    rcases hy with hy | hy
    · left
      rw [hΦ ⟨y, hyC⟩ ⟨y, hy⟩ 1 (by simp), smul_cons_apply_zero]
    · right
      obtain ⟨x, ⟨hxL, hxb⟩, s, hs, hyx⟩ := mem_convexJoin_singleton_iff.1 hy
      rw [hΦ ⟨y, hyC⟩ ⟨x, hxL⟩ s hyx, smul_cons_apply_zero, tail_smul_cons, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg hs.1, mem_sphere_zero_iff_norm.1 hxb, mul_one]
  · intro hy
    have hyC : y ∈ convexJoin ℝ {p} L := hCc.frontier_subset hy
    rw [← Φ.coe_apply_mem_frontier_iff ⟨y, hyC⟩, frontier_pyramid] at hy
    obtain ⟨x, hx, s, hs, hyx⟩ := mem_convexJoin_singleton_iff.1 hyC
    rw [hΦ ⟨y, hyC⟩ ⟨x, hx⟩ s hyx] at hy
    obtain ⟨-, hy⟩ := hy
    simp only [smul_cons_apply_zero, tail_smul_cons, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1] at hy
    rcases hy with h | h
    · left
      rw [hyx, h]
      simpa using hx
    · right
      rcases hs.1.eq_or_lt with h0 | h0
      · obtain ⟨x', hx'⟩ := chartBoundary_nonempty d
        refine mem_convexJoin_singleton_iff.2 ⟨x', hx', 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        rw [hyx, ← h0]
        simp
      · have h1 : ‖(d.homeo ⟨x, hx⟩ : Fin n → ℝ)‖ = 1 := by
          have := h.trans (mul_one s).symm
          exact mul_left_cancel₀ h0.ne' this
        exact mem_convexJoin_singleton_iff.2 ⟨x, ⟨hx, mem_sphere_zero_iff_norm.2 h1⟩, s, hs, hyx⟩

/-- The affine function `(ℓ y - ℓ p) / (r - ℓ p)`: `0` at `p` and `1` on the hyperplane
`{ℓ = r}`. -/
noncomputable def levelRatio {m : ℕ} (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ) (p : Fin m → ℝ) :
    (Fin m → ℝ) →ᴬ[ℝ] ℝ :=
  (r - ℓ p)⁻¹ • (ℓ.toContinuousAffineMap - ContinuousAffineMap.const ℝ (Fin m → ℝ) (ℓ p))

theorem levelRatio_apply {m : ℕ} (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ) (p y : Fin m → ℝ) :
    levelRatio ℓ r p y = (r - ℓ p)⁻¹ * (ℓ y - ℓ p) := by
  simp [levelRatio]

theorem levelRatio_self {m : ℕ} (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) (r : ℝ) (p : Fin m → ℝ) :
    levelRatio ℓ r p p = 0 := by
  simp [levelRatio_apply]

theorem levelRatio_eq_one {m : ℕ} (ℓ : (Fin m → ℝ) →L[ℝ] ℝ) {r : ℝ} {p y : Fin m → ℝ}
    (hp : ℓ p ≠ r) (hy : ℓ y = r) : levelRatio ℓ r p y = 1 := by
  rw [levelRatio_apply, hy, inv_mul_cancel₀ (sub_ne_zero.2 hp.symm)]

/-- **Cone neighbourhoods, hyperplane form.** If `L` lies in the hyperplane `{ℓ = r}` of `ℝⁿ⁺¹`,
`p` lies off it and `d : L ≅ closedDisk n` is a bi-PL chart (`n ≠ 0`), then the cone `p * L`
fills `L ∪ p * ∂L`. -/
theorem isPLBallFilling_convexJoin_of_level [NeZero n] {L : Set (Fin (n + 1) → ℝ)}
    {p : Fin (n + 1) → ℝ} (ℓ : (Fin (n + 1) → ℝ) →L[ℝ] ℝ) {r : ℝ} (hL : ∀ x ∈ L, ℓ x = r)
    (hp : ℓ p ≠ r) (d : PLHomeo L (closedDisk n)) :
    IsPLBallFilling (n + 1) (L ∪ convexJoin ℝ {p} (chartBoundary d)) (convexJoin ℝ {p} L) :=
  isPLBallFilling_convexJoin (levelRatio ℓ r p) (levelRatio_self ℓ r p)
    (fun x hx => levelRatio_eq_one ℓ hp (hL x hx)) d

/-- A cone `p * X` over a subset `X` of `L` meets `L` only in `X`, when `L` lies in a hyperplane
missing `p` (`σ = 0` at `p`, `σ = 1` on `L`). -/
theorem convexJoin_inter_subset {m : ℕ} {L X : Set (Fin m → ℝ)} {p : Fin m → ℝ}
    (σ : (Fin m → ℝ) →ᴬ[ℝ] ℝ) (hσp : σ p = 0) (hσL : ∀ x ∈ L, σ x = 1) (hXL : X ⊆ L) :
    convexJoin ℝ {p} X ∩ L ⊆ X := by
  rintro y ⟨hy, hyL⟩
  obtain ⟨x, hx, s, -, rfl⟩ := mem_convexJoin_singleton_iff.1 hy
  have hs := hσL _ hyL
  rw [apply_lineMap_of_eq σ hσp (hσL x (hXL hx))] at hs
  rw [hs]
  simpa using hx

/-- **Coning off a disk of a PL sphere** (steps 6–8). Let `B` fill `S ⊆ ℝ³`, and let `L ⊆ S`
be a PL disk with chart `d` in the plane `{ℓ = r}`, and `p` a point off the plane whose cone
`p * L` meets `B` only in `L`. Then `B ∪ p * L` fills the sphere obtained from `S` by replacing
the open disk `L \ ∂L` with the cone `p * ∂L` over its rim. -/
theorem IsPLBallFilling.union_convexJoin {S B L : Set (Fin 3 → ℝ)} {p : Fin 3 → ℝ}
    (h : IsPLBallFilling 3 S B) (ℓ : (Fin 3 → ℝ) →L[ℝ] ℝ) {r : ℝ} (hL : ∀ x ∈ L, ℓ x = r)
    (hp : ℓ p ≠ r) (d : PLHomeo L (closedDisk 2)) (hLS : L ⊆ S)
    (hB : B ∩ convexJoin ℝ {p} L = L) :
    IsPLBallFilling 3 ((S \ (L \ chartRim d)) ∪ convexJoin ℝ {p} (chartRim d))
      (B ∪ convexJoin ℝ {p} L) := by
  have hc := isPLBallFilling_convexJoin_of_level (n := 2) ℓ hL hp d
  rw [chartBoundary_eq_chartRim] at hc
  have := h.union hc d hLS subset_union_left hB
  convert this using 1
  have hsub := convexJoin_inter_subset (levelRatio ℓ r p) (levelRatio_self ℓ r p)
    (fun x hx => levelRatio_eq_one ℓ hp (hL x hx)) (chartRim_subset d)
  ext y
  simp only [mem_union, mem_sdiff]
  constructor
  · rintro (⟨hyS, hy⟩ | hy)
    · exact ⟨Or.inl hyS, hy⟩
    · refine ⟨Or.inr (Or.inr hy), fun ⟨hyL, hyR⟩ => hyR (hsub ⟨hy, hyL⟩)⟩
  · rintro ⟨(hyS | hyL | hy), hy'⟩
    · exact Or.inl ⟨hyS, hy'⟩
    · exact Or.inl ⟨hLS hyL, hy'⟩
    · exact Or.inr hy

end ConeChart

end FCT.Geometry
