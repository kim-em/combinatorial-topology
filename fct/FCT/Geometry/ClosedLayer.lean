module

public import FCT.Geometry.ClosedBundle
public import FCT.Geometry.LinearHomeo

/-!
# Heights on a closed 1-truss layer

For a 1-truss bundle `p : Bundle B E` with closed fibres and a height function `h : E → ℝ`, a
point `x` of `|Δ E|` has a base point `map p.proj x` in `|Δ B|` and a height
`Σ_e x_e h e`.  The **sheet height** of a singular `g` at a base point `y` is
`Σ_b y_b h (up g b)`; it is the height of the unique point over `y` whose least vertex is `g`
(`height_eq_sheetHeight`).  The comparison of heights with sheet heights is termwise
(`height_sub_sheetHeight`).

Heights (`IsHeight`) are strictly frame-increasing on each fibre and `0` at the frame-first
element; the **top height** at a base point weighs the heights of the frame-last elements.  These
are used by the embedding by base point and height (`FCT.Geometry.ClosedEmbedding`) and the lift
through a closed layer (`FCT.Geometry.ClosedLift`; Wei, `lift_affine`, statement only).
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex FCT.Geometry

namespace FCT.Truss.Bundle

universe u w

variable {B : Type w} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}

/-- The **height** of a point of `|Δ E|` for heights `h` on the total poset. -/
noncomputable def height (h : E → ℝ) (x : OrdReal E) : ℝ := ∑ e ∈ x.val.support, coords x e * h e

variable [DecidableEq B]

/-- The **sheet height** of `g` at a base point `y`: the base weights against the heights of the
sheet through `g`. -/
noncomputable def sheetHeight (p : Bundle B E) (h : E → ℝ) (g : E) (y : OrdReal B) : ℝ :=
  ∑ b ∈ y.val.support, coords y b * h (p.up g b)

/-- The sheet height at the base point of `x` is a sum over the support of `x`. -/
lemma sheetHeight_map (h : E → ℝ) (g : E) (x : OrdReal E) :
    p.sheetHeight h g (OrdReal.map p.proj x) =
      ∑ e ∈ x.val.support, coords x e * h (p.up g (p.proj e)) := by
  classical
  unfold sheetHeight
  simp_rw [OrdReal.coords_map, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.sum_eq_single (p.proj e)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · intro hb
    exfalso
    apply hb
    rw [OrdReal.support_map]
    exact Finset.mem_image_of_mem _ he

/-- **Heights against sheet heights, termwise.** -/
lemma height_sub_sheetHeight (h : E → ℝ) (g : E) (x : OrdReal E) :
    height h x - p.sheetHeight h g (OrdReal.map p.proj x) =
      ∑ e ∈ x.val.support, coords x e * (h e - h (p.up g (p.proj e))) := by
  rw [sheetHeight_map, height, ← Finset.sum_sub_distrib]
  simp_rw [mul_sub]

/-- **The height of a point in the dual cell of a singular element is its sheet height.** -/
theorem height_eq_sheetHeight (hc : ∀ y, (p.fibre y).IsClosed) (h : E → ℝ) (x : OrdReal E)
    (hx : p.dim (OrdReal.leastVertex x) = 0) :
    height h x = p.sheetHeight h (OrdReal.leastVertex x) (OrdReal.map p.proj x) := by
  rw [← sub_eq_zero, height_sub_sheetHeight]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [← eq_up hc hx (OrdReal.leastVertex_le x he), sub_self, mul_zero]

omit [DecidableEq B] in
/-- **Heights** on a bundle with closed fibres: strictly frame-increasing on each fibre and `0` at
the frame-first element.  (The frame-last element is not normalised: a fibre may be a single
point.) -/
def IsHeight (p : Bundle B E) (h : E → ℝ) : Prop :=
  (∀ y (s t : {e : E // p.proj e = y}), (p.fibre y).FLT s t → h s.1 < h t.1) ∧
    ∀ y, h ((p.fibre y).fmin).1 = 0

/-- The **top height** at a base point: the base weights against the heights of the frame-last
elements. -/
noncomputable def topHeight (p : Bundle B E) (h : E → ℝ) (y : OrdReal B) : ℝ :=
  ∑ b ∈ y.val.support, coords y b * h ((p.fibre b).fmax).1

omit [DecidableEq B] in
lemma IsHeight.le {h : E → ℝ} (hh : IsHeight p h) {y : B} {s t : {e : E // p.proj e = y}}
    (hst : (p.fibre y).FLE s t) : h s.1 ≤ h t.1 := by
  rcases eq_or_ne s t with rfl | hne
  · exact le_rfl
  · exact (hh.1 y s t ((p.fibre y).fLT_of_fLE_of_ne hst hne)).le

omit [DecidableEq B] in
lemma coords_pos {x : OrdReal E} {e : E} (he : e ∈ x.val.support) : 0 < coords x e :=
  lt_of_le_of_ne (AbstractSimplicialComplex.Realization.nonneg _ x e)
    (Ne.symm (Finsupp.mem_support_iff.1 he))

/-- **A point in the dual cell of a regular element lies strictly between the sheets of its
frame neighbours.** -/
theorem sheetHeight_lt_height (hc : ∀ y, (p.fibre y).IsClosed) {h : E → ℝ} (hh : IsHeight p h)
    (x : OrdReal E) {x₀ : B} {c a c' : {e : E // p.proj e = x₀}}
    (ha : a.1 = OrdReal.leastVertex x) (hca : (p.fibre x₀).FCov c a)
    (hac : (p.fibre x₀).FCov a c') (hcd : (p.fibre x₀).dim c = 0)
    (hcd' : (p.fibre x₀).dim c' = 0) :
    p.sheetHeight h c.1 (OrdReal.map p.proj x) < height h x ∧
      height h x < p.sheetHeight h c'.1 (OrdReal.map p.proj x) := by
  have hsd : p.dim c.1 = 0 := by rw [dim_mk]; exact hcd
  have hsd' : p.dim c'.1 = 0 := by rw [dim_mk]; exact hcd'
  have hmem : a.1 ∈ x.val.support := ha ▸ OrdReal.leastVertex_mem x
  -- Termwise bounds over the support.
  have hbd (e : E) (he : e ∈ x.val.support) :
      h (p.up c.1 (p.proj e)) ≤ h e ∧ h e ≤ h (p.up c'.1 (p.proj e)) := by
    have hae : a.1 ≤ e := ha ▸ OrdReal.leastVertex_le x he
    have hxy : x₀ ≤ p.proj e := a.2 ▸ p.proj.monotone hae
    have h1 := (up_spec hc hsd (c.2.symm ▸ hxy)).1
    have h2 := (up_spec hc hsd' (c'.2.symm ▸ hxy)).1
    obtain ⟨hl, hr⟩ := fLE_up_of_le (e := ⟨e, rfl⟩) hc hxy hca hac hcd hcd' hae h1 h2
    exact ⟨hh.le hl, hh.le hr⟩
  have hca' := hh.1 x₀ c a ((p.fibre x₀).fLT_of_fCov hca)
  have hac' := hh.1 x₀ a c' ((p.fibre x₀).fLT_of_fCov hac)
  have hupc : p.up c.1 (p.proj a.1) = c.1 :=
    (congrArg (p.up c.1) (a.2.trans c.2.symm)).trans (up_self hc hsd)
  have hupc' : p.up c'.1 (p.proj a.1) = c'.1 :=
    (congrArg (p.up c'.1) (a.2.trans c'.2.symm)).trans (up_self hc hsd')
  constructor
  · rw [← sub_pos, height_sub_sheetHeight]
    refine Finset.sum_pos' (fun e he => mul_nonneg (coords_pos he).le
      (sub_nonneg.2 (hbd e he).1)) ⟨a.1, hmem, mul_pos (coords_pos hmem) ?_⟩
    rw [hupc]
    exact sub_pos.2 hca'
  · rw [← sub_pos, ← neg_sub, neg_pos, height_sub_sheetHeight]
    refine Finset.sum_neg' (fun e he => mul_nonpos_of_nonneg_of_nonpos (coords_pos he).le
      (sub_nonpos.2 (hbd e he).2)) ⟨a.1, hmem, mul_neg_of_pos_of_neg (coords_pos hmem) ?_⟩
    rw [hupc']
    exact sub_neg.2 hac'

end FCT.Truss.Bundle
