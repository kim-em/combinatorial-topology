module

public import FCT.Geometry.ClosedEmbedding
public import FCT.Truss.TowerCoarsening

/-!
# Lifting a PL comparison through a closed 1-truss layer

Let `p : Bundle B E` and `q : Bundle B' E'` have closed fibres and let `c : HomOver p q α` be a
fibrewise coarsening over `α : B →o B'`.  Let `A : |Δ B| ≅ |Δ B'|` carry cells along `α` and be
linear in barycentric coordinates.  Then `c` is realised by a bi-PL homeomorphism
`K : |Δ E| ≅ |Δ E'|` over `A` (`exists_lift`; Wei, `lift_affine`, statement only).

The proof embeds both totals by base point and height (`FCT.Geometry.ClosedEmbedding`) and takes
`K = ψ⁻¹ ∘ (a × id) ∘ φ` (`OrdReal.linearHomeo`).  The heights `k` on `q` are frame ranks; the
heights on `p` are **placed** relative to `k` (`place`): a vertex `e` over `b` gets a height
positioned at the base point `A b` exactly as `c e` lies among the singular sheets of `q`
(`isPositioned_place`).

* `IsPositioned q k y t g`: compared with the sheet heights at `y` of the singular elements of
  the fibre of `g`, the height `t` lies as `g` lies in the frame order.
* A point is positioned like its least vertex (`isPositioned_leastVertex`), and two positioned
  heights are ordered like their elements (`lt_of_isPositioned`), so a positioned height
  determines the element (`eq_of_isPositioned`).  This is the cell analysis.
* The height of a point of `|Δ E|` is positioned, at the image base point, like `c` of its least
  vertex (`isPositioned_height_place`), by summing the vertex placements; so `K` carries cells
  along `c`.
-/

@[expose] public section

open Set TauCeti.AbstractSimplicialComplex FCT.Geometry

namespace FCT.Truss.Bundle

open OneTrussStr

/-! ### Positioned heights -/

section Position

universe u w

variable {B : Type w} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}
  {h : E → ℝ}

/-- Along a sheet below `e`, heights stay below `e`: if the singular `s` lies frame-below `g` in
one fibre and `g ≤ e`, then the sheet of `s` over `proj e` lies frame-below `e`. -/
lemma le_up_of_le (hc : ∀ y, (p.fibre y).IsClosed) (hh : IsHeight p h) {s g e : E}
    (hsg : p.proj s = p.proj g) (hs : p.dim s = 0) (hle : h s ≤ h g) (hge : g ≤ e) :
    h (p.up s (p.proj e)) ≤ h e := by
  have hxy : p.proj g ≤ p.proj e := p.proj.monotone hge
  obtain ⟨h1, h2⟩ := up_spec hc hs (hsg ▸ hxy)
  by_contra hlt
  push Not at hlt
  have hf : (p.fibre (p.proj e)).FLT ⟨e, rfl⟩ ⟨p.up s (p.proj e), h1⟩ := hh.fLT_of_lt hlt
  rcases hle.lt_or_eq with hlt' | heq
  · exact (p.arrow hxy).bimono (hh.fLT_of_lt (s := ⟨s, hsg⟩) (t := ⟨g, rfl⟩) hlt') hf h2 hge
  · obtain rfl := hh.eq_of_eq hsg heq
    rw [← eq_up hc hs hge] at hlt
    exact lt_irrefl _ hlt

/-- Mirror of `le_up_of_le`. -/
lemma up_le_of_le (hc : ∀ y, (p.fibre y).IsClosed) (hh : IsHeight p h) {s g e : E}
    (hsg : p.proj s = p.proj g) (hs : p.dim s = 0) (hle : h g ≤ h s) (hge : g ≤ e) :
    h e ≤ h (p.up s (p.proj e)) := by
  have hxy : p.proj g ≤ p.proj e := p.proj.monotone hge
  obtain ⟨h1, h2⟩ := up_spec hc hs (hsg ▸ hxy)
  by_contra hlt
  push Not at hlt
  have hf : (p.fibre (p.proj e)).FLT ⟨p.up s (p.proj e), h1⟩ ⟨e, rfl⟩ := hh.fLT_of_lt hlt
  rcases hle.lt_or_eq with hlt' | heq
  · exact (p.arrow hxy).bimono (hh.fLT_of_lt (s := ⟨g, rfl⟩) (t := ⟨s, hsg⟩) hlt') hf hge h2
  · obtain rfl := hh.eq_of_eq hsg heq.symm
    rw [← eq_up hc hs hge] at hlt
    exact lt_irrefl _ hlt

variable [DecidableEq B]

/-- `t` is **positioned like `g`** at the base point `y`: against the sheet height at `y` of
every singular `s` of the fibre of `g`, it lies as `g` lies in the frame order. -/
def IsPositioned (p : Bundle B E) (h : E → ℝ) (y : OrdReal B) (t : ℝ) (g : E) : Prop :=
  ∀ s : E, p.proj s = p.proj g → p.dim s = 0 →
    (h s ≤ h g → p.sheetHeight h s y ≤ t) ∧ (h s < h g → p.sheetHeight h s y < t) ∧
      (h g ≤ h s → t ≤ p.sheetHeight h s y) ∧ (h g < h s → t < p.sheetHeight h s y)

/-- **A point is positioned like its least vertex.** -/
theorem isPositioned_leastVertex (hc : ∀ y, (p.fibre y).IsClosed) (hh : IsHeight p h)
    (z : OrdReal E) :
    p.IsPositioned h (OrdReal.map p.proj z) (height h z) (OrdReal.leastVertex z) := by
  intro s hsg hs
  set g := OrdReal.leastVertex z
  have hg : g ∈ z.val.support := OrdReal.leastVertex_mem z
  have hup : p.up s (p.proj g) = s := by rw [← hsg]; exact up_self hc hs
  have hle (e : E) (he : e ∈ z.val.support) : g ≤ e := OrdReal.leastVertex_le z he
  refine ⟨fun hsg' => ?_, fun hsg' => ?_, fun hsg' => ?_, fun hsg' => ?_⟩
  · rw [← sub_nonneg, height_sub_sheetHeight]
    exact Finset.sum_nonneg fun e he => mul_nonneg (coords_pos he).le
      (sub_nonneg.2 (le_up_of_le hc hh hsg hs hsg' (hle e he)))
  · rw [← sub_pos, height_sub_sheetHeight]
    refine Finset.sum_pos' (fun e he => mul_nonneg (coords_pos he).le
      (sub_nonneg.2 (le_up_of_le hc hh hsg hs hsg'.le (hle e he))))
      ⟨g, hg, mul_pos (coords_pos hg) ?_⟩
    rw [hup]
    exact sub_pos.2 hsg'
  · rw [← sub_nonpos, height_sub_sheetHeight]
    exact Finset.sum_nonpos fun e he => mul_nonpos_of_nonneg_of_nonpos (coords_pos he).le
      (sub_nonpos.2 (up_le_of_le hc hh hsg hs hsg' (hle e he)))
  · rw [← sub_neg, height_sub_sheetHeight]
    refine Finset.sum_neg' (fun e he => mul_nonpos_of_nonneg_of_nonpos (coords_pos he).le
      (sub_nonpos.2 (up_le_of_le hc hh hsg hs hsg'.le (hle e he))))
      ⟨g, hg, mul_neg_of_pos_of_neg (coords_pos hg) ?_⟩
    rw [hup]
    exact sub_neg.2 hsg'

omit [DecidableEq B] in
/-- **Positioned heights are ordered like their elements.** -/
theorem lt_of_isPositioned (hc : ∀ y, (p.fibre y).IsClosed) (hh : IsHeight p h) {y : OrdReal B}
    {t t' : ℝ} {g g' : E} (hp : p.IsPositioned h y t g) (hp' : p.IsPositioned h y t' g')
    (hb : p.proj g = p.proj g') (hlt : h g < h g') : t < t' := by
  rcases fin2_eq_zero_or_one (p.dim g) with hd | hd
  · exact ((hp g rfl hd).2.2.1 le_rfl).trans_lt ((hp' g hb hd).2.1 hlt)
  · obtain ⟨-, c', -, hcov', -, -, -, hc'd⟩ :=
      exists_neighbours (hc (p.proj g)) (a := ⟨g, rfl⟩) hd
    have hs : p.dim c'.1 = 0 := by rw [dim_mk]; exact hc'd
    have h1 : h g < h c'.1 := hh.1 _ _ _ ((p.fibre _).fLT_of_fCov hcov')
    have h2 : h c'.1 ≤ h g' := hh.le ((p.fibre _).fLE_of_fCov_of_fLT hcov'
      (hh.fLT_of_lt (s := ⟨g, rfl⟩) (t := ⟨g', hb.symm⟩) hlt))
    exact ((hp c'.1 c'.2 hs).2.2.2 h1).trans_le ((hp' c'.1 (c'.2.trans hb) hs).1 h2)

omit [DecidableEq B] in
/-- **A positioned height determines the element.** -/
theorem eq_of_isPositioned (hc : ∀ y, (p.fibre y).IsClosed) (hh : IsHeight p h) {y : OrdReal B}
    {t : ℝ} {g g' : E} (hp : p.IsPositioned h y t g) (hp' : p.IsPositioned h y t g')
    (hb : p.proj g = p.proj g') : g = g' := by
  by_contra hne
  rcases lt_or_gt_of_ne (fun heq => hne (hh.eq_of_eq hb heq)) with h1 | h1
  · exact lt_irrefl _ (lt_of_isPositioned hc hh hp hp' hb h1)
  · exact lt_irrefl _ (lt_of_isPositioned hc hh hp' hp hb.symm h1)

omit [DecidableEq B] in
/-- **Sheets are ordered like their singular elements**, at base points above their fibre. -/
lemma sheetHeight_le_sheetHeight (hc : ∀ y, (p.fibre y).IsClosed) (hh : IsHeight p h)
    {y : OrdReal B} {s s' : E} (hss : p.proj s = p.proj s') (hs : p.dim s = 0)
    (hs' : p.dim s' = 0) (hy : ∀ b ∈ y.val.support, p.proj s' ≤ b) (hle : h s ≤ h s') :
    p.sheetHeight h s y ≤ p.sheetHeight h s' y := by
  rw [← sub_nonneg, sheetHeight, sheetHeight, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun b hb => ?_
  rw [← mul_sub]
  obtain ⟨h1, h2⟩ := up_spec hc hs' (hy b hb)
  have := le_up_of_le hc hh hss hs hle h2
  rw [h1] at this
  exact mul_nonneg (coords_pos hb).le (sub_nonneg.2 this)

omit [DecidableEq B] in
/-- Strict form of `sheetHeight_le_sheetHeight`, when the fibre is the least base vertex. -/
lemma sheetHeight_lt_sheetHeight (hc : ∀ y, (p.fibre y).IsClosed) (hh : IsHeight p h)
    {y : OrdReal B} {s s' : E} (hss : p.proj s = p.proj s') (hs : p.dim s = 0)
    (hs' : p.dim s' = 0) (hy : OrdReal.leastVertex y = p.proj s') (hlt : h s < h s') :
    p.sheetHeight h s y < p.sheetHeight h s' y := by
  have hy' (b : B) (hb : b ∈ y.val.support) : p.proj s' ≤ b := hy ▸ OrdReal.leastVertex_le y hb
  rw [← sub_pos, sheetHeight, sheetHeight, ← Finset.sum_sub_distrib]
  have hb₀ : p.proj s' ∈ y.val.support := hy ▸ OrdReal.leastVertex_mem y
  refine Finset.sum_pos' (fun b hb => ?_) ⟨p.proj s', hb₀, ?_⟩
  · rw [← mul_sub]
    obtain ⟨h1, h2⟩ := up_spec hc hs' (hy' b hb)
    have := le_up_of_le hc hh hss hs hlt.le h2
    rw [h1] at this
    exact mul_nonneg (coords_pos hb).le (sub_nonneg.2 this)
  · have hus : p.up s (p.proj s') = s := by rw [← hss]; exact up_self hc hs
    rw [← mul_sub, up_self hc hs', hus]
    exact mul_pos (coords_pos hb₀) (sub_pos.2 hlt)

omit [DecidableEq B] in
/-- Sheet heights along a sheet: above the sheet's base vertex, the sheet through `s` is the
sheet through its element over that vertex. -/
lemma sheetHeight_up (hc : ∀ y, (p.fibre y).IsClosed) {s : E} (hs : p.dim s = 0) {b' : B}
    (hsb : p.proj s ≤ b') {y : OrdReal B} (hy : ∀ b ∈ y.val.support, b' ≤ b) :
    p.sheetHeight h (p.up s b') y = p.sheetHeight h s y :=
  Finset.sum_congr rfl fun b hb => by rw [up_up hc hs hsb (hy b hb)]

/-- Regrouping a base sum over the points of `x`. -/
lemma sum_map_proj (F : B → ℝ) (x : OrdReal E) :
    ∑ b ∈ (OrdReal.map p.proj x).val.support, coords (OrdReal.map p.proj x) b * F b =
      ∑ e ∈ x.val.support, coords x e * F (p.proj e) := by
  classical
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

omit [DecidableEq B] in
lemma sheetHeight_eq_sum_univ [Fintype B] (g : E) (y : OrdReal B) :
    p.sheetHeight h g y = ∑ b, coords y b * h (p.up g b) :=
  Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by
    rw [show coords y b = 0 from Finsupp.notMem_support_iff.1 hb, zero_mul]

omit [DecidableEq B] in
lemma topHeight_eq_sum_univ [Fintype B] (y : OrdReal B) :
    p.topHeight h y = ∑ b, coords y b * h ((p.fibre b).fmax).1 :=
  Finset.sum_subset (Finset.subset_univ _) fun b _ hb => by
    rw [show coords y b = 0 from Finsupp.notMem_support_iff.1 hb, zero_mul]

end Position

/-! ### Linear base maps -/

section Linear

variable {B B' : Type*} [PartialOrder B] [PartialOrder B']

lemma coords_eq_sum_vertex (y : OrdReal B) :
    coords y = ∑ b ∈ y.val.support, coords y b • coords (AbstractSimplicialComplex.vertex (orderComplex B) b) := by
  classical
  funext b''
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, coords, AbstractSimplicialComplex.vertex_val,
    Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  split_ifs with hb
  · rfl
  · exact Finsupp.notMem_support_iff.1 hb

lemma leastVertex_vertex (b : B) : OrdReal.leastVertex (AbstractSimplicialComplex.vertex (orderComplex B) b) = b :=
  vertex_mem_dualCell b

/-- A sum against the coordinates of `A y`, for `A` linear in coordinates, is the weighted sum of
the sums at the images of the vertices. -/
lemma sum_coords_linear [Fintype B'] {A : OrdReal B → OrdReal B'}
    {a : (B → ℝ) →L[ℝ] (B' → ℝ)} (ha : ∀ y, coords (A y) = a (coords y)) (F : B' → ℝ)
    (y : OrdReal B) :
    ∑ b', coords (A y) b' * F b' =
      ∑ b ∈ y.val.support, coords y b * ∑ b', coords (A (AbstractSimplicialComplex.vertex (orderComplex B) b)) b' * F b' := by
  have hA' : coords (A y) =
      ∑ b ∈ y.val.support, coords y b • coords (A (AbstractSimplicialComplex.vertex (orderComplex B) b)) := by
    rw [ha y]
    conv_lhs => rw [coords_eq_sum_vertex y]
    rw [map_sum]
    simp_rw [map_smul, ← ha]
  rw [hA']
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
  ring

end Linear

/-! ### Placing heights relative to a coarsening -/

section Lift

universe u

variable {B B' E E' : Type u} [PartialOrder B] [PartialOrder B'] [PartialOrder E]
  [PartialOrder E'] {p : Bundle B E} {q : Bundle B' E'}
  {α : B →o B'}

/-- `d` and `d'` are the frame neighbours of `g`, read in heights. -/
def IsNbrs (q : Bundle B' E') (k : E' → ℝ) (g d d' : E') : Prop :=
  q.proj d = q.proj g ∧ q.proj d' = q.proj g ∧ q.dim d = 0 ∧ q.dim d' = 0 ∧ k d < k g ∧
    k g < k d' ∧ (∀ s, q.proj s = q.proj g → k s < k g → k s ≤ k d) ∧
      ∀ s, q.proj s = q.proj g → k g < k s → k d' ≤ k s

lemma exists_isNbrs (hc : ∀ y, (q.fibre y).IsClosed) {k : E' → ℝ} (hk : IsHeight q k) {g : E'}
    (hg : q.dim g = 1) : ∃ dd : E' × E', IsNbrs q k g dd.1 dd.2 := by
  obtain ⟨c, c', hcov, hcov', -, -, hcd, hc'd⟩ := exists_neighbours (hc (q.proj g)) (a := ⟨g, rfl⟩) hg
  refine ⟨(c.1, c'.1), c.2, c'.2, by rw [dim_mk]; exact hcd, by rw [dim_mk]; exact hc'd,
    hk.1 _ _ _ ((q.fibre _).fLT_of_fCov hcov), hk.1 _ _ _ ((q.fibre _).fLT_of_fCov hcov'),
    fun s hs hlt => ?_, fun s hs hlt => ?_⟩
  · exact hk.le ((q.fibre _).fLE_of_fLT_of_fCov hcov (hk.fLT_of_lt (s := ⟨s, hs⟩) (t := ⟨g, rfl⟩) hlt))
  · exact hk.le ((q.fibre _).fLE_of_fCov_of_fLT hcov' (hk.fLT_of_lt (s := ⟨g, rfl⟩) (t := ⟨s, hs⟩) hlt))

open Classical in
/-- A choice of frame neighbours of a regular element. -/
noncomputable def nbrs (q : Bundle B' E') (k : E' → ℝ) (g : E') : E' × E' :=
  if h : ∃ dd : E' × E', IsNbrs q k g dd.1 dd.2 then h.choose else (g, g)

lemma nbrs_spec (hc : ∀ y, (q.fibre y).IsClosed) {k : E' → ℝ} (hk : IsHeight q k) {g : E'}
    (hg : q.dim g = 1) : IsNbrs q k g (nbrs q k g).1 (nbrs q k g).2 := by
  have h := exists_isNbrs hc hk hg
  rw [nbrs, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

variable [Fintype E]

/-- The interpolation weight of a regular-block element: its frame rank, squeezed into
`(0, 1)`. -/
noncomputable def theta (p : Bundle B E) (e : E) : ℝ := (p.rk e + 1 : ℝ) / (Fintype.card E + 1)

lemma theta_pos (e : E) : 0 < theta p e := by unfold theta; positivity

lemma theta_lt_one (e : E) : theta p e < 1 := by
  classical
  unfold theta
  rw [div_lt_one (by positivity)]
  have h1 := (p.fibre (p.proj e)).rank_lt_card ⟨e, rfl⟩
  have h2 : Nat.card {a : E // p.proj a = p.proj e} ≤ Fintype.card E := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_subtype_le _
  have : (p.rk e : ℝ) + 1 ≤ Fintype.card E := by
    rw [rk]; exact_mod_cast (h1.trans_le h2)
  linarith

lemma theta_lt_theta {y : B} {s t : {e : E // p.proj e = y}} (h : (p.fibre y).FLT s t) :
    theta p s.1 < theta p t.1 := by
  unfold theta
  refine div_lt_div_of_pos_right ?_ (by positivity)
  rw [rk_eq s.2, rk_eq t.2]
  exact_mod_cast Nat.add_lt_add_right ((p.fibre y).rank_lt_rank h) 1

/-- The **placed height** of `e`, relative to the heights `k` of `q` at the base point `A b` of
`b = proj e`.  If `c e` is singular it is the sheet height of `c e`; if `c e` is regular it
interpolates between the sheet heights of the frame neighbours of `c e`, by frame rank. -/
noncomputable def place (c : HomOver p q α) (A : OrdReal B → OrdReal B') (k : E' → ℝ) (e : E) :
    ℝ :=
  if q.dim (c.toFun e) = 0 then
    q.sheetHeight k (c.toFun e) (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e)))
  else
    q.sheetHeight k (nbrs q k (c.toFun e)).1 (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e))) +
      (q.sheetHeight k (nbrs q k (c.toFun e)).2 (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e))) -
        q.sheetHeight k (nbrs q k (c.toFun e)).1 (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e)))) *
        theta p e

variable {A : OrdReal B ≃ₜ OrdReal B'} {c : HomOver p q α} {k : E' → ℝ}

omit [Fintype E] in
lemma support_A_vertex (hA : CarriesCells α A) (b : B) :
    OrdReal.leastVertex (A (AbstractSimplicialComplex.vertex (orderComplex B) b)) = α b := by
  rw [hA, leastVertex_vertex]

omit [Fintype E] in
lemma le_of_mem_A_vertex (hA : CarriesCells α A) {b : B} {b' : B'}
    (hb' : b' ∈ (A (AbstractSimplicialComplex.vertex (orderComplex B) b)).val.support) : α b ≤ b' :=
  support_A_vertex hA b ▸ OrdReal.leastVertex_le _ hb'

/-- **The placed height of a vertex is positioned like its image.** -/
theorem isPositioned_place (hcq : ∀ y, (q.fibre y).IsClosed) (hk : IsHeight q k)
    (hA : CarriesCells α A) (e : E) :
    q.IsPositioned k (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e))) (place c A k e) (c.toFun e) := by
  set y := A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e))
  set g := c.toFun e
  have hpg : q.proj g = α (p.proj e) := c.proj_toFun e
  have hy : OrdReal.leastVertex y = q.proj g := by rw [hpg]; exact support_A_vertex hA _
  have hy' (b' : B') (hb' : b' ∈ y.val.support) : q.proj g ≤ b' :=
    hpg ▸ le_of_mem_A_vertex hA hb'
  -- Sheet order at `y` on the fibre of `g`.
  have hle {s s' : E'} (hs : q.proj s = q.proj g) (hs' : q.proj s' = q.proj g) (hsd : q.dim s = 0)
      (hsd' : q.dim s' = 0) (h : k s ≤ k s') : q.sheetHeight k s y ≤ q.sheetHeight k s' y :=
    sheetHeight_le_sheetHeight hcq hk (hs.trans hs'.symm) hsd hsd' (hs' ▸ hy') h
  have hlt {s s' : E'} (hs : q.proj s = q.proj g) (hs' : q.proj s' = q.proj g) (hsd : q.dim s = 0)
      (hsd' : q.dim s' = 0) (h : k s < k s') : q.sheetHeight k s y < q.sheetHeight k s' y :=
    sheetHeight_lt_sheetHeight hcq hk (hs.trans hs'.symm) hsd hsd' (hy.trans hs'.symm) h
  by_cases hd : q.dim g = 0
  · have hpl : place c A k e = q.sheetHeight k g y := ite_eq_left hd
    rw [hpl]
    intro s hs hsd
    exact ⟨hle hs rfl hsd hd, hlt hs rfl hsd hd, hle rfl hs hd hsd, hlt rfl hs hd hsd⟩
  · have hd1 : q.dim g = 1 := by
      rcases fin2_eq_zero_or_one (q.dim g) with h | h
      · exact absurd h hd
      · exact h
    obtain ⟨hpd, hpd', hdd, hdd', hkd, hkd', hlo, hhi⟩ := nbrs_spec hcq hk hd1
    set d := (nbrs q k g).1
    set d' := (nbrs q k g).2
    have hpl : place c A k e = q.sheetHeight k d y +
        (q.sheetHeight k d' y - q.sheetHeight k d y) * theta p e := ite_eq_right hd
    have hdd'lt := hlt hpd hpd' hdd hdd' (hkd.trans hkd')
    have hθ0 := theta_pos (p := p) e
    have hθ1 := theta_lt_one (p := p) e
    have hlow : q.sheetHeight k d y < place c A k e := by rw [hpl]; nlinarith
    have hhigh : place c A k e < q.sheetHeight k d' y := by rw [hpl]; nlinarith
    intro s hs hsd
    have hne : k s ≠ k g := fun h' => by
      have := hk.eq_of_eq hs h'
      rw [this, hd1] at hsd
      exact absurd hsd (by decide)
    have hbelow (h : k s ≤ k g) : q.sheetHeight k s y < place c A k e :=
      (hle hs hpd hsd hdd (hlo s hs (lt_of_le_of_ne h hne))).trans_lt hlow
    have habove (h : k g ≤ k s) : place c A k e < q.sheetHeight k s y :=
      hhigh.trans_le (hle hpd' hs hdd' hsd (hhi s hs (lt_of_le_of_ne h hne.symm)))
    exact ⟨fun h => (hbelow h).le, fun h => hbelow h.le, fun h => (habove h).le,
      fun h => habove h.le⟩

omit [Fintype E] in
/-- The fibre of a coarsening at a regular element is regular. -/
lemma HomOver.dim_toFun_eq_one (hcc : c.IsCoarsening) {e : E} (he : p.dim e = 1) :
    q.dim (c.toFun e) = 1 := by
  have := (hcc (p.proj e)).1 ⟨e, rfl⟩ he
  rw [← dim_mk] at this
  exact this

omit [Fintype E] in
/-- Over a singular element, the block of a coarsening is a single element. -/
lemma HomOver.eq_of_toFun_eq (hcc : c.IsCoarsening) {y : B} {s t : {e : E // p.proj e = y}}
    (hst : (p.fibre y).FLT s t) (heq : c.toFun s.1 = c.toFun t.1)
    (hd : q.dim (c.toFun s.1) = 0) : False := by
  obtain ⟨u, hsu, hut⟩ := (p.fibre y).exists_fCov_of_fLT hst
  set G := c.fib y
  have h1 : (q.fibre (α y)).FLE (G.toFun s) (G.toFun u) := G.frame_mono ((p.fibre y).fLE_of_fLT
    ((p.fibre y).fLT_of_fCov hsu))
  have h2 : (q.fibre (α y)).FLE (G.toFun u) (G.toFun t) := G.frame_mono hut
  have hGst : G.toFun s = G.toFun t := Subtype.ext heq
  have hsu' : G.toFun u = G.toFun s :=
    (q.fibre (α y)).fLE_antisymm (hGst ▸ h2) h1
  have hdim : (p.fibre y).dim s ≠ (p.fibre y).dim u := (p.fibre y).dim_ne_of_fAdj (Or.inl hsu)
  have hds : (q.fibre (α y)).dim (G.toFun s) = 0 := by rw [← dim_mk]; exact hd
  rcases fin2_eq_zero_or_one ((p.fibre y).dim s) with h | h
  · have hu : (p.fibre y).dim u = 1 := by
      rcases fin2_eq_zero_or_one ((p.fibre y).dim u) with h' | h'
      · exact absurd (h.trans h'.symm) hdim
      · exact h'
    have := (hcc y).1 u hu
    rw [hsu', hds] at this
    exact absurd this (by decide)
  · have := (hcc y).1 s h
    rw [hds] at this
    exact absurd this (by decide)

omit [Fintype E] in
lemma HomOver.toFun_fmin (hcc : c.IsCoarsening) (y : B) :
    c.toFun ((p.fibre y).fmin).1 = ((q.fibre (α y)).fmin).1 := by
  have : (c.fib y).toFun (p.fibre y).fmin = (q.fibre (α y)).fmin :=
    (q.fibre (α y)).eq_fmin fun t => by
      obtain ⟨b, rfl⟩ := (hcc y).2 t
      exact (c.fib y).frame_mono ((p.fibre y).fmin_fLE b)
  exact congrArg Subtype.val this

omit [Fintype E] in
lemma HomOver.toFun_fmax (hcc : c.IsCoarsening) (y : B) :
    c.toFun ((p.fibre y).fmax).1 = ((q.fibre (α y)).fmax).1 := by
  have : (c.fib y).toFun (p.fibre y).fmax = (q.fibre (α y)).fmax :=
    (q.fibre (α y)).eq_fmax fun t => by
      obtain ⟨b, rfl⟩ := (hcc y).2 t
      exact (c.fib y).frame_mono ((p.fibre y).fLE_fmax b)
  exact congrArg Subtype.val this

/-- **The placed heights are heights.** -/
theorem isHeight_place (hcq : ∀ y, (q.fibre y).IsClosed) (hk : IsHeight q k)
    (hA : CarriesCells α A) (hcc : c.IsCoarsening) : IsHeight p (place c A k) := by
  refine ⟨fun y s t hst => ?_, fun y => ?_⟩
  · have hPs := isPositioned_place (c := c) hcq hk hA s.1
    have hPt := isPositioned_place (c := c) hcq hk hA t.1
    rw [s.2] at hPs
    rw [t.2] at hPt
    have hb : q.proj (c.toFun s.1) = q.proj (c.toFun t.1) := by
      rw [c.proj_toFun, c.proj_toFun, s.2, t.2]
    have hle : k (c.toFun s.1) ≤ k (c.toFun t.1) := hk.le ((c.fib y).frame_mono
      ((p.fibre y).fLE_of_fLT hst))
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_of_isPositioned hcq hk hPs hPt hb hlt
    have hg := hk.eq_of_eq hb heq
    have hd : q.dim (c.toFun s.1) ≠ 0 := fun hd => HomOver.eq_of_toFun_eq hcc hst hg hd
    have hpe : p.proj t.1 = p.proj s.1 := t.2.trans s.2.symm
    have hps : place c A k s.1 = _ := ite_eq_right hd
    have hpt : place c A k t.1 = _ := ite_eq_right (hg ▸ hd)
    rw [hps, hpt, ← hg, hpe]
    have hd1 : q.dim (c.toFun s.1) = 1 := by
      rcases fin2_eq_zero_or_one (q.dim (c.toFun s.1)) with h | h
      · exact absurd h hd
      · exact h
    obtain ⟨hpd, hpd', hdd, hdd', hkd, hkd', -, -⟩ := nbrs_spec hcq hk hd1
    have hy : OrdReal.leastVertex (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj s.1))) =
        q.proj (nbrs q k (c.toFun s.1)).2 := by
      rw [hpd', c.proj_toFun]; exact support_A_vertex hA _
    have hσ := sheetHeight_lt_sheetHeight hcq hk (hpd.trans hpd'.symm) hdd hdd' hy (hkd.trans hkd')
    have hθ := theta_lt_theta hst
    nlinarith
  · have hfm := HomOver.toFun_fmin hcc y
    have hd : q.dim (c.toFun ((p.fibre y).fmin).1) = 0 := by
      rw [hfm, dim_mk]; exact ((isClosed_iff _).1 (hcq (α y))).1
    have hpl : place c A k ((p.fibre y).fmin).1 = _ := ite_eq_left hd
    rw [hpl, sheetHeight]
    refine Finset.sum_eq_zero fun b' hb' => ?_
    have hle : α y ≤ b' := by
      have := le_of_mem_A_vertex hA hb'
      rwa [((p.fibre y).fmin).2] at this
    have hfm' : c.toFun ((p.fibre y).fmin).1 ≤ ((q.fibre b').fmin).1 := by
      rw [hfm]; exact fmin_le_fmin hcq hle
    have hup := eq_up hcq hd hfm'
    rw [((q.fibre b').fmin).2] at hup
    rw [← hup, hk.2, mul_zero]

variable [Fintype B']

/-- The top heights of the placed heights are those of `k` at the image base point. -/
theorem topHeight_place (hcq : ∀ y, (q.fibre y).IsClosed) (hA : CarriesCells α A)
    {a : (B → ℝ) →L[ℝ] (B' → ℝ)} (ha : ∀ y, coords (A y) = a (coords y))
    (hcc : c.IsCoarsening) (y : OrdReal B) :
    p.topHeight (place c A k) y = q.topHeight k (A y) := by
  rw [topHeight_eq_sum_univ (p := q) (A y), sum_coords_linear ha, topHeight]
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  rw [← topHeight_eq_sum_univ (p := q)]
  have hfm := HomOver.toFun_fmax hcc b
  have hd : q.dim (c.toFun ((p.fibre b).fmax).1) = 0 := by
    rw [hfm, dim_mk]; exact ((isClosed_iff _).1 (hcq (α b))).2
  have hpl : place c A k ((p.fibre b).fmax).1 = _ := ite_eq_left hd
  rw [hpl, ((p.fibre b).fmax).2, sheetHeight, topHeight]
  refine Finset.sum_congr rfl fun b' hb' => ?_
  have hle : α b ≤ b' := le_of_mem_A_vertex hA hb'
  have h1 := up_spec hcq hd (y := b') (by rw [c.proj_toFun, ((p.fibre b).fmax).2]; exact hle)
  have h2 : ((q.fibre (α b)).fmax).1 ≤ q.up (c.toFun ((p.fibre b).fmax).1) b' := by
    rw [← hfm]; exact h1.2
  have := eq_fmax_of_fmax_le hcq h2
  rw [h1.1] at this
  rw [this]

/-- **The height of a point is positioned like the image of its least vertex**, at the image base
point: the vertex placements sum up. -/
theorem isPositioned_height_place [DecidableEq B]
    (hcq : ∀ y, (q.fibre y).IsClosed) (hk : IsHeight q k) (hA : CarriesCells α A)
    {a : (B → ℝ) →L[ℝ] (B' → ℝ)} (ha : ∀ y, coords (A y) = a (coords y)) (x : OrdReal E) :
    q.IsPositioned k (A (OrdReal.map p.proj x)) (height (place c A k) x)
      (c.toFun (OrdReal.leastVertex x)) := by
  set f := OrdReal.leastVertex x
  have hf : f ∈ x.val.support := OrdReal.leastVertex_mem x
  intro s hs hsd
  -- The sheet height at the image base point, regrouped over the points of `x`.
  have hσ : q.sheetHeight k s (A (OrdReal.map p.proj x)) =
      ∑ e ∈ x.val.support, coords x e *
        q.sheetHeight k s (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e))) := by
    rw [sheetHeight_eq_sum_univ, sum_coords_linear ha]
    simp_rw [← sheetHeight_eq_sum_univ]
    exact sum_map_proj (fun b => q.sheetHeight k s (A (AbstractSimplicialComplex.vertex (orderComplex B) b))) x
  have hdiff : height (place c A k) x - q.sheetHeight k s (A (OrdReal.map p.proj x)) =
      ∑ e ∈ x.val.support, coords x e *
        (place c A k e - q.sheetHeight k s (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e)))) := by
    rw [hσ, height, ← Finset.sum_sub_distrib]
    simp_rw [mul_sub]
  -- Termwise: compare with the sheet through `s` over the base of `c e`.
  have hterm (e : E) (he : e ∈ x.val.support) :
      ∃ s₂ : E', q.proj s₂ = q.proj (c.toFun e) ∧ q.dim s₂ = 0 ∧
        (k s ≤ k (c.toFun f) → k s₂ ≤ k (c.toFun e)) ∧
        (k (c.toFun f) ≤ k s → k (c.toFun e) ≤ k s₂) ∧
        q.sheetHeight k s (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e))) =
          q.sheetHeight k s₂ (A (AbstractSimplicialComplex.vertex (orderComplex B) (p.proj e))) := by
    have hfe : c.toFun f ≤ c.toFun e := c.toFun.monotone (OrdReal.leastVertex_le x he)
    have hse : q.proj s ≤ q.proj (c.toFun e) := hs ▸ q.proj.monotone hfe
    obtain ⟨h1, -⟩ := up_spec hcq hsd hse
    refine ⟨q.up s (q.proj (c.toFun e)), h1, dim_up hcq hsd hse,
      fun h => le_up_of_le hcq hk hs hsd h hfe, fun h => up_le_of_le hcq hk hs hsd h hfe, ?_⟩
    refine (sheetHeight_up hcq hsd hse fun b' hb' => ?_).symm
    rw [c.proj_toFun]
    exact le_of_mem_A_vertex hA hb'
  have hupf : q.up s (q.proj (c.toFun f)) = s := by rw [← hs]; exact up_self hcq hsd
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← sub_nonneg, hdiff]
    refine Finset.sum_nonneg fun e he => mul_nonneg (coords_pos he).le (sub_nonneg.2 ?_)
    obtain ⟨s₂, hs₂, hd₂, hl, -, heq⟩ := hterm e he
    rw [heq]
    exact (isPositioned_place hcq hk hA e s₂ hs₂ hd₂).1 (hl h)
  · rw [← sub_pos, hdiff]
    refine Finset.sum_pos' (fun e he => mul_nonneg (coords_pos he).le (sub_nonneg.2 ?_))
      ⟨f, hf, mul_pos (coords_pos hf) (sub_pos.2 ?_)⟩
    · obtain ⟨s₂, hs₂, hd₂, hl, -, heq⟩ := hterm e he
      rw [heq]
      exact (isPositioned_place hcq hk hA e s₂ hs₂ hd₂).1 (hl h.le)
    · exact (isPositioned_place hcq hk hA f s hs hsd).2.1 h
  · rw [← sub_nonpos, hdiff]
    refine Finset.sum_nonpos fun e he =>
      mul_nonpos_of_nonneg_of_nonpos (coords_pos he).le (sub_nonpos.2 ?_)
    obtain ⟨s₂, hs₂, hd₂, -, hu, heq⟩ := hterm e he
    rw [heq]
    exact (isPositioned_place hcq hk hA e s₂ hs₂ hd₂).2.2.1 (hu h)
  · rw [← sub_neg, hdiff]
    refine Finset.sum_neg' (fun e he =>
      mul_nonpos_of_nonneg_of_nonpos (coords_pos he).le (sub_nonpos.2 ?_))
      ⟨f, hf, mul_neg_of_pos_of_neg (coords_pos hf) (sub_neg.2 ?_)⟩
    · obtain ⟨s₂, hs₂, hd₂, -, hu, heq⟩ := hterm e he
      rw [heq]
      exact (isPositioned_place hcq hk hA e s₂ hs₂ hd₂).2.2.1 (hu h.le)
    · exact (isPositioned_place hcq hk hA f s hs hsd).2.2.2 h

omit [Fintype E] [Fintype B'] in
/-- Frame ranks are heights. -/
lemma isHeight_rk (q : Bundle B' E') : IsHeight q (fun e => (q.rk e : ℝ)) := by
  refine ⟨fun y s t hst => ?_, fun y => ?_⟩
  · change (q.rk s.1 : ℝ) < q.rk t.1
    rw [rk_eq s.2, rk_eq t.2]
    exact_mod_cast (q.fibre y).rank_lt_rank hst
  · change (q.rk ((q.fibre y).fmin).1 : ℝ) = 0
    rw [rk_eq ((q.fibre y).fmin).2]
    have : {b | (q.fibre y).FLT b (q.fibre y).fmin} = ∅ :=
      Set.eq_empty_of_forall_notMem fun b hb =>
        (q.fibre y).not_fLT_of_fLE ((q.fibre y).fmin_fLE b) hb
    simp [OneTrussStr.rank, this]

/-- **Lifting through a closed layer** (Wei, `lift_affine`).  Let `p` and `q` have closed fibres,
`c : HomOver p q α` be a fibrewise coarsening, and `A : |Δ B| ≅ |Δ B'|` carry cells along `α` and
be linear in barycentric coordinates.  Then a bi-PL homeomorphism `K : |Δ E| ≅ |Δ E'|` over `A`
realises `c`. -/
theorem exists_lift [DecidableEq B] [DecidableEq B'] [Fintype E']
    (hcp : ∀ y, (p.fibre y).IsClosed) (hcq : ∀ y, (q.fibre y).IsClosed) (hA : CarriesCells α A)
    {a : (B → ℝ) →L[ℝ] (B' → ℝ)} (ha : ∀ y, coords (A y) = a (coords y))
    (hcc : c.IsCoarsening) :
    ∃ K : OrdReal E ≃ₜ OrdReal E', RealisedBy c.toFun K ∧
      ∀ x, OrdReal.map q.proj (K x) = A (OrdReal.map p.proj x) := by
  set k : E' → ℝ := fun e => (q.rk e : ℝ)
  have hk : IsHeight q k := isHeight_rk q
  have hh : IsHeight p (place c A k) := isHeight_place hcq hk hA hcc
  set φ : (E → ℝ) →L[ℝ] (B' → ℝ) × ℝ :=
    (a.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp (p.embed (place c A k))
  set ψ := q.embed k
  have hφx (x : OrdReal E) :
      φ (coords x) = (coords (A (OrdReal.map p.proj x)), height (place c A k) x) := by
    simp only [φ, ContinuousLinearMap.comp_apply, embed_coords]
    rw [ha]
    rfl
  have hψx (z : OrdReal E') : ψ (coords z) = (coords (OrdReal.map q.proj z), height k z) :=
    embed_coords z
  have hφ : Function.Injective (φ ∘ coords) := by
    intro x x' hxx'
    simp only [Function.comp_apply, hφx, Prod.mk.injEq] at hxx'
    exact eq_of_map_eq_of_height_eq hh (A.injective (coords_injective hxx'.1)) hxx'.2
  have hψ : Function.Injective (ψ ∘ coords) := injective_embed hk
  have him : range (φ ∘ coords) = range (ψ ∘ coords) := by
    rw [range_embed hcq hk]
    ext ⟨w, t⟩
    constructor
    · rintro ⟨x, hx⟩
      simp only [Function.comp_apply, hφx, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      refine ⟨_, rfl, (height_mem_Icc hh x).1, ?_⟩
      rw [← topHeight_place hcq hA ha hcc]
      exact (height_mem_Icc hh x).2
    · rintro ⟨y', rfl, ht0, ht1⟩
      obtain ⟨x, hx, hxt⟩ := exists_height_eq hcp hh (A.symm y') ht0
        (by rw [topHeight_place hcq hA ha hcc, A.apply_symm_apply]; exact ht1)
      exact ⟨x, by simp only [Function.comp_apply, hφx, hx, hxt, A.apply_symm_apply]⟩
  refine ⟨OrdReal.linearHomeo hφ hψ him, ⟨OrdReal.isPLHomeo_linearHomeo hφ hψ him,
    OrdReal.carriesCells_linearHomeo hφ hψ him fun x z hz => ?_⟩, fun x => ?_⟩
  · rw [hψx, hφx, Prod.mk.injEq] at hz
    have hy : OrdReal.map q.proj z = A (OrdReal.map p.proj x) := coords_injective hz.1
    have h1 := isPositioned_leastVertex hcq hk z
    rw [hy, hz.2] at h1
    have h2 := isPositioned_height_place (c := c) hcq hk hA ha x
    refine eq_of_isPositioned hcq hk h1 h2 ?_
    calc q.proj (OrdReal.leastVertex z) = OrdReal.leastVertex (OrdReal.map q.proj z) :=
          (OrdReal.leastVertex_map _ _).symm
      _ = OrdReal.leastVertex (A (OrdReal.map p.proj x)) := by rw [hy]
      _ = α (OrdReal.leastVertex (OrdReal.map p.proj x)) := hA _
      _ = α (p.proj (OrdReal.leastVertex x)) := by rw [OrdReal.leastVertex_map]
      _ = q.proj (c.toFun (OrdReal.leastVertex x)) := (c.proj_toFun _).symm
  · have := OrdReal.linearHomeo_spec hφ hψ him x
    rw [hψx, hφx, Prod.mk.injEq] at this
    exact coords_injective this.1

end Lift

end FCT.Truss.Bundle
