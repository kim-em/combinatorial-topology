module

public import FCT.Geometry.ClosedLift
public import FCT.Geometry.LinkSphere
public import FCT.Geometry.CMD
public import FCT.Geometry.Completion
public import FCT.Truss.CoarseningTermination

/-!
# Closed cells of fibrewise closed towers are PL balls with spherical links

In a fibrewise closed tower every cell `x` has a **cell frame** (`HasCellFrame`): a linear map
of ambient barycentric coordinates to `ℝᵈ`, `d` the dimension of `x`, injective on the closed dual
cell `spanned (Ici x)` and with `vertex x` interior to the image.  So the link `spanned (Ioi x)` is
a PL sphere of dimension `d - 1` (`HasCellFrame.standardSpherePair`): this is the sphere clause of
Wei's `distinguished` (Wei `closed_stage`, `cell_coordinates`, statements only).

The frame is built level by level (`Bundle.hasCellFrame`).  Over a base cell `e = proj x` with a
frame `a`, the frame at `x` is `a ∘ proj` when `x` is singular, and `(a ∘ proj, height)` when `x`
is regular, with heights strictly increasing along the fibres.

* Injectivity: a point of the closed cell is determined by its base point and its height
  (`Bundle.eq_of_map_eq_of_height_eq`); over a singular `x` the height is the sheet height of `x`.
* Interior: near `a (vertex e)` the base point lies in the open dual cell of `e`.  A height
  between the sheets of the frame neighbours of a regular `x` (the sheet height of a singular `x`)
  is attained there (`Bundle.exists_height_eq`) by a point whose least vertex is `x`, since the
  height determines the dual cell over a base point (`Bundle.eq_of_isPositioned`).

`STower.hasCellFrame` assembles the levels, and `STower.completion_standardSpherePair` states the
sphere clause for the cubical completion of a tower over a one-point base.
-/

@[expose] public section

open Set Topology TauCeti.AbstractSimplicialComplex FCT.Geometry

namespace FCT.Truss.Bundle

open OneTrussStr

universe u

variable {B : Type u} [PartialOrder B] {E : Type u} [PartialOrder E] {p : Bundle B E}

lemma sheetHeight_vertex [DecidableEq B] (h : E → ℝ) (s : E) (b : B) :
    p.sheetHeight h s (AbstractSimplicialComplex.vertex (orderComplex B) b) = h (p.up s b) := by
  unfold sheetHeight
  rw [AbstractSimplicialComplex.vertex_val, Finsupp.support_single b one_ne_zero,
    Finset.sum_singleton]
  simp [coords]

variable {h : E → ℝ}

lemma sheetHeight_nonneg (hh : IsHeight p h) (s : E) (y : OrdReal B) :
    0 ≤ p.sheetHeight h s y :=
  Finset.sum_nonneg fun _ hb => mul_nonneg (coords_pos hb).le (hh.nonneg _)

lemma sheetHeight_le_topHeight (hc : ∀ y, (p.fibre y).IsClosed) (hh : IsHeight p h) {s : E}
    (hs : p.dim s = 0) {y : OrdReal B} (hy : ∀ b ∈ y.val.support, p.proj s ≤ b) :
    p.sheetHeight h s y ≤ p.topHeight h y := by
  refine Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (coords_pos hb).le
  obtain ⟨h1, -⟩ := up_spec hc hs (hy b hb)
  have := hh.le_fmax (p.up s b)
  rwa [h1] at this

lemma continuous_sheetHeight [Fintype B] (s : E) :
    Continuous fun y : OrdReal B => p.sheetHeight h s y := by
  classical
  have : (fun y : OrdReal B => p.sheetHeight h s y) =
      fun y => ∑ b, coords y b * h (p.up s b) := funext fun y => sheetHeight_eq_sum_univ s y
  rw [this]
  exact continuous_finsetSum _ fun b _ =>
    ((continuous_apply b).comp OrdReal.continuous_coords).mul continuous_const

/-- **A cell frame through a closed layer.**  If the base cell `proj x` has a frame of
dimension `d`, then `x` has one of dimension `d + dim x`. -/
theorem hasCellFrame [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
    (hc : ∀ y, (p.fibre y).IsClosed) {x : E} {d : ℕ} (hb : HasCellFrame (p.proj x) d) :
    HasCellFrame x (d + (p.dim x : ℕ)) := by
  classical
  obtain ⟨aE, haE, hintE⟩ := hb
  set e := p.proj x with he
  let h : E → ℝ := fun f => (p.rk f : ℝ)
  have hh : IsHeight p h := isHeight_rk p
  let push := OrdReal.pushCoords p.proj
  have hpush (w : OrdReal E) : push (coords w) = coords (OrdReal.map p.proj w) :=
    OrdReal.pushCoords_coords _ w
  have hK1 {w : OrdReal E} (hw : w ∈ spanned (Ici x)) : OrdReal.map p.proj w ∈ spanned (Ici e) := by
    intro b hb
    rw [Finset.mem_coe, OrdReal.support_map] at hb
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hb
    exact p.proj.monotone (hw hf)
  have hK2 : OrdReal.map p.proj (AbstractSimplicialComplex.vertex (orderComplex E) x) =
      AbstractSimplicialComplex.vertex (orderComplex B) e := OrdReal.map_vertex _ _
  -- the open set of base points near the apex, in the open dual cell of `e`
  set U := interior (aE '' (coords '' spanned (Ici e))) \ aE '' (coords '' spanned (Ioi e))
  have hUo : IsOpen U := by
    refine isOpen_interior.sdiff ?_
    rw [image_image]
    exact ((isCompact_spanned _).image (aE.continuous.comp OrdReal.continuous_coords)).isClosed
  have hcU : aE (coords (AbstractSimplicialComplex.vertex (orderComplex B) e)) ∈ U := by
    refine ⟨hintE, ?_⟩
    rintro ⟨_, ⟨y, hy, rfl⟩, hyc⟩
    exact sub_ne_zero_of_mem_spanned_Ioi haE hy (sub_eq_zero.2 hyc)
  have hUcell {q : Fin d → ℝ} (hq : q ∈ U) :
      ∃ y ∈ spanned (Ici e), aE (coords y) = q ∧ OrdReal.leastVertex y = e := by
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := interior_subset hq.1
    refine ⟨y, hy, rfl, ?_⟩
    have hle : e ≤ OrdReal.leastVertex y := hy (OrdReal.leastVertex_mem y)
    by_contra hne
    exact hq.2 ⟨_, ⟨y, fun b hb => lt_of_lt_of_le (lt_of_le_of_ne hle (Ne.symm hne))
      (OrdReal.leastVertex_le y hb), rfl⟩, rfl⟩
  have hsupp {y : OrdReal B} (hy : OrdReal.leastVertex y = e) : ∀ b ∈ y.val.support, e ≤ b :=
    fun b hb => hy ▸ OrdReal.leastVertex_le y hb
  -- lifting a positioned height over the open dual cell of `e` into the closed cell of `x`
  have hlift {y : OrdReal B} (hy : OrdReal.leastVertex y = e) {t : ℝ} (h0 : 0 ≤ t)
      (h1 : t ≤ p.topHeight h y) (hpos : p.IsPositioned h y t x) :
      ∃ w ∈ spanned (Ici x), OrdReal.map p.proj w = y ∧ height h w = t := by
    obtain ⟨w, hwy, hwt⟩ := exists_height_eq hc hh y h0 h1
    have hg := isPositioned_leastVertex hc hh w
    rw [hwy, hwt] at hg
    have hproj : p.proj (OrdReal.leastVertex w) = p.proj x := by
      rw [← OrdReal.leastVertex_map, hwy, hy]
    have hgx := eq_of_isPositioned hc hh hg hpos hproj
    exact ⟨w, fun f hf => hgx ▸ OrdReal.leastVertex_le w hf, hwy, hwt⟩
  rcases fin2_eq_zero_or_one (p.dim x) with hd | hd
  · -- `x` singular: the frame of the base
    rw [hd, Fin.val_zero, add_zero]
    have hht {w : OrdReal E} (hw : w ∈ spanned (Ici x)) :
        height h w = p.sheetHeight h x (OrdReal.map p.proj w) := by
      rw [← sub_eq_zero, height_sub_sheetHeight]
      refine Finset.sum_eq_zero fun f hf => ?_
      rw [← eq_up hc hd (hw hf), sub_self, mul_zero]
    refine ⟨aE.comp push, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ heq
      simp only [ContinuousLinearMap.comp_apply, hpush] at heq
      have hm := coords_injective (haE ⟨_, hK1 hw, rfl⟩ ⟨_, hK1 hw', rfl⟩ heq)
      exact congrArg coords (eq_of_map_eq_of_height_eq hh hm (by rw [hht hw, hht hw', hm]))
    · simp only [ContinuousLinearMap.comp_apply, hpush, hK2]
      refine interior_maximal (fun q hq => ?_) hUo hcU
      obtain ⟨y, hy, rfl, hly⟩ := hUcell hq
      have hpos : p.IsPositioned h y (p.sheetHeight h x y) x := fun s hs hs0 =>
        ⟨fun hle => sheetHeight_le_sheetHeight hc hh hs hs0 hd (hsupp hly) hle,
          fun hlt => sheetHeight_lt_sheetHeight hc hh hs hs0 hd hly hlt,
          fun hle => sheetHeight_le_sheetHeight hc hh hs.symm hd hs0 (hs ▸ hsupp hly) hle,
          fun hlt => sheetHeight_lt_sheetHeight hc hh hs.symm hd hs0 (hs ▸ hly) hlt⟩
      obtain ⟨w, hw, hwy, -⟩ := hlift hly (sheetHeight_nonneg hh x y)
        (sheetHeight_le_topHeight hc hh hd (hsupp hly)) hpos
      exact ⟨_, ⟨w, hw, rfl⟩, by simp only [ContinuousLinearMap.comp_apply, hpush, hwy]⟩
  · -- `x` regular: the frame of the base and the height
    rw [hd]
    obtain ⟨c, c', hcov, hcov', -, -, hcd, hc'd⟩ :=
      exists_neighbours (hc e) (a := ⟨x, rfl⟩) ((dim_mk ⟨x, rfl⟩).symm.trans hd)
    have hcs : p.dim c.1 = 0 := (dim_mk c).trans hcd
    have hcs' : p.dim c'.1 = 0 := (dim_mk c').trans hc'd
    have hce : p.proj c.1 = e := c.2
    have hce' : p.proj c'.1 = e := c'.2
    have hcx : h c.1 < h x := hh.1 e c ⟨x, rfl⟩ ((p.fibre e).fLT_of_fCov hcov)
    have hxc' : h x < h c'.1 := hh.1 e ⟨x, rfl⟩ c' ((p.fibre e).fLT_of_fCov hcov')
    -- a height strictly between the neighbouring sheets is positioned like `x`
    have hposR {y : OrdReal B} (hly : OrdReal.leastVertex y = e) {t : ℝ}
        (ht1 : p.sheetHeight h c.1 y < t) (ht2 : t < p.sheetHeight h c'.1 y) :
        p.IsPositioned h y t x := by
      intro s hs hs0
      have hne : h s ≠ h x := fun heq => by
        have := hh.eq_of_eq hs heq
        subst this
        rw [hd] at hs0
        exact absurd hs0 (by decide)
      have below (hlt : h s < h x) : p.sheetHeight h s y ≤ p.sheetHeight h c.1 y := by
        have hfl : (p.fibre e).FLT ⟨s, hs⟩ ⟨x, rfl⟩ := hh.fLT_of_lt hlt
        exact sheetHeight_le_sheetHeight hc hh (hs.trans hce.symm) hs0 hcs
          (fun b hb => by rw [hce]; exact hsupp hly b hb) (hh.le ((p.fibre e).fLE_of_fLT_of_fCov hcov hfl))
      have above (hlt : h x < h s) : p.sheetHeight h c'.1 y ≤ p.sheetHeight h s y := by
        have hcs2 : h c'.1 ≤ h s := le_of_not_gt fun hlt2 =>
          hcov'.2 (hh.fLT_of_lt (s := ⟨x, rfl⟩) (t := ⟨s, hs⟩) hlt)
            (hh.fLT_of_lt (s := ⟨s, hs⟩) (t := c') hlt2)
        have hy : ∀ b ∈ y.val.support, p.proj s ≤ b := fun b hb => hs ▸ hsupp hly b hb
        exact sheetHeight_le_sheetHeight hc hh (hce'.trans hs.symm) hcs' hs0 hy hcs2
      refine ⟨fun hle => ?_, fun hlt => ?_, fun hle => ?_, fun hlt => ?_⟩
      · exact (below (lt_of_le_of_ne hle hne)).trans ht1.le
      · exact (below hlt).trans_lt ht1
      · exact ht2.le.trans (above (lt_of_le_of_ne hle (Ne.symm hne)))
      · exact ht2.trans_le (above hlt)
    let aF : (E → ℝ) →L[ℝ] (Fin d → ℝ) × ℝ :=
      (aE.prodMap (ContinuousLinearMap.id ℝ ℝ)).comp (p.embed h)
    have haF (w : OrdReal E) : aF (coords w) = (aE (coords (OrdReal.map p.proj w)), height h w) := by
      simp [aF, embed_coords]
    have hhv : height h (AbstractSimplicialComplex.vertex (orderComplex E) x) = h x := by
      simp [height, coords]
    refine hasCellFrame_of_clm (V := (Fin d → ℝ) × ℝ) (by simp) aF ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ heq
      rw [haF, haF, Prod.mk.injEq] at heq
      have hm := coords_injective (haE ⟨_, hK1 hw, rfl⟩ ⟨_, hK1 hw', rfl⟩ heq.1)
      exact congrArg coords (eq_of_map_eq_of_height_eq hh hm heq.2)
    · rw [haF, hK2, hhv]
      obtain ⟨G, hG, hGy⟩ := exists_continuousOn_comp aE (isCompact_spanned (Ici e)) haE
        (fun y => p.sheetHeight h c.1 y) (continuous_sheetHeight c.1)
      obtain ⟨G', hG', hGy'⟩ := exists_continuousOn_comp aE (isCompact_spanned (Ici e)) haE
        (fun y => p.sheetHeight h c'.1 y) (continuous_sheetHeight c'.1)
      have hUsub : U ⊆ aE '' (coords '' spanned (Ici e)) := fun q hq => interior_subset hq.1
      have hfst : MapsTo Prod.fst (Prod.fst ⁻¹' U : Set ((Fin d → ℝ) × ℝ)) U := fun _ hq => hq
      set O1 : Set ((Fin d → ℝ) × ℝ) := Prod.fst ⁻¹' U ∩ (fun q => q.2 - G q.1) ⁻¹' Ioi 0
      have hO1 : IsOpen O1 :=
        (continuous_snd.continuousOn.sub ((hG.mono hUsub).comp continuous_fst.continuousOn
          hfst)).isOpen_inter_preimage (hUo.preimage continuous_fst) isOpen_Ioi
      set O : Set ((Fin d → ℝ) × ℝ) := O1 ∩ (fun q => G' q.1 - q.2) ⁻¹' Ioi 0
      have hO : IsOpen O :=
        ((((hG'.mono hUsub).comp continuous_fst.continuousOn hfst).sub
          continuous_snd.continuousOn).mono inter_subset_left).isOpen_inter_preimage hO1 isOpen_Ioi
      have hve : AbstractSimplicialComplex.vertex (orderComplex B) e ∈ spanned (Ici e) := by
        intro b hb
        rw [Finset.mem_coe, AbstractSimplicialComplex.vertex_val] at hb
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hb)]
        exact le_refl e
      have hup : p.up c.1 e = c.1 := by have := up_self hc hcs; rwa [hce] at this
      have hup' : p.up c'.1 e = c'.1 := by have := up_self hc hcs'; rwa [hce'] at this
      refine interior_maximal (fun q hq => ?_) hO ⟨⟨hcU, ?_⟩, ?_⟩
      · obtain ⟨⟨hq1, hq2⟩, hq3⟩ := hq
        obtain ⟨y, hy, hyq, hly⟩ := hUcell hq1
        simp only [mem_preimage, mem_Ioi, sub_pos] at hq2 hq3
        rw [← hyq, hGy y hy] at hq2
        rw [← hyq, hGy' y hy] at hq3
        obtain ⟨w, hw, hwy, hwt⟩ := hlift hly ((sheetHeight_nonneg hh c.1 y).trans hq2.le)
          (hq3.le.trans (sheetHeight_le_topHeight hc hh hcs' (fun b hb => by
            rw [hce']; exact hsupp hly b hb))) (hposR hly hq2 hq3)
        refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
        rw [haF, hwy, hwt, hyq]
      · simp only [mem_preimage, mem_Ioi, sub_pos]
        rw [hGy _ hve, sheetHeight_vertex, hup]
        exact hcx
      · simp only [mem_preimage, mem_Ioi, sub_pos]
        rw [hGy' _ hve, sheetHeight_vertex, hup']
        exact hxc'

end FCT.Truss.Bundle

namespace FCT.Truss.STower

universe u

variable {B : PartOrd.{u}}

lemma totalDim_snoc {n : ℕ} (s : Fin n → Fin 2) (a : Fin 2) :
    totalDim (Fin.snoc (α := fun _ => Fin 2) s a) = totalDim s + (a : ℕ) := by
  simp [totalDim, Fin.sum_univ_castSucc]

/-- **Cell frames in a fibrewise closed tower.**  Given cell frames on a finite base, every cell
`x` of a fibrewise closed tower has a cell frame of dimension the base dimension of its
projection plus its total dimension (Wei, `cell_coordinates`, statement only). -/
theorem hasCellFrame [Finite B] {dB : B → ℕ} (hB : ∀ b, HasCellFrame b (dB b)) :
    {n : ℕ} → {F : PartOrd.{u}} → (T : STower B n F) → T.IsFibClosed →
      ∀ x : F, HasCellFrame x (dB (T.proj x) + totalDim (T.dimSig x))
  | 0, _, base, _, x => by simpa [totalDim] using hB x
  | _ + 1, _, @snoc _ _ E F T p, hT, x => by
    classical
    have := T.finite_top
    have := (snoc T p).finite_top
    let := Fintype.ofFinite E
    let := Fintype.ofFinite F
    have ih := hasCellFrame hB T hT.1 (p.proj x)
    have := Bundle.hasCellFrame hT.2 ih
    rw [dimSig_snoc, totalDim_snoc, ← add_assoc]
    exact this

/-- **The sphere clause of Wei's `distinguished`.**  In the cubical completion of a tower over a
one-point base, the link `spanned (Ioi z)` of every cell `z` is a PL sphere of dimension one less
than the total dimension of `z`: a standard sphere pair with empty marked set. -/
theorem completion_standardSpherePair [Finite B] [Subsingleton B] {n : ℕ} {F : PartOrd.{u}}
    (T : STower B n F) (z : T.completion.top) :
    StandardSpherePair (spanned (Ioi z)) ∅ (totalDim (T.completion.tower.dimSig z)) 0 := by
  classical
  have := T.completion.tower.finite_top
  let := Fintype.ofFinite T.completion.top
  have h := hasCellFrame (dB := fun _ => 0) (fun b => hasCellFrame_of_subsingleton b)
    T.completion.tower (completion_isFibClosed T) z
  rw [zero_add] at h
  exact h.standardSpherePair

/-- The same inside an upper marked set: for `K` upper and `z ∈ K`, the link inside `K` is the
whole link (Wei's form, with `K = r⁻¹ Q`). -/
theorem completion_standardSpherePair_inter [Finite B] [Subsingleton B] {n : ℕ}
    {F : PartOrd.{u}} (T : STower B n F) {K : Set T.completion.top} (hK : IsUpperSet K)
    {z : T.completion.top} (hz : z ∈ K) :
    StandardSpherePair (spanned (K ∩ Ioi z)) ∅ (totalDim (T.completion.tower.dimSig z)) 0 := by
  have hKz : K ∩ Ioi z = Ioi z := inter_eq_right.2 fun _ hy => hK (le_of_lt hy) hz
  rw [hKz]
  exact completion_standardSpherePair T z

end FCT.Truss.STower
