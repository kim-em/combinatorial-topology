module

public import FCT.Realization.HomDegStrict

/-!
# Straightening maps of mesh towers, and fullness for mesh degeneracies

Dorn–Douglas, *Framed combinatorial topology*, DD arXiv:2112.14700, Term 4.17 and Term 4.59
(mesh degeneracies, with the interval-strata clause), Constr 4.92 (the interpolation of cuts),
Rmk 4.101 and Prop 4.82.

A map `d` of 1-mesh families out of a closed bundle `F` over a base with a cellular model is
**straightened** by the interpolation of FCT/Realization/Interp.lean: the cuts of `F` are carried
to their images under `d`, which may collide, and each interval between consecutive cuts goes
strictly monotonically onto the interval between the images of its end cuts, or to a point when
these images agree (`MeshFamily.straightPair`, a cut pair whose second cuts are only weakly
increasing). The straightened map `MeshFamily.straight` sends every point to the stratum of its
image under `d` (`MeshFamily.tot_straight`); it is surjective on fibres when `d` is
(`MeshFamily.fibSurj_straight`), and when `d` is singular it is strictly increasing on every
interval stratum it does not collapse (**`MeshFamily.intvStrict_straight`**).

Up a tower, every stage is first transported to the straightened stage below
(`MeshFamily.Hom.transport`), then straightened:
**`MeshTower.Hom.exists_straight`**, for closed towers with cellular models of their bases.
Hence **every mesh degeneracy of closed towers sends every point to the same stratum as a mesh
degeneracy in DD's sense** (`MeshTower.Hom.exists_isStrictDegeneracy_sameLab`), with the same
entrance path truss map. For closed `n`-meshes:

* **`NMesh.exists_isStrictDegeneracy_etrs`**: fullness of `ETrs` on mesh degeneracies in DD's
  sense, so the fibres of `ETrs` on these are nonempty;
* **`NMesh.contractibleSpace_strictDegMshFib_full`** (nonempty and contractible fibres),
  **`NMesh.etrsStrictDegMshMap_homotopyEquiv`**, **`NMesh.zerothHomotopyStrictDegEquiv`**,
  **`NMesh.subsingleton_homotopyGroup_strictDeg`**, bundled as
  **`meshStrictDegWeakEquivClosed`**: the space of mesh degeneracies in DD's sense is homotopy
  equivalent, through `ETrs`, to the discrete set of truss degeneracies.
-/

@[expose] public section

noncomputable section

open Set Filter Topology FCT.Geometry FCT.Truss

namespace FCT.Mesh

namespace MeshFamily

universe u v w

/-! ### Heights between consecutive cuts -/

section Between

variable {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S} (F : MeshFamily σ)

/-- **The height between two consecutive cuts.** -/
lemma height_of_between {b : B} {j : ℕ} (hj : j + 1 < F.ncut (σ b)) {y : ℝ}
    (h₁ : F.cut (σ b) j b < y) (h₂ : y < F.cut (σ b) (j + 1) b) : F.height b y = 2 * j + 2 := by
  have hn : y ∉ F.cutSet b := by
    intro hy
    obtain ⟨k, hk, rfl⟩ := F.mem_cutSet.1 hy
    rcases le_or_gt k j with h | h
    · exact (F.cut_le h (by omega)).not_gt h₁
    · exact (F.cut_le (show j + 1 ≤ k by omega) hk).not_gt h₂
  have e₁ := F.height_mono (b := b) h₁.le
  have e₂ := F.height_mono (b := b) h₂.le
  rw [(F.height_eq_odd_iff (i := j)).2 ⟨by omega, rfl⟩] at e₁
  rw [(F.height_eq_odd_iff (i := j + 1)).2 ⟨hj, rfl⟩] at e₂
  rw [F.height_even_of_notMem hn] at e₁ e₂ ⊢
  omega

end Between

/-! ### The straightening cut pair -/

section Straight

variable {X : Type u} [TopologicalSpace X] {I : Type v} {τ : X → I}
  {X' : Type u} [TopologicalSpace X'] {I' : Type v} {τ' : X' → I'}
  {F : MeshFamily τ} {F' : MeshFamily τ'} (hF : F.IsClosedBundle) {b : StratMap τ τ'}
  (d : Hom F F' b) {P : Type w} [PartialOrder P] (M : CellModel τ P)

open Classical in
/-- The height of the image under `d` of a point of `X × ℝ`, and `0` off the total space. -/
def imHt (q : X × ℝ) : ℝ := if h : q ∈ F.total then (d.toFun ⟨q, h⟩).1.2 else 0

lemma imHt_of_mem {q : X × ℝ} (h : q ∈ F.total) : imHt d q = (d.toFun ⟨q, h⟩).1.2 := by
  simp [imHt, h]

lemma continuousOn_imHt : ContinuousOn (imHt d) F.total := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : F.total.domRestrict (imHt d) = fun q : F.total ↦ (d.toFun q).1.2 :=
    funext fun q ↦ imHt_of_mem d q.2
  rw [this]
  exact continuous_snd.comp (continuous_subtypeVal.comp d.continuous)

/-- The image of a point lies in the fibre over the image of its base point. -/
lemma im_mem (p : F.total) : (d.toFun p).1.2 ∈ F'.supp (b.toFun p.1.1) := by
  have h : (d.toFun p).1.2 ∈ F'.supp (d.toFun p).1.1 := (d.toFun p).2
  rwa [d.fst] at h

variable (F) in
/-- The point at the extension of the `j`-th cut over the cell `z`, over the point of `X` at
`v`. -/
def cutPt (z : P) (j : ℕ) (v : OrdReal P) : X × ℝ :=
  (M.φ.symm v, F.extendCut (M.ι z) j (M.φ.symm v))

include hF in
lemma ncut_pos_cell (z : P) : 0 < F.ncut (M.ι z) := by
  have := (F.lo_cut (M.pt z) (hF.2 _).1).1
  rwa [M.label_pt] at this

include hF in
/-- The extended cuts land on cuts, so their points lie in the total space. -/
lemma cutPt_mem {z : P} {j : ℕ} (hj : j < F.ncut (M.ι z)) {v : OrdReal P}
    (hv : v ∈ spanned (Ici z)) : cutPt F M z j v ∈ F.total := by
  obtain ⟨m, hm, he, -⟩ := hF.hasSingularLimits.extendCut_eq hj (mem_closure_symm M hv)
  change F.extendCut (M.ι z) j (M.φ.symm v) ∈ F.supp (M.φ.symm v)
  rw [he]
  exact F.cut_mem _ hm

include hF in
lemma continuousOn_imHt_cutPt (z : P) {j : ℕ} (hj : j < F.ncut (M.ι z)) :
    ContinuousOn (fun v ↦ imHt d (cutPt F M z j v)) (spanned (Ici z)) :=
  (continuousOn_imHt d).comp (M.φ.symm.continuous.continuousOn.prodMk
    ((hF.hasSingularLimits.continuousOn_extendCut hj).comp M.φ.symm.continuous.continuousOn
      fun _ hv ↦ mem_closure_symm M hv)) fun _ hv ↦ cutPt_mem hF M hj hv

lemma extendCut_lt_cell (z : P) {i j : ℕ} (hij : i < j) (hj : j < F.ncut (M.ι z))
    {v : OrdReal P} (hv : v ∈ dualCell z) :
    F.extendCut (M.ι z) i (M.φ.symm v) < F.extendCut (M.ι z) j (M.φ.symm v) := by
  have hτ : τ (M.φ.symm v) = M.ι z := by rw [label_symm M v]; exact congrArg _ hv
  rw [extendCut_eq_cut_of_continuousOn (hij.trans hj) hτ, extendCut_eq_cut_of_continuousOn hj hτ]
  have := F.cut_lt (M.φ.symm v) hij (by rw [hτ]; exact hj)
  rwa [hτ] at this

include hF in
lemma extendCut_land_zero (z : P) {v : OrdReal P} (hv : v ∈ spanned (Ici z)) :
    F.extendCut (M.ι z) 0 (M.φ.symm v) =
      F.extendCut (M.ι (OrdReal.leastVertex v)) 0 (M.φ.symm v) := by
  have hxs := subset_closure (show M.φ.symm v ∈ τ ⁻¹' {M.ι (OrdReal.leastVertex v)} from
    label_symm M v)
  rw [extendCut_zero_eq_lo hF (mem_closure_symm M hv) (ncut_pos_cell hF M z),
    extendCut_zero_eq_lo hF hxs (ncut_pos_cell hF M _)]

include hF in
lemma extendCut_land_last (z : P) {v : OrdReal P} (hv : v ∈ spanned (Ici z)) :
    F.extendCut (M.ι z) (F.ncut (M.ι z) - 1) (M.φ.symm v) =
      F.extendCut (M.ι (OrdReal.leastVertex v)) (F.ncut (M.ι (OrdReal.leastVertex v)) - 1)
        (M.φ.symm v) := by
  have hxs := subset_closure (show M.φ.symm v ∈ τ ⁻¹' {M.ι (OrdReal.leastVertex v)} from
    label_symm M v)
  rw [extendCut_last_eq_hi hF (mem_closure_symm M hv) (ncut_pos_cell hF M z),
    extendCut_last_eq_hi hF hxs (ncut_pos_cell hF M _)]

/-- **The straightening cut pair** of a map `d` of 1-mesh families out of a closed bundle, over
the cellular model of the base: the cuts of the source, and the heights of their images under
`d`, which may collide. -/
def straightPair [Finite P] : Interp.CutPair P where
  A := univ
  isLowerSet_A := isLowerSet_univ
  n z := F.ncut (M.ι z)
  f z j v := F.extendCut (M.ι z) j (M.φ.symm v)
  g z j v := imHt d (cutPt F M z j v)
  n_pos z _ := ncut_pos_cell hF M z
  continuousOn_f z _ j hj := (hF.hasSingularLimits.continuousOn_extendCut hj).comp
    M.φ.symm.continuous.continuousOn fun _ hv ↦ mem_closure_symm M hv.1
  continuousOn_g z _ j hj := (continuousOn_imHt_cutPt hF d M z hj).mono inter_subset_left
  bdd_g z _ j hj := Interp.bdd_of_continuousOn (continuousOn_imHt_cutPt hF d M z hj) _
  f_lt z _ _ _ hij hj _ hv := extendCut_lt_cell M z hij hj hv
  g_mono z _ i j hij hj v hv := by
    have hs := Interp.CutPair.mem_spanned_of_dualCell hv
    change imHt d (cutPt F M z i v) ≤ imHt d (cutPt F M z j v)
    rw [imHt_of_mem d (cutPt_mem hF M (hij.trans hj) hs), imHt_of_mem d (cutPt_mem hF M hj hs)]
    exact d.mono _ _ rfl (extendCut_lt_cell M z hij hj hv).le
  land z _ j hj v hv := by
    obtain ⟨m, hm, he, -⟩ := hF.hasSingularLimits.extendCut_eq hj (mem_closure_symm M hv.1)
    rw [label_symm M v] at hm he
    have he' : F.extendCut (M.ι z) j (M.φ.symm v) =
        F.extendCut (M.ι (OrdReal.leastVertex v)) m (M.φ.symm v) :=
      he.trans (extendCut_self M hm).symm
    refine ⟨m, hm, he', ?_⟩
    unfold cutPt
    rw [he']
  land_zero z _ v hv := by
    have he := extendCut_land_zero hF M z hv.1
    refine ⟨he, ?_⟩
    unfold cutPt
    rw [he]
  land_last z _ v hv := by
    have he := extendCut_land_last hF M z hv.1
    refine ⟨he, ?_⟩
    unfold cutPt
    rw [he]

variable [Finite P]

lemma straightPair_n (x : X) :
    (straightPair hF d M).n (OrdReal.leastVertex (M.φ x)) = F.ncut (τ x) := by
  change F.ncut _ = _
  rw [← M.label x]

lemma straightPair_f (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (straightPair hF d M).f (OrdReal.leastVertex (M.φ x)) i (M.φ x) = F.cut (τ x) i x := by
  change F.extendCut _ i (M.φ.symm (M.φ x)) = _
  rw [Homeomorph.symm_apply_apply, ← M.label x]
  exact extendCut_eq_cut_of_continuousOn hi rfl

lemma straightPair_g (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (straightPair hF d M).g (OrdReal.leastVertex (M.φ x)) i (M.φ x) =
      (d.toFun ⟨(x, F.cut (τ x) i x), F.cut_mem x hi⟩).1.2 := by
  change imHt d (cutPt F M _ i (M.φ x)) = _
  have : cutPt F M (OrdReal.leastVertex (M.φ x)) i (M.φ x) = (x, F.cut (τ x) i x) := by
    unfold cutPt
    rw [Homeomorph.symm_apply_apply, ← M.label x, extendCut_eq_cut_of_continuousOn hi rfl]
  rw [this]
  exact imHt_of_mem d (F.cut_mem x hi)

lemma supp_eq_straightPair (x : X) : F.supp x =
    Icc ((straightPair hF d M).f (OrdReal.leastVertex (M.φ x)) 0 (M.φ x))
      ((straightPair hF d M).f (OrdReal.leastVertex (M.φ x))
        ((straightPair hF d M).n (OrdReal.leastVertex (M.φ x)) - 1) (M.φ x)) := by
  have hpos := (F.lo_cut x (hF.2 x).1).1
  rw [straightPair_n, straightPair_f hF d M x hpos, straightPair_f hF d M x (by omega),
    closedSupp hF, (F.lo_cut x (hF.2 x).1).2, (F.hi_cut x (hF.2 x).2).2]

variable [Fintype P] [DecidableEq P]

/-- The straightened fibre map sends cuts to the images of the cuts. -/
lemma G_straightPair_cut (x : X) {i : ℕ} (hi : i < F.ncut (τ x)) :
    (straightPair hF d M).G (M.φ x) (F.cut (τ x) i x) =
      (d.toFun ⟨(x, F.cut (τ x) i x), F.cut_mem x hi⟩).1.2 := by
  have := (straightPair hF d M).G_cut trivial (Interp.CutPair.mem_spanned_of_dualCell rfl) trivial
    (by rw [straightPair_n]; exact hi)
  rwa [straightPair_f hF d M x hi, straightPair_g hF d M x hi] at this

lemma G_straightPair_mem (q : F.total) :
    (straightPair hF d M).G (M.φ q.1.1) q.1.2 ∈ F'.supp (b.toFun q.1.1) := by
  set x := q.1.1
  have hq : q.1.2 ∈ F.supp x := q.2
  rw [supp_eq_straightPair hF d M] at hq
  have h := (straightPair hF d M).G_mem_Icc trivial rfl hq
  have hpos := (F.lo_cut x (hF.2 x).1).1
  rw [straightPair_n, straightPair_g hF d M x hpos, straightPair_g hF d M x (by omega)] at h
  exact mem_supp_of_between (im_mem d ⟨(x, F.cut (τ x) 0 x), F.cut_mem x hpos⟩)
    (im_mem d ⟨(x, F.cut (τ x) (F.ncut (τ x) - 1) x), F.cut_mem x (by omega)⟩) h.1 h.2

/-- **The straightened map**, as a map of total spaces. -/
def straightFun (q : F.total) : F'.total :=
  ⟨(b.toFun q.1.1, (straightPair hF d M).G (M.φ q.1.1) q.1.2), G_straightPair_mem hF d M q⟩

/-- **The straightened map sends every point to the stratum of its image under `d`.** -/
lemma height_straightFun (q : F.total) :
    F'.height (b.toFun q.1.1) ((straightPair hF d M).G (M.φ q.1.1) q.1.2) =
      F'.height (b.toFun q.1.1) (d.toFun q).1.2 := by
  set D := straightPair hF d M
  obtain ⟨⟨x, t⟩, hq⟩ := q
  change t ∈ F.supp x at hq
  change F'.height (b.toFun x) (D.G (M.φ x) t) =
    F'.height (b.toFun x) (d.toFun ⟨(x, t), hq⟩).1.2
  set c := OrdReal.leastVertex (M.φ x)
  have hn : D.n c = F.ncut (τ x) := straightPair_n hF d M x
  have hpos := (F.lo_cut x (hF.2 x).1).1
  -- the image heights of the points of the fibre
  have hpt : ∀ {s} (hs : s ∈ F.supp x), imHt d (x, s) = (d.toFun ⟨(x, s), hs⟩).1.2 :=
    fun hs ↦ imHt_of_mem d hs
  by_cases hc : t ∈ F.cutSet x
  · obtain ⟨i, hi, rfl⟩ := F.mem_cutSet.1 hc
    rw [G_straightPair_cut hF d M x hi]
  -- the interior of a piece
  have hq' := hq
  rw [closedSupp hF, ← (F.lo_cut x (hF.2 x).1).2, ← (F.hi_cut x (hF.2 x).2).2] at hq'
  have hlast : t < F.cut (τ x) (F.ncut (τ x) - 1) x :=
    lt_of_le_of_ne hq'.2 fun h ↦ hc (F.mem_cutSet.2 ⟨_, by omega, h.symm⟩)
  obtain ⟨j, hj, hj₁, hj₂⟩ := D.exists_piece (z := c) (x := M.φ x) (y := t) trivial
    (by rw [straightPair_f hF d M x hpos]; exact hq'.1)
    (by rw [hn, straightPair_f hF d M x (by omega)]; exact hlast)
  rw [hn] at hj
  have hfj := straightPair_f hF d M x (i := j) (by omega)
  have hfj' := straightPair_f hF d M x hj
  set a := F.cut (τ x) j x
  set a' := F.cut (τ x) (j + 1) x
  rw [hfj] at hj₁
  rw [hfj'] at hj₂
  have ha : a < t := lt_of_le_of_ne hj₁ fun h ↦ hc (F.mem_cutSet.2 ⟨j, by omega, h⟩)
  have hma : a ∈ F.supp x := F.cut_mem x (i := j) (by omega)
  have hma' : a' ∈ F.supp x := F.cut_mem x hj
  have hGa : D.G (M.φ x) a = (d.toFun ⟨(x, a), hma⟩).1.2 :=
    G_straightPair_cut hF d M x (i := j) (by omega)
  have hGa' : D.G (M.φ x) a' = (d.toFun ⟨(x, a'), hma'⟩).1.2 := G_straightPair_cut hF d M x hj
  have hda : (d.toFun ⟨(x, a), hma⟩).1.2 ≤ (d.toFun ⟨(x, t), hq⟩).1.2 := d.mono _ _ rfl ha.le
  have hda' : (d.toFun ⟨(x, t), hq⟩).1.2 ≤ (d.toFun ⟨(x, a'), hma'⟩).1.2 :=
    d.mono _ _ rfl hj₂.le
  have hGm := D.monotone_G (x := M.φ x) trivial
  have hG₁ : D.G (M.φ x) a ≤ D.G (M.φ x) t := hGm ha.le
  have hG₂ : D.G (M.φ x) t ≤ D.G (M.φ x) a' := hGm hj₂.le
  rcases (hda.trans hda').lt_or_eq with hlt | heq
  · -- a piece that is not collapsed: the image of the open piece is one stratum
    have hgj : D.g c j (M.φ x) < D.g c (j + 1) (M.φ x) := by
      rw [straightPair_g hF d M x (i := j) (by omega), straightPair_g hF d M x hj]; exact hlt
    have hjD : j + 1 < D.n c := by rw [hn]; exact hj
    have e₁ : D.G (M.φ x) a < D.G (M.φ x) t := D.G_lt_of_piece trivial rfl hjD hgj
      hfj.le (by rw [hfj']; exact F.cut_lt x (Nat.lt_succ_self j) hj) ha
    have e₂ : D.G (M.φ x) t < D.G (M.φ x) a' := D.G_lt_of_piece trivial rfl hjD hgj
      (by rw [hfj]; exact hj₁) (by rw [hfj']; exact hj₂) hj₂
    have hcont : ContinuousOn (fun s ↦ imHt d (x, s)) (Icc a a') :=
      (continuousOn_imHt d).comp (Continuous.prodMk_right x).continuousOn
        fun s hs ↦ mem_supp_of_between hma hma' hs.1 hs.2
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc (ha.trans hj₂).le hcont
      (show D.G (M.φ x) t ∈ Icc (imHt d (x, a)) (imHt d (x, a')) by
        rw [hpt hma, hpt hma', ← hGa, ← hGa']; exact ⟨e₁.le, e₂.le⟩)
    have hms : s ∈ F.supp x := mem_supp_of_between hma hma' hs.1 hs.2
    change imHt d (x, s) = _ at hse
    rw [hpt hms] at hse
    have hs₁ : a < s := lt_of_le_of_ne hs.1 fun h ↦ by
      subst h; rw [← hGa] at hse; exact e₁.ne hse
    have hs₂ : s < a' := lt_of_le_of_ne hs.2 fun h ↦ by
      subst h; rw [← hGa'] at hse; exact e₂.ne' hse
    have htot : F.tot ⟨(x, s), hms⟩ = F.tot ⟨(x, t), hq⟩ := Prod.ext rfl (by
      change F.height x s = F.height x t
      rw [F.height_of_between hj hs₁ hs₂, F.height_of_between hj ha hj₂])
    have h₂ := congrArg Prod.snd ((d.comm ⟨(x, s), hms⟩).trans
      ((congrArg d.lab htot).trans (d.comm ⟨(x, t), hq⟩).symm))
    change F'.height (d.toFun _).1.1 (d.toFun _).1.2 =
      F'.height (d.toFun _).1.1 (d.toFun _).1.2 at h₂
    rw [d.fst, d.fst, hse] at h₂
    exact h₂
  · -- a collapsed piece: both maps are constant on it
    have : D.G (M.φ x) t = (d.toFun ⟨(x, t), hq⟩).1.2 := by
      rw [hGa] at hG₁; rw [hGa'] at hG₂
      linarith
    rw [this]

lemma continuous_straightFun : Continuous (straightFun hF d M) :=
  Continuous.subtype_mk ((b.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
    (((straightPair hF d M).continuous_Gp rfl).comp
      ((M.φ.continuous.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (continuous_snd.comp continuous_subtypeVal)))) _

/-- **The straightening** of a map of 1-mesh families out of a closed bundle over a base with a
cellular model: over every point of the base, the cuts go to their images, and each interval
between consecutive cuts goes onto the interval between their images by the interpolation of
cuts (DD Constr 4.92), strictly monotonically unless these images agree. -/
def straight : Hom F F' b where
  toFun := straightFun hF d M
  continuous := continuous_straightFun hF d M
  lab := d.lab
  comm q := by
    rw [← d.comm]
    refine Prod.ext ?_ ?_
    · change τ' (b.toFun q.1.1) = τ' (d.toFun q).1.1
      rw [d.fst]
    · change F'.height (b.toFun q.1.1) ((straightPair hF d M).G (M.φ q.1.1) q.1.2) =
        F'.height (d.toFun q).1.1 (d.toFun q).1.2
      rw [height_straightFun hF d M q, d.fst]
  fst _ := rfl
  mono p q hpq h := by
    change (straightPair hF d M).G (M.φ p.1.1) p.1.2 ≤ (straightPair hF d M).G (M.φ q.1.1) q.1.2
    rw [hpq]
    exact (straightPair hF d M).monotone_G trivial h

lemma straight_apply (q : F.total) :
    ((straight hF d M).toFun q).1 = (b.toFun q.1.1, (straightPair hF d M).G (M.φ q.1.1) q.1.2) :=
  rfl

/-- **The straightening sends every point to the stratum of its image.** -/
lemma tot_straight (q : F.total) : F'.tot ((straight hF d M).toFun q) = F'.tot (d.toFun q) := by
  rw [(straight hF d M).comm, d.comm]
  rfl

lemma isSingular_straight (hs : d.IsSingular) : (straight hF d M).IsSingular := fun z hz ↦ by
  rw [tot_straight]; exact hs z hz

/-- **The straightening of a map surjective on fibres is surjective on fibres.** -/
lemma fibSurj_straight (hd : d.FibSurj) : (straight hF d M).FibSurj := by
  intro x q' hq'
  set D := straightPair hF d M
  have hn : D.n (OrdReal.leastVertex (M.φ x)) = F.ncut (τ x) := straightPair_n hF d M x
  have hpos := (F.lo_cut x (hF.2 x).1).1
  have hlo : F.cut (τ x) 0 x ∈ F.supp x := F.cut_mem x hpos
  have hhi : F.cut (τ x) (F.ncut (τ x) - 1) x ∈ F.supp x := F.cut_mem x (by omega)
  -- the target point is between the images of the end cuts
  obtain ⟨p, hpb, hpq⟩ := hd x q' hq'
  have hp : p.1.2 ∈ F.supp x := hpb ▸ p.2
  have hp' := hp
  rw [closedSupp hF, ← (F.lo_cut x (hF.2 x).1).2, ← (F.hi_cut x (hF.2 x).2).2] at hp'
  have hpp : p = ⟨(x, p.1.2), hp⟩ := Subtype.ext (Prod.ext hpb rfl)
  have h₁ : (d.toFun ⟨(x, _), hlo⟩).1.2 ≤ q'.1.2 := by
    rw [← hpq, hpp]; exact d.mono _ _ rfl hp'.1
  have h₂ : q'.1.2 ≤ (d.toFun ⟨(x, _), hhi⟩).1.2 := by
    rw [← hpq, hpp]; exact d.mono _ _ rfl hp'.2
  rw [← straightPair_g hF d M x hpos, ← straightPair_g hF d M x (by omega), ← hn] at *
  obtain ⟨y, hy, hye⟩ := D.exists_G_eq trivial rfl ⟨h₁, h₂⟩
  have hy' : y ∈ F.supp x := by rw [supp_eq_straightPair hF d M]; exact hy
  exact ⟨⟨(x, y), hy'⟩, rfl, Subtype.ext (Prod.ext hq'.symm hye)⟩

/-- **The straightening of a singular map is strictly increasing on every interval stratum it
does not collapse** (DD Term 4.17). -/
theorem intvStrict_straight (hs : d.IsSingular) : (straight hF d M).IntvStrict := by
  intro p q hpq _ hns hlt
  set D := straightPair hF d M
  obtain ⟨⟨x, t⟩, hp⟩ := p
  obtain ⟨⟨x', t'⟩, hq⟩ := q
  obtain rfl : x = x' := hpq
  change t ∈ F.supp x at hp
  change t' ∈ F.supp x at hq
  change t < t' at hlt
  change D.G (M.φ x) t < D.G (M.φ x) t'
  rw [tot_straight] at hns
  set c := OrdReal.leastVertex (M.φ x)
  have hn : D.n c = F.ncut (τ x) := straightPair_n hF d M x
  have hpos := (F.lo_cut x (hF.2 x).1).1
  have hp' := hp
  have hq' := hq
  rw [closedSupp hF, ← (F.lo_cut x (hF.2 x).1).2, ← (F.hi_cut x (hF.2 x).2).2] at hp' hq'
  obtain ⟨j, hj, hj₁, hj₂⟩ := D.exists_piece (z := c) (x := M.φ x) (y := t) trivial
    (by rw [straightPair_f hF d M x hpos]; exact hp'.1)
    (by rw [hn, straightPair_f hF d M x (by omega)]; exact hlt.trans_le hq'.2)
  have hjD := hj
  rw [hn] at hj
  have hfj := straightPair_f hF d M x (i := j) (by omega)
  have hfj' := straightPair_f hF d M x hj
  refine D.G_lt_of_piece trivial rfl hjD ?_ hj₁ hj₂ hlt
  -- the images of the end cuts of the piece differ, as the image of `p` is not singular
  rw [straightPair_g hF d M x (i := j) (by omega), straightPair_g hF d M x hj]
  rw [hfj] at hj₁
  rw [hfj'] at hj₂
  have hma : F.cut (τ x) j x ∈ F.supp x := F.cut_mem x (i := j) (by omega)
  have hma' : F.cut (τ x) (j + 1) x ∈ F.supp x := F.cut_mem x hj
  have hda : (d.toFun ⟨(x, _), hma⟩).1.2 ≤ (d.toFun ⟨(x, t), hp⟩).1.2 := d.mono _ _ rfl hj₁
  have hda' : (d.toFun ⟨(x, t), hp⟩).1.2 ≤ (d.toFun ⟨(x, _), hma'⟩).1.2 :=
    d.mono _ _ rfl hj₂.le
  refine lt_of_le_of_ne (hda.trans hda') fun heq ↦ hns ?_
  -- otherwise the image of `p` is the image of the cut `j`
  have hpt : d.toFun ⟨(x, t), hp⟩ = d.toFun ⟨(x, _), hma⟩ := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [d.fst, d.fst]
    · exact le_antisymm (hda'.trans heq.ge) hda
  rw [hpt]
  exact hs _ ((F.isSing_tot_iff _).2 (F.mem_cutSet.2 ⟨j, (show j < F.ncut (τ x) by omega), rfl⟩))

/-- **The straightening of a mesh degeneracy is a mesh degeneracy in DD's sense.** -/
theorem isStrictDegeneracy_straight (hd : d.IsDegeneracy) :
    (straight hF d M).IsStrictDegeneracy :=
  ⟨⟨isSingular_straight hF d M hd.1, fibSurj_straight hF d M hd.2.1, hd.2.2⟩,
    intvStrict_straight hF d M hd.1⟩

end Straight

end MeshFamily

/-! ### Towers -/

namespace MeshTower

universe u v w

/-- Mesh degeneracies are singular. -/
theorem Hom.IsDegeneracy.isSingular : {n : ℕ} → {B : Type u} → [TopologicalSpace B] →
    {S : Type v} → {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} →
    {σ' : B' → S'} → {T : MeshTower n σ} → {T' : MeshTower n σ'} → {f : StratMap σ σ'} →
    {h : T.Hom T' f} → h.IsDegeneracy → h.IsSingular
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => trivial
  | _ + 1, _, _, _, _, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, ⟨_, _⟩, ⟨⟨hs, _⟩, hh⟩ =>
    ⟨hs, Hom.IsDegeneracy.isSingular hh⟩

/-- **Straightening maps of closed mesh towers.** A singular map `h` of closed mesh towers, out of
a tower with cellular models of its bases, sends every point to the same stratum as a singular map
over any base map `f'` with the same strata of images as the base map of `h`, strictly increasing
on every interval stratum it does not collapse, and surjective on fibres if `h` is.

At each stage the map is transported to the new base map (`MeshFamily.Hom.transport`), then
straightened (`MeshFamily.straight`); the upper stages are straightened over the straightened
stage. -/
theorem Hom.exists_straight : {n : ℕ} → {B : Type u} → [TopologicalSpace B] → {S : Type v} →
    {σ : B → S} → {B' : Type u} → [TopologicalSpace B'] → {S' : Type v} → {σ' : B' → S'} →
    {T : MeshTower n σ} → {T' : MeshTower n σ'} → T.IsClosedTower → T.HasCells.{u, v, w} →
    T'.IsClosedTower → {f f' : StratMap σ σ'} → (∀ b, σ' (f'.toFun b) = σ' (f.toFun b)) →
    (h : T.Hom T' f) → h.IsSingular →
    ∃ k : T.Hom T' f', k.SameLab h ∧ k.IsSingular ∧ (h.IsFibSurj → k.IsFibSurj) ∧
      k.IsIntvStrict
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
    ⟨PUnit.unit, trivial, trivial, fun _ ↦ trivial, trivial⟩
  | _ + 1, B, _, _, σ, B', _, _, σ', ⟨F, T⟩, ⟨F', T'⟩, ⟨hF, hT⟩, ⟨⟨P, _, _, _, ⟨M⟩⟩, hC⟩,
    ⟨hF', hT'⟩, f, f', hff, ⟨c, h⟩, ⟨hcs, hs⟩ => by
    -- the bottom stage, transported to the new base map
    have hβ : Continuous fun p : Unit × B ↦ f.toFun p.2 := f.continuous.comp continuous_snd
    have hη : Continuous fun p : Unit × B ↦ f'.toFun p.2 := f'.continuous.comp continuous_snd
    set c₁ := MeshFamily.Hom.transport hF' M hβ hη (g := f.lab) (fun p ↦ f.comm p.2)
      (fun p ↦ (hff p.2).trans (f.comm p.2)) (f := fun _ ↦ f) (f' := fun _ ↦ f')
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ c) ()
    have hc₁ : ∀ q, F'.tot (c₁.toFun q) = F'.tot (c.toFun q) := fun q ↦
      MeshFamily.Hom.tot_transport _ _ _ _ _ _ _ _ _ _ q
    have hc₁s : c₁.IsSingular := fun z hz ↦ by rw [hc₁]; exact hcs z hz
    -- then straightened
    set c' := MeshFamily.straight hF c₁ M
    have hc' : ∀ q, F'.tot (c'.toFun q) = F'.tot (c.toFun q) := fun q ↦
      (MeshFamily.tot_straight hF c₁ M q).trans (hc₁ q)
    -- the upper stages, over the straightened stage
    obtain ⟨k, hkl, hks, hkS, hkI⟩ := Hom.exists_straight hT hC hT' (f := c.toStratMap)
      (f' := c'.toStratMap) hc' h hs
    exact ⟨⟨c', k⟩, ⟨hc', hkl⟩, ⟨MeshFamily.isSingular_straight hF c₁ M hc₁s, hks⟩,
      fun hS ↦ ⟨MeshFamily.fibSurj_straight hF c₁ M
        (MeshFamily.Hom.fibSurj_transport _ _ _ _ _ _ _ _ _ (fun _ ↦ hS.1) _), hkS hS.2⟩,
      ⟨MeshFamily.intvStrict_straight hF c₁ M hc₁s, hkI⟩⟩

variable {n : ℕ} {B : Type u} [TopologicalSpace B] {S : Type v} {σ : B → S}
  {B' : Type u} [TopologicalSpace B'] {S' : Type v} {σ' : B' → S'}
  {T : MeshTower n σ} {T' : MeshTower n σ'} {f : StratMap σ σ'}

/-- **Every mesh degeneracy of closed towers sends every point to the same stratum as a mesh
degeneracy in DD's sense** (DD Term 4.17 and Term 4.59), when the source has cellular models of its
bases: its straightening. -/
theorem Hom.exists_isStrictDegeneracy_sameLab (hT : T.IsClosedTower) (hC : T.HasCells.{u, v, w})
    (hT' : T'.IsClosedTower) (h : T.Hom T' f) (hd : h.IsDegeneracy) :
    ∃ k : T.Hom T' f, k.IsStrictDegeneracy ∧ k.SameLab h := by
  obtain ⟨k, hkl, -, hkS, hkI⟩ :=
    Hom.exists_straight hT hC hT' (f' := f) (fun _ ↦ rfl) h hd.isSingular
  exact ⟨k, (Hom.isStrictDegeneracy_iff k).2
    ⟨Hom.isDegeneracy_of_sameLab (fun _ ↦ rfl) hkl hd (hkS hd.isFibSurj), hkI⟩, hkl⟩

/-- **Fullness on mesh degeneracies in DD's sense, closed towers**: every mesh degeneracy of closed
towers has the entrance path truss map of a mesh degeneracy in DD's sense, when the source has
cellular models of its bases. -/
theorem Hom.exists_isStrictDegeneracy_etrs [Fact (IsEntrAntisymm σ)] [Fact (IsEntrAntisymm σ')]
    (hT : T.IsClosedTower) (hC : T.HasCells.{u, v, w}) (hT' : T'.IsClosedTower) (h : T.Hom T' f)
    (hd : h.IsDegeneracy) :
    ∃ k : T.Hom T' f, k.IsStrictDegeneracy ∧
      ETrsGen.map (T.hasEntrBundles_of_isClosedTower hT) (T'.hasEntrBundles_of_isClosedTower hT')
        k = ETrsGen.map _ _ h := by
  obtain ⟨k, hk, hkl⟩ := Hom.exists_isStrictDegeneracy_sameLab hT hC hT' h hd
  exact ⟨k, hk, Tower.Hom.eq_of_eqv _ _ (ETrsGen.map_eqv_of_labEq _ _ (Hom.labEq_of_sameLab hkl))⟩

end MeshTower

/-! ### Closed `n`-meshes -/

namespace NMesh

universe w

variable {n : ℕ}

/-- **Fullness of `ETrs` on mesh degeneracies in DD's sense, closed `n`-meshes** (DD Term 4.17,
Term 4.59 and Rmk 4.101): every degeneracy of the entrance path trusses of closed `n`-meshes is the
entrance path truss map of a mesh degeneracy in DD's sense. -/
theorem exists_isStrictDegeneracy_etrs (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id) (hc : c.IsDegeneracy) :
    ∃ h : M.Hom M' (StratMap.id pointStrat), h.IsStrictDegeneracy ∧ ETrsGen.map _ _ h = c := by
  obtain ⟨h, hh, rfl⟩ := exists_isDegeneracy_etrs M M' hM hM' c hc
  exact MeshTower.Hom.exists_isStrictDegeneracy_etrs hM (M.hasCells hM) hM' h hh

/-- **Weak faithfulness and fullness on mesh degeneracies in DD's sense, closed `n`-meshes** (DD
Rmk 4.101 for degeneracies, with Term 4.17 in full): over every degeneracy of entrance path trusses
the fibre of `ETrs` on mesh degeneracies is nonempty and contractible. -/
theorem contractibleSpace_strictDegMshFib_full (M M' : NMesh n) (hM : M.IsClosedTower)
    (hM' : M'.IsClosedTower)
    (c : (ETrsGen M (M.hasEntrBundles_of_isClosedTower hM)).Hom
      (ETrsGen M' (M'.hasEntrBundles_of_isClosedTower hM')) OrderHom.id) (hc : c.IsDegeneracy) :
    (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty ∧
      ContractibleSpace (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c) := by
  obtain ⟨h, hh, he⟩ := exists_isStrictDegeneracy_etrs M M' hM hM' c hc
  have hne : (MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ c).Nonempty :=
    ⟨⟨h.data, h, hh, rfl⟩, (MeshTower.etrsStrictDegMsh_eq _ _ _ h rfl).trans he⟩
  exact ⟨hne, contractibleSpace_strictDegMshFib M M' hM hM' c hne⟩

section StrictDeg

variable (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower)

/-- The entrance path truss functor on mesh degeneracies in DD's sense of closed `n`-meshes, into
the discrete space of truss degeneracies; continuous by DD Prop 4.82
(`MeshTower.isLocallyConstant_etrsStrictDegMsh`). -/
def etrsStrictDegMshMap :
    C(MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat), DegTrussHom M M' hM hM') where
  toFun e := ⟨MeshTower.etrsStrictDegMsh _ _ e, MeshTower.etrsDegMsh_isDegeneracy _ _ _⟩
  continuous_toFun := by
    refine continuous_discrete_rng.2 fun b ↦ ?_
    convert (MeshTower.isLocallyConstant_etrsStrictDegMsh (M.hasEntrBundles_of_isClosedTower hM)
      (M'.hasEntrBundles_of_isClosedTower hM') (f := StratMap.id pointStrat)).isOpen_fiber b.1
      using 1
    ext e
    exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

lemma preimage_etrsStrictDegMshMap (d : DegTrussHom M M' hM hM') :
    etrsStrictDegMshMap M M' hM hM' ⁻¹' {d} =
      MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _ d.1 := by
  ext e
  exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

/-- **The space of mesh degeneracies in DD's sense of closed `n`-meshes is homotopy equivalent,
through `ETrs`, to the discrete set of degeneracies of their entrance path trusses** (DD Rmk 4.101
and Prop 4.82). -/
theorem etrsStrictDegMshMap_homotopyEquiv : ∃ g : C(DegTrussHom M M' hM hM',
      MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
    (g.comp (etrsStrictDegMshMap M M' hM hM')).Homotopic (ContinuousMap.id _) ∧
      ((etrsStrictDegMshMap M M' hM hM').comp g).Homotopic (ContinuousMap.id _) :=
  exists_homotopyEquiv_of_fibres _ fun d ↦ by
    have := (contractibleSpace_strictDegMshFib_full M M' hM hM' d.1 d.2).2
    exact (Homeomorph.setCongr (preimage_etrsStrictDegMshMap M M' hM hM' d)).contractibleSpace

/-- **The path components of the space of mesh degeneracies in DD's sense of closed `n`-meshes are
the degeneracies of their entrance path trusses.** -/
def zerothHomotopyStrictDegEquiv :
    ZerothHomotopy (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) ≃
      DegTrussHom M M' hM hM' :=
  zerothHomotopyEquivOfFibres (etrsStrictDegMshMap M M' hM hM')
    (fun d ↦ by
      obtain ⟨⟨e, he⟩, -⟩ := contractibleSpace_strictDegMshFib_full M M' hM hM' d.1 d.2
      exact ⟨e, Subtype.ext he⟩)
    (fun a b hab ↦ by
      have hfib := (contractibleSpace_strictDegMshFib_full M M' hM hM' _
        (etrsStrictDegMshMap M M' hM hM' b).2).2
      have ha : a ∈ MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _
          (etrsStrictDegMshMap M M' hM hM' b).1 := congrArg Subtype.val hab
      exact (PathConnectedSpace.joined (⟨a, ha⟩ : MeshTower.StrictDegMshFib _ _ _) ⟨b, rfl⟩).map
        continuous_subtypeVal)

@[simp] lemma zerothHomotopyStrictDegEquiv_mk
    (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) :
    zerothHomotopyStrictDegEquiv M M' hM hM' (ZerothHomotopy.mk e) =
      etrsStrictDegMshMap M M' hM hM' e := rfl

include hM hM' in
/-- **All homotopy groups of the space of mesh degeneracies in DD's sense of closed `n`-meshes
vanish**, at every base point and in every positive dimension. -/
theorem subsingleton_homotopyGroup_strictDeg (N : Type w) [Nonempty N]
    (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) :
    Subsingleton
      (HomotopyGroup N (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) e) := by
  have hx : e ∈ MeshTower.StrictDegMshFib (f := StratMap.id pointStrat) _ _
      (MeshTower.etrsStrictDegMsh (M.hasEntrBundles_of_isClosedTower hM)
        (M'.hasEntrBundles_of_isClosedTower hM') e) := rfl
  obtain ⟨K⟩ := MeshTower.nonempty_homotopyRel_strictDegMshFib hM hM' (M.hasCells hM) _ ⟨e, hx⟩
  have := subsingleton_homotopyGroup_of_homotopyRel K N
  exact subsingleton_homotopyGroup_of_subset (etrsStrictDegMshMap M M' hM hM').continuous hx
    (fun y hy ↦ congrArg Subtype.val hy) N

end StrictDeg

end NMesh

/-- **`ETrs` on mesh degeneracies in DD's sense of closed `n`-meshes is a weak equivalence onto
truss degeneracies** (DD Term 4.17, Term 4.59, Rmk 4.101 and Prop 4.82): for closed `n`-meshes `M`,
`M'`, the map `ETrs` from the space of mesh degeneracies `M → M'` in DD's sense to the discrete set
of degeneracies of entrance path trusses is a homotopy equivalence and a bijection on path
components, and all homotopy groups of positive dimension of the space vanish. -/
def MeshStrictDegWeakEquivClosed (n : ℕ) : Prop :=
  ∀ (M M' : NMesh n) (hM : M.IsClosedTower) (hM' : M'.IsClosedTower),
    (∃ g : C(NMesh.DegTrussHom M M' hM hM',
        MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
      (g.comp (NMesh.etrsStrictDegMshMap M M' hM hM')).Homotopic (ContinuousMap.id _) ∧
        ((NMesh.etrsStrictDegMshMap M M' hM hM').comp g).Homotopic (ContinuousMap.id _)) ∧
    (∃ E : ZerothHomotopy (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) ≃
        NMesh.DegTrussHom M M' hM hM',
      ∀ e, E (ZerothHomotopy.mk e) = NMesh.etrsStrictDegMshMap M M' hM hM' e) ∧
    ∀ (N : Type) [Nonempty N] (e : MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)),
      Subsingleton
        (HomotopyGroup N (MeshTower.StrictDegMshHomSp M M' (StratMap.id pointStrat)) e)

/-- `ETrs` on mesh degeneracies in DD's sense of closed `n`-meshes is a weak equivalence onto truss
degeneracies. -/
theorem meshStrictDegWeakEquivClosed (n : ℕ) : MeshStrictDegWeakEquivClosed n := fun M M' hM hM' ↦
  ⟨NMesh.etrsStrictDegMshMap_homotopyEquiv M M' hM hM',
    ⟨NMesh.zerothHomotopyStrictDegEquiv M M' hM hM', fun _ ↦ rfl⟩,
    fun N _ e ↦ NMesh.subsingleton_homotopyGroup_strictDeg M M' hM hM' N e⟩

end FCT.Mesh
